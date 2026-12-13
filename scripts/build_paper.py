"""Build the article and a deterministic, source-only ZIP in a clean directory."""
import argparse
from datetime import datetime, timezone
import hashlib
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo


PAPER = Path(__file__).resolve().parents[1] / "paper"
EPOCH = "1797173445"
SOURCES = ("paper.tex",)  # Bibliography is in the article.
INSTRUCTIONS = f"""The wrapper-count spectrum of simply typed lambda terms
TLCA 26 research project

Unpack in an empty directory. The editable article includes its bibliography.
Build with Tectonic 0.17.0 from this directory.

SOURCE_DATE_EPOCH={EPOCH} RAYON_NUM_THREADS=1 tectonic --untrusted paper.tex

The first run may fetch TeX packages. For a cached build add --only-cached.
The package bundle can affect byte equality. The PDF is published at
https://github.com/mhenglein/TLCA-26-decreasing-measures/blob/main/paper/paper.pdf
See the verification section for proof coverage and reproduction instructions.
"""


def source_archive() -> bytes:
    output = BytesIO()
    stamp = datetime.fromtimestamp(int(EPOCH), timezone.utc).timetuple()[:6]
    with ZipFile(output, "w") as archive:
        files = {name: (PAPER / name).read_bytes() for name in SOURCES}
        files["BUILD.txt"] = INSTRUCTIONS.encode()
        for name, data in files.items():
            info = ZipInfo(name, stamp)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data)
    return output.getvalue()


def typeset(archive: bytes, offline: bool) -> bytes:
    with tempfile.TemporaryDirectory(prefix="tlca26-paper-") as temp:
        directory = Path(temp)
        with ZipFile(BytesIO(archive)) as source:
            source.extractall(directory)
        command = ["tectonic", "--untrusted", "--keep-logs"]
        if offline:
            command.append("--only-cached")
        result = subprocess.run(
            [*command, "paper.tex"], check=True, cwd=directory, timeout=180,
            env={**os.environ, "SOURCE_DATE_EPOCH": EPOCH, "RAYON_NUM_THREADS": "1"},
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        log = (directory / "paper.log").read_text(errors="replace")
        problems = re.findall(
            r"^.*(?:Overfull |Underfull |Missing character:|Warning:|^warning:).*$",
            result.stdout + "\n" + log, re.MULTILINE,
        )
        if problems:
            raise SystemExit("\n".join(problems))
        return (directory / "paper.pdf").read_bytes()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the published files without writing")
    parser.add_argument("--offline", action="store_true", help="use cached TeX resources only")
    args = parser.parse_args()
    archive = source_archive()
    try:
        pdf = typeset(archive, args.offline)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout) from error
    for name, data in [("paper-source.zip", archive), ("paper.pdf", pdf)]:
        path = PAPER / name
        if args.check:
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f"{name} differs from the clean build. Check the source and TeX bundle.")
        else:
            path.write_bytes(data)
        print(f"{hashlib.sha256(data).hexdigest()}  {name}")


if __name__ == "__main__":
    main()
