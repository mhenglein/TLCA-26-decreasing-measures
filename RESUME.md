# Test the fifteenth row

15 December 2026 · [Issue 18](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/18) · [Proposed classification](research/work/occurrence-arithmetic/fifteen.md)

Based on [main](https://github.com/mhenglein/TLCA-26-decreasing-measures/commit/012e5929fbca3c177e8e41ef381b4721c33010b6) at `012e5929fbca3c177e8e41ef381b4721c33010b6`, with research through `af316223f155fe5c991970c152dd57d4e6e098c7`. Main verifies the rows through fourteen and an initial interval from fifteen onward.

The new projection and synchronized path arguments propose 5,031 feasible shifted prices at length fifteen, with first gap 2,783. The Python files compile and the updated residue, query and boundary checks in certify.py pass. These checks alone do not establish the negative cases.

## Next test

Confirm the full clean replay of `python3.12 -B research/work/occurrence-arithmetic/verify.py --limit 15` including all typed witnesses and the upper table. In particular check 2783 and the three exclusions from synchronization. Inspect the exact revision and any subsequent corrections before integration. Keep this file off main.
