import FrontierResearch

open FrontierResearch
open FrontierResearch.Arithmetic

-- Direct comparisons with the published implementation. Its eager search
-- for W = 22, 26, 28 at length six would exceed practical resources.
#guard (List.range 6).map row == (List.range 6).map Spectrum.spectrum
#guard ((List.range 65).filter (fun w => ![22,26,28].contains w)).all
  (fun w => filter? 6 w == some (Spectrum.test 6 w))
#guard [29,30,31].map (Spectrum.test 6) == [true,false,true]
#guard [22,26,28].map (filter? 6) == [some false,some true,some false]
#guard [46,58,76,78].map (filter? 8) == [some true,some true,some false,some false]
#guard [125,126,127].map (filter? 9) == [some true,some false,some true]
#guard [251,252,253,254,255].map (filter? 10) ==
  [some true,some false,some false,some true,some true]
#guard filter? 10 177 == some true
#guard filter? 10 178 == none
#guard filter? 45 (127*2^19-2) == some true
#guard filter? 45 (127*2^19-1) == none
#guard filter? 1000000000 1000000000 == some true
#guard filter? 1000000000 1 == some false
#guard filter? 1006 (29*2^1000-1) == some false

-- Kernel equalities for every input and complete rows, including the
-- three length-six cases omitted from the direct evaluation above.
#check product_region
#check below_iff
#check quarter_test
#check outside
#check ternary
#check reachable
#check undecided
#check test_eq
#check closed_iff
#check six
#check seven
#check eight
#check nine
#print axioms FrontierResearch.Arithmetic.test_eq
#eval [29,30,31].map (Spectrum.test 6)
#eval (List.range 10).map (fun n => (row n).length)
