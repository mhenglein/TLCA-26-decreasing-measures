import FrontierResearch.Spectrum

-- Run with 'lake env lean SpectrumExamples.lean' in formal/ after lake build.
-- These executable checks exercise the implementation. The theorems below
-- are the proofs for all inputs, including those too costly to evaluate.
open FrontierResearch.Spectrum

#check attainable_iff
#check small_iff
#check closed_pair_iff
#print axioms FrontierResearch.Spectrum.attainable_iff

#guard (List.range 6).map spectrum ==
  [[0], [1], [2, 3], [3, 4, 5, 7], [4, 5, 6, 7, 8, 9, 11, 15],
   [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 31]]
#guard [29, 30, 31].map (test 6) == [true, false, true]
#guard test 0 1 == false
#guard test 4 3 == false
-- Directly exercise the bounded generator, bypassing every shortcut.
#guard check 1 0 0
#guard !(check 1 1 1)

#eval (List.range 6).map spectrum
#eval [29, 30, 31].map (test 6)
