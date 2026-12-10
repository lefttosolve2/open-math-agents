import OMAReductions.R_oeis_a212294_R1

/-! Step `oeis-a212294.R1.H1`: every `m` with `10 ≤ m ≤ 65` is a sum of distinct twin
primes.  An explicit witness set is given for each of the 56 values. -/

theorem OMA.solution : OMA.R_oeis_a212294_R1.H1 := by
  intro n h10 h65
  interval_cases n
  · refine ⟨({3, 7} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({5, 7} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({13} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 11} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 7} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 13} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({17} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({5, 13} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 17} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 13} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 7, 13} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({5, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 17} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({7, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11, 17} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({29} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 29} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 11, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 13, 19} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({5, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 29} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({7, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11, 29} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({41} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 41} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 11, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 13, 31} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({5, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 41} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({7, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 5, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11, 41} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 7, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({11, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 11, 41} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({13, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 11, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({17, 41} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({59} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({17, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({61} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 59} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 17, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 61} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
  · refine ⟨({3, 19, 43} : Finset ℕ), ?_, ?_⟩
    · intro p hp
      fin_cases hp <;> (unfold OMA.S_oeis_a212294.isTwinPrime; decide)
    · norm_num
