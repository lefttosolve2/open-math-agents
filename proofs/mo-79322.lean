import OMAStatements.S_mo_79322
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have part1 : ∀ d, d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
    intro d
    simp only [OMA.S_mo_79322.pairedDivisors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨-, hd⟩ | ⟨e, ⟨-, he⟩, rfl⟩)
      · exact hd
      · exact Nat.div_dvd_of_dvd he
    · intro hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      by_cases hds : d ≤ n.sqrt
      · left
        exact ⟨⟨hd0, hds⟩, hd⟩
      · right
        obtain ⟨e, rfl⟩ := hd
        have he0 : 0 < e := Nat.pos_of_mul_pos_left hn
        have hlt : d * e < d * d := by
          have := Nat.sqrt_lt'.1 (lt_of_not_ge hds)
          linarith
        have hed : e < d := lt_of_mul_lt_mul_left hlt (Nat.zero_le d)
        refine ⟨e, ⟨⟨he0, ?_⟩, dvd_mul_left e d⟩, Nat.mul_div_cancel d he0⟩
        apply Nat.le_sqrt.2
        exact Nat.mul_le_mul_right e hed.le
  refine ⟨part1, ?_, ?_⟩
  · intro h
    have hmem := Finset.max'_mem _ h
    rw [Finset.mem_filter] at hmem
    refine ⟨⟨(part1 _).1 hmem.1, hmem.2⟩, ?_⟩
    rintro d ⟨hd, hdm⟩
    exact Finset.le_max' _ d (Finset.mem_filter.2 ⟨(part1 d).2 hd, hdm⟩)
  · intro h
    have hmem := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hmem
    refine ⟨⟨(part1 _).1 hmem.1, hmem.2⟩, ?_⟩
    rintro d ⟨hd, hdm⟩
    exact Finset.min'_le _ d (Finset.mem_filter.2 ⟨(part1 d).2 hd, hdm⟩)
