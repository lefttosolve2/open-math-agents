import OMAStatements.S_mo_235835

open OMA.S_mo_235835

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  let R := MonoidAlgebra ℚ G
  let I := augIdeal G
  let q := Ideal.Quotient.mk (I ^ n)
  have hmem (y : R ⧸ I ^ n) : y ∈ I.map q ↔ y ^ n = 0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ n) y
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective q (Ideal.Quotient.mk_surjective (I := I ^ n))).1 h
      rw [← he, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hb n)
    · intro h
      rw [← map_pow] at h
      by_cases hn : n = 0
      · subst n
        have ha : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (by
          change a ∈ I ^ 0
          rw [Submodule.pow_zero, Ideal.one_eq_top]
          exact Submodule.mem_top)
        rw [ha]
        exact Submodule.zero_mem _
      · have ha : a^n ∈ I := Ideal.pow_le_self hn (Ideal.Quotient.eq_zero_iff_mem.1 h)
        have hz := RingHom.mem_ker.1 ha
        rw [map_pow] at hz
        exact Ideal.mem_map_of_mem q (RingHom.mem_ker.2 (eq_zero_of_pow_eq_zero hz))
  rw [hmem, hmem, ← map_pow]
  exact f.map_eq_zero_iff
