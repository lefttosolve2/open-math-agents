import OMAStatements.S_mo_346180

-- Problem: Saturation with respect to $f$ of an ideal $I$
-- Upstream: formal-conjectures statements/mo-346180.lean:0 (declaration OMA.S_mo_346180.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hQ hprim g
    subst hQ
    constructor
    · rintro ⟨n, hn⟩ J hJ hf
      have hle : Q.inf id ≤ J := Finset.inf_le (f := id) hJ
      have hmem : g * f ^ n ∈ J := by
        rw [mul_comm]
        exact hle hn
      rcases (Ideal.isPrimary_iff.mp (hprim J hJ)).2 hmem with h | h
      · exact h
      · exact absurd (Ideal.mem_radical_of_pow_mem h) hf
    · clear hprim
      induction Q using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, by simp⟩
      | insert a s ha ih =>
        intro h
        obtain ⟨n, hn⟩ := ih (fun J hJ hf => h J (Finset.mem_insert_of_mem hJ) hf)
        by_cases hfa : f ∈ a.radical
        · obtain ⟨m, hm⟩ := hfa
          refine ⟨m + n, ?_⟩
          rw [Finset.inf_insert]
          refine ⟨?_, ?_⟩
          · have : f ^ (m + n) * g = f ^ m * (f ^ n * g) := by ring
            rw [this]
            exact a.mul_mem_right _ hm
          · have : f ^ (m + n) * g = f ^ m * (f ^ n * g) := by ring
            rw [this]
            exact Ideal.mul_mem_left _ _ hn
        · refine ⟨n, ?_⟩
          rw [Finset.inf_insert]
          exact ⟨Ideal.mul_mem_left _ _ (h a (Finset.mem_insert_self a s) hfa), hn⟩
  · intro k σ _ _ _ I f
    ext x
    simp only [mem_zeroLocus_iff, mem_vanishingIdeal_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro hx g ⟨n, hn⟩
      apply hx
      rintro y ⟨hyI, hyf⟩
      have h1 := hyI _ hn
      rw [map_mul, map_pow] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (eq_zero_of_pow_eq_zero h) hyf
      · exact h
    · intro hx h hh
      have hrad : h * f ∈ I.radical := by
        have hN : vanishingIdeal k (zeroLocus k I) = I.radical :=
          vanishingIdeal_zeroLocus_eq_radical I
        rw [← hN, mem_vanishingIdeal_iff]
        intro y hy
        rw [map_mul]
        by_cases hyf : aeval y f = 0
        · rw [hyf, mul_zero]
        · rw [hh y ⟨mem_zeroLocus_iff.mp hy, hyf⟩, zero_mul]
      obtain ⟨m, hm⟩ := hrad
      have h2 : aeval x (h ^ m) = 0 := by
        apply hx
        refine ⟨m, ?_⟩
        rw [← mul_pow, mul_comm]
        exact hm
      rw [map_pow] at h2
      exact eq_zero_of_pow_eq_zero h2
