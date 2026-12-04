import OMAStatements.S_mo_346180
theorem W346180.pow_all {R : Type*} [CommRing R] (f g : R) (Q : Finset (Ideal R))
    (h : ∀ J ∈ Q, f ∈ J.radical ∨ g ∈ J) : ∃ n : ℕ, ∀ J ∈ Q, f ^ n * g ∈ J := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨0, fun J hJ => absurd hJ (Finset.notMem_empty J)⟩
  | insert K Q hK ih =>
    obtain ⟨n, hn⟩ := ih (fun J hJ => h J (Finset.mem_insert_of_mem hJ))
    rcases h K (Finset.mem_insert_self K Q) with hf | hg
    · obtain ⟨m, hm⟩ := hf
      refine ⟨n + m, fun J hJ => ?_⟩
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · rw [pow_add, mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hm)
      · rw [pow_add, mul_comm (f ^ n), mul_assoc]
        exact Ideal.mul_mem_left _ _ (hn J hJ')
    · refine ⟨n, fun J hJ => ?_⟩
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact Ideal.mul_mem_left _ _ hg
      · exact hn J hJ'

open Set MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hQ hprim g
    constructor
    · rintro ⟨n, hn⟩ J hJ hf
      have hI : f ^ n * g ∈ J := by
        rw [← hQ] at hn
        exact (Finset.inf_le (f := id) hJ) hn
      rw [mul_comm] at hI
      rcases (Ideal.isPrimary_iff.mp (hprim J hJ)).2 hI with h | h
      · exact h
      · exfalso
        apply hf
        obtain ⟨m, hm⟩ := h
        exact ⟨n * m, by rw [pow_mul]; exact hm⟩
    · intro h
      obtain ⟨n, hn⟩ := W346180.pow_all f g Q (fun J hJ => by
        by_cases hf : f ∈ J.radical
        · exact Or.inl hf
        · exact Or.inr (h J hJ hf))
      refine ⟨n, ?_⟩
      rw [← hQ]
      exact (Ideal.span_singleton_le_iff_mem _).mp
        (Finset.le_inf (fun J hJ => (Ideal.span_singleton_le_iff_mem _).mpr (hn J hJ)))
  · intro k σ _ _ _ I f
    ext x
    simp only [mem_zeroLocus_iff, mem_vanishingIdeal_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx g hg
      obtain ⟨n, hn⟩ := hg
      apply hx
      intro y hy
      have hyI : y ∈ zeroLocus k I := hy.1
      have hyf : aeval y f ≠ 0 := hy.2
      have h0 := (mem_zeroLocus_iff.mp hyI) _ hn
      rw [map_mul, map_pow] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (pow_ne_zero n hyf)
      · exact h
    · intro hx h hh
      have hfh : h * f ∈ vanishingIdeal k (zeroLocus k I) := by
        rw [mem_vanishingIdeal_iff]
        intro y hy
        rw [map_mul]
        by_cases hyf : aeval y f = 0
        · rw [hyf, mul_zero]
        · rw [hh y ⟨hy, hyf⟩, zero_mul]
      rw [vanishingIdeal_zeroLocus_eq_radical] at hfh
      obtain ⟨m, hm⟩ := hfh
      have h2 : aeval x (h ^ m) = 0 := hx (h ^ m) ⟨m, by rw [← mul_pow, mul_comm]; exact hm⟩
      rw [map_pow] at h2
      by_contra hne
      exact pow_ne_zero m hne h2
