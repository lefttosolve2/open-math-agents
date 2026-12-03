import OMAStatements.S_mo_346180
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hQ hprim g
    constructor
    · rintro ⟨n, hn⟩ J hJ hf
      have hmem : f ^ n * g ∈ Q.inf id := by
        rw [hQ]
        exact hn
      have hle : Q.inf id ≤ J := Finset.inf_le hJ
      have hJ' : g * f ^ n ∈ J := by
        rw [mul_comm]
        exact hle hmem
      rcases (Ideal.isPrimary_iff.mp (hprim J hJ)).2 hJ' with h | h
      · exact h
      · exfalso
        apply hf
        obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp h
        exact Ideal.mem_radical_iff.mpr ⟨n * m, by rw [pow_mul]; exact hm⟩
    · intro h
      have hex : ∀ J ∈ Q, ∃ m : ℕ, f ^ m * g ∈ J := by
        intro J hJ
        by_cases hf : f ∈ J.radical
        · obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hf
          exact ⟨m, J.mul_mem_right g hm⟩
        · exact ⟨0, by rw [pow_zero, one_mul]; exact h J hJ hf⟩
      choose! n hn using hex
      refine ⟨Q.sup n, ?_⟩
      rw [← hQ]
      have key : ∀ (Q' : Finset (Ideal R)) (x : R), (∀ J ∈ Q', x ∈ J) → x ∈ Q'.inf id := by
        intro Q' x
        induction Q' using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert J Q'' hJ ih =>
          intro hall
          rw [Finset.inf_insert]
          exact Submodule.mem_inf.mpr ⟨hall J (Finset.mem_insert_self _ _),
            ih (fun K hK => hall K (Finset.mem_insert_of_mem hK))⟩
      apply key
      intro J hJ
      have hle : n J ≤ Q.sup n := Finset.le_sup hJ
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have e : f ^ (Q.sup n) * g = f ^ d * (f ^ (n J) * g) := by
        rw [hd, pow_add]
        ring
      rw [e]
      exact J.mul_mem_left _ (hn J hJ)
  · intro k σ _ _ _ I f
    ext x
    constructor
    · intro hx
      show ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) → MvPolynomial.aeval x g = 0
      rintro g ⟨n, hn⟩
      apply MvPolynomial.mem_zeroLocus_iff.mp hx g
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro y ⟨hyI, hyf⟩
      have h1 : MvPolynomial.aeval y (f ^ n * g) = 0 := MvPolynomial.mem_zeroLocus_iff.mp hyI _ hn
      rw [map_mul, map_pow] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (pow_ne_zero n hyf)
      · exact h
    · intro hx
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro p hp
      have h1 : f * p ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy
        rw [map_mul]
        by_cases hf : MvPolynomial.aeval y f = 0
        · rw [hf, zero_mul]
        · rw [MvPolynomial.mem_vanishingIdeal_iff.mp hp y ⟨hy, hf⟩, mul_zero]
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at h1
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
      have h2 : MvPolynomial.aeval x (p ^ n) = 0 := hx (p ^ n) ⟨n, by rw [← mul_pow]; exact hn⟩
      rw [map_pow] at h2
      by_contra hne
      exact pow_ne_zero n hne h2
