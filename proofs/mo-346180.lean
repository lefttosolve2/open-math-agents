import OMAStatements.S_mo_346180

open Set MvPolynomial

private theorem saturation_membership {R : Type*} [CommRing R] (I : Ideal R)
    (Q : Finset (Ideal R)) (f : R) (hQ : Q.inf id = I)
    (hprim : ∀ J ∈ Q, J.IsPrimary) (g : R) :
    (∃ n : ℕ, f ^ n * g ∈ I) ↔ ∀ J ∈ Q, f ∉ J.radical → g ∈ J := by
  classical
  constructor
  · rintro ⟨n, hn⟩ J hJ hf
    rw [← hQ] at hn
    have hm : f ^ n * g ∈ J := (Submodule.mem_finsetInf.mp hn) J hJ
    rw [mul_comm] at hm
    exact ((Ideal.isPrimary_iff.mp (hprim J hJ)).2 hm).resolve_right
      (fun h => hf (Ideal.mem_radical_of_pow_mem h))
  · intro hg
    have witnesses : ∀ J : Q, ∃ n : ℕ, f ^ n * g ∈ J.val := by
      intro J
      by_cases hf : f ∈ J.val.radical
      · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
        exact ⟨n, mul_comm g _ ▸ J.val.mul_mem_left g hn⟩
      · exact ⟨0, by simpa using hg J.val J.property hf⟩
    choose n hn using witnesses
    let N := Q.attach.sup n
    refine ⟨N, ?_⟩
    rw [← hQ, Submodule.mem_finsetInf]
    intro J hJ
    let j : Q := ⟨J, hJ⟩
    have hle : n j ≤ N := Finset.le_sup (Finset.mem_attach Q j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact J.mul_mem_left _ (hn j)

theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨@saturation_membership, ?_⟩
  intro k σ _ _ _ I f
  classical
  let V : Set (σ → k) := zeroLocus k I \ {x | aeval x f = 0}
  change zeroLocus k (vanishingIdeal k V) = _
  ext x
  constructor
  · intro hx g ⟨n, hn⟩
    apply (mem_zeroLocus_iff.mp hx) g
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    have h := (mem_zeroLocus_iff.mp hy.1) (f ^ n * g) hn
    rw [map_mul, map_pow] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hy.2)
  · intro hx
    apply mem_zeroLocus_iff.mpr
    intro g hg
    have hfg : f * g ∈ vanishingIdeal k (zeroLocus k I) := by
      apply mem_vanishingIdeal_iff.mpr
      intro y hy
      rw [map_mul]
      by_cases hf : aeval y f = 0
      · simp [hf]
      · rw [(mem_vanishingIdeal_iff.mp hg) y ⟨hy, hf⟩, mul_zero]
    rw [vanishingIdeal_zeroLocus_eq_radical] at hfg
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hfg
    have hs : ∃ m : ℕ, f ^ m * g ^ n ∈ I := ⟨n, by simpa only [mul_pow] using hn⟩
    have hgpow : aeval x (g ^ n) = 0 := hx (g ^ n) hs
    rw [map_pow] at hgpow
    by_contra hne
    exact pow_ne_zero n hne hgpow
