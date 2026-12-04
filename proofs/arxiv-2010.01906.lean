import OMAStatements.S_arxiv_2010_01906

namespace OMA.P_arxiv_2010_01906

open OMA.S_arxiv_2010_01906

private lemma centralizerInLevi_iff_isUnit {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (X : L) (DX : Module.End K M) (TX : Module.End K W)
    (hX : ∀ x : L, e ⁅X, x⁆ = (DX (e x).1, TX (e x).2)) :
    centralizerInLevi e X ↔ IsUnit TX := by
  have hker : centralizerInLevi e X ↔ LinearMap.ker TX = ⊥ := by
    constructor
    · intro hcent
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hbr : ⁅X, e.symm (0, w)⁆ = 0 := by
        apply e.injective
        rw [hX, map_zero, LinearEquiv.apply_symm_apply]
        ext
        · simp
        · exact hw
      have h2 := hcent (e.symm (0, w)) hbr
      simpa using h2
    · intro hbot x hbr
      have h0 : e ⁅X, x⁆ = 0 := by rw [hbr, map_zero]
      rw [hX] at h0
      have hw : TX (e x).2 = 0 := congrArg Prod.snd h0
      have hmem : (e x).2 ∈ LinearMap.ker TX := hw
      rw [hbot] at hmem
      exact hmem
  rw [hker]
  constructor
  · intro hbot
    have hinj : Function.Injective TX := LinearMap.ker_eq_bot.mp hbot
    have hsurj : Function.Surjective TX := LinearMap.injective_iff_surjective.mp hinj
    let eqv : W ≃ₗ[K] W := LinearEquiv.ofBijective TX ⟨hinj, hsurj⟩
    refine ⟨⟨TX, eqv.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · ext w; exact eqv.apply_symm_apply w
    · ext w; exact eqv.symm_apply_apply w
  · rintro ⟨u, hu⟩
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hmul : (((u⁻¹ : (Module.End K W)ˣ) : Module.End K W) * TX) w = w := by
      rw [← hu, Units.inv_mul]
      rfl
    rw [Module.End.mul_apply, hw, map_zero] at hmul
    exact hmul.symm

private lemma isUnit_add_of_commute_isNilpotent {R : Type*} [Ring R] {a b : R}
    (hcomm : Commute a b) (ha : IsUnit a) (hb : IsNilpotent b) : IsUnit (a + b) := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨m, hm⟩
  set x : R := -((u⁻¹ : Rˣ) : R) * b
  have hcomm_uinv : Commute ((u⁻¹ : Rˣ) : R) b :=
    Commute.units_inv_left hcomm
  have hx_pow : x ^ m = 0 := by
    have hcomm_neg : Commute (-((u⁻¹ : Rˣ) : R)) b := hcomm_uinv.neg_left
    rw [show x = (-((u⁻¹ : Rˣ) : R)) * b from rfl, hcomm_neg.mul_pow, hm, mul_zero]
  have hgeom : (1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range m, x * x ^ k = ∑ k ∈ Finset.range m, x ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => (pow_succ' x k).symm
    rw [hshift]
    have hsub := Finset.sum_range_sub' (fun k => x ^ k) m
    rw [pow_zero, hx_pow] at hsub
    have : (∑ k ∈ Finset.range m, x ^ k) - ∑ k ∈ Finset.range m, x ^ (k + 1) =
        ∑ k ∈ Finset.range m, (x ^ k - x ^ (k + 1)) := (Finset.sum_sub_distrib _ _).symm
    rw [this, hsub, sub_zero]
  have hgeom' : (∑ k ∈ Finset.range m, x ^ k) * (1 - x) = 1 := by
    have hcomm_sum : Commute (∑ k ∈ Finset.range m, x ^ k) (1 - x) := by
      refine Commute.sum_left _ _ _ fun k _ => ?_
      exact (Commute.one_right _).sub_right (Commute.pow_left (Commute.refl x) k)
    rw [hcomm_sum.eq, hgeom]
  have hfac : (u : R) + b = (u : R) * (1 - x) := by
    simp only [x, neg_mul, sub_neg_eq_add]
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hfac]
  exact u.isUnit.mul ⟨⟨1 - x, ∑ k ∈ Finset.range m, x ^ k, hgeom, hgeom'⟩, rfl⟩

theorem solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hcomm hnil
  have h1 := centralizerInLevi_iff_isUnit e A D (S + N) hA
  have h3 := centralizerInLevi_iff_isUnit e Ass Dss S hAss
  have h2 : IsUnit (S + N) ↔ IsUnit S := by
    constructor
    · intro hu
      have hneg : IsNilpotent (-N) := hnil.neg
      have hcomm' : Commute (S + N) (-N) :=
        (hcomm.symm.add_left (Commute.refl N)).neg_right
      have hres := isUnit_add_of_commute_isNilpotent hcomm' hu hneg
      simpa [add_assoc] using hres
    · intro hu
      exact isUnit_add_of_commute_isNilpotent hcomm.symm hu hnil
  exact ⟨h1, h2, h3.symm⟩

end OMA.P_arxiv_2010_01906

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main :=
  OMA.P_arxiv_2010_01906.solution
