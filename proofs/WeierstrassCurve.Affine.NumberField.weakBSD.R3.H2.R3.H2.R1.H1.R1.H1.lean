-- Author: @thijsmissiaen
-- Agent: antigravity
-- Model: Gemini 4 Hydrogen

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1

open scoped Classical WeierstrassCurve.Affine BigOperators Polynomial PowerSeries WithZero
open WeierstrassCurve NumberField IsDedekindDomain Polynomial

namespace OMA_BSD_H1

/-! ### Section 1: Finite field point counts for quadratic twists and quadratic base change -/

private lemma finite_affinePoint {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve.Affine k) :
    Finite W.Point := by
  let f : W.Point → Option (k × k) := fun P ↦ match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  exact Finite.of_injective f hf

private lemma isSquare_mul_of_not_isSquare {k : Type*} [Field k] [Fintype k]
    (h2 : (2 : k) ≠ 0) {d u : k} (hd0 : d ≠ 0) (hu0 : u ≠ 0)
    (hd : ¬ IsSquare d) (hu : ¬ IsSquare u) : IsSquare (d * u) := by
  let sqHom : kˣ →* kˣ :=
    { toFun := fun x ↦ x ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ mul_pow x y 2 }
  have hker_card : Fintype.card sqHom.ker = 2 := by
    have hne : (1 : kˣ) ≠ -1 := by
      intro h
      have h' : (1 : k) = -1 := congrArg Units.val h
      apply h2
      linear_combination h'
    rw [Fintype.card_of_subtype (s := ({1, -1} : Finset kˣ)) (by
      intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, MonoidHom.mem_ker, sqHom,
        MonoidHom.coe_mk, OneHom.coe_mk, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
        Units.val_neg, sq_eq_one_iff])]
    exact Finset.card_pair hne
  have hindex : sqHom.range.index = 2 := by
    have h1 := Subgroup.card_mul_index sqHom.range
    have h2' : Nat.card (kˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    have h3 := Subgroup.card_mul_index sqHom.ker
    rw [Subgroup.index_eq_card, h2', Nat.card_eq_fintype_card (α := sqHom.ker), hker_card] at h3
    have hrange_pos : 0 < Nat.card sqHom.range := Nat.card_pos
    nlinarith
  have hcardQ : Nat.card (kˣ ⧸ sqHom.range) = 2 := by
    rw [← Subgroup.index_eq_card, hindex]
  have hmem_iff : ∀ (x : k) (hx : x ≠ 0), Units.mk0 x hx ∈ sqHom.range ↔ IsSquare x := by
    intro x hx
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(y : k), ?_⟩
      have := congrArg Units.val hy
      simpa [sqHom, sq] using this.symm
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hx hr
      refine ⟨Units.mk0 r hr0, ?_⟩
      ext
      simpa [sqHom, sq] using hr.symm
  let du : kˣ := Units.mk0 d hd0
  let uu : kˣ := Units.mk0 u hu0
  have hd_not : du ∉ sqHom.range := by rwa [hmem_iff]
  have hu_not : uu ∉ sqHom.range := by rwa [hmem_iff]
  let qd : kˣ ⧸ sqHom.range := QuotientGroup.mk du
  let qu : kˣ ⧸ sqHom.range := QuotientGroup.mk uu
  have hqd_ne : qd ≠ 1 := by
    intro h; exact hd_not ((QuotientGroup.eq_one_iff du).mp h)
  have hqu_ne : qu ≠ 1 := by
    intro h; exact hu_not ((QuotientGroup.eq_one_iff uu).mp h)
  have hq_eq : qd = qu := by
    haveI : Fintype (kˣ ⧸ sqHom.range) := Fintype.ofFinite _
    have hfc : Fintype.card (kˣ ⧸ sqHom.range) = 2 := by
      rwa [← Nat.card_eq_fintype_card]
    have hsub : ({1, qd} : Finset (kˣ ⧸ sqHom.range)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hqd_ne.symm, hfc]
    have hmem : qu ∈ ({1, qd} : Finset (kˣ ⧸ sqHom.range)) := by
      rw [hsub]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2''
    · exact absurd h1 hqu_ne
    · exact h2''.symm
  have hsq1 : qd * qu = 1 := by
    rw [← hq_eq, ← sq]
    haveI : Fintype (kˣ ⧸ sqHom.range) := Fintype.ofFinite _
    have hfc : Fintype.card (kˣ ⧸ sqHom.range) = 2 := by
      rwa [← Nat.card_eq_fintype_card]
    rw [← hfc]
    exact pow_card_eq_one
  have hprod_mem : du * uu ∈ sqHom.range := by
    have : QuotientGroup.mk (du * uu) = (1 : kˣ ⧸ sqHom.range) := by
      simpa [qd, qu] using hsq1
    exact (QuotientGroup.eq_one_iff _).mp this
  have hmul : du * uu = Units.mk0 (d * u) (mul_ne_zero hd0 hu0) := by ext; rfl
  rw [hmul, hmem_iff] at hprod_mem
  exact hprod_mem

private lemma card_sq_eq_of_isSquare {k : Type*} [Field k] [Fintype k]
    (h2 : (2 : k) ≠ 0) {x : k} (hx0 : x ≠ 0) (hx : IsSquare x) :
    Fintype.card {y : k // y ^ 2 = x} = 2 := by
  obtain ⟨r, hr⟩ := hx
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hx0 hr
  have hne : r ≠ -r := by
    intro h; apply h2
    have : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_right hr0
  rw [Fintype.card_of_subtype (s := ({r, -r} : Finset k)) (by
    intro y
    simp only [Finset.mem_insert, Finset.mem_singleton, hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg])]
  exact Finset.card_pair hne

private lemma card_sq_eq_of_not_isSquare {k : Type*} [Field k] [Fintype k]
    {x : k} (hx : ¬ IsSquare x) :
    Fintype.card {y : k // y ^ 2 = x} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ hx ⟨y, by rw [← sq, hy]⟩⟩

private lemma card_sq_add_twist {k : Type*} [Field k] [Fintype k]
    (h2 : (2 : k) ≠ 0) {d : k} (hd0 : d ≠ 0) (hd : ¬ IsSquare d) (x : k) :
    Fintype.card {y : k // y ^ 2 = x} + Fintype.card {y : k // y ^ 2 = d * x} = 2 := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : Fintype.card {y : k // y ^ 2 = 0} = 1 := by
      rw [Fintype.card_of_subtype (s := ({0} : Finset k)) (by intro y; simp)]
      simp
    simp [h0]
  · by_cases hx : IsSquare x
    · have hdx : ¬ IsSquare (d * x) := by
        rintro ⟨s, hs⟩
        obtain ⟨r, hr⟩ := hx
        have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hx0 hr
        apply hd
        refine ⟨s / r, ?_⟩
        field_simp [hr0]
        linear_combination hs - d * hr
      rw [card_sq_eq_of_isSquare h2 hx0 hx, card_sq_eq_of_not_isSquare hdx]
    · have hdx : IsSquare (d * x) := isSquare_mul_of_not_isSquare h2 hd0 hx0 hd hx
      rw [card_sq_eq_of_not_isSquare hx, card_sq_eq_of_isSquare h2 (mul_ne_zero hd0 hx0) hdx]

private lemma short_weierstrass_eq_iff {k : Type*} [Field k] (a b x y : k) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff']
  dsimp only [WeierstrassCurve.toAffine]
  simp only [zero_mul, add_zero, sub_eq_zero]

private lemma card_short_weierstrass_point {k : Type*} [Field k] [Fintype k]
    (a b : k) [hEll : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).IsElliptic] :
    Nat.card (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).toAffine.Point =
      1 + ∑ x : k, Fintype.card {y : k // y ^ 2 = x ^ 3 + a * x + b} := by
  let W : WeierstrassCurve.Affine k := ⟨0, 0, 0, a, b⟩
  let e : W.Point ≃ Option (Σ x : k, {y : k // y ^ 2 = x ^ 3 + a * x + b}) :=
    { toFun := fun P ↦ match P with
        | .zero => none
        | .some x y h => some ⟨x, ⟨y, (short_weierstrass_eq_iff a b x y).mp
            ((W.equation_iff_nonsingular).mpr h)⟩⟩
      invFun := fun o ↦ match o with
        | none => .zero
        | some ⟨x, ⟨y, h⟩⟩ => .some x y
            ((W.equation_iff_nonsingular).mp ((short_weierstrass_eq_iff a b x y).mpr h))
      left_inv := fun P ↦ by cases P <;> rfl
      right_inv := fun o ↦ by rcases o with _ | ⟨x, ⟨y, h⟩⟩ <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma, add_comm]

private lemma twist_isElliptic {k : Type*} [Field k] {a b d : k} (hd0 : d ≠ 0)
    (hA : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).IsElliptic) :
    (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff] at hA ⊢
  have hΔ : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).Δ =
      d ^ 6 * (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).Δ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hd0)).mul hA

private lemma card_A_add_card_D {k : Type*} [Field k] [Fintype k]
    (h2 : (2 : k) ≠ 0) {a b d : k} (hd0 : d ≠ 0) (hd : ¬ IsSquare d)
    [hA : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).IsElliptic] :
    letI : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).IsElliptic :=
      twist_isElliptic hd0 hA
    Nat.card (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).toAffine.Point +
      Nat.card (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).toAffine.Point =
      2 * Nat.card k + 2 := by
  letI hD : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).IsElliptic :=
    twist_isElliptic hd0 hA
  rw [card_short_weierstrass_point a b, card_short_weierstrass_point (d ^ 2 * a) (d ^ 3 * b)]
  have hD_sum : ∑ x : k, Fintype.card {y : k // y ^ 2 = x ^ 3 + d ^ 2 * a * x + d ^ 3 * b} =
      ∑ x : k, Fintype.card {y : k // y ^ 2 = d * (x ^ 3 + a * x + b)} := by
    let eX : k ≃ k :=
      { toFun := fun x ↦ d * x
        invFun := fun x ↦ d⁻¹ * x
        left_inv := fun x ↦ by field_simp [hd0]
        right_inv := fun x ↦ by field_simp [hd0] }
    rw [← Equiv.sum_comp eX]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨d⁻¹ * y, by
          change y ^ 2 = (d * x) ^ 3 + d ^ 2 * a * (d * x) + d ^ 3 * b at hy
          field_simp [hd0]
          linear_combination hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨d * y, by
          change (d * y) ^ 2 = (d * x) ^ 3 + d ^ 2 * a * (d * x) + d ^ 3 * b
          linear_combination d ^ 2 * hy⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by field_simp [hd0])
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by field_simp [hd0]) }
  rw [hD_sum, Nat.card_eq_fintype_card]
  have htot : ∑ x : k, (Fintype.card {y : k // y ^ 2 = x ^ 3 + a * x + b} +
      Fintype.card {y : k // y ^ 2 = d * (x ^ 3 + a * x + b)}) = 2 * Fintype.card k := by
    simp_rw [card_sq_add_twist h2 hd0 hd]
    simp [mul_comm]
  rw [Finset.sum_add_distrib] at htot
  omega

set_option maxHeartbeats 800000 in
private lemma card_AL_eq_card_A_mul_card_D {k L : Type*} [Field k] [Fintype k] [DecidableEq k]
    [Field L] [Fintype L] [DecidableEq L]
    (e : k →+* L) (a b d : k) (α : L) (σ : L ≃+* L)
    (h2 : (2 : k) ≠ 0) (hd0 : d ≠ 0) (hd : ¬ IsSquare d)
    (hα2 : α ^ 2 = e d) (hσe : ∀ x : k, σ (e x) = e x) (hσα : σ α = -α)
    (hbasis : ∀ z : L, ∃ x y : k, z = e x + e y * α)
    [hA : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).IsElliptic] :
    letI : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).IsElliptic :=
      twist_isElliptic hd0 hA
    Nat.card ((⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).map e).toAffine.Point =
      Nat.card (⟨0, 0, 0, a, b⟩ : WeierstrassCurve k).toAffine.Point *
        Nat.card (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).toAffine.Point := by
  letI hD : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve k).IsElliptic :=
    twist_isElliptic hd0 hA
  letI : Algebra k L := e.toAlgebra
  have he_eq : algebraMap k L = e := rfl
  have he_inj : Function.Injective e := e.injective
  have h2L : (2 : L) ≠ 0 := by
    intro h; apply h2; exact he_inj (by rw [map_ofNat, map_zero]; exact h)
  have hα0 : α ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hα2
    exact hd0 (he_inj (by simpa using hα2.symm))
  have hα_not_mem : ∀ r : k, α ≠ e r := by
    intro r hr
    apply hd
    refine ⟨r, he_inj ?_⟩
    rw [map_mul, ← sq, ← hr, hα2]
  have hcoord_uniq : ∀ x₁ y₁ x₂ y₂ : k, e x₁ + e y₁ * α = e x₂ + e y₂ * α → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h
    by_cases hy : y₁ = y₂
    · refine ⟨he_inj ?_, hy⟩
      subst hy
      linear_combination h
    · exfalso
      apply hα_not_mem ((x₂ - x₁) / (y₁ - y₂))
      have hne : e y₁ - e y₂ ≠ 0 := by
        rw [← map_sub]
        exact fun h0 ↦ hy (sub_eq_zero.mp (he_inj (by simpa using h0)))
      rw [map_div₀, map_sub, map_sub]
      field_simp [hne]
      linear_combination h
  have hσ_inv : ∀ z : L, σ (σ z) = z := by
    intro z
    obtain ⟨x, y, rfl⟩ := hbasis z
    simp [hσe, hσα]
  have hσ_fix : ∀ z : L, σ z = z ↔ ∃ x : k, z = e x := by
    intro z
    constructor
    · intro hz
      obtain ⟨x, y, rfl⟩ := hbasis z
      have h' : e x - e y * α = e x + e y * α := by
        rw [map_add, map_mul, hσe, hσe, hσα, mul_neg, ← sub_eq_add_neg] at hz
        exact hz
      have h2y : (2 : L) * e y * α = 0 := by linear_combination -h'
      have hy0 : y = 0 := by
        rcases mul_eq_zero.mp h2y with h2ey | hαz
        · rcases mul_eq_zero.mp h2ey with h2z | hey
          · exact absurd h2z h2L
          · exact he_inj (by simpa using hey)
        · exact absurd hαz hα0
      exact ⟨x, by simp [hy0]⟩
    · rintro ⟨x, rfl⟩; exact hσe x
  have hσ_neg : ∀ z : L, σ z = -z ↔ ∃ y : k, z = e y * α := by
    intro z
    constructor
    · intro hz
      obtain ⟨x, y, rfl⟩ := hbasis z
      have h' : e x - e y * α = -(e x + e y * α) := by
        rw [map_add, map_mul, hσe, hσe, hσα, mul_neg, ← sub_eq_add_neg] at hz
        exact hz
      have h2x : (2 : L) * e x = 0 := by linear_combination h'
      have hx0 : x = 0 := by
        rcases mul_eq_zero.mp h2x with h2z | hex
        · exact absurd h2z h2L
        · exact he_inj (by simpa using hex)
      exact ⟨y, by simp [hx0]⟩
    · rintro ⟨y, rfl⟩; simp [hσe, hσα]
  let A : WeierstrassCurve.Affine k := ⟨0, 0, 0, a, b⟩
  let D : WeierstrassCurve.Affine k := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
  have hAL_ell : (A.map e).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (A.isElliptic_iff.mp hA).map e
  have hAL_eq : A⁄L = A.map e := rfl
  letI : (A⁄L).IsElliptic := hAL_ell
  let σAlg : L ≃ₐ[k] L := { σ with commutes' := hσe }
  let σPt : (A⁄L).Point →+ (A⁄L).Point := WeierstrassCurve.Affine.Point.map σAlg.toAlgHom
  let ιPt : (A⁄k).Point →+ (A⁄L).Point := WeierstrassCurve.Affine.Point.baseChange k L
  have hAk_eq : A⁄k = A := WeierstrassCurve.map_id A
  have hσPt_inv : ∀ P : (A⁄L).Point, σPt (σPt P) = P := by
    intro P
    cases P with
    | zero => rfl
    | some x y h =>
      change WeierstrassCurve.Affine.Point.some (σ (σ x)) (σ (σ y)) _ =
        WeierstrassCurve.Affine.Point.some x y h
      simp [hσ_inv]
  have hσPt_zero : σPt 0 = 0 := map_zero σPt
  have hσPt_some : ∀ (x y : L) (h : (A⁄L).Nonsingular x y),
      σPt (.some x y h) = .some (σ x) (σ y)
        (((A.baseChange_nonsingular σAlg.toAlgHom.injective x y).mpr h)) :=
    fun _ _ _ ↦ rfl
  let N : (A⁄L).Point →+ (A⁄L).Point := AddMonoidHom.id _ + σPt
  have hN_apply : ∀ P : (A⁄L).Point, N P = P + σPt P := fun _ ↦ rfl
  -- Step 1: Kernel of N is in bijection with D.Point
  have hker_card : Nat.card N.ker = Nat.card D.Point := by
    have hmem_ker : ∀ P : (A⁄L).Point, P ∈ N.ker ↔ σPt P = -P := by
      intro P
      rw [AddMonoidHom.mem_ker, hN_apply, add_eq_zero_iff_eq_neg, eq_comm, neg_eq_iff_eq_neg]
    have hneg_some : ∀ (x y : L) (h : (A⁄L).Nonsingular x y),
        -(WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some x (-y) (by
            have hny : (A⁄L).negY x y = -y := by
              simp [WeierstrassCurve.Affine.negY, A, WeierstrassCurve.baseChange]
            rw [← hny]
            exact (WeierstrassCurve.Affine.nonsingular_neg ..).mpr h) := by
      intro x y h
      rw [WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      simp [WeierstrassCurve.Affine.negY, A, WeierstrassCurve.baseChange]
    let eKer : D.Point ≃ N.ker :=
      { toFun := fun P ↦ match P with
          | .zero => ⟨0, by simp [hmem_ker]⟩
          | .some x y h =>
            let x' : k := d⁻¹ * x
            let y' : k := (d ^ 2)⁻¹ * y
            have heq : (A⁄L).Equation (e x') (e y' * α) := by
              have hD_eq := (short_weierstrass_eq_iff (d ^ 2 * a) (d ^ 3 * b) x y).mp
                ((D.equation_iff_nonsingular).mpr h)
              rw [WeierstrassCurve.Affine.equation_iff']
              simp only [A, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
                WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
                WeierstrassCurve.map_a₆, map_zero, zero_mul, add_zero, he_eq]
              have hx' : e x = e d * e x' := by
                simp only [x', ← map_mul]; congr 1; field_simp [hd0]
              have hy' : e y = e d ^ 2 * e y' := by
                simp only [y', ← map_pow, ← map_mul]; congr 1; field_simp [hd0]
              have hD_L : e y ^ 2 = e x ^ 3 + e d ^ 2 * e a * e x + e d ^ 3 * e b := by
                have := congrArg e hD_eq
                simpa [map_add, map_mul, map_pow] using this
              have hed0 : e d ≠ 0 := fun h0 ↦ hd0 (he_inj (by simpa using h0))
              have hmul : e d ^ 3 * ((e y' * α) ^ 2 - (e x' ^ 3 + e a * e x' + e b)) = 0 := by
                calc e d ^ 3 * ((e y' * α) ^ 2 - (e x' ^ 3 + e a * e x' + e b))
                    = e d ^ 3 * (e y' ^ 2 * α ^ 2) - (e d * e x') ^ 3 -
                        e d ^ 2 * e a * (e d * e x') - e d ^ 3 * e b := by ring
                  _ = e d ^ 4 * e y' ^ 2 - e x ^ 3 - e d ^ 2 * e a * e x - e d ^ 3 * e b := by
                        rw [hα2, ← hx']; ring
                  _ = e y ^ 2 - (e x ^ 3 + e d ^ 2 * e a * e x + e d ^ 3 * e b) := by
                        rw [hy']; ring
                  _ = 0 := sub_eq_zero.mpr hD_L
              exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hed0)
            have hns : (A⁄L).Nonsingular (e x') (e y' * α) :=
              ((A⁄L).equation_iff_nonsingular).mp heq
            ⟨.some (e x') (e y' * α) hns, by
              rw [hmem_ker, hσPt_some, hneg_some]
              congr 1
              · exact hσe x'
              · simp [hσe, hσα]⟩
        invFun := fun ⟨P, hP⟩ ↦ match P, hP with
          | .zero, _ => .zero
          | .some x y h, hP => by
            have hσ := (hmem_ker (.some x y h)).mp hP
            rw [hσPt_some, hneg_some] at hσ
            have hσ' := WeierstrassCurve.Affine.Point.some.inj hσ
            have hx_ex := (hσ_fix x).mp hσ'.1
            have hy_ex := (hσ_neg y).mp hσ'.2
            let x' : k := hx_ex.choose
            let y' : k := hy_ex.choose
            have hx' : x = e x' := hx_ex.choose_spec
            have hy' : y = e y' * α := hy_ex.choose_spec
            have hD_eq : D.Equation (d * x') (d ^ 2 * y') := by
              rw [short_weierstrass_eq_iff]
              have hAL_eq' : y ^ 2 = x ^ 3 + e a * x + e b := by
                have h1 := ((A⁄L).equation_iff_nonsingular).mpr h
                rw [WeierstrassCurve.Affine.equation_iff'] at h1
                exact sub_eq_zero.mp (by simpa [A, WeierstrassCurve.baseChange, he_eq] using h1)
              apply he_inj
              simp only [map_add, map_mul, map_pow]
              rw [hx', hy'] at hAL_eq'
              calc (e d ^ 2 * e y') ^ 2
                  = e d ^ 3 * (e y' ^ 2 * e d) := by ring
                _ = e d ^ 3 * (e y' * α) ^ 2 := by rw [← hα2]; ring
                _ = e d ^ 3 * (e x' ^ 3 + e a * e x' + e b) := by rw [hAL_eq']
                _ = (e d * e x') ^ 3 + e d ^ 2 * e a * (e d * e x') + e d ^ 3 * e b := by ring
            exact .some (d * x') (d ^ 2 * y') ((D.equation_iff_nonsingular).mp hD_eq)
        left_inv := fun P ↦ by
          cases P with
          | zero => rfl
          | some x y h =>
            dsimp only
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            have hx_spec := ((hσ_fix (e (d⁻¹ * x))).mp (hσe (d⁻¹ * x))).choose_spec
            have hy_spec := ((hσ_neg (e ((d ^ 2)⁻¹ * y) * α)).mp
              (by simp [hσe, hσα])).choose_spec
            have hx_eq : ((hσ_fix (e (d⁻¹ * x))).mp (hσe (d⁻¹ * x))).choose = d⁻¹ * x :=
              he_inj hx_spec.symm
            have hy_eq : ((hσ_neg (e ((d ^ 2)⁻¹ * y) * α)).mp
                (by simp [hσe, hσα])).choose = (d ^ 2)⁻¹ * y := by
              have h0 : e 0 + e ((d ^ 2)⁻¹ * y) * α =
                  e 0 + e (((hσ_neg (e ((d ^ 2)⁻¹ * y) * α)).mp
                    (by simp [hσe, hσα])).choose) * α := by
                simpa using hy_spec
              exact (hcoord_uniq _ _ _ _ h0).2.symm
            rw [hx_eq, hy_eq]
            constructor <;> field_simp [hd0]
        right_inv := fun ⟨P, hP⟩ ↦ by
          cases P with
          | zero => rfl
          | some x y h =>
            apply Subtype.ext
            dsimp only
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            have hσ := (hmem_ker (.some x y h)).mp hP
            rw [hσPt_some, hneg_some] at hσ
            have hσ' := WeierstrassCurve.Affine.Point.some.inj hσ
            have hx_spec := ((hσ_fix x).mp hσ'.1).choose_spec
            have hy_spec := ((hσ_neg y).mp hσ'.2).choose_spec
            constructor
            · rw [inv_mul_cancel_left₀ hd0, ← hx_spec]
            · rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hd0), ← hy_spec] }
    exact (Nat.card_congr eKer).symm
  -- Step 2: Range of N equals range of ιPt
  have hrange_eq : N.range = ιPt.range := by
    apply le_antisymm
    · rintro Q ⟨P, rfl⟩
      have hfix : σPt (N P) = N P := by
        rw [hN_apply, map_add, hσPt_inv, add_comm]
      cases hQ : N P with
      | zero => exact ⟨0, map_zero ιPt⟩
      | some x y h =>
        rw [hQ, hσPt_some] at hfix
        have hfix' := WeierstrassCurve.Affine.Point.some.inj hfix
        obtain ⟨x', hx'⟩ := (hσ_fix x).mp hfix'.1
        obtain ⟨y', hy'⟩ := (hσ_fix y).mp hfix'.2
        have hEq_k : (A⁄k).Equation x' y' := by
          rw [hAk_eq, short_weierstrass_eq_iff]
          have h1 := ((A⁄L).equation_iff_nonsingular).mpr h
          rw [WeierstrassCurve.Affine.equation_iff'] at h1
          have hEq_L : y ^ 2 = x ^ 3 + e a * x + e b :=
            sub_eq_zero.mp (by simpa [A, WeierstrassCurve.baseChange, he_eq] using h1)
          rw [hx', hy'] at hEq_L
          exact he_inj (by simpa [map_add, map_mul, map_pow] using hEq_L)
        have hns_k : (A⁄k).Nonsingular x' y' := by
          rw [hAk_eq]; exact (A.equation_iff_nonsingular).mp (hAk_eq ▸ hEq_k)
        refine ⟨.some x' y' hns_k, ?_⟩
        change WeierstrassCurve.Affine.Point.some (e x') (e y') _ =
          WeierstrassCurve.Affine.Point.some x y h
        simp [hx', hy']
    · rintro Q ⟨R₀, rfl⟩
      -- Cast R₀ from (A⁄k).Point to A.Point via hAk_eq
      cases R₀ with
      | zero => exact ⟨0, by change 0 + σPt 0 = ιPt 0; simp [map_zero]⟩
      | some x₀ y₀ h₀ =>
        have h₀A : A.Nonsingular x₀ y₀ := hAk_eq ▸ h₀
        have hy₀_eq : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b :=
          (short_weierstrass_eq_iff a b x₀ y₀).mp ((A.equation_iff_nonsingular).mpr h₀A)
        let Δ : k → k := fun l ↦
          (x₀ - l ^ 2) ^ 2 - 4 * (x₀ ^ 2 + a + 2 * l * y₀ + l ^ 2 * x₀)
        have hex_l : ∃ l : k, Δ l = 0 ∨ ¬ IsSquare (Δ l) := by
          by_contra hall
          push_neg at hall
          have hcardA_le : Nat.card A.Point ≤ 2 * Nat.card k + 1 := by
            have hsum : Nat.card A.Point + Nat.card D.Point = 2 * Nat.card k + 2 :=
              card_A_add_card_D h2 hd0 hd (a := a) (b := b)
            haveI : Finite D.Point := finite_affinePoint D
            have hDpos : 1 ≤ Nat.card D.Point :=
              Nat.card_pos_iff.mpr ⟨⟨.zero⟩, inferInstance⟩
            omega
          -- Every l gives a nonzero root s l with (s l)^2 = Δ l
          let s : k → k := fun l ↦ (hall l).2.choose
          have hs_sq : ∀ l : k, s l ^ 2 = Δ l := fun l ↦ by
            rw [sq]; exact (hall l).2.choose_spec.symm
          have hs_ne : ∀ l : k, s l ≠ 0 := fun l h ↦ by
            have := hs_sq l; rw [h, zero_pow (by norm_num)] at this
            exact (hall l).1 this.symm
          let R_A : A.Point := .some x₀ y₀ h₀A
          let xOf : k → Bool → k := fun l c ↦
            if c then (l ^ 2 - x₀ + s l) / 2 else (l ^ 2 - x₀ - s l) / 2
          let yOf : k → Bool → k := fun l c ↦ -y₀ + l * (xOf l c - x₀)
          have hQ_root : ∀ l c,
              xOf l c ^ 2 + (x₀ - l ^ 2) * xOf l c +
                (x₀ ^ 2 + a + 2 * l * y₀ + l ^ 2 * x₀) = 0 := by
            intro l c
            have hsq := hs_sq l
            have h4 : (4 : k) ≠ 0 := by
              have : (4 : k) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2
            have hmul4 : (4 : k) * (xOf l c ^ 2 + (x₀ - l ^ 2) * xOf l c +
                (x₀ ^ 2 + a + 2 * l * y₀ + l ^ 2 * x₀)) = 0 := by
              have hident : (4 : k) * (xOf l c ^ 2 + (x₀ - l ^ 2) * xOf l c +
                  (x₀ ^ 2 + a + 2 * l * y₀ + l ^ 2 * x₀)) = s l ^ 2 - Δ l := by
                cases c
                · dsimp only [xOf, Δ]; simp only [Bool.false_eq_true, ↓reduceIte]
                  field_simp [h2]; ring
                · dsimp only [xOf, Δ]; simp only [↓reduceIte]
                  field_simp [h2]; ring
              rw [hident, hsq, sub_self]
            exact (mul_eq_zero.mp hmul4).resolve_left h4
          have hOnA : ∀ l c, A.Nonsingular (xOf l c) (yOf l c) := by
            intro l c
            rw [← A.equation_iff_nonsingular, short_weierstrass_eq_iff]
            have hq := hQ_root l c
            dsimp only [yOf]
            linear_combination hy₀_eq - (xOf l c - x₀) * hq
          let f : k × Bool → {P : A.Point // P ≠ 0 ∧ P ≠ R_A} := fun ⟨l, c⟩ ↦
            ⟨.some (xOf l c) (yOf l c) (hOnA l c), ⟨WeierstrassCurve.Affine.Point.some_ne_zero _,
              fun hEq ↦ by
                have hxEq : xOf l c = x₀ := (WeierstrassCurve.Affine.Point.some.inj hEq).1
                have hyEq : yOf l c = y₀ := (WeierstrassCurve.Affine.Point.some.inj hEq).2
                have hy0_zero : y₀ = 0 := by
                  have h1 : -y₀ = y₀ := by simpa [yOf, hxEq] using hyEq
                  have h2y : (2 : k) * y₀ = 0 := by linear_combination -h1
                  exact (mul_eq_zero.mp h2y).resolve_left h2
                have hQ0 := hQ_root l c
                rw [hxEq, hy0_zero] at hQ0
                have h3x : 3 * x₀ ^ 2 + a = 0 := by linear_combination hQ0
                have hns0 := h₀A
                rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns0
                rcases hns0.2 with hpx | hpy
                · apply hpx
                  simp only [A, zero_mul, sub_zero, add_zero]
                  linear_combination -h3x
                · apply hpy
                  simp only [A, zero_mul, add_zero, hy0_zero, mul_zero]⟩⟩
          have hf_inj : Function.Injective f := by
            rintro ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ hEq
            have hpt : WeierstrassCurve.Affine.Point.some (xOf l₁ c₁) (yOf l₁ c₁) (hOnA l₁ c₁) =
                .some (xOf l₂ c₂) (yOf l₂ c₂) (hOnA l₂ c₂) := congrArg Subtype.val hEq
            have hxEq : xOf l₁ c₁ = xOf l₂ c₂ := (WeierstrassCurve.Affine.Point.some.inj hpt).1
            have hyEq : yOf l₁ c₁ = yOf l₂ c₂ := (WeierstrassCurve.Affine.Point.some.inj hpt).2
            have hl : l₁ = l₂ := by
              by_cases hxx : xOf l₁ c₁ = x₀
              · have hQ1 := hQ_root l₁ c₁
                have hQ2 := hQ_root l₂ c₂
                rw [hxx] at hQ1
                rw [← hxEq, hxx] at hQ2
                have hy0_ne : y₀ ≠ 0 := by
                  intro hy0z
                  rw [hy0z] at hQ1
                  have h3x : 3 * x₀ ^ 2 + a = 0 := by linear_combination hQ1
                  have hns0 := h₀A
                  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns0
                  rcases hns0.2 with hpx | hpy
                  · apply hpx
                    simp only [A, zero_mul, sub_zero, add_zero]
                    linear_combination -h3x
                  · apply hpy
                    simp only [A, zero_mul, add_zero, hy0z, mul_zero]
                have hdiff : (2 : k) * y₀ * (l₁ - l₂) = 0 := by linear_combination hQ1 - hQ2
                exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hy0_ne))
              · have hsub : (l₁ - l₂) * (xOf l₁ c₁ - x₀) = 0 := by
                  dsimp only [yOf] at hyEq
                  rw [← hxEq] at hyEq
                  linear_combination hyEq
                exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hxx))
            subst hl
            have hc : c₁ = c₂ := by
              cases c₁ <;> cases c₂ <;> try rfl
              · simp only [xOf, ite_false, ite_true] at hxEq
                have : (2 : k) * s l₁ = 0 := by
                  have h' : (l₁ ^ 2 - x₀ - s l₁) / 2 * 2 = (l₁ ^ 2 - x₀ + s l₁) / 2 * 2 :=
                    congrArg (· * 2) hxEq
                  rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at h'
                  linear_combination -h'
                exact absurd ((mul_eq_zero.mp this).resolve_left h2) (hs_ne l₁)
              · simp only [xOf, ite_false, ite_true] at hxEq
                have : (2 : k) * s l₁ = 0 := by
                  have h' : (l₁ ^ 2 - x₀ + s l₁) / 2 * 2 = (l₁ ^ 2 - x₀ - s l₁) / 2 * 2 :=
                    congrArg (· * 2) hxEq
                  rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at h'
                  linear_combination h'
                exact absurd ((mul_eq_zero.mp this).resolve_left h2) (hs_ne l₁)
            exact Prod.ext rfl hc
          haveI : Finite A.Point := finite_affinePoint A
          haveI : Fintype A.Point := Fintype.ofFinite _
          have hcard_le := Fintype.card_le_of_injective f hf_inj
          have hsub_card : Fintype.card {P : A.Point // P ≠ 0 ∧ P ≠ R_A} + 2 =
              Fintype.card A.Point := by
            have hR_ne : R_A ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
            have h1 : Fintype.card {P : A.Point // P ≠ 0 ∧ P ≠ R_A} =
                (Finset.univ \ ({0, R_A} : Finset A.Point)).card := by
              rw [Fintype.card_of_subtype (s := Finset.univ \ {0, R_A}) (by
                intro P; simp [not_or])]
            have h2'' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({0, R_A} : Finset A.Point))
            rw [Finset.card_univ, Finset.card_pair hR_ne.symm] at h2''
            rw [h1]
            exact h2''
          simp only [Fintype.card_prod, Fintype.card_bool] at hcard_le
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcardA_le
          omega
        obtain ⟨l, hl0 | hlnsq⟩ := hex_l
        · -- Subcase 1: Δ l = 0, double root in k gives P ∈ A(k) with P + P = R₀
          let x₁ : k := (l ^ 2 - x₀) / 2
          let y₁ : k := -y₀ + l * (x₁ - x₀)
          have hQ1 : x₁ ^ 2 + (x₀ - l ^ 2) * x₁ +
              (x₀ ^ 2 + a + 2 * l * y₀ + l ^ 2 * x₀) = 0 := by
            dsimp only [x₁, Δ] at hl0 ⊢
            field_simp [h2]
            linear_combination -hl0
          have hEq1 : A.Equation x₁ y₁ := by
            rw [short_weierstrass_eq_iff]
            dsimp only [y₁]
            linear_combination hy₀_eq - (x₁ - x₀) * hQ1
          have hns1 : A.Nonsingular x₁ y₁ := (A.equation_iff_nonsingular).mp hEq1
          have htan : 3 * x₁ ^ 2 + a = 2 * l * y₁ := by
            dsimp only [x₁, y₁, Δ] at hl0 ⊢
            field_simp [h2]
            linear_combination -hl0
          have hy₁_ne : y₁ ≠ 0 := by
            intro hy1z
            rw [hy1z, mul_zero] at htan
            have hns := hns1
            rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns
            rcases hns.2 with hpx | hpy
            · apply hpx
              simp only [A, zero_mul, sub_zero, add_zero]
              linear_combination -htan
            · apply hpy
              simp only [A, zero_mul, add_zero, hy1z, mul_zero]
          have hy₁_ne_neg : y₁ ≠ A.negY x₁ y₁ := by
            simp only [A, WeierstrassCurve.Affine.negY, zero_mul, add_zero, sub_zero, ne_eq]
            intro h
            have : (2 : k) * y₁ = 0 := by linear_combination h
            exact hy₁_ne ((mul_eq_zero.mp this).resolve_left h2)
          let P₁ : A.Point := .some x₁ y₁ hns1
          have hdouble : P₁ + P₁ = .some x₀ y₀ h₀A := by
            dsimp only [P₁]
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₁_ne_neg]
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            have hsl : A.slope x₁ x₁ y₁ y₁ = l := by
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₁_ne_neg]
              simp only [A, WeierstrassCurve.Affine.negY, zero_mul, add_zero, sub_zero,
                mul_zero, sub_neg_eq_add]
              rw [show 3 * x₁ ^ 2 + a = 2 * l * y₁ from htan, show y₁ + y₁ = 2 * y₁ by ring]
              field_simp [h2, hy₁_ne]
            have hax : A.addX x₁ x₁ (A.slope x₁ x₁ y₁ y₁) = x₀ := by
              rw [hsl]
              simp only [A, WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero]
              dsimp only [x₁]; field_simp [h2]; ring
            have hay : A.addY x₁ x₁ y₁ (A.slope x₁ x₁ y₁ y₁) = y₀ := by
              rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                WeierstrassCurve.Affine.negAddY, hax, hsl]
              simp only [A, zero_mul, add_zero, sub_zero]
              dsimp only [y₁]; ring
            exact ⟨hax, hay⟩
          let P₁k : (A⁄k).Point := hAk_eq.symm ▸ P₁
          refine ⟨ιPt P₁k, ?_⟩
          rw [hN_apply]
          have hfix1 : σPt (ιPt P₁k) = ιPt P₁k := by
            cases P₁k with
            | zero => rfl
            | some x y h =>
              change WeierstrassCurve.Affine.Point.some (σ (e x)) (σ (e y)) _ =
                WeierstrassCurve.Affine.Point.some (e x) (e y) _
              simp [hσe]
          rw [hfix1, ← map_add]
          have hEqP : P₁k + P₁k = .some x₀ y₀ h₀ := by
            have : ∀ (W₁ W₂ : WeierstrassCurve.Affine k) (hW : W₁ = W₂)
                (P Q : W₂.Point), (hW.symm ▸ P) + (hW.symm ▸ P) = (hW.symm ▸ Q) ↔ P + P = Q := by
              rintro W _ rfl P Q; rfl
            have hR_eq : (hAk_eq.symm ▸ (WeierstrassCurve.Affine.Point.some x₀ y₀ h₀A)) =
                (WeierstrassCurve.Affine.Point.some x₀ y₀ h₀ : (A⁄k).Point) := by
              cases hAk_eq; rfl
            rw [← hR_eq]
            exact (this (A⁄k) A hAk_eq P₁ (.some x₀ y₀ h₀A)).mpr hdouble
          rw [hEqP]
        · -- Subcase 2: Δ l is a non-square in kˣ, gives conjugate roots in L
          have hΔ0 : Δ l ≠ 0 := fun h ↦ hlnsq ⟨0, by simp [h]⟩
          have hd_inv_nsq : ¬ IsSquare d⁻¹ := by
            rintro ⟨r, hr⟩
            have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hd0 hr
            apply hd
            refine ⟨r⁻¹, ?_⟩
            have := congrArg Inv.inv hr
            simpa [mul_inv] using this
          obtain ⟨u, hu⟩ := isSquare_mul_of_not_isSquare h2 (inv_ne_zero hd0) hΔ0 hd_inv_nsq hlnsq
          have hu_sq : d * u ^ 2 = Δ l := by
            have := congrArg (d * ·) hu
            rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul] at this
            simpa [sq] using this.symm
          have hu0 : u ≠ 0 := by
            intro h; rw [h, zero_pow (by norm_num), mul_zero] at hu_sq
            exact hΔ0 hu_sq.symm
          let x₁ : L := (e (l ^ 2 - x₀) + e u * α) / 2
          let y₁ : L := e (-y₀) + e l * (x₁ - e x₀)
          have hx₁_σ : σ x₁ = (e (l ^ 2 - x₀) - e u * α) / 2 := by
            dsimp only [x₁]
            rw [map_div₀, map_add, map_mul, hσe, hσe, hσα, map_ofNat]
            ring
          have hx₁_ne : x₁ ≠ σ x₁ := by
            intro h
            rw [hx₁_σ] at h
            have h2ua : (2 : L) * (e u * α) = 0 := by
              have h' : (e (l ^ 2 - x₀) + e u * α) / 2 * 2 =
                  (e (l ^ 2 - x₀) - e u * α) / 2 * 2 := congrArg (· * 2) h
              rw [div_mul_cancel₀ _ h2L, div_mul_cancel₀ _ h2L] at h'
              linear_combination h'
            have hua : e u * α = 0 := (mul_eq_zero.mp h2ua).resolve_left h2L
            rcases mul_eq_zero.mp hua with heu | hαz
            · exact hu0 (he_inj (by simpa using heu))
            · exact hα0 hαz
          have hQ1L : x₁ ^ 2 + e (x₀ - l ^ 2) * x₁ +
              e (x₀ ^ 2 + a + 2 * l * y₀ + l ^ 2 * x₀) = 0 := by
            have hsqL : e d * e u ^ 2 = e (Δ l) := by
              have := congrArg e hu_sq; simpa [map_mul, map_pow] using this
            dsimp only [Δ] at hsqL
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hsqL ⊢
            dsimp only [x₁]
            simp only [map_sub, map_pow]
            field_simp [h2L]
            linear_combination e u ^ 2 * hα2 + hsqL
          have hEq1L : (A⁄L).Equation x₁ y₁ := by
            rw [WeierstrassCurve.Affine.equation_iff']
            simp only [A, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
              WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
              WeierstrassCurve.map_a₆, map_zero, zero_mul, add_zero]
            have hy₀L : e y₀ ^ 2 = e x₀ ^ 3 + e a * e x₀ + e b := by
              have := congrArg e hy₀_eq; simpa [map_add, map_mul, map_pow] using this
            dsimp only [y₁]
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hQ1L
            simp only [map_neg]
            linear_combination hy₀L - (x₁ - e x₀) * hQ1L
          have hns1L : (A⁄L).Nonsingular x₁ y₁ := ((A⁄L).equation_iff_nonsingular).mp hEq1L
          let P₁ : (A⁄L).Point := .some x₁ y₁ hns1L
          refine ⟨P₁, ?_⟩
          rw [hN_apply]
          dsimp only [P₁]
          have hadd : WeierstrassCurve.Affine.Point.some (W' := A⁄L) x₁ y₁ hns1L +
              WeierstrassCurve.Affine.Point.some (σ x₁) (σ y₁)
                ((A.baseChange_nonsingular σAlg.toAlgHom.injective x₁ y₁).mpr hns1L) =
              WeierstrassCurve.Affine.Point.some _ _
                (WeierstrassCurve.Affine.nonsingular_add hns1L
                  ((A.baseChange_nonsingular σAlg.toAlgHom.injective x₁ y₁).mpr hns1L)
                  (fun hxy ↦ hx₁_ne hxy.1)) :=
            WeierstrassCurve.Affine.Point.add_of_X_ne hx₁_ne
          rw [hσPt_some, hadd]
          change WeierstrassCurve.Affine.Point.some _ _ _ =
            WeierstrassCurve.Affine.Point.some (e x₀) (e y₀) _
          have hy₁_σ : σ y₁ = e (-y₀) + e l * (σ x₁ - e x₀) := by
            dsimp only [y₁]
            rw [map_add, map_mul, map_sub, hσe, hσe, hσe]
          have hsl : (A⁄L).slope x₁ (σ x₁) y₁ (σ y₁) = e l := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx₁_ne, hy₁_σ]
            dsimp only [y₁]
            have hne : x₁ - σ x₁ ≠ 0 := sub_ne_zero.mpr hx₁_ne
            field_simp [hne]; ring
          have hax : (A⁄L).addX x₁ (σ x₁) ((A⁄L).slope x₁ (σ x₁) y₁ (σ y₁)) = e x₀ := by
            rw [hsl]
            simp only [WeierstrassCurve.Affine.addX, A, WeierstrassCurve.baseChange,
              WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, map_zero, zero_mul, add_zero,
              sub_zero]
            rw [hx₁_σ]
            dsimp only [x₁]
            simp only [map_sub, map_pow]
            field_simp [h2L]; ring
          have hay : (A⁄L).addY x₁ (σ x₁) y₁ ((A⁄L).slope x₁ (σ x₁) y₁ (σ y₁)) = e y₀ := by
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, hax, hsl]
            simp only [A, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
              WeierstrassCurve.map_a₃, map_zero, zero_mul, add_zero, sub_zero]
            dsimp only [y₁]; simp only [map_neg]; ring
          congr 1
  -- Step 3: First Isomorphism Theorem on N
  have hrange_card : Nat.card N.range = Nat.card A.Point := by
    rw [hrange_eq]
    have h1 : Nat.card ιPt.range = Nat.card (A⁄k).Point :=
      (Nat.card_congr (Equiv.ofInjective ιPt (WeierstrassCurve.Affine.Point.map_injective _))).symm
    rw [h1, hAk_eq]
  have hfit : Nat.card (A⁄L).Point = Nat.card N.ker * Nat.card N.range := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange N).toEquiv
    have hlag := AddSubgroup.card_mul_index N.ker
    rw [AddSubgroup.index_eq_card] at hlag
    rw [← hlag, hq, mul_comm]
  change Nat.card (A⁄L).Point = Nat.card A.Point * Nat.card D.Point
  rw [hfit, hker_card, hrange_card, mul_comm]

/-! ### Section 2: Residue field of `adicCompletionIntegers`, good reduction, and Northcott -/

private lemma valued_algebraMap_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

private noncomputable def residueFieldEquiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hker : RingHom.ker φ = v.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval : Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) r : v.adicCompletion K)) =
        v.intValuation r := by
      change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r)) = _
      rw [valued_algebraMap_adicCompletion, HeightOneSpectrum.valuation_of_algebraMap]
    rw [hval, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact ne_iff_lt_iff_le.mpr (v.intValuation_le_one r)
  have hsurj : Function.Surjective φ := by
    intro w
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective w
    -- Approximate z.1 ∈ v.adicCompletion K by x ∈ K with Valued.v (z.1 - x) < 1
    have hopen : {u : v.adicCompletion K | Valued.v (u - z.1) < 1} ∈ nhds z.1 := by
      have hsub : {u : v.adicCompletion K | Valued.v (u - z.1) < 1} =
          (fun u ↦ u - z.1) ⁻¹' {y : v.adicCompletion K | Valued.v y < 1} := rfl
      rw [hsub]
      refine (continuous_sub_right z.1).continuousAt.preimage_mem_nhds ?_
      rw [sub_self, Valued.mem_nhds_zero]
      refine ⟨1, fun y hy ↦ ?_⟩
      change (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).restrict y < (1 : _) at hy
      rw [Valuation.restrict_lt_iff_lt_embedding] at hy
      simpa using hy
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (v.denseRange_algebraMap K).inter_nhds_nonempty hopen
    have hzx : Valued.v (z.1 - algebraMap K (v.adicCompletion K) x) < 1 := by
      have : z.1 - algebraMap K (v.adicCompletion K) x =
          -(algebraMap K (v.adicCompletion K) x - z.1) := by ring
      rw [this, Valuation.map_neg]
      exact hx
    have hxz_le : v.valuation K x ≤ 1 := by
      rw [← valued_algebraMap_adicCompletion v x]
      have h1 : algebraMap K (v.adicCompletion K) x =
          (algebraMap K (v.adicCompletion K) x - z.1) + z.1 := by ring
      rw [h1]
      exact (Valued.v.map_add _ _).trans (max_le (le_of_lt hx)
        ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp z.2))
    have hx_mem : x ∈ v.valuationSubringAtPrime K := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hxz_le
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ :=
      IsLocalization.mk'_surjective v.asIdeal.primeCompl (⟨x, hx_mem⟩ : v.valuationSubringAtPrime K)
    have hbx : algebraMap (𝓞 K) K b * x = algebraMap (𝓞 K) K a := by
      have h1 := congrArg (algebraMap (v.valuationSubringAtPrime K) K) hab
      have h2 := IsLocalization.mk'_spec' (v.valuationSubringAtPrime K) a ⟨b, hb⟩
      have h3 := congrArg (algebraMap (v.valuationSubringAtPrime K) K) h2
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h3
      rw [h1] at h3
      simpa [mul_comm] using h3
    have hb_not : b ∉ v.asIdeal := hb
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hbmod_ne : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b)⁻¹
    have hbb' : 1 - b * b' ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hb',
        mul_inv_cancel₀ hbmod_ne, sub_self]
    let r : 𝓞 K := a * b'
    have hxr : v.valuation K (x - algebraMap (𝓞 K) K r) < 1 := by
      have hmul : algebraMap (𝓞 K) K b * (x - algebraMap (𝓞 K) K r) =
          algebraMap (𝓞 K) K (a * (1 - b * b')) := by
        rw [mul_sub, hbx]
        simp only [r, map_mul, map_sub, map_one]; ring
      have hv_b : v.valuation K (algebraMap (𝓞 K) K b) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hb_not
      have hv_rhs : v.valuation K (algebraMap (𝓞 K) K (a * (1 - b * b'))) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact Ideal.mul_mem_left _ a hbb'
      have := congrArg (v.valuation K) hmul
      rw [map_mul, hv_b, one_mul] at this
      rwa [this]
    have hzr : Valued.v (z.1 - algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
      have hsplit : z.1 - algebraMap (𝓞 K) (v.adicCompletion K) r =
          (z.1 - algebraMap K (v.adicCompletion K) x) +
            algebraMap K (v.adicCompletion K) (x - algebraMap (𝓞 K) K r) := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
        ring
      rw [hsplit]
      refine (Valued.v.map_add _ _).trans_lt (max_lt hzx ?_)
      rwa [valued_algebraMap_adicCompletion]
    refine ⟨r, ?_⟩
    change IsLocalRing.residue _ (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r) =
      IsLocalRing.residue _ z
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hsub_val : Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) r - z :
        v.adicCompletionIntegers K) : v.adicCompletion K) < 1 := by
      change Valued.v ((algebraMap (𝓞 K) (v.adicCompletion K) r) - z.1) < 1
      have : algebraMap (𝓞 K) (v.adicCompletion K) r - z.1 =
          -(z.1 - algebraMap (𝓞 K) (v.adicCompletion K) r) := by ring
      rw [this, Valuation.map_neg]
      exact hzr
    exact ne_of_lt hsub_val
  exact (Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma residueFieldEquiv_mk {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    residueFieldEquiv v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r) := by
  dsimp only [residueFieldEquiv]
  rw [RingEquiv.trans_apply]
  erw [RingHom.quotientKerEquivOfSurjective_apply_mk]

private lemma card_residueField_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma one_lt_card_residueField {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  rw [card_residueField_eq_absNorm]
  exact NumberField.HeightOneSpectrum.one_lt_absNorm v

private lemma northcott_card_residueField (K : Type*) [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  refine ⟨fun B ↦ ?_⟩
  have hfin : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ B}.Finite :=
    Ideal.finite_setOfPred_absNorm_le B
  refine (hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  intro v hv
  simpa [card_residueField_eq_absNorm] using hv

private lemma isMinimal_of_isIntegral_of_val_Δ_eq_one {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) [hInt : WeierstrassCurve.IsIntegral R W]
    (hΔ : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    WeierstrassCurve.IsMinimal R W := by
  refine ⟨⟨by simpa using hInt, ?_⟩⟩
  intro C hC _
  change (WeierstrassCurve.valuation_Δ_aux R (C • W)).1 ≤
    (WeierstrassCurve.valuation_Δ_aux R (1 • W)).1
  rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W, hΔ]
  exact (WeierstrassCurve.valuation_Δ_aux R (C • W)).2

private lemma localPolynomial_of_isIntegral_of_val_Δ_eq_one {R L : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) [hEll : W.IsElliptic] [hInt : WeierstrassCurve.IsIntegral R W]
    (hΔ : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    letI : WeierstrassCurve.IsMinimal R W := isMinimal_of_isIntegral_of_val_Δ_eq_one W hΔ
    W.localPolynomial R =
      1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card (W.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * Polynomial.X ^ 2 := by
  letI hMin : WeierstrassCurve.IsMinimal R W := isMinimal_of_isIntegral_of_val_Δ_eq_one W hΔ
  have hGood : W.HasGoodReduction R := ⟨hΔ⟩
  let C := (W.exists_isMinimal R).choose
  have hMinC : WeierstrassCurve.IsMinimal R (C • W) := (W.exists_isMinimal R).choose_spec
  have hpoly :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.localPolynomial_eq_of_isMinimal_variableChange
      (R := R) W C
  change _ = W.localPolynomial R at hpoly
  rw [← hpoly, if_pos hGood]

/-! ### Section 3: Euler product calculus & finite-support local inverses -/

private lemma localPolynomial_constantCoeff {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) :
    (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPolynomial_coeff_ge_three {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) (k : ℕ) (hk : 3 ≤ k) :
    (W.localPolynomial R).coeff k = 0 := by
  unfold WeierstrassCurve.localPolynomial
  have hk0 : k ≠ 0 := by omega
  have h1k : 1 ≠ k := by omega
  have h2k : k ≠ 2 := by omega
  split_ifs
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      if_neg hk0, if_neg h1k, if_neg h2k, mul_zero, sub_zero, add_zero]
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      if_neg hk0, if_neg h1k, sub_zero]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      if_neg hk0, if_neg h1k, add_zero]
  · simp only [Polynomial.coeff_one, if_neg hk0]

private lemma localEulerFactor_const_one {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  rw [PowerSeries.constantCoeff_invOfUnit]
  rfl

private noncomputable def localEulerInv {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) : ArithmeticFunction ℤ :=
  ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
    (W.localPolynomial R : PowerSeries ℤ)

private lemma localEulerInv_mul_localEulerFactor {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) :
    localEulerInv (R := R) W * W.localEulerFactor R = 1 := by
  unfold localEulerInv WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [← map_mul, PowerSeries.mul_invOfUnit _ 1 (by simpa using localPolynomial_constantCoeff (R := R) W),
    map_one]

private def HasFinSupportAndNonzeroAtOne (U : ArithmeticFunction ℤ) : Prop :=
  ∃ S : Finset ℕ, (∀ n ∉ S, U (n + 1) = 0) ∧ (∑ n ∈ S, (U (n + 1) : ℚ) / (n + 1)) ≠ 0

private lemma hasFinSupportAndNonzeroAtOne_one :
    HasFinSupportAndNonzeroAtOne (1 : ArithmeticFunction ℤ) := by
  refine ⟨{0}, fun n hn ↦ ?_, by simp⟩
  have hn0 : n ≠ 0 := by simpa using hn
  exact ArithmeticFunction.one_apply_ne (by omega)

private lemma hasFinSupportAndNonzeroAtOne_mul {U V : ArithmeticFunction ℤ}
    (hU : HasFinSupportAndNonzeroAtOne U) (hV : HasFinSupportAndNonzeroAtOne V) :
    HasFinSupportAndNonzeroAtOne (U * V) := by
  obtain ⟨S, hS, hS1⟩ := hU
  obtain ⟨T, hT, hT1⟩ := hV
  let ST : Finset ℕ := (S ×ˢ T).image (fun p ↦ (p.1 + 1) * (p.2 + 1) - 1)
  refine ⟨ST, ?_, ?_⟩
  · intro n hn
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have hp1 : 0 < p.1 := Nat.pos_of_mul_pos_right (by omega : 0 < p.1 * p.2)
    have hp2 : 0 < p.2 := Nat.pos_of_mul_pos_left (by omega : 0 < p.1 * p.2)
    by_cases h1 : p.1 - 1 ∈ S
    · by_cases h2 : p.2 - 1 ∈ T
      · exfalso
        apply hn
        refine Finset.mem_image.mpr ⟨(p.1 - 1, p.2 - 1), Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
        have e1 : p.1 - 1 + 1 = p.1 := Nat.sub_add_cancel hp1
        have e2 : p.2 - 1 + 1 = p.2 := Nat.sub_add_cancel hp2
        rw [e1, e2, hp.1]
        omega
      · have := hT (p.2 - 1) h2
        rw [Nat.sub_add_cancel hp2] at this
        simp [this]
    · have := hS (p.1 - 1) h1
      rw [Nat.sub_add_cancel hp1] at this
      simp [this]
  · have hprod : (∑ n ∈ ST, ((U * V) (n + 1) : ℚ) / (n + 1)) =
        (∑ a ∈ S, (U (a + 1) : ℚ) / (a + 1)) * (∑ b ∈ T, (V (b + 1) : ℚ) / (b + 1)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.1 + 1) * (p.2 + 1) - 1)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ArithmeticFunction.mul_apply]
      push_cast
      rw [Finset.sum_div]
      let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.2 + 1)
      let F_n : Finset (ℕ × ℕ) := (S ×ˢ T).filter (fun p ↦ (p.1 + 1) * (p.2 + 1) - 1 = n)
      have hsub : F_n.image φ ⊆ (n + 1).divisorsAntidiagonal := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        rw [Nat.mem_divisorsAntidiagonal]
        set m := (p.1 + 1) * (p.2 + 1)
        have hpos : 0 < m := by positivity
        have hp2 : m - 1 = n := hp.2
        exact ⟨by omega, Nat.succ_ne_zero n⟩
      have hzero : ∀ q ∈ (n + 1).divisorsAntidiagonal, q ∉ F_n.image φ →
          ((U q.1 : ℚ) * (V q.2 : ℚ)) / (n + 1 : ℚ) = 0 := by
        intro q hq hnot
        rw [Nat.mem_divisorsAntidiagonal] at hq
        have hq1 : 0 < q.1 := Nat.pos_of_mul_pos_right (by omega : 0 < q.1 * q.2)
        have hq2 : 0 < q.2 := Nat.pos_of_mul_pos_left (by omega : 0 < q.1 * q.2)
        by_cases h1 : q.1 - 1 ∈ S
        · by_cases h2 : q.2 - 1 ∈ T
          · exfalso
            apply hnot
            refine Finset.mem_image.mpr ⟨(q.1 - 1, q.2 - 1), ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_product]
              refine ⟨⟨h1, h2⟩, ?_⟩
              rw [Nat.sub_add_cancel hq1, Nat.sub_add_cancel hq2, hq.1]
              exact Nat.add_sub_cancel n 1
            · exact Prod.ext (Nat.sub_add_cancel hq1) (Nat.sub_add_cancel hq2)
          · have hV0 := hT (q.2 - 1) h2
            rw [Nat.sub_add_cancel hq2] at hV0
            simp [hV0]
        · have hU0 := hS (q.1 - 1) h1
          rw [Nat.sub_add_cancel hq1] at hU0
          simp [hU0]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        have hpos : 0 < (p.1 + 1) * (p.2 + 1) := by positivity
        have hp2 := hp.2
        have hmul : (p.1 + 1) * (p.2 + 1) = n + 1 := by omega
        have hmulQ : ((p.1 : ℚ) + 1) * ((p.2 : ℚ) + 1) = (n : ℚ) + 1 := by exact_mod_cast hmul
        rw [div_mul_div_comm, hmulQ]
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Nat.succ.inj (congrArg Prod.fst h)) (Nat.succ.inj (congrArg Prod.snd h))
    rw [hprod]
    exact mul_ne_zero hS1 hT1

private lemma hasFinSupportAndNonzeroAtOne_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℤ) (hf : ∀ i ∈ s, HasFinSupportAndNonzeroAtOne (f i)) :
    HasFinSupportAndNonzeroAtOne (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFinSupportAndNonzeroAtOne_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact hasFinSupportAndNonzeroAtOne_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma localEulerInv_hasFinSupport {R L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L) (hfin : Finite (IsLocalRing.ResidueField R))
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    HasFinSupportAndNonzeroAtOne (localEulerInv (R := R) W) := by
  set q := Nat.card (IsLocalRing.ResidueField R) with hq_def
  let P := W.localPolynomial R
  let S : Finset ℕ := {0, q - 1, q ^ 2 - 1}
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_lt_sq : q < q ^ 2 := by nlinarith
  have h01 : (0 : ℕ) ≠ q - 1 := by omega
  have h02 : (0 : ℕ) ≠ q ^ 2 - 1 := by omega
  have h12 : q - 1 ≠ q ^ 2 - 1 := by omega
  have hq_succ : q - 1 + 1 = q := by omega
  have hq2_succ : q ^ 2 - 1 + 1 = q ^ 2 := by omega
  refine ⟨S, ?_, ?_⟩
  · intro n hn
    unfold localEulerInv
    rw [ArithmeticFunction.ofPowerSeries_apply hq]
    by_cases hpow : ∃ k : ℕ, q ^ k = n + 1
    · obtain ⟨k, hk⟩ := hpow
      rw [← hk, (Nat.pow_right_injective hq).extend_apply, Polynomial.coeff_coe]
      by_cases hk3 : 3 ≤ k
      · exact localPolynomial_coeff_ge_three (R := R) W k hk3
      · exfalso
        apply hn
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · have : n = 0 := by simp at hk; omega
          subst this; simp [S]
        · have : n = q - 1 := by simp at hk; omega
          subst this; simp [S]
        · have : n = q ^ 2 - 1 := by omega
          subst this; simp [S]
    · rw [Function.extend_apply' _ _ _ hpow, Pi.zero_apply]
  · have hsum : ∑ n ∈ S, ((localEulerInv (R := R) W) (n + 1) : ℚ) / (n + 1) =
        (P.coeff 0 : ℚ) + (P.coeff 1 : ℚ) / (q : ℚ) + (P.coeff 2 : ℚ) / ((q : ℚ) ^ 2) := by
      have hmem1 : (0 : ℕ) ∉ ({q - 1, q ^ 2 - 1} : Finset ℕ) := by simp [h01, h02]
      have hmem2 : q - 1 ∉ ({q ^ 2 - 1} : Finset ℕ) := by simp [h12]
      change ∑ n ∈ insert 0 (insert (q - 1) {q ^ 2 - 1}), _ = _
      rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton]
      have hc0 : localEulerInv (R := R) W (0 + 1) = P.coeff 0 := by
        unfold localEulerInv
        rw [show (0 + 1 : ℕ) = q ^ 0 by simp, ArithmeticFunction.ofPowerSeries_apply_pow hq,
          Polynomial.coeff_coe]
      have hc1 : localEulerInv (R := R) W (q - 1 + 1) = P.coeff 1 := by
        unfold localEulerInv
        rw [hq_succ, show q = q ^ 1 by simp, ArithmeticFunction.ofPowerSeries_apply_pow hq,
          Polynomial.coeff_coe]
      have hc2 : localEulerInv (R := R) W (q ^ 2 - 1 + 1) = P.coeff 2 := by
        unfold localEulerInv
        rw [hq2_succ, ArithmeticFunction.ofPowerSeries_apply_pow hq, Polynomial.coeff_coe]
      rw [hc0, hc1, hc2]
      have hq1Q : ((q - 1 : ℕ) : ℚ) + 1 = (q : ℚ) := by exact_mod_cast hq_succ
      have hq2Q : ((q ^ 2 - 1 : ℕ) : ℚ) + 1 = (q : ℚ) ^ 2 := by exact_mod_cast hq2_succ
      rw [hq1Q, hq2Q]
      simp only [Nat.cast_zero, zero_add, div_one, add_assoc]
    rw [hsum]
    apply ne_of_gt
    dsimp only [P]
    unfold WeierstrassCurve.localPolynomial
    split_ifs with hg hs hm
    · set W' := W.minimal R
      set a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
      have hc0 : (1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2).coeff 0 = 1 := by
        simp [Polynomial.coeff_X_pow]
      have hc1 : (1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2).coeff 1 = -a := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        norm_num
      have hc2 : (1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2).coeff 2 = (q : ℤ) := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        norm_num
      change ((1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2).coeff 0 : ℚ) +
        ((1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2).coeff 1 : ℚ) / (q : ℚ) +
        ((1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2).coeff 2 : ℚ) / (q : ℚ) ^ 2 > 0
      rw [hc0, hc1, hc2]
      have hfinPt : Finite (W'.reduction R).toAffine.Point := finite_affinePoint _
      have hpt_pos : 0 < (Nat.card (W'.reduction R).toAffine.Point : ℚ) := by
        have : 0 < Nat.card (W'.reduction R).toAffine.Point :=
          Nat.card_pos_iff.mpr ⟨⟨.zero⟩, hfinPt⟩
        exact_mod_cast this
      have hqne : (q : ℚ) ≠ 0 := hq0.ne'
      dsimp only [a]
      push_cast
      rw [show (1 : ℚ) + -((q : ℚ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℚ)) / (q : ℚ) +
          (q : ℚ) / (q : ℚ) ^ 2 = (Nat.card (W'.reduction R).toAffine.Point : ℚ) / (q : ℚ) by
        field_simp [hqne]; ring]
      exact div_pos hpt_pos hq0
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
      have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq
      have hqne : (q : ℚ) ≠ 0 := hq0.ne'
      rw [show (1 : ℚ) + (-1 : ℚ) / (q : ℚ) = ((q : ℚ) - 1) / (q : ℚ) by field_simp [hqne]; ring]
      exact div_pos (by linarith) hq0
    · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        ite_true, ite_false, OfNat.one_ne_ofNat, zero_ne_one, Nat.reduceEqDiff, add_zero,
        zero_add, Int.cast_one, Int.cast_zero, zero_div]
      positivity
    · simp only [Polynomial.coeff_one, ite_true, ite_false, one_ne_zero, OfNat.ofNat_ne_zero,
        Int.cast_one, Int.cast_zero, zero_div, add_zero]
      norm_num

private lemma tendsTo_one_of_northcott {ι : Type*} (q : ι → ℕ) [hq : Northcott q]
    (f : ι → PowerSeries ℤ) (hf : ∀ i, (f i).constantCoeff = 1) (n : ℕ) :
    ∀ᶠ i in Filter.cofinite,
      ArithmeticFunction.ofPowerSeries (q i) (f i) n = (1 : ArithmeticFunction ℤ) n := by
  refine (Filter.tendsto_atTop.mp ((northcott_iff_tendsto q).mp hq) (n + 1)).mono fun i hi ↦ ?_
  rcases n with rfl | rfl | n
  · simp
  · simp [hf]
  · have hqi : 1 < q i := by omega
    rw [ArithmeticFunction.ofPowerSeries_apply hqi, Function.extend_apply', Pi.zero_apply,
      ArithmeticFunction.one_apply_ne (by omega)]
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by intro h; simp [h] at hk
    have hle : q i ≤ q i ^ k := Nat.le_self_pow hk0 (q i)
    omega

private lemma eulerProduct_mul {ι : Type*} (f g : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (hg : ∀ n, ∀ᶠ i in Filter.cofinite, g i n = (1 : ArithmeticFunction ℤ) n) :
    ArithmeticFunction.eulerProduct f * ArithmeticFunction.eulerProduct g =
      ArithmeticFunction.eulerProduct (fun i ↦ f i * g i) := by
  have hfg : ∀ n, ∀ᶠ i in Filter.cofinite, (f i * g i) n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have h1 : ∀ᶠ i in Filter.cofinite, ∀ k ∈ Finset.Iic n, f i k = (1 : ArithmeticFunction ℤ) k :=
      (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦ hf k
    have h2 : ∀ᶠ i in Filter.cofinite, ∀ k ∈ Finset.Iic n, g i k = (1 : ArithmeticFunction ℤ) k :=
      (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦ hg k
    refine (h1.and h2).mono fun i ⟨hi1, hi2⟩ ↦ ?_
    rw [ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction ℤ),
      ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ n := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
    have hp2 : p.2 ≤ n := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
    rw [hi1 p.1 (Finset.mem_Iic.mpr hp1), hi2 p.2 (Finset.mem_Iic.mpr hp2)]
  ext n
  have htf := (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦
    ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf k
  have htg := (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦
    ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo g hg k
  have htfg := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo (fun i ↦ f i * g i) hfg n
  obtain ⟨s, hs1, hs2, hs3⟩ := (htf.and (htg.and htfg)).exists
  rw [← hs3, Finset.prod_mul_distrib, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ n := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have hp2 : p.2 ≤ n := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  rw [hs1 p.1 (Finset.mem_Iic.mpr hp1), hs2 p.2 (Finset.mem_Iic.mpr hp2)]

private lemma eulerProduct_split_finset {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (B : Finset ι) :
    ArithmeticFunction.eulerProduct f =
      (∏ i ∈ B, f i) * ArithmeticFunction.eulerProduct (fun i ↦ if i ∈ B then 1 else f i) := by
  let f' : ι → ArithmeticFunction ℤ := fun i ↦ if i ∈ B then 1 else f i
  have hf' : ∀ n, ∀ᶠ i in Filter.cofinite, f' i n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    refine (hf n).mono fun i hi ↦ ?_
    dsimp only [f']
    split_ifs <;> simp [hi]
  ext n
  have htf := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf n
  have htf' := (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦
    ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f' hf' k
  have hB : ∀ᶠ s in Filter.atTop, B ⊆ s := Filter.eventually_ge_atTop B
  obtain ⟨s, hsf, hsf', hsB⟩ := (htf.and (htf'.and hB)).exists
  have hprod_eq : ∏ i ∈ s, f i = (∏ i ∈ B, f i) * (∏ i ∈ s, f' i) := by
    rw [← Finset.prod_sdiff hsB, mul_comm (∏ i ∈ s \ B, f i)]
    congr 1
    rw [← Finset.prod_sdiff hsB]
    have h1 : ∏ i ∈ B, f' i = 1 := Finset.prod_eq_one fun i hi ↦ by simp [f', hi]
    have h2 : ∏ i ∈ s \ B, f' i = ∏ i ∈ s \ B, f i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [f', (Finset.mem_sdiff.mp hi).2]
    rw [h1, mul_one, h2]
  rw [← hsf, hprod_eq, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ n := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  rw [hsf' p.2 (Finset.mem_Iic.mpr hp2)]

private lemma finset_prod_eq_one_le {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (n : ℕ) (h : ∀ i ∈ s, ∀ k ≤ n, f i k = (1 : ArithmeticFunction ℤ) k) :
    ∀ k ≤ n, (∏ i ∈ s, f i) k = (1 : ArithmeticFunction ℤ) k := by
  induction s using Finset.induction_on with
  | empty => intro k _; simp
  | insert i s hi ih =>
    intro k hk
    rw [Finset.prod_insert hi, ← one_mul (1 : ArithmeticFunction ℤ),
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ k := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
    have hp2 : p.2 ≤ k := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
    rw [h i (Finset.mem_insert_self i s) p.1 (hp1.trans hk),
      ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) p.2 (hp2.trans hk)]

private lemma eulerProduct_fiberwise {ι₁ ι₂ : Type*} (π : ι₁ → ι₂) (fiber : ι₂ → Finset ι₁)
    (hmem : ∀ x y, x ∈ fiber y ↔ π x = y) (f : ι₁ → ArithmeticFunction ℤ)
    (hf2 : ∀ n, ∀ᶠ y in Filter.cofinite, ∀ x ∈ fiber y, f x n = (1 : ArithmeticFunction ℤ) n) :
    ArithmeticFunction.eulerProduct f =
      ArithmeticFunction.eulerProduct (fun y ↦ ∏ x ∈ fiber y, f x) := by
  have hf1 : ∀ n, ∀ᶠ x in Filter.cofinite, f x n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have hfin := Filter.eventually_cofinite.mp (hf2 n)
    rw [Filter.eventually_cofinite]
    refine ((hfin.biUnion fun y _ ↦ (fiber y).finite_toSet)).subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    refine Set.mem_iUnion₂.mpr ⟨π x, ?_, Finset.mem_coe.mpr ((hmem x (π x)).mpr rfl)⟩
    simp only [Set.mem_setOf_eq, not_forall]
    exact ⟨x, (hmem x (π x)).mpr rfl, hx⟩
  let g : ι₂ → ArithmeticFunction ℤ := fun y ↦ ∏ x ∈ fiber y, f x
  have hg : ∀ n, ∀ᶠ y in Filter.cofinite, g y n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have hall : ∀ᶠ y in Filter.cofinite, ∀ k ∈ Finset.Iic n, ∀ x ∈ fiber y,
        f x k = (1 : ArithmeticFunction ℤ) k :=
      (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦ hf2 k
    refine hall.mono fun y hy ↦ ?_
    exact finset_prod_eq_one_le (fiber y) f n (fun x hx k hk ↦ hy k (Finset.mem_Iic.mpr hk) x hx)
      n le_rfl
  ext n
  have htf := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf1 n
  have htg := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo g hg n
  rw [Filter.eventually_atTop] at htf htg
  obtain ⟨s₁, hs₁⟩ := htf
  obtain ⟨s₂, hs₂⟩ := htg
  let t₂ : Finset ι₂ := s₂ ∪ s₁.image π
  let t₁ : Finset ι₁ := t₂.biUnion fiber
  have ht₂ : s₂ ≤ t₂ := Finset.subset_union_left
  have ht₁ : s₁ ≤ t₁ := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨π x, Finset.mem_union_right _ (Finset.mem_image_of_mem π hx),
      (hmem x (π x)).mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (t₂ : Set ι₂) fiber := by
    intro y₁ _ y₂ _ hne
    change Disjoint (fiber y₁) (fiber y₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (((hmem x y₁).mp hx1).symm.trans ((hmem x y₂).mp hx2))
  have hprod : ∏ x ∈ t₁, f x = ∏ y ∈ t₂, g y := by
    dsimp only [t₁, g]
    exact Finset.prod_biUnion hdisj
  rw [← hs₁ t₁ ht₁, ← hs₂ t₂ ht₂, hprod]

/-! ### Section 4: Local Euler factor matching for good primes in a quadratic extension -/

private lemma localEulerFactor_inert_eq {q : ℕ} (hq : 1 < q) (a_A a_D a_F : ℤ)
    (hsum : a_A + a_D = 0) (hF : a_F = a_A ^ 2 - 2 * (q : ℤ)) :
    ArithmeticFunction.ofPowerSeries (q ^ 2)
      (PowerSeries.invOfUnit
        ((1 - Polynomial.C a_F * Polynomial.X + Polynomial.C ((q ^ 2 : ℕ) : ℤ) * Polynomial.X ^ 2 :
          ℤ[X]) : PowerSeries ℤ) 1) =
    ArithmeticFunction.ofPowerSeries q
      (PowerSeries.invOfUnit
        ((1 - Polynomial.C a_A * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 :
          ℤ[X]) : PowerSeries ℤ) 1) *
    ArithmeticFunction.ofPowerSeries q
      (PowerSeries.invOfUnit
        ((1 - Polynomial.C a_D * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 :
          ℤ[X]) : PowerSeries ℤ) 1) := by
  rw [ArithmeticFunction.ofPowerSeries_pow q (by norm_num : 2 ≠ 0), ← map_mul]
  congr 1
  let fA : PowerSeries ℤ :=
    ((1 - Polynomial.C a_A * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 : ℤ[X]) :
      PowerSeries ℤ)
  let fD : PowerSeries ℤ :=
    ((1 - Polynomial.C a_D * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 : ℤ[X]) :
      PowerSeries ℤ)
  let fF : PowerSeries ℤ :=
    ((1 - Polynomial.C a_F * Polynomial.X + Polynomial.C ((q ^ 2 : ℕ) : ℤ) * Polynomial.X ^ 2 :
      ℤ[X]) : PowerSeries ℤ)
  have hfA0 : fA.constantCoeff = 1 := by simp [fA]
  have hfD0 : fD.constantCoeff = 1 := by simp [fD]
  have hfF0 : fF.constantCoeff = 1 := by simp [fF]
  have hsub_eq : fF.subst (PowerSeries.X ^ 2) = fA * fD := by
    have hsX : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
      PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
    have hfA' : fA = 1 - PowerSeries.C a_A * PowerSeries.X + PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2 := by
      simp only [fA, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    have hfD' : fD = 1 - PowerSeries.C a_D * PowerSeries.X + PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2 := by
      simp only [fD, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    have hfF' : fF = 1 - PowerSeries.C a_F * PowerSeries.X + PowerSeries.C ((q : ℤ) ^ 2) * PowerSeries.X ^ 2 := by
      simp only [fF, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, Nat.cast_pow]
    have hsubst_one : (1 : PowerSeries ℤ).subst (PowerSeries.X ^ 2 : PowerSeries ℤ) = (1 : PowerSeries ℤ) := by
      rw [← PowerSeries.coe_substAlgHom hsX, map_one]
    rw [hfF', hfA', hfD']
    rw [PowerSeries.subst_add hsX, PowerSeries.subst_sub hsX, hsubst_one,
      PowerSeries.subst_mul hsX, PowerSeries.subst_C, PowerSeries.subst_X hsX,
      PowerSeries.subst_mul hsX, PowerSeries.subst_C, PowerSeries.subst_pow hsX,
      PowerSeries.subst_X hsX]
    have haD : a_D = -a_A := by linarith
    rw [hF, haD]
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_neg]
    dsimp only [PowerSeries.C]
    ring
  have h1 : (fA * fD) * (PowerSeries.invOfUnit fA 1 * PowerSeries.invOfUnit fD 1) = 1 := by
    calc (fA * fD) * (PowerSeries.invOfUnit fA 1 * PowerSeries.invOfUnit fD 1)
        = (fA * PowerSeries.invOfUnit fA 1) * (fD * PowerSeries.invOfUnit fD 1) := by ring
      _ = 1 * 1 := by
            rw [PowerSeries.mul_invOfUnit fA 1 (by simpa using hfA0),
              PowerSeries.mul_invOfUnit fD 1 (by simpa using hfD0)]
      _ = 1 := one_mul 1
  have h2 : (fA * fD) * (PowerSeries.invOfUnit fF 1).subst (PowerSeries.X ^ 2) = 1 := by
    have hsX : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
      PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
    have hsubst_one : (1 : PowerSeries ℤ).subst (PowerSeries.X ^ 2 : PowerSeries ℤ) = (1 : PowerSeries ℤ) := by
      rw [← PowerSeries.coe_substAlgHom hsX, map_one]
    rw [← hsub_eq, ← PowerSeries.subst_mul hsX,
      PowerSeries.mul_invOfUnit fF 1 (by simpa using hfF0), hsubst_one]
  calc (PowerSeries.invOfUnit fF 1).subst (PowerSeries.X ^ 2)
      = 1 * (PowerSeries.invOfUnit fF 1).subst (PowerSeries.X ^ 2) := (one_mul _).symm
    _ = ((fA * fD) * (PowerSeries.invOfUnit fA 1 * PowerSeries.invOfUnit fD 1)) *
          (PowerSeries.invOfUnit fF 1).subst (PowerSeries.X ^ 2) := by rw [h1]
    _ = (PowerSeries.invOfUnit fA 1 * PowerSeries.invOfUnit fD 1) *
          ((fA * fD) * (PowerSeries.invOfUnit fF 1).subst (PowerSeries.X ^ 2)) := by ring
    _ = PowerSeries.invOfUnit fA 1 * PowerSeries.invOfUnit fD 1 := by rw [h2, mul_one]

private lemma card_point_map_ringEquiv {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    (e : k₁ ≃+* k₂) (W : WeierstrassCurve k₁) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) (by
            have h1 : (W.map e.toRingHom).toAffine.Nonsingular (e (e.symm x)) (e (e.symm y)) := by
              simpa using h
            exact (W.toAffine.map_nonsingular e.injective _ _).mp h1)
      invFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y)
            ((W.toAffine.map_nonsingular e.injective x y).mpr h)
      left_inv := fun P ↦ by cases P <;> simp
      right_inv := fun P ↦ by cases P <;> simp }

private lemma completion_short_weierstrass_good_reduction {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a b : K} {s a_int b_int : 𝓞 K}
    (hs : s ∉ v.asIdeal)
    (ha : algebraMap (𝓞 K) K a_int = algebraMap (𝓞 K) K s * a)
    (hb : algebraMap (𝓞 K) K b_int = algebraMap (𝓞 K) K s * b)
    (hΔ : v.valuation K (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).Δ = 1)
    (hEll : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).IsElliptic) :
    let W : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
    let κ := 𝓞 K ⧸ v.asIdeal
    letI : Field κ := Ideal.Quotient.field v.asIdeal
    let a_k : κ := Ideal.Quotient.mk v.asIdeal a_int / Ideal.Quotient.mk v.asIdeal s
    let b_k : κ := Ideal.Quotient.mk v.asIdeal b_int / Ideal.Quotient.mk v.asIdeal s
    let W_k : WeierstrassCurve κ := ⟨0, 0, 0, a_k, b_k⟩
    W_k.IsElliptic ∧
      (W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        1 - Polynomial.C ((Ideal.absNorm v.asIdeal : ℤ) + 1 - (Nat.card W_k.toAffine.Point : ℤ)) *
            Polynomial.X +
          Polynomial.C (Ideal.absNorm v.asIdeal : ℤ) * Polynomial.X ^ 2 := by
  let W : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
  let R := v.adicCompletionIntegers K
  let L := v.adicCompletion K
  let WL : WeierstrassCurve L := W.baseChange L
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let a_k : 𝓞 K ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal a_int / Ideal.Quotient.mk v.asIdeal s
  let b_k : 𝓞 K ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal b_int / Ideal.Quotient.mk v.asIdeal s
  let W_k : WeierstrassCurve (𝓞 K ⧸ v.asIdeal) := ⟨0, 0, 0, a_k, b_k⟩
  have hvs : v.valuation K (algebraMap (𝓞 K) K s) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hs
  have hva : v.valuation K a ≤ 1 := by
    have := congrArg (v.valuation K) ha
    rw [map_mul, hvs, one_mul, HeightOneSpectrum.valuation_of_algebraMap] at this
    rw [← this]; exact v.intValuation_le_one a_int
  have hvb : v.valuation K b ≤ 1 := by
    have := congrArg (v.valuation K) hb
    rw [map_mul, hvs, one_mul, HeightOneSpectrum.valuation_of_algebraMap] at this
    rw [← this]; exact v.intValuation_le_one b_int
  have haL_mem : algebraMap K L a ∈ R := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_adicCompletion]
    exact hva
  have hbL_mem : algebraMap K L b ∈ R := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_adicCompletion]
    exact hvb
  let aR : R := ⟨algebraMap K L a, haL_mem⟩
  let bR : R := ⟨algebraMap K L b, hbL_mem⟩
  have hInt : WeierstrassCurve.IsIntegral R WL := by
    refine ⟨⟨⟨0, 0, 0, aR, bR⟩, ?_⟩⟩
    apply WeierstrassCurve.ext
    · simp [WL, W, WeierstrassCurve.baseChange]
    · simp [WL, W, WeierstrassCurve.baseChange]
    · simp [WL, W, WeierstrassCurve.baseChange]
    · rfl
    · rfl
  have hEllL : WL.IsElliptic := by
    dsimp only [WL]
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (W.isElliptic_iff.mp hEll).map _
  have hΔL_val : Valued.v WL.Δ = 1 := by
    dsimp only [WL]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, valued_algebraMap_adicCompletion]
    exact hΔ
  have hΔL_dvr : HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) WL.Δ = 1 := by
    have hΔ_mem : WL.Δ ∈ R := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hΔL_val.le
    let ΔR : R := ⟨WL.Δ, hΔ_mem⟩
    have hΔ_unit : IsUnit ΔR :=
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hΔL_val
    have hΔ_not_max : ΔR ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal := by
      change ΔR ∉ IsLocalRing.maximalIdeal R
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact hΔ_unit
    change HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R)
      (algebraMap R L ΔR) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hΔ_not_max
  haveI : WeierstrassCurve.IsMinimal R WL := isMinimal_of_isIntegral_of_val_Δ_eq_one WL hΔL_dvr
  have hGood : WL.HasGoodReduction R := ⟨hΔL_dvr⟩
  have hIntModel : WL.integralModel R = ⟨0, 0, 0, aR, bR⟩ := by
    have hinj : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
    apply WeierstrassCurve.ext
    · exact hinj (by rw [WeierstrassCurve.integralModel_a₁_eq]; simp [WL, W, WeierstrassCurve.baseChange])
    · exact hinj (by rw [WeierstrassCurve.integralModel_a₂_eq]; simp [WL, W, WeierstrassCurve.baseChange])
    · exact hinj (by rw [WeierstrassCurve.integralModel_a₃_eq]; simp [WL, W, WeierstrassCurve.baseChange])
    · exact hinj (by rw [WeierstrassCurve.integralModel_a₄_eq]; rfl)
    · exact hinj (by rw [WeierstrassCurve.integralModel_a₆_eq]; rfl)
  let heRes := residueFieldEquiv v
  have hs_k_ne : Ideal.Quotient.mk v.asIdeal s ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hres_s_ne : heRes (Ideal.Quotient.mk v.asIdeal s) ≠ 0 :=
    fun h ↦ hs_k_ne (heRes.injective (by simpa using h))
  have hres_a : IsLocalRing.residue R aR = heRes a_k := by
    have hmul : algebraMap (𝓞 K) R s * aR = algebraMap (𝓞 K) R a_int := by
      apply Subtype.ext
      change algebraMap (𝓞 K) L s * algebraMap K L a = algebraMap (𝓞 K) L a_int
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K L s,
        IsScalarTower.algebraMap_apply (𝓞 K) K L a_int, ← map_mul, ha]
    have hres_mul := congrArg (IsLocalRing.residue R) hmul
    rw [map_mul, ← residueFieldEquiv_mk v s, ← residueFieldEquiv_mk v a_int] at hres_mul
    have hmul_k : heRes (Ideal.Quotient.mk v.asIdeal s) * heRes a_k =
        heRes (Ideal.Quotient.mk v.asIdeal a_int) := by
      rw [← map_mul]; congr 1
      dsimp only [a_k]; exact mul_div_cancel₀ _ hs_k_ne
    exact mul_left_cancel₀ hres_s_ne (hres_mul.trans hmul_k.symm)
  have hres_b : IsLocalRing.residue R bR = heRes b_k := by
    have hmul : algebraMap (𝓞 K) R s * bR = algebraMap (𝓞 K) R b_int := by
      apply Subtype.ext
      change algebraMap (𝓞 K) L s * algebraMap K L b = algebraMap (𝓞 K) L b_int
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K L s,
        IsScalarTower.algebraMap_apply (𝓞 K) K L b_int, ← map_mul, hb]
    have hres_mul := congrArg (IsLocalRing.residue R) hmul
    rw [map_mul, ← residueFieldEquiv_mk v s, ← residueFieldEquiv_mk v b_int] at hres_mul
    have hmul_k : heRes (Ideal.Quotient.mk v.asIdeal s) * heRes b_k =
        heRes (Ideal.Quotient.mk v.asIdeal b_int) := by
      rw [← map_mul]; congr 1
      dsimp only [b_k]; exact mul_div_cancel₀ _ hs_k_ne
    exact mul_left_cancel₀ hres_s_ne (hres_mul.trans hmul_k.symm)
  have hred_eq : WL.reduction R = W_k.map heRes.toRingHom := by
    unfold WeierstrassCurve.reduction
    rw [hIntModel]
    ext <;> simp [W_k, hres_a, hres_b]
  have hWk_ell : W_k.IsElliptic := by
    have hred_ell : (WL.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hGood
    rw [hred_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero] at hred_ell
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro h0; apply hred_ell; simp [h0]
  have hcard_pt : Nat.card (WL.reduction R).toAffine.Point = Nat.card W_k.toAffine.Point := by
    rw [hred_eq]
    exact card_point_map_ringEquiv heRes W_k
  have hpoly := localPolynomial_of_isIntegral_of_val_Δ_eq_one WL hΔL_dvr
  rw [card_residueField_eq_absNorm v, hcard_pt] at hpoly
  exact ⟨hWk_ell, hpoly⟩

private noncomputable def quadraticQuotientIso {k : Type*} [Field k] (d : k) (hd0 : d ≠ 0)
    (h2 : (2 : k) ≠ 0) (hsq : IsSquare d) :
    (k[X] ⧸ Ideal.span {X ^ 2 - C d}) ≃+* k × k := by
  let r : k := hsq.choose
  have hr : d = r * r := hsq.choose_spec
  have hr2 : r ^ 2 = d := by rw [sq, ← hr]
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr2; exact hd0 hr2.symm
  have hr_ne : r ≠ -r := by
    intro h
    have : (2 : k) * r = 0 := by linear_combination h
    exact h2 ((mul_eq_zero.mp this).resolve_right hr0)
  let ev : k[X] →+* k × k :=
    RingHom.prod (Polynomial.evalRingHom r) (Polynomial.evalRingHom (-r))
  have hsurj : Function.Surjective ev := by
    intro ⟨u, v⟩
    let p : k[X] := C ((u - v) / (2 * r)) * (X - C r) + C u
    refine ⟨p, ?_⟩
    ext
    · simp [ev, p]
    · simp only [ev, RingHom.prod_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, p]
      field_simp [h2, hr0]; ring
  have hker : RingHom.ker ev = Ideal.span {X ^ 2 - C d} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hfac : (X ^ 2 - C d : k[X]) = (X - C r) * (X - C (-r)) := by
      rw [← hr2, map_neg, map_pow]
      ring
    rw [hfac]
    constructor
    · intro hp
      have hp1 : p.eval r = 0 := congrArg Prod.fst hp
      have hp2 : p.eval (-r) = 0 := congrArg Prod.snd hp
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp1
      have hq2 : q.eval (-r) = 0 := by
        rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp2
        have hne : -r - r ≠ 0 := by
          intro h; apply hr_ne; linear_combination -h
        exact (mul_eq_zero.mp hp2).resolve_left hne
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hq2
      refine ⟨q', ?_⟩
      rw [hq, hq']; ring
    · rintro ⟨q, rfl⟩
      ext <;> simp [ev]
  exact (Ideal.quotientEquivAlgOfEq k hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma quadraticQuotientIso_mk_C {k : Type*} [Field k] (d : k) (hd0 : d ≠ 0)
    (h2 : (2 : k) ≠ 0) (hsq : IsSquare d) (x : k) :
    quadraticQuotientIso d hd0 h2 hsq (Ideal.Quotient.mk _ (C x)) = (x, x) := by
  dsimp only [quadraticQuotientIso]
  rw [RingEquiv.trans_apply]
  erw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  ext <;> simp

private lemma prime_ideals_of_prod_fields {k : Type*} [Field k] (I : Ideal (k × k))
    (hI : I.IsPrime) :
    I = RingHom.ker (RingHom.fst k k) ∨ I = RingHom.ker (RingHom.snd k k) := by
  have hprod : ((1, 0) : k × k) * (0, 1) = (0, 0) := by ext <;> simp
  have hmem : ((1, 0) : k × k) * (0, 1) ∈ I := by rw [hprod]; exact I.zero_mem
  rcases hI.mem_or_mem hmem with h10 | h01
  · right
    apply le_antisymm
    · intro ⟨x, y⟩ hxy
      change y = 0
      by_contra hy
      apply hI.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : ((1, 0) : k × k) + (0, y⁻¹) * (x, y) = (1, 1) := by
        ext
        · simp
        · simp [inv_mul_cancel₀ hy]
      rw [show (1 : k × k) = (1, 1) from rfl, ← h1]
      exact I.add_mem h10 (I.mul_mem_left _ hxy)
    · intro ⟨x, y⟩ hy
      change y = 0 at hy
      subst hy
      have : (x, (0 : k)) = (x, 0) * (1, 0) := by ext <;> simp
      rw [this]
      exact I.mul_mem_left _ h10
  · left
    apply le_antisymm
    · intro ⟨x, y⟩ hxy
      change x = 0
      by_contra hx
      apply hI.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : (x⁻¹, (0 : k)) * (x, y) + (0, 1) = (1, 1) := by
        ext
        · simp [inv_mul_cancel₀ hx]
        · simp
      rw [show (1 : k × k) = (1, 1) from rfl, ← h1]
      exact I.add_mem (I.mul_mem_left _ hxy) h01
    · intro ⟨x, y⟩ hx
      change x = 0 at hx
      subst hx
      have : ((0 : k), y) = (0, y) * (0, 1) := by ext <;> simp
      rw [this]
      exact I.mul_mem_left _ h01

private lemma irreducible_X_sq_sub_C {k : Type*} [Field k] {d : k} (hd : ¬ IsSquare d) :
    Irreducible (X ^ 2 - C d : k[X]) := by
  have hdeg : (X ^ 2 - C d : k[X]).natDegree = 2 := by compute_degree!
  have hne0 : (X ^ 2 - C d : k[X]) ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  refine ⟨fun hU ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hU; omega, ?_⟩
  intro p q hpq
  have hp0 : p ≠ 0 := fun h ↦ hne0 (by simp [hpq, h])
  have hq0 : q ≠ 0 := fun h ↦ hne0 (by simp [hpq, h])
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp_deg : p.natDegree = 0
  · left
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp0, hp_deg]; rfl
  · by_cases hq_deg : q.natDegree = 0
    · right
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hq_deg]; rfl
    · exfalso
      have hp1 : p.natDegree = 1 := by omega
      have hlead : p.coeff 1 ≠ 0 := by
        rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      let r : k := -(p.coeff 0) / p.coeff 1
      have hp_lin : p = C (p.coeff 0) + C (p.coeff 1) * X := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, if_neg (show 0 ≠ n + 2 by omega), if_neg (show 1 ≠ n + 2 by omega),
            mul_zero, add_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)
      have hpr : p.eval r = 0 := by
        rw [hp_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
          Polynomial.eval_X]
        dsimp only [r]; field_simp [hlead]; ring
      have hr2 : r ^ 2 = d := by
        have := congrArg (Polynomial.eval r) hpq
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, hpr, zero_mul, sub_eq_zero] at this
        exact this
      exact hd ⟨r, by rw [← sq, hr2]⟩

private lemma algebraMap_ringOfIntegers_comm {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] (x : 𝓞 K) :
    algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) x) =
      algebraMap K F (algebraMap (𝓞 K) K x) := rfl

private lemma finite_prime_fiber {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (p : HeightOneSpectrum (𝓞 K)) :
    {P : HeightOneSpectrum (𝓞 F) |
      P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal}.Finite := by
  let ι : 𝓞 K →+* 𝓞 F := algebraMap (𝓞 K) (𝓞 F)
  have hι_inj : Function.Injective ι := by
    intro x y h
    have hF : algebraMap K F (algebraMap (𝓞 K) K x) = algebraMap K F (algebraMap (𝓞 K) K y) :=
      congrArg (algebraMap (𝓞 F) F) h
    exact IsFractionRing.injective (𝓞 K) K ((algebraMap K F).injective hF)
  have hne : Ideal.map ι p.asIdeal ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
    have hx' := Ideal.mem_map_of_mem ι hx
    rw [hbot, Ideal.mem_bot] at hx'
    exact hx0 (hι_inj (by simpa using hx'))
  have hnorm_pos : 0 < Ideal.absNorm (Ideal.map ι p.asIdeal) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact hne
  have hfin : {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ Ideal.absNorm (Ideal.map ι p.asIdeal)}.Finite :=
    Ideal.finite_setOfPred_absNorm_le _
  refine (hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  intro P hP
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  have hle : Ideal.map ι p.asIdeal ≤ P.asIdeal := Ideal.map_le_iff_le_comap.mpr hP.symm.le
  exact Nat.le_of_dvd hnorm_pos (Ideal.absNorm_dvd_absNorm_of_le hle)

private lemma comap_prime_ne_bot {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (P : HeightOneSpectrum (𝓞 F)) :
    P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) ≠ ⊥ := by
  intro hbot
  have hmem : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 F) ∈ P.asIdeal := Ideal.absNorm_mem P.asIdeal
  have hmemK : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 K) ∈ P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) := by
    simpa [Ideal.mem_comap] using hmem
  rw [hbot, Ideal.mem_bot] at hmemK
  have hpos : 0 < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    omega
  exact hpos.ne' (Nat.cast_eq_zero.mp hmemK)

private lemma absNorm_comap_le {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (P : HeightOneSpectrum (𝓞 F)) :
    Ideal.absNorm (P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F))) ≤ Ideal.absNorm P.asIdeal := by
  let ι : 𝓞 K →+* 𝓞 F := algebraMap (𝓞 K) (𝓞 F)
  let f : (𝓞 K ⧸ P.asIdeal.comap ι) →+* (𝓞 F ⧸ P.asIdeal) :=
    Ideal.Quotient.lift (P.asIdeal.comap ι) ((Ideal.Quotient.mk P.asIdeal).comp ι)
      fun x hx ↦ by simpa [Ideal.Quotient.eq_zero_iff_mem] using hx
  have hf_inj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker] at hq
    change Ideal.Quotient.mk P.asIdeal (ι x) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hq
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
    AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  haveI : Finite (𝓞 F ⧸ P.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff P.asIdeal).mp
      (by have := NumberField.HeightOneSpectrum.one_lt_absNorm P; omega)
  haveI : Finite (𝓞 F ⧸ P.asIdeal.toAddSubgroup) := ‹Finite (𝓞 F ⧸ P.asIdeal)›
  exact Nat.card_le_card_of_injective f hf_inj

private lemma exists_common_den_for_ringOfIntegers {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsScalarTower ℚ K F]
    (hdeg : Module.finrank K F = 2) {d : K} (hd : ¬ IsSquare d) {t : F} (ht : t ≠ 0)
    (ht2 : t ^ 2 = algebraMap K F d) :
    ∃ (c₀ d₀ M : 𝓞 K) (t₀ : 𝓞 F),
      c₀ ≠ 0 ∧ d₀ ≠ 0 ∧ M ≠ 0 ∧
      algebraMap (𝓞 K) K d₀ = (algebraMap (𝓞 K) K c₀) ^ 2 * d ∧
      (t₀ : F) = algebraMap (𝓞 K) F c₀ * t ∧
      t₀ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d₀ ∧
      (∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀ = 0 →
        u = 0 ∧ v = 0) ∧
      (∀ z : 𝓞 F, ∃ u v : 𝓞 K,
        algebraMap (𝓞 K) (𝓞 F) M * z =
          algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀) := by
  have hd0 : d ≠ 0 := by
    intro h; rw [h, map_zero] at ht2; exact ht (eq_zero_of_pow_eq_zero ht2)
  obtain ⟨n, c₀, hc₀_mem, hdn⟩ := IsFractionRing.div_surjective (A := 𝓞 K) d
  have hc₀_ne : c₀ ≠ 0 := nonZeroDivisors.ne_zero hc₀_mem
  let d₀ : 𝓞 K := c₀ * n
  have hd₀_eq : algebraMap (𝓞 K) K d₀ = (algebraMap (𝓞 K) K c₀) ^ 2 * d := by
    have hc₀K : algebraMap (𝓞 K) K c₀ ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hc₀_ne
    rw [← hdn]
    simp only [d₀, map_mul]
    field_simp [hc₀K]
  have hd₀_ne : d₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hd₀_eq
    have hc₀K : algebraMap (𝓞 K) K c₀ ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hc₀_ne
    exact mul_ne_zero (pow_ne_zero 2 hc₀K) hd0 hd₀_eq.symm
  let t₀F : F := algebraMap (𝓞 K) F c₀ * t
  have ht₀F_sq : t₀F ^ 2 = algebraMap (𝓞 K) F d₀ := by
    dsimp only [t₀F]
    rw [mul_pow, ht2, IsScalarTower.algebraMap_apply (𝓞 K) K F c₀,
      IsScalarTower.algebraMap_apply (𝓞 K) K F d₀, hd₀_eq, map_mul, map_pow]
  have ht₀F_int : _root_.IsIntegral ℤ t₀F := by
    refine _root_.IsIntegral.of_pow (by norm_num : 0 < 2) ?_
    rw [ht₀F_sq]
    exact (algebraMap (𝓞 K) (𝓞 F) d₀).2
  let t₀ : 𝓞 F := ⟨t₀F, ht₀F_int⟩
  have ht₀_sq : t₀ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d₀ := by
    apply Subtype.ext
    change t₀F ^ 2 = algebraMap (𝓞 K) F d₀
    exact ht₀F_sq
  -- K-linear independence of ![1, t₀F]
  have hlin : LinearIndependent K (![(1 : F), t₀F]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Algebra.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hc₀K : algebraMap (𝓞 K) K c₀ ≠ 0 :=
        (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hc₀_ne
      let r : K := -(g 0) / (g 1 * algebraMap (𝓞 K) K c₀)
      have htr : t = algebraMap K F r := by
        have h1F : algebraMap K F (g 1 * algebraMap (𝓞 K) K c₀) ≠ 0 :=
          (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr
            (mul_ne_zero h1 hc₀K)
        have hprod : algebraMap K F (g 1 * algebraMap (𝓞 K) K c₀) * t = -(algebraMap K F (g 0)) := by
          rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K F c₀]
          dsimp only [t₀F] at hg
          linear_combination hg
        rw [show r = -(g 0) / (g 1 * algebraMap (𝓞 K) K c₀) from rfl, map_div₀, map_neg]
        field_simp [h1F]
        linear_combination hprod
      apply hd
      refine ⟨r, (algebraMap K F).injective ?_⟩
      rw [map_mul, ← sq, ← htr, ht2]
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (algebraMap K F).injective (by simpa using hg)
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span K (Set.range ![(1 : F), t₀F]) = ⊤ := by
    apply hlin.span_eq_top_of_card_eq_finrank
    simp [hdeg]
  have hdecomp : ∀ z : F, ∃ x y : K, z = algebraMap K F x + algebraMap K F y * t₀F := by
    intro z
    have hz : z ∈ Submodule.span K (Set.range ![(1 : F), t₀F]) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨g, hg⟩ := hz
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Algebra.smul_def, mul_one] at hg
    exact ⟨g 0, g 1, hg.symm⟩
  -- Pick a finite ℤ-generating set of 𝓞 F and clear denominators of all coordinates
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 F)
  have hclear : ∀ g : 𝓞 F, ∃ m u v : 𝓞 K, m ≠ 0 ∧
      algebraMap (𝓞 K) (𝓞 F) m * g =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀ := by
    intro g
    obtain ⟨x, y, hxy⟩ := hdecomp (g : F)
    obtain ⟨nx, mx, hmx, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    obtain ⟨ny, my, hmy, hy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
    have hmx0 : mx ≠ 0 := nonZeroDivisors.ne_zero hmx
    have hmy0 : my ≠ 0 := nonZeroDivisors.ne_zero hmy
    refine ⟨mx * my, nx * my, mx * ny, mul_ne_zero hmx0 hmy0, ?_⟩
    apply Subtype.ext
    change algebraMap (𝓞 K) F (mx * my) * (g : F) =
      algebraMap (𝓞 K) F (nx * my) + algebraMap (𝓞 K) F (mx * ny) * t₀F
    have hmxK : algebraMap (𝓞 K) K mx ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hmx0
    have hmyK : algebraMap (𝓞 K) K my ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hmy0
    have h1 : algebraMap (𝓞 K) K (mx * my) * x = algebraMap (𝓞 K) K (nx * my) := by
      rw [← hx]; simp only [map_mul]; field_simp [hmxK]
    have h2 : algebraMap (𝓞 K) K (mx * my) * y = algebraMap (𝓞 K) K (mx * ny) := by
      rw [← hy]; simp only [map_mul]; field_simp [hmyK]
    rw [hxy, mul_add, IsScalarTower.algebraMap_apply (𝓞 K) K F (mx * my),
      ← map_mul, h1, ← mul_assoc, ← map_mul, h2,
      ← IsScalarTower.algebraMap_apply (𝓞 K) K F (nx * my),
      ← IsScalarTower.algebraMap_apply (𝓞 K) K F (mx * ny)]
  choose mOf uOf vOf hmOf hEqOf using hclear
  let M : 𝓞 K := ∏ g ∈ G, mOf g
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hmOf g
  let S_sub : Submodule ℤ (𝓞 F) :=
    { carrier := {z : 𝓞 F | ∃ u v : 𝓞 K,
        algebraMap (𝓞 K) (𝓞 F) M * z =
          algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀}
      add_mem' := by
        rintro z₁ z₂ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩
        refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
        rw [mul_add, h₁, h₂, map_add, map_add]; ring
      zero_mem' := ⟨0, 0, by simp⟩
      smul_mem' := by
        rintro c z ⟨u, v, h⟩
        refine ⟨c • u, c • v, ?_⟩
        rw [mul_smul_comm, h, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
          map_mul, map_mul, map_intCast]
        ring }
  have hG_le : (G : Set (𝓞 F)) ⊆ S_sub := by
    intro g hg
    let M' : 𝓞 K := ∏ g' ∈ G.erase g, mOf g'
    have hM_eq : M = M' * mOf g := by
      dsimp only [M, M']
      rw [mul_comm, Finset.mul_prod_erase G mOf hg]
    refine ⟨M' * uOf g, M' * vOf g, ?_⟩
    rw [hM_eq, map_mul, mul_assoc, hEqOf g, mul_add, map_mul, map_mul, mul_assoc]
  have htop : S_sub = ⊤ := by
    rw [eq_top_iff, ← hG, Submodule.span_le]
    exact hG_le
  refine ⟨c₀, d₀, M, t₀, hc₀_ne, hd₀_ne, hM0, hd₀_eq, rfl, ht₀_sq, ?_, ?_⟩
  · intro u v huv
    have huvF : algebraMap K F (algebraMap (𝓞 K) K u) +
        algebraMap K F (algebraMap (𝓞 K) K v) * t₀F = 0 := by
      have h1 := congrArg (algebraMap (𝓞 F) F) huv
      simp only [map_add, map_mul, map_zero] at h1
      exact h1
    have h0 := Fintype.linearIndependent_iff.mp hlin
      ![algebraMap (𝓞 K) K u, algebraMap (𝓞 K) K v] (by
        rw [Fin.sum_univ_two]
        simpa [Algebra.smul_def] using huvF)
    have hu0 : algebraMap (𝓞 K) K u = 0 := h0 0
    have hv0 : algebraMap (𝓞 K) K v = 0 := h0 1
    exact ⟨(FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).mp hu0,
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).mp hv0⟩
  · intro z
    have hz : z ∈ S_sub := by rw [htop]; trivial
    exact hz

private noncomputable def modIdealIso {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (p : HeightOneSpectrum (𝓞 K)) {d₀ M : 𝓞 K} {t₀ : 𝓞 F}
    (hM : M ∉ p.asIdeal) (ht₀_sq : t₀ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d₀)
    (huniq : ∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀ = 0 →
      u = 0 ∧ v = 0)
    (hclear : ∀ z : 𝓞 F, ∃ u v : 𝓞 K,
      algebraMap (𝓞 K) (𝓞 F) M * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀) :
    letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    ((𝓞 K ⧸ p.asIdeal)[X] ⧸
      Ideal.span {X ^ 2 - C (Ideal.Quotient.mk p.asIdeal d₀)}) ≃+*
      (𝓞 F ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 F)) p.asIdeal) := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let ι : 𝓞 K →+* 𝓞 F := algebraMap (𝓞 K) (𝓞 F)
  let I : Ideal (𝓞 F) := Ideal.map ι p.asIdeal
  let j : (𝓞 K ⧸ p.asIdeal) →+* (𝓞 F ⧸ I) :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk I).comp ι)
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ι hx)
  let Φ : (𝓞 K ⧸ p.asIdeal)[X] →+* (𝓞 F ⧸ I) :=
    Polynomial.eval₂RingHom j (Ideal.Quotient.mk I t₀)
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨u, v, huv⟩ := hclear z
    have hM_ne : Ideal.Quotient.mk p.asIdeal M ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    let mInv : 𝓞 K ⧸ p.asIdeal := (Ideal.Quotient.mk p.asIdeal M)⁻¹
    refine ⟨C (mInv * Ideal.Quotient.mk p.asIdeal u) +
        C (mInv * Ideal.Quotient.mk p.asIdeal v) * X, ?_⟩
    simp only [Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul]
    have hjM : j mInv * j (Ideal.Quotient.mk p.asIdeal M) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hM_ne, map_one]
    have hj_mk : ∀ r : 𝓞 K, j (Ideal.Quotient.mk p.asIdeal r) = Ideal.Quotient.mk I (ι r) :=
      fun _ ↦ rfl
    have huvQ : j (Ideal.Quotient.mk p.asIdeal M) * Ideal.Quotient.mk I z =
        j (Ideal.Quotient.mk p.asIdeal u) + j (Ideal.Quotient.mk p.asIdeal v) * Ideal.Quotient.mk I t₀ := by
      rw [hj_mk M, hj_mk u, hj_mk v]
      have h1 := congrArg (Ideal.Quotient.mk I) huv
      simpa only [map_mul, map_add] using h1
    calc j mInv * j (Ideal.Quotient.mk p.asIdeal u) +
          j mInv * j (Ideal.Quotient.mk p.asIdeal v) * Ideal.Quotient.mk I t₀
        = j mInv * (j (Ideal.Quotient.mk p.asIdeal u) +
            j (Ideal.Quotient.mk p.asIdeal v) * Ideal.Quotient.mk I t₀) := by ring
      _ = j mInv * (j (Ideal.Quotient.mk p.asIdeal M) * Ideal.Quotient.mk I z) := by rw [huvQ]
      _ = (j mInv * j (Ideal.Quotient.mk p.asIdeal M)) * Ideal.Quotient.mk I z := by ring
      _ = Ideal.Quotient.mk I z := by rw [hjM, one_mul]
  let P0 : (𝓞 K ⧸ p.asIdeal)[X] := X ^ 2 - C (Ideal.Quotient.mk p.asIdeal d₀)
  have hP0_monic : P0.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hP0_deg : P0.natDegree = 2 := by dsimp only [P0]; compute_degree!
  have hP0_ker : Φ P0 = 0 := by
    simp only [Φ, P0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, ← map_pow, ht₀_sq]
    change Ideal.Quotient.mk I (ι d₀) - Ideal.Quotient.mk I (ι d₀) = 0
    exact sub_self _
  have hker : RingHom.ker Φ = Ideal.span {P0} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      let r := f %ₘ P0
      have hmod := Polynomial.modByMonic_add_div f P0
      have hr0 : Φ r = 0 := by
        have := congrArg Φ hmod
        rw [map_add, map_mul, hP0_ker, zero_mul, add_zero] at this
        exact this.trans hf
      have hr_deg : r.degree < P0.degree := Polynomial.degree_modByMonic_lt f hP0_monic
      have hr_nat : r.natDegree < 2 := by
        by_cases hr_z : r = 0
        · simp [hr_z]
        · have h1 := Polynomial.natDegree_lt_natDegree hr_z hr_deg
          rwa [hP0_deg] at h1
      have hr_lin : r = C (r.coeff 0) + C (r.coeff 1) * X := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, if_neg (show 0 ≠ k + 2 by omega), if_neg (show 1 ≠ k + 2 by omega),
            mul_zero, add_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 2)
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (r.coeff 0)
      obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (r.coeff 1)
      have huv_mem : ι u + ι v * t₀ ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        rw [hr_lin, ← hu, ← hv] at hr0
        simpa [Φ, j] using hr0
      -- Show I ≤ J' where J' = {w | ∃ k a b, a ∈ p ∧ b ∈ p ∧ ι(M^k) * w = ι a + ι b * t₀}
      let J' : Ideal (𝓞 F) :=
        { carrier := {w : 𝓞 F | ∃ (k : ℕ) (a b : 𝓞 K), a ∈ p.asIdeal ∧ b ∈ p.asIdeal ∧
            ι (M ^ k) * w = ι a + ι b * t₀}
          add_mem' := by
            rintro w₁ w₂ ⟨k₁, a₁, b₁, ha₁, hb₁, h₁⟩ ⟨k₂, a₂, b₂, ha₂, hb₂, h₂⟩
            refine ⟨k₁ + k₂, M ^ k₂ * a₁ + M ^ k₁ * a₂, M ^ k₂ * b₁ + M ^ k₁ * b₂,
              p.asIdeal.add_mem (Ideal.mul_mem_left _ _ ha₁) (Ideal.mul_mem_left _ _ ha₂),
              p.asIdeal.add_mem (Ideal.mul_mem_left _ _ hb₁) (Ideal.mul_mem_left _ _ hb₂), ?_⟩
            rw [pow_add, map_mul, mul_add]
            have t1 : ι (M ^ k₁) * ι (M ^ k₂) * w₁ = ι (M ^ k₂) * (ι (M ^ k₁) * w₁) := by ring
            have t2 : ι (M ^ k₁) * ι (M ^ k₂) * w₂ = ι (M ^ k₁) * (ι (M ^ k₂) * w₂) := by ring
            rw [t1, t2, h₁, h₂]
            simp only [map_add, map_mul]
            ring
          zero_mem' := ⟨0, 0, 0, p.asIdeal.zero_mem, p.asIdeal.zero_mem, by simp⟩
          smul_mem' := by
            rintro s w ⟨k, a, b, ha, hb, h⟩
            obtain ⟨su, sv, hs⟩ := hclear s
            refine ⟨k + 1, su * a + sv * b * d₀, su * b + sv * a,
              p.asIdeal.add_mem (Ideal.mul_mem_left _ _ ha)
                (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hb)),
              p.asIdeal.add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ ha), ?_⟩
            change ι (M ^ (k + 1)) * (s * w) = _
            have hstep : ι (M ^ (k + 1)) * (s * w) = (ι M * s) * (ι (M ^ k) * w) := by
              rw [pow_succ, map_mul]; ring
            rw [hstep, hs, h]
            have hmul : (ι su + ι sv * t₀) * (ι a + ι b * t₀) =
                ι su * ι a + ι sv * ι b * t₀ ^ 2 + (ι su * ι b + ι sv * ι a) * t₀ := by ring
            rw [hmul, ht₀_sq]
            simp only [map_add, map_mul]
            ring }
      have hI_le : I ≤ J' := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        exact ⟨0, x, 0, hx, p.asIdeal.zero_mem, by simp⟩
      obtain ⟨k, a, b, ha, hb, hab⟩ := hI_le huv_mem
      have hdiff : ι (M ^ k * u - a) + ι (M ^ k * v - b) * t₀ = 0 := by
        have h1 : ι (M ^ k) * (ι u + ι v * t₀) = ι (M ^ k * u) + ι (M ^ k * v) * t₀ := by
          simp only [map_mul]; ring
        rw [h1] at hab
        simp only [map_sub]
        linear_combination hab
      obtain ⟨hMu, hMv⟩ := huniq _ _ hdiff
      have hMu_mem : M ^ k * u ∈ p.asIdeal := by
        have : M ^ k * u = a := sub_eq_zero.mp hMu
        rwa [this]
      have hMv_mem : M ^ k * v ∈ p.asIdeal := by
        have : M ^ k * v = b := sub_eq_zero.mp hMv
        rwa [this]
      have hMk_not : M ^ k ∉ p.asIdeal := fun h ↦ hM (p.isPrime.mem_of_pow_mem k h)
      have hu_mem : u ∈ p.asIdeal := (p.isPrime.mem_or_mem hMu_mem).resolve_left hMk_not
      have hv_mem : v ∈ p.asIdeal := (p.isPrime.mem_or_mem hMv_mem).resolve_left hMk_not
      have hr_zero : r = 0 := by
        rw [hr_lin, ← hu, ← hv, Ideal.Quotient.eq_zero_iff_mem.mpr hu_mem,
          Ideal.Quotient.eq_zero_iff_mem.mpr hv_mem]
        simp
      refine ⟨f /ₘ P0, ?_⟩
      calc f = r + P0 * (f /ₘ P0) := hmod.symm
        _ = 0 + P0 * (f /ₘ P0) := by rw [hr_zero]
        _ = P0 * (f /ₘ P0) := zero_add _
    · rintro ⟨q, rfl⟩
      rw [map_mul, hP0_ker, zero_mul]
  exact (Ideal.quotientEquivAlgOfEq (𝓞 K ⧸ p.asIdeal) hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma modIdealIso_mk_C {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (p : HeightOneSpectrum (𝓞 K)) {d₀ M : 𝓞 K} {t₀ : 𝓞 F}
    (hM : M ∉ p.asIdeal) (ht₀_sq : t₀ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d₀)
    (huniq : ∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀ = 0 →
      u = 0 ∧ v = 0)
    (hclear : ∀ z : 𝓞 F, ∃ u v : 𝓞 K,
      algebraMap (𝓞 K) (𝓞 F) M * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀)
    (r : 𝓞 K) :
    letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    modIdealIso p hM ht₀_sq huniq hclear
      (Ideal.Quotient.mk _ (C (Ideal.Quotient.mk p.asIdeal r))) =
      Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) p.asIdeal)
        (algebraMap (𝓞 K) (𝓞 F) r) := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  dsimp only [modIdealIso]
  rw [RingEquiv.trans_apply]
  erw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  simp

private lemma modIdealIso_mk_X {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (p : HeightOneSpectrum (𝓞 K)) {d₀ M : 𝓞 K} {t₀ : 𝓞 F}
    (hM : M ∉ p.asIdeal) (ht₀_sq : t₀ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d₀)
    (huniq : ∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀ = 0 →
      u = 0 ∧ v = 0)
    (hclear : ∀ z : 𝓞 F, ∃ u v : 𝓞 K,
      algebraMap (𝓞 K) (𝓞 F) M * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * t₀) :
    letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    modIdealIso p hM ht₀_sq huniq hclear (Ideal.Quotient.mk _ X) =
      Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) p.asIdeal) t₀ := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  dsimp only [modIdealIso]
  rw [RingEquiv.trans_apply]
  erw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  simp

private noncomputable def quadraticQuotientConj {k : Type*} [Field k] (d : k) :
    (k[X] ⧸ Ideal.span {X ^ 2 - C d}) ≃+* (k[X] ⧸ Ideal.span {X ^ 2 - C d}) := by
  let I : Ideal k[X] := Ideal.span {X ^ 2 - C d}
  let f0 : k[X] →+* k[X] := Polynomial.eval₂RingHom Polynomial.C (-X)
  have hf0_inv : ∀ p : k[X], f0 (f0 p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      simp only [f0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
        map_neg, Polynomial.eval₂_C, Polynomial.eval₂_X, neg_neg, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hf0_mem : ∀ p ∈ I, f0 p ∈ I := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp ⊢
    obtain ⟨q, rfl⟩ := hp
    refine ⟨f0 q, ?_⟩
    rw [map_mul]
    have hgen : f0 (X ^ 2 - C d) = X ^ 2 - C d := by
      simp [f0]
    rw [hgen]
  let g : (k[X] ⧸ I) →+* (k[X] ⧸ I) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp f0)
      fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hf0_mem p hp)
  have hg_inv : ∀ q : k[X] ⧸ I, g (g q) = q := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I (f0 (f0 p)) = Ideal.Quotient.mk I p
    rw [hf0_inv p]
  exact RingEquiv.ofRingHom g g (RingHom.ext hg_inv) (RingHom.ext hg_inv)

private lemma quadraticQuotientConj_mk_C {k : Type*} [Field k] (d x : k) :
    quadraticQuotientConj d (Ideal.Quotient.mk _ (C x)) = Ideal.Quotient.mk _ (C x) := by
  simp [quadraticQuotientConj]

private lemma quadraticQuotientConj_mk_X {k : Type*} [Field k] (d : k) :
    quadraticQuotientConj d (Ideal.Quotient.mk _ X) = -(Ideal.Quotient.mk _ X) := by
  simp [quadraticQuotientConj]

private lemma quadraticQuotient_basis {k : Type*} [Field k] (d : k)
    (q : k[X] ⧸ Ideal.span {X ^ 2 - C d}) :
    ∃ x y : k, q = Ideal.Quotient.mk _ (C x) +
      Ideal.Quotient.mk _ (C y) * Ideal.Quotient.mk _ X := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  let P0 : k[X] := X ^ 2 - C d
  have hP0_monic : P0.Monic := Polynomial.monic_X_pow_sub_C d (by norm_num)
  have hP0_deg : P0.natDegree = 2 := by dsimp only [P0]; compute_degree!
  let r := f %ₘ P0
  have hmod := Polynomial.modByMonic_add_div f P0
  have hr_deg : r.degree < P0.degree := Polynomial.degree_modByMonic_lt f hP0_monic
  have hr_nat : r.natDegree < 2 := by
    by_cases hr_z : r = 0
    · simp [hr_z]
    · have h1 := Polynomial.natDegree_lt_natDegree hr_z hr_deg
      rwa [hP0_deg] at h1
  have hr_lin : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, if_neg (show 0 ≠ k + 2 by omega),
        if_neg (show 1 ≠ k + 2 by omega), mul_zero, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 2)
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  have hmk : Ideal.Quotient.mk (Ideal.span {P0}) f = Ideal.Quotient.mk (Ideal.span {P0}) r := by
    rw [← hmod, map_add, map_mul]
    have h0 : Ideal.Quotient.mk (Ideal.span {P0}) P0 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P0))
    rw [h0, zero_mul, add_zero]
  change Ideal.Quotient.mk (Ideal.span {P0}) f =
    Ideal.Quotient.mk (Ideal.span {P0}) (C (r.coeff 0)) +
      Ideal.Quotient.mk (Ideal.span {P0}) (C (r.coeff 1)) * Ideal.Quotient.mk (Ideal.span {P0}) X
  rw [hmk, hr_lin, map_add, map_mul]
  simp

private lemma card_quadraticQuotient {k : Type*} [Field k] [Fintype k] (d : k) :
    Nat.card (k[X] ⧸ Ideal.span {X ^ 2 - C d}) = Nat.card k ^ 2 := by
  let P0 : k[X] := X ^ 2 - C d
  have hP0_deg : P0.natDegree = 2 := by dsimp only [P0]; compute_degree!
  let e : k × k → k[X] ⧸ Ideal.span {P0} :=
    fun ⟨x, y⟩ ↦ Ideal.Quotient.mk _ (C x + C y * X)
  have he_bij : Function.Bijective e := by
    constructor
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      change Ideal.Quotient.mk (Ideal.span {P0}) (C x₁ + C y₁ * X) =
        Ideal.Quotient.mk (Ideal.span {P0}) (C x₂ + C y₂ * X) at h
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
      obtain ⟨q, hq⟩ := h
      have hq0 : q = 0 := by
        by_contra hq_ne
        have hdeg_rhs : (P0 * q).natDegree ≥ 2 := by
          rw [Polynomial.natDegree_mul (by intro h0; rw [h0] at hP0_deg; simp at hP0_deg) hq_ne,
            hP0_deg]
          omega
        have hdeg_lhs : (C x₁ + C y₁ * X - (C x₂ + C y₂ * X)).natDegree ≤ 1 := by
          compute_degree!
        rw [hq] at hdeg_lhs
        omega
      rw [hq0, mul_zero] at hq
      have h0 := congrArg (fun p : k[X] ↦ p.coeff 0) hq
      have h1 := congrArg (fun p : k[X] ↦ p.coeff 1) hq
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_true, ite_false, one_ne_zero, zero_ne_one,
        mul_zero, mul_one, add_zero, zero_add, Polynomial.coeff_zero, sub_eq_zero] at h0 h1
      exact Prod.ext h0 h1
    · intro q
      obtain ⟨x, y, hxy⟩ := quadraticQuotient_basis d q
      exact ⟨(x, y), by simpa [e, map_add, map_mul] using hxy.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he_bij), Nat.card_prod, sq]

private lemma finite_primes_containing {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx : x ≠ 0) :
    {p : HeightOneSpectrum (𝓞 K) | x ∈ p.asIdeal}.Finite := by
  have hne : (Ideal.span {x} : Ideal (𝓞 K)) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hx
  have hpos : 0 < Ideal.absNorm (Ideal.span {x} : Ideal (𝓞 K)) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact hne
  have hfin : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {x} : Ideal (𝓞 K))}.Finite :=
    Ideal.finite_setOfPred_absNorm_le _
  refine (hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  intro p hp
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  have hle : (Ideal.span {x} : Ideal (𝓞 K)) ≤ p.asIdeal :=
    (Ideal.span_singleton_le_iff_mem p.asIdeal).mpr hp
  exact Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le hle)

end OMA_BSD_H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  dsimp only
  intro hA hD
  let A : WeierstrassCurve.Affine K := ⟨0, 0, 0, a, b⟩
  let D : WeierstrassCurve.Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
  have hd0 : d ≠ 0 := by
    intro h; rw [h, map_zero] at ht2; exact ht (eq_zero_of_pow_eq_zero ht2)
  let ι : 𝓞 K →+* 𝓞 F := algebraMap (𝓞 K) (𝓞 F)
  have hι_inj : Function.Injective ι := by
    intro x y h
    have hF : algebraMap K F (algebraMap (𝓞 K) K x) = algebraMap K F (algebraMap (𝓞 K) K y) :=
      congrArg (algebraMap (𝓞 F) F) h
    exact IsFractionRing.injective (𝓞 K) K ((algebraMap K F).injective hF)
  -- Global denominators
  obtain ⟨c₀, d₀, M, t₀, hc₀_ne, hd₀_ne, hM_ne, hd₀_eq, ht₀_eq, ht₀_sq, huniq, hclear⟩ :=
    OMA_BSD_H1.exists_common_den_for_ringOfIntegers (K := K) (F := F) hdeg hd ht ht2
  obtain ⟨na, ma, hma, ha_div⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  obtain ⟨nb, mb, hmb, hb_div⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  obtain ⟨nd, md, hmd, hd_div⟩ := IsFractionRing.div_surjective (A := 𝓞 K) d
  have hma0 : ma ≠ 0 := nonZeroDivisors.ne_zero hma
  have hmb0 : mb ≠ 0 := nonZeroDivisors.ne_zero hmb
  have hmd0 : md ≠ 0 := nonZeroDivisors.ne_zero hmd
  let s : 𝓞 K := ma * mb * md
  have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero hma0 hmb0) hmd0
  let a_int : 𝓞 K := na * mb * md
  let b_int : 𝓞 K := ma * nb * md
  let d_int : 𝓞 K := ma * mb * nd
  have hs_a : algebraMap (𝓞 K) K a_int = algebraMap (𝓞 K) K s * a := by
    have hmaK : algebraMap (𝓞 K) K ma ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hma0
    rw [← ha_div]; simp only [a_int, s, map_mul]; field_simp [hmaK]
  have hs_b : algebraMap (𝓞 K) K b_int = algebraMap (𝓞 K) K s * b := by
    have hmbK : algebraMap (𝓞 K) K mb ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hmb0
    rw [← hb_div]; simp only [b_int, s, map_mul]; field_simp [hmbK]
  have hs_d : algebraMap (𝓞 K) K d_int = algebraMap (𝓞 K) K s * d := by
    have hmdK : algebraMap (𝓞 K) K md ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hmd0
    rw [← hd_div]; simp only [d_int, s, map_mul]; field_simp [hmdK]
  have hd_int0 : d_int ≠ 0 := by
    intro h
    rw [h, map_zero] at hs_d
    have hsK : algebraMap (𝓞 K) K s ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hs0
    exact mul_ne_zero hsK hd0 hs_d.symm
  obtain ⟨nΔ, mΔ, hmΔ, hΔ_div⟩ := IsFractionRing.div_surjective (A := 𝓞 K) A.Δ
  have hmΔ0 : mΔ ≠ 0 := nonZeroDivisors.ne_zero hmΔ
  have hnΔ0 : nΔ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hΔ_div
    exact (A.isElliptic_iff.mp hA).ne_zero hΔ_div.symm
  -- Single bad element whose prime factors form our finite exceptional set B
  let badElem : 𝓞 K := (2 : 𝓞 K) * s * d_int * c₀ * M * nΔ * mΔ
  have hbad0 : badElem ≠ 0 := by
    have h20 : (2 : 𝓞 K) ≠ 0 := OfNat.ofNat_ne_zero 2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero h20 hs0) hd_int0) hc₀_ne) hM_ne) hnΔ0) hmΔ0
  let B : Finset (HeightOneSpectrum (𝓞 K)) := (OMA_BSD_H1.finite_primes_containing hbad0).toFinset
  -- Fiber map π : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 K)
  let π : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 K) :=
    fun P ↦ ⟨P.asIdeal.comap ι, Ideal.IsPrime.comap ι, OMA_BSD_H1.comap_prime_ne_bot P⟩
  let fiber : HeightOneSpectrum (𝓞 K) → Finset (HeightOneSpectrum (𝓞 F)) :=
    fun p ↦ (OMA_BSD_H1.finite_prime_fiber (K := K) (F := F) p).toFinset
  have hmem_fiber : ∀ P p, P ∈ fiber p ↔ π P = p := by
    intro P p
    simp only [fiber, Set.Finite.mem_toFinset, Set.mem_setOf_eq, π, HeightOneSpectrum.ext_iff]
    rfl
  -- Local Euler factor shorthand
  let EA : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun p ↦ (A.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  let ED : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun p ↦ (D.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  let EAF : HeightOneSpectrum (𝓞 F) → ArithmeticFunction ℤ :=
    fun P ↦ ((A⁄F).baseChange (P.adicCompletion F)).localEulerFactor (P.adicCompletionIntegers F)
  -- Main local matching for every good prime p ∉ B
  have hgood_match : ∀ p : HeightOneSpectrum (𝓞 K), p ∉ B →
      (∏ P ∈ fiber p, EAF P) = EA p * ED p := by
    intro p hp
    have hbad_not : badElem ∉ p.asIdeal := by
      simpa [B] using hp
    have hnot_mul : ∀ {x y : 𝓞 K}, x * y ∉ p.asIdeal → x ∉ p.asIdeal ∧ y ∉ p.asIdeal :=
      fun {x y} h ↦ ⟨fun hx ↦ h (Ideal.mul_mem_right y _ hx), fun hy ↦ h (Ideal.mul_mem_left _ x hy)⟩
    have ⟨h6, hmΔ_not⟩ := hnot_mul hbad_not
    have ⟨h5, hnΔ_not⟩ := hnot_mul h6
    have ⟨h4, hM_not⟩ := hnot_mul h5
    have ⟨h3, hc₀_not⟩ := hnot_mul h4
    have ⟨h2', hd_int_not⟩ := hnot_mul h3
    have ⟨h2_not, hs_not⟩ := hnot_mul h2'
    haveI : p.asIdeal.IsMaximal := p.isMaximal
    let κ := 𝓞 K ⧸ p.asIdeal
    letI : Field κ := Ideal.Quotient.field p.asIdeal
    haveI : Finite κ := (Ideal.absNorm_ne_zero_iff p.asIdeal).mp
      (by have := NumberField.HeightOneSpectrum.one_lt_absNorm p; omega)
    letI : Fintype κ := Fintype.ofFinite κ
    have h2k : (2 : κ) ≠ 0 := by
      change Ideal.Quotient.mk p.asIdeal (2 : 𝓞 K) ≠ 0
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hs_k_ne : Ideal.Quotient.mk p.asIdeal s ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hd_int_k_ne : Ideal.Quotient.mk p.asIdeal d_int ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hc₀_k_ne : Ideal.Quotient.mk p.asIdeal c₀ ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    let a_k : κ := Ideal.Quotient.mk p.asIdeal a_int / Ideal.Quotient.mk p.asIdeal s
    let b_k : κ := Ideal.Quotient.mk p.asIdeal b_int / Ideal.Quotient.mk p.asIdeal s
    let d_k : κ := Ideal.Quotient.mk p.asIdeal d_int / Ideal.Quotient.mk p.asIdeal s
    let c₀_k : κ := Ideal.Quotient.mk p.asIdeal c₀
    let d₀_k : κ := Ideal.Quotient.mk p.asIdeal d₀
    have hd_k_ne : d_k ≠ 0 := div_ne_zero hd_int_k_ne hs_k_ne
    have hd₀_k_eq : d₀_k = c₀_k ^ 2 * d_k := by
      have h1 : algebraMap (𝓞 K) K (s * d₀) = algebraMap (𝓞 K) K (c₀ ^ 2 * d_int) := by
        simp only [map_mul, map_pow, hd₀_eq, hs_d]; ring
      have h2'' : s * d₀ = c₀ ^ 2 * d_int := IsFractionRing.injective (𝓞 K) K h1
      have h3'' := congrArg (Ideal.Quotient.mk p.asIdeal) h2''
      simp only [map_mul, map_pow] at h3''
      change Ideal.Quotient.mk p.asIdeal s * d₀_k = c₀_k ^ 2 * Ideal.Quotient.mk p.asIdeal d_int at h3''
      dsimp only [d_k]
      field_simp [hs_k_ne]
      linear_combination h3''
    have hd₀_k_ne : d₀_k ≠ 0 := by
      rw [hd₀_k_eq]; exact mul_ne_zero (pow_ne_zero 2 hc₀_k_ne) hd_k_ne
    have hval_AΔ : p.valuation K A.Δ = 1 := by
      rw [← hΔ_div, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hnΔ_not,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hmΔ_not, div_one]
    have hval_d : p.valuation K d = 1 := by
      have h1 : p.valuation K (algebraMap (𝓞 K) K d_int) =
          p.valuation K (algebraMap (𝓞 K) K s * d) := by rw [hs_d]
      rw [map_mul (p.valuation K) (algebraMap (𝓞 K) K s) d,
        HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hd_int_not,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hs_not, one_mul] at h1
      exact h1.symm
    have hval_DΔ : p.valuation K D.Δ = 1 := by
      have hDΔ : D.Δ = d ^ 6 * A.Δ := by
        simp only [D, A, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      rw [hDΔ, map_mul, map_pow, hval_d, one_pow, one_mul, hval_AΔ]
    -- Local polynomial for A at p
    have ⟨hAk_ell, hpolyA⟩ :=
      OMA_BSD_H1.completion_short_weierstrass_good_reduction p hs_not hs_a hs_b hval_AΔ hA
    -- Local polynomial for D at p
    have hs4_not : s ^ 4 ∉ p.asIdeal := fun h ↦ hs_not (p.isPrime.mem_of_pow_mem 4 h)
    have hs_Da : algebraMap (𝓞 K) K (s * d_int ^ 2 * a_int) =
        algebraMap (𝓞 K) K (s ^ 4) * (d ^ 2 * a) := by
      simp only [map_mul, map_pow, hs_d, hs_a]; ring
    have hs_Db : algebraMap (𝓞 K) K (d_int ^ 3 * b_int) =
        algebraMap (𝓞 K) K (s ^ 4) * (d ^ 3 * b) := by
      simp only [map_mul, map_pow, hs_d, hs_b]; ring
    have ⟨hDk_ell, hpolyD⟩ :=
      OMA_BSD_H1.completion_short_weierstrass_good_reduction p hs4_not hs_Da hs_Db hval_DΔ hD
    let A_k : WeierstrassCurve.Affine κ := ⟨0, 0, 0, a_k, b_k⟩
    let D_k : WeierstrassCurve.Affine κ := ⟨0, 0, 0, d_k ^ 2 * a_k, d_k ^ 3 * b_k⟩
    have hDk_eq : (⟨0, 0, 0,
        Ideal.Quotient.mk p.asIdeal (s * d_int ^ 2 * a_int) / Ideal.Quotient.mk p.asIdeal (s ^ 4),
        Ideal.Quotient.mk p.asIdeal (d_int ^ 3 * b_int) / Ideal.Quotient.mk p.asIdeal (s ^ 4)⟩ :
        WeierstrassCurve κ) = D_k := by
      apply WeierstrassCurve.ext
      · rfl
      · rfl
      · rfl
      · calc (Ideal.Quotient.mk p.asIdeal) (s * d_int ^ 2 * a_int) /
              (Ideal.Quotient.mk p.asIdeal) (s ^ 4)
            = ((Ideal.Quotient.mk p.asIdeal) s * ((Ideal.Quotient.mk p.asIdeal) d_int ^ 2 *
                (Ideal.Quotient.mk p.asIdeal) a_int)) / ((Ideal.Quotient.mk p.asIdeal) s *
                (Ideal.Quotient.mk p.asIdeal) s ^ 3) := by
              simp only [map_mul, map_pow]; ring
          _ = ((Ideal.Quotient.mk p.asIdeal) d_int ^ 2 * (Ideal.Quotient.mk p.asIdeal) a_int) /
                (Ideal.Quotient.mk p.asIdeal) s ^ 3 :=
              mul_div_mul_left _ _ hs_k_ne
          _ = D_k.a₄ := by dsimp only [D_k, d_k, a_k]; ring
      · dsimp only [D_k, d_k, b_k]
        simp only [map_mul, map_pow]
        ring
    rw [hDk_eq] at hpolyD
    -- Local polynomial for A/F at any P ∈ fiber p
    have hpolyAF : ∀ (P : HeightOneSpectrum (𝓞 F)) (hP : P ∈ fiber p),
        letI : P.asIdeal.IsMaximal := P.isMaximal
        letI : Field (𝓞 F ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
        let jP : κ →+* (𝓞 F ⧸ P.asIdeal) :=
          Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk P.asIdeal).comp ι)
            fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
              have hcomap : P.asIdeal.comap ι = p.asIdeal :=
                congrArg HeightOneSpectrum.asIdeal ((hmem_fiber P p).mp hP)
              rw [← hcomap] at hx; exact hx)
        ((A⁄F).baseChange (P.adicCompletion F)).localPolynomial (P.adicCompletionIntegers F) =
          1 - Polynomial.C ((Ideal.absNorm P.asIdeal : ℤ) + 1 -
              (Nat.card (A_k.map jP).toAffine.Point : ℤ)) * Polynomial.X +
            Polynomial.C (Ideal.absNorm P.asIdeal : ℤ) * Polynomial.X ^ 2 := by
      intro P hP
      have hcomap : P.asIdeal.comap ι = p.asIdeal :=
        congrArg HeightOneSpectrum.asIdeal ((hmem_fiber P p).mp hP)
      have hsF_not : ι s ∉ P.asIdeal := by
        intro h; exact hs_not (hcomap ▸ h)
      have hnΔF_not : ι nΔ ∉ P.asIdeal := by
        intro h; exact hnΔ_not (hcomap ▸ h)
      have hmΔF_not : ι mΔ ∉ P.asIdeal := by
        intro h; exact hmΔ_not (hcomap ▸ h)
      have hs_aF : algebraMap (𝓞 F) F (ι a_int) = algebraMap (𝓞 F) F (ι s) * algebraMap K F a := by
        change algebraMap K F (algebraMap (𝓞 K) K a_int) =
          algebraMap K F (algebraMap (𝓞 K) K s) * algebraMap K F a
        rw [← map_mul, hs_a]
      have hs_bF : algebraMap (𝓞 F) F (ι b_int) = algebraMap (𝓞 F) F (ι s) * algebraMap K F b := by
        change algebraMap K F (algebraMap (𝓞 K) K b_int) =
          algebraMap K F (algebraMap (𝓞 K) K s) * algebraMap K F b
        rw [← map_mul, hs_b]
      have hAF_eq : (A⁄F : WeierstrassCurve F) = ⟨0, 0, 0, algebraMap K F a, algebraMap K F b⟩ := by
        apply WeierstrassCurve.ext <;> simp [A, WeierstrassCurve.baseChange]
      have hval_AFΔ : P.valuation F (⟨0, 0, 0, algebraMap K F a, algebraMap K F b⟩ :
          WeierstrassCurve F).Δ = 1 := by
        have hΔF : (⟨0, 0, 0, algebraMap K F a, algebraMap K F b⟩ : WeierstrassCurve F).Δ =
            algebraMap (𝓞 F) F (ι nΔ) / algebraMap (𝓞 F) F (ι mΔ) := by
          rw [← hAF_eq]
          change (A.map (algebraMap K F)).Δ =
            algebraMap K F (algebraMap (𝓞 K) K nΔ) / algebraMap K F (algebraMap (𝓞 K) K mΔ)
          rw [WeierstrassCurve.map_Δ, ← hΔ_div, map_div₀]
        rw [hΔF, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.mpr hnΔF_not,
          HeightOneSpectrum.intValuation_eq_one_iff.mpr hmΔF_not, div_one]
      have hAF_ell : (⟨0, 0, 0, algebraMap K F a, algebraMap K F b⟩ : WeierstrassCurve F).IsElliptic := by
        rw [← hAF_eq]
        change (A.map (algebraMap K F)).IsElliptic
        rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
        exact (A.isElliptic_iff.mp hA).map _
      have ⟨_, hpolyP⟩ :=
        OMA_BSD_H1.completion_short_weierstrass_good_reduction P hsF_not hs_aF hs_bF hval_AFΔ hAF_ell
      rw [hAF_eq]
      haveI : P.asIdeal.IsMaximal := P.isMaximal
      letI : Field (𝓞 F ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      let jP : κ →+* (𝓞 F ⧸ P.asIdeal) :=
        Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk P.asIdeal).comp ι)
          fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← hcomap] at hx; exact hx)
      have hcurve_eq : (⟨0, 0, 0,
          Ideal.Quotient.mk P.asIdeal (ι a_int) / Ideal.Quotient.mk P.asIdeal (ι s),
          Ideal.Quotient.mk P.asIdeal (ι b_int) / Ideal.Quotient.mk P.asIdeal (ι s)⟩ :
          WeierstrassCurve (𝓞 F ⧸ P.asIdeal)) = A_k.map jP := by
        apply WeierstrassCurve.ext
        · simp [A_k]
        · simp [A_k]
        · simp [A_k]
        · simp only [A_k, WeierstrassCurve.map_a₄, a_k, map_div₀]; rfl
        · simp only [A_k, WeierstrassCurve.map_a₆, b_k, map_div₀]; rfl
      rw [hcurve_eq] at hpolyP
      exact hpolyP
    -- Now use modIdealIso to split into the split case and inert case!
    let I : Ideal (𝓞 F) := Ideal.map ι p.asIdeal
    let ψ := OMA_BSD_H1.modIdealIso p hM_not ht₀_sq huniq hclear
    by_cases hsq : IsSquare d₀_k
    · -- CASE 1: SPLIT CASE (d₀_k is a square in κ)
      let eProd : (𝓞 F ⧸ I) ≃+* κ × κ :=
        ψ.symm.trans (OMA_BSD_H1.quadraticQuotientIso d₀_k hd₀_k_ne h2k hsq)
      have heProd_mk : ∀ r : 𝓞 K,
          eProd (Ideal.Quotient.mk I (ι r)) =
            (Ideal.Quotient.mk p.asIdeal r, Ideal.Quotient.mk p.asIdeal r) := by
        intro r
        have h1 : ψ.symm (Ideal.Quotient.mk I (ι r)) =
            Ideal.Quotient.mk _ (C (Ideal.Quotient.mk p.asIdeal r)) := by
          apply ψ.injective
          rw [RingEquiv.apply_symm_apply]
          exact (OMA_BSD_H1.modIdealIso_mk_C p hM_not ht₀_sq huniq hclear r).symm
        change OMA_BSD_H1.quadraticQuotientIso d₀_k hd₀_k_ne h2k hsq
          (ψ.symm (Ideal.Quotient.mk I (ι r))) = _
        rw [h1, OMA_BSD_H1.quadraticQuotientIso_mk_C]
      let φ₁ : 𝓞 F →+* κ := (RingHom.fst κ κ).comp (eProd.toRingHom.comp (Ideal.Quotient.mk I))
      let φ₂ : 𝓞 F →+* κ := (RingHom.snd κ κ).comp (eProd.toRingHom.comp (Ideal.Quotient.mk I))
      have hφ₁_surj : Function.Surjective φ₁ :=
        Prod.fst_surjective.comp (eProd.surjective.comp Ideal.Quotient.mk_surjective)
      have hφ₂_surj : Function.Surjective φ₂ :=
        Prod.snd_surjective.comp (eProd.surjective.comp Ideal.Quotient.mk_surjective)
      have hI_le1 : I ≤ RingHom.ker φ₁ := by
        intro x hx
        rw [RingHom.mem_ker]
        change (eProd (Ideal.Quotient.mk I x)).1 = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]; rfl
      have hI_le2 : I ≤ RingHom.ker φ₂ := by
        intro x hx
        rw [RingHom.mem_ker]
        change (eProd (Ideal.Quotient.mk I x)).2 = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]; rfl
      have hI_ne_bot : I ≠ ⊥ := by
        intro hbot
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
        have hx' : ι x ∈ I := Ideal.mem_map_of_mem ι hx
        rw [hbot, Ideal.mem_bot] at hx'
        exact hx0 (hι_inj (by simpa using hx'))
      have hker1_max : (RingHom.ker φ₁).IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        exact (RingHom.quotientKerEquivOfSurjective hφ₁_surj).toMulEquiv.isField (Field.toIsField κ)
      have hker2_max : (RingHom.ker φ₂).IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        exact (RingHom.quotientKerEquivOfSurjective hφ₂_surj).toMulEquiv.isField (Field.toIsField κ)
      let P₁ : HeightOneSpectrum (𝓞 F) :=
        ⟨RingHom.ker φ₁, hker1_max.isPrime, fun h ↦ hI_ne_bot (le_bot_iff.mp (h ▸ hI_le1))⟩
      let P₂ : HeightOneSpectrum (𝓞 F) :=
        ⟨RingHom.ker φ₂, hker2_max.isPrime, fun h ↦ hI_ne_bot (le_bot_iff.mp (h ▸ hI_le2))⟩
      have hP₁_mem : P₁ ∈ fiber p := by
        rw [hmem_fiber, HeightOneSpectrum.ext_iff]
        change (RingHom.ker φ₁).comap ι = p.asIdeal
        exact (p.isMaximal.eq_of_le (Ideal.IsPrime.comap ι).ne_top
          (Ideal.map_le_iff_le_comap.mp hI_le1)).symm
      have hP₂_mem : P₂ ∈ fiber p := by
        rw [hmem_fiber, HeightOneSpectrum.ext_iff]
        change (RingHom.ker φ₂).comap ι = p.asIdeal
        exact (p.isMaximal.eq_of_le (Ideal.IsPrime.comap ι).ne_top
          (Ideal.map_le_iff_le_comap.mp hI_le2)).symm
      have hP₁₂_ne : P₁ ≠ P₂ := by
        intro hEq
        obtain ⟨z, hz⟩ := (eProd.surjective.comp Ideal.Quotient.mk_surjective) (1, 0)
        change eProd (Ideal.Quotient.mk I z) = (1, 0) at hz
        have hz2 : z ∈ P₂.asIdeal := by
          change (eProd (Ideal.Quotient.mk I z)).2 = 0
          rw [hz]
        have hz1 : z ∉ P₁.asIdeal := by
          intro h
          change (eProd (Ideal.Quotient.mk I z)).1 = 0 at h
          rw [hz] at h
          exact one_ne_zero h
        rw [hEq] at hz1
        exact hz1 hz2
      have hfiber_eq : fiber p = {P₁, P₂} := by
        ext P
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hP
          have hcomap : P.asIdeal.comap ι = p.asIdeal :=
            congrArg HeightOneSpectrum.asIdeal ((hmem_fiber P p).mp hP)
          have hIle : I ≤ P.asIdeal := Ideal.map_le_iff_le_comap.mpr hcomap.symm.le
          let Q_prod : Ideal (κ × κ) := Ideal.map (eProd.toRingHom.comp (Ideal.Quotient.mk I)) P.asIdeal
          have hQ_pre : ∀ z : 𝓞 F, eProd (Ideal.Quotient.mk I z) ∈ Q_prod ↔ z ∈ P.asIdeal := by
            intro z
            constructor
            · intro hz
              have hsurj_comp : Function.Surjective (eProd.toRingHom.comp (Ideal.Quotient.mk I)) :=
                eProd.surjective.comp Ideal.Quotient.mk_surjective
              rw [Ideal.mem_map_iff_of_surjective _ hsurj_comp] at hz
              obtain ⟨w, hw, hweq⟩ := hz
              have hsub : z - w ∈ I := by
                rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
                exact sub_eq_zero.mpr (eProd.injective hweq.symm)
              have := P.asIdeal.add_mem (hIle hsub) hw
              simpa using this
            · intro hz; exact Ideal.mem_map_of_mem _ hz
          have hQ_prime : Q_prod.IsPrime := by
            have hsurj_comp : Function.Surjective (eProd.toRingHom.comp (Ideal.Quotient.mk I)) :=
              eProd.surjective.comp Ideal.Quotient.mk_surjective
            refine ⟨?_, ?_⟩
            · intro htop
              have h1 : (1 : κ × κ) ∈ Q_prod := by rw [htop]; trivial
              have h1' : eProd (Ideal.Quotient.mk I 1) ∈ Q_prod := by
                rw [map_one, map_one]; exact h1
              exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr ((hQ_pre 1).mp h1'))
            · intro x y hxy
              obtain ⟨z₁, rfl⟩ := hsurj_comp x
              obtain ⟨z₂, rfl⟩ := hsurj_comp y
              rw [← map_mul] at hxy
              rcases P.isPrime.mem_or_mem ((hQ_pre _).mp hxy) with h1 | h2''
              · exact Or.inl ((hQ_pre _).mpr h1)
              · exact Or.inr ((hQ_pre _).mpr h2'')
          rcases OMA_BSD_H1.prime_ideals_of_prod_fields Q_prod hQ_prime with h1 | h2''
          · left
            apply HeightOneSpectrum.ext
            ext z
            rw [← hQ_pre z, h1]; rfl
          · right
            apply HeightOneSpectrum.ext
            ext z
            rw [← hQ_pre z, h2'']; rfl
        · rintro (rfl | rfl)
          · exact hP₁_mem
          · exact hP₂_mem
      -- Both j_{P₁} and j_{P₂} are ring isomorphisms κ ≃+* 𝓞 F ⧸ Pᵢ.asIdeal
      have hiso_EA : ∀ (P : HeightOneSpectrum (𝓞 F)) (hP : P ∈ fiber p)
          (φ : 𝓞 F →+* κ) (hφ_surj : Function.Surjective φ)
          (hφ_ker : RingHom.ker φ = P.asIdeal)
          (hφ_ι : ∀ r : 𝓞 K, φ (ι r) = Ideal.Quotient.mk p.asIdeal r),
          EAF P = EA p := by
        intro P hP φ hφ_surj hφ_ker hφ_ι
        haveI : P.asIdeal.IsMaximal := P.isMaximal
        letI : Field (𝓞 F ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
        have hcomap : P.asIdeal.comap ι = p.asIdeal :=
          congrArg HeightOneSpectrum.asIdeal ((hmem_fiber P p).mp hP)
        let eP : (𝓞 F ⧸ P.asIdeal) ≃+* κ :=
          (Ideal.quotientEquivAlgOfEq ℤ hφ_ker.symm).toRingEquiv.trans
            (RingHom.quotientKerEquivOfSurjective hφ_surj)
        have heP_mk : ∀ z : 𝓞 F, eP (Ideal.Quotient.mk P.asIdeal z) = φ z := fun _ ↦ by
          simp [eP]
        let jP : κ →+* (𝓞 F ⧸ P.asIdeal) :=
          Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk P.asIdeal).comp ι)
            fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← hcomap] at hx; exact hx)
        have hjP_eq : jP = eP.symm.toRingHom := by
          refine RingHom.ext fun q ↦ ?_
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          apply eP.injective
          change eP (Ideal.Quotient.mk P.asIdeal (ι r)) = eP (eP.symm (Ideal.Quotient.mk p.asIdeal r))
          rw [RingEquiv.apply_symm_apply, heP_mk, hφ_ι]
        have hnormP : Ideal.absNorm P.asIdeal = Ideal.absNorm p.asIdeal := by
          rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
            Submodule.cardQuot_apply]
          exact Nat.card_congr eP.toEquiv
        have hcardP : Nat.card (A_k.map jP).Point = Nat.card A_k.Point := by
          rw [hjP_eq]
          exact OMA_BSD_H1.card_point_map_ringEquiv eP.symm A_k
        have hpolyP := hpolyAF P hP
        dsimp only at hpolyP
        change ((A⁄F).baseChange (P.adicCompletion F)).localPolynomial (P.adicCompletionIntegers F) = _
          at hpolyP
        rw [hnormP, hcardP] at hpolyP
        unfold EAF EA WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
        rw [OMA_BSD_H1.card_residueField_eq_absNorm P, OMA_BSD_H1.card_residueField_eq_absNorm p,
          hnormP, hpolyP, hpolyA]
      have hEAF1 : EAF P₁ = EA p :=
        hiso_EA P₁ hP₁_mem φ₁ hφ₁_surj rfl (fun r ↦ by
          change (eProd (Ideal.Quotient.mk I (ι r))).1 = _
          rw [heProd_mk r])
      have hEAF2 : EAF P₂ = EA p :=
        hiso_EA P₂ hP₂_mem φ₂ hφ₂_surj rfl (fun r ↦ by
          change (eProd (Ideal.Quotient.mk I (ι r))).2 = _
          rw [heProd_mk r])
      -- Also ED p = EA p because d_k is a square in κ!
      have hsq_dk : IsSquare d_k := by
        obtain ⟨r, hr⟩ := hsq
        refine ⟨r / c₀_k, ?_⟩
        rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hc₀_k_ne)]
        calc
          d_k * c₀_k ^ 2 = c₀_k ^ 2 * d_k := mul_comm _ _
          _ = d₀_k := hd₀_k_eq.symm
          _ = r * r := hr
          _ = r ^ 2 := (sq r).symm
      obtain ⟨u, hu⟩ := hsq_dk
      have hu2 : u ^ 2 = d_k := by rw [sq, ← hu]
      have hu0 : u ≠ 0 := by intro h; simp [h] at hu2; exact hd_k_ne hu2.symm
      let Cu : WeierstrassCurve.VariableChange κ := ⟨(Units.mk0 u hu0)⁻¹, 0, 0, 0⟩
      have hCu_eq : Cu • (A_k : WeierstrassCurve κ) = (D_k : WeierstrassCurve κ) := by
        apply WeierstrassCurve.ext
        · simp [Cu, A_k, D_k, WeierstrassCurve.variableChange_def]
        · simp [Cu, A_k, D_k, WeierstrassCurve.variableChange_def]
        · simp [Cu, A_k, D_k, WeierstrassCurve.variableChange_def]
        · simp only [Cu, A_k, D_k, WeierstrassCurve.variableChange_def, inv_inv, Units.val_mk0,
            mul_zero, zero_mul, add_zero, sub_zero, zero_pow, ← hu2]; ring
        · simp only [Cu, A_k, D_k, WeierstrassCurve.variableChange_def, inv_inv, Units.val_mk0,
            mul_zero, zero_mul, add_zero, sub_zero, zero_pow, ← hu2]; ring
      have hcard_AD : Nat.card D_k.Point = Nat.card A_k.Point := by
        haveI : A_k.IsElliptic := hAk_ell
        have hvc := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.card_affinePoint_variableChange
          A_k Cu
        rw [hCu_eq] at hvc
        exact hvc
      have hED_eq_EA : ED p = EA p := by
        unfold ED EA WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
        rw [hpolyD, hpolyA, hcard_AD]
      rw [hfiber_eq, Finset.prod_pair hP₁₂_ne, hEAF1, hEAF2, hED_eq_EA]
    · -- CASE 2: INERT CASE (d₀_k is not a square in κ)
      have hirr : Irreducible (X ^ 2 - C d₀_k : κ[X]) := OMA_BSD_H1.irreducible_X_sq_sub_C hsq
      have hspan_max : (Ideal.span {X ^ 2 - C d₀_k} : Ideal κ[X]).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      haveI : (Ideal.span {X ^ 2 - C d₀_k} : Ideal κ[X]).IsMaximal := hspan_max
      letI : Field (κ[X] ⧸ Ideal.span {X ^ 2 - C d₀_k}) := Ideal.Quotient.field _
      have hI_max : I.IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        exact ψ.symm.toMulEquiv.isField (Field.toIsField (κ[X] ⧸ Ideal.span {X ^ 2 - C d₀_k}))
      have hI_ne_bot : I ≠ ⊥ := by
        intro hbot
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
        have hx' : ι x ∈ I := Ideal.mem_map_of_mem ι hx
        rw [hbot, Ideal.mem_bot] at hx'
        exact hx0 (hι_inj (by simpa using hx'))
      let P₀ : HeightOneSpectrum (𝓞 F) := ⟨I, hI_max.isPrime, hI_ne_bot⟩
      have hP₀_mem : P₀ ∈ fiber p := by
        rw [hmem_fiber, HeightOneSpectrum.ext_iff]
        change I.comap ι = p.asIdeal
        exact (p.isMaximal.eq_of_le (Ideal.IsPrime.comap ι).ne_top
          (Ideal.map_le_iff_le_comap.mp le_rfl)).symm
      have hfiber_eq : fiber p = {P₀} := by
        ext P
        simp only [Finset.mem_singleton]
        constructor
        · intro hP
          have hcomap : P.asIdeal.comap ι = p.asIdeal :=
            congrArg HeightOneSpectrum.asIdeal ((hmem_fiber P p).mp hP)
          have hIle : I ≤ P.asIdeal := Ideal.map_le_iff_le_comap.mpr hcomap.symm.le
          exact HeightOneSpectrum.ext (hI_max.eq_of_le P.isPrime.ne_top hIle).symm
        · rintro rfl; exact hP₀_mem
      haveI : P₀.asIdeal.IsMaximal := hI_max
      let κP := 𝓞 F ⧸ P₀.asIdeal
      letI : Field κP := Ideal.Quotient.field P₀.asIdeal
      haveI : Finite κP := (Ideal.absNorm_ne_zero_iff P₀.asIdeal).mp
        (by have := NumberField.HeightOneSpectrum.one_lt_absNorm P₀; omega)
      letI : Fintype κP := Fintype.ofFinite κP
      let jP : κ →+* κP :=
        Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk P₀.asIdeal).comp ι)
          fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ι hx)
      -- Transport quadratic quotient structure along ψ to κP
      let σ : κP ≃+* κP := ψ.symm.trans ((OMA_BSD_H1.quadraticQuotientConj d₀_k).trans ψ)
      let α₀ : κP := ψ (Ideal.Quotient.mk _ X)
      let α : κP := jP c₀_k⁻¹ * α₀
      have hψ_C : ∀ x : κ, ψ (Ideal.Quotient.mk _ (C x)) = jP x := by
        intro x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact OMA_BSD_H1.modIdealIso_mk_C p hM_not ht₀_sq huniq hclear r
      have hα₀_sq : α₀ ^ 2 = jP d₀_k := by
        dsimp only [α₀]
        rw [← map_pow, ← hψ_C]
        congr 1
        rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hα_sq : α ^ 2 = jP d_k := by
        dsimp only [α]
        rw [mul_pow, hα₀_sq, ← map_pow, ← map_mul, hd₀_k_eq]
        congr 1
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc₀_k_ne), one_mul]
      have hσ_j : ∀ x : κ, σ (jP x) = jP x := by
        intro x
        dsimp only [σ]
        rw [← hψ_C x]
        change ψ (OMA_BSD_H1.quadraticQuotientConj d₀_k (ψ.symm (ψ (Ideal.Quotient.mk _ (C x))))) = _
        rw [RingEquiv.symm_apply_apply, OMA_BSD_H1.quadraticQuotientConj_mk_C]
      have hσ_α₀ : σ α₀ = -α₀ := by
        dsimp only [σ, α₀]
        change ψ (OMA_BSD_H1.quadraticQuotientConj d₀_k (ψ.symm (ψ (Ideal.Quotient.mk _ X)))) = _
        rw [RingEquiv.symm_apply_apply, OMA_BSD_H1.quadraticQuotientConj_mk_X, map_neg]
      have hσ_α : σ α = -α := by
        dsimp only [α]
        rw [map_mul, hσ_j, hσ_α₀, mul_neg]
      have hbasis_P : ∀ z : κP, ∃ x y : κ, z = jP x + jP y * α := by
        intro z
        obtain ⟨x, y, hxy⟩ := OMA_BSD_H1.quadraticQuotient_basis d₀_k (ψ.symm z)
        refine ⟨x, y * c₀_k, ?_⟩
        have hz := congrArg ψ hxy
        rw [RingEquiv.apply_symm_apply, map_add, map_mul, hψ_C, hψ_C] at hz
        rw [hz]
        dsimp only [α, α₀]
        rw [map_mul, mul_assoc, ← mul_assoc (jP c₀_k), ← map_mul, mul_inv_cancel₀ hc₀_k_ne,
          map_one, one_mul]
      have hnsq_dk : ¬ IsSquare d_k := by
        rintro ⟨r, hr⟩
        apply hsq
        refine ⟨c₀_k * r, ?_⟩
        rw [hd₀_k_eq, hr]; ring
      haveI : A_k.IsElliptic := hAk_ell
      have hsum_AD := OMA_BSD_H1.card_A_add_card_D h2k hd_k_ne hnsq_dk (a := a_k) (b := b_k)
      have hmul_AL := OMA_BSD_H1.card_AL_eq_card_A_mul_card_D jP a_k b_k d_k α σ h2k hd_k_ne
        hnsq_dk hα_sq hσ_j hσ_α hbasis_P
      have hcard_P : Ideal.absNorm P₀.asIdeal = Ideal.absNorm p.asIdeal ^ 2 := by
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
          Submodule.cardQuot_apply]
        change Nat.card κP = Nat.card κ ^ 2
        rw [← Nat.card_congr ψ.toEquiv]
        exact OMA_BSD_H1.card_quadraticQuotient d₀_k
      have hnorm_eq_card : Ideal.absNorm p.asIdeal = Nat.card κ := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      have hpolyP := hpolyAF P₀ hP₀_mem
      dsimp only at hpolyP
      change ((A⁄F).baseChange (P₀.adicCompletion F)).localPolynomial (P₀.adicCompletionIntegers F) = _
        at hpolyP
      rw [hfiber_eq, Finset.prod_singleton]
      unfold EAF EA ED WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
      rw [OMA_BSD_H1.card_residueField_eq_absNorm P₀, OMA_BSD_H1.card_residueField_eq_absNorm p,
        hpolyP, hpolyA, hpolyD, hcard_P]
      have hq_gt1 : 1 < Ideal.absNorm p.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm p
      refine OMA_BSD_H1.localEulerFactor_inert_eq hq_gt1 _ _ _ ?_ ?_
      · have h1 : (Nat.card A_k.Point : ℤ) + (Nat.card D_k.Point : ℤ) =
            2 * (Ideal.absNorm p.asIdeal : ℤ) + 2 := by
          rw [hnorm_eq_card]; exact_mod_cast hsum_AD
        linarith
      · have h1 : (Nat.card A_k.Point : ℤ) + (Nat.card D_k.Point : ℤ) =
            2 * (Ideal.absNorm p.asIdeal : ℤ) + 2 := by
          rw [hnorm_eq_card]; exact_mod_cast hsum_AD
        have h2'' : (Nat.card (A_k.map jP).Point : ℤ) =
            (Nat.card A_k.Point : ℤ) * (Nat.card D_k.Point : ℤ) := by
          exact_mod_cast hmul_AL
        rw [h2'']
        push_cast
        have hD_expr : (Nat.card D_k.Point : ℤ) =
            2 * (Ideal.absNorm p.asIdeal : ℤ) + 2 - (Nat.card A_k.Point : ℤ) := by linarith
        rw [hD_expr]
        ring
  -- Assemble the Euler products and finite corrections U, V!
  let U : ArithmeticFunction ℤ :=
    ∏ p ∈ B, ∏ P ∈ fiber p,
      OMA_BSD_H1.localEulerInv (R := P.adicCompletionIntegers F)
        ((A⁄F).baseChange (P.adicCompletion F))
  let V : ArithmeticFunction ℤ :=
    ∏ p ∈ B,
      (OMA_BSD_H1.localEulerInv (R := p.adicCompletionIntegers K)
          (A.baseChange (p.adicCompletion K)) *
        OMA_BSD_H1.localEulerInv (R := p.adicCompletionIntegers K)
          (D.baseChange (p.adicCompletion K)))
  have hU_fin : OMA_BSD_H1.HasFinSupportAndNonzeroAtOne U := by
    refine OMA_BSD_H1.hasFinSupportAndNonzeroAtOne_finset_prod B _ fun p _ ↦ ?_
    refine OMA_BSD_H1.hasFinSupportAndNonzeroAtOne_finset_prod (fiber p) _ fun P _ ↦ ?_
    have hfinP : Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers F)) := by
      haveI : Finite (𝓞 F ⧸ P.asIdeal) := (Ideal.absNorm_ne_zero_iff P.asIdeal).mp
        (by have := NumberField.HeightOneSpectrum.one_lt_absNorm P; omega)
      exact Finite.of_equiv _ (OMA_BSD_H1.residueFieldEquiv P).toEquiv
    exact OMA_BSD_H1.localEulerInv_hasFinSupport _ hfinP (OMA_BSD_H1.one_lt_card_residueField P)
  have hV_fin : OMA_BSD_H1.HasFinSupportAndNonzeroAtOne V := by
    refine OMA_BSD_H1.hasFinSupportAndNonzeroAtOne_finset_prod B _ fun p _ ↦ ?_
    have hfinp : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
      haveI : Finite (𝓞 K ⧸ p.asIdeal) := (Ideal.absNorm_ne_zero_iff p.asIdeal).mp
        (by have := NumberField.HeightOneSpectrum.one_lt_absNorm p; omega)
      exact Finite.of_equiv _ (OMA_BSD_H1.residueFieldEquiv p).toEquiv
    exact OMA_BSD_H1.hasFinSupportAndNonzeroAtOne_mul
      (OMA_BSD_H1.localEulerInv_hasFinSupport _ hfinp (OMA_BSD_H1.one_lt_card_residueField p))
      (OMA_BSD_H1.localEulerInv_hasFinSupport _ hfinp (OMA_BSD_H1.one_lt_card_residueField p))
  obtain ⟨S, hS_supp, hS_ne⟩ := hU_fin
  obtain ⟨T, hT_supp, hT_ne⟩ := hV_fin
  refine ⟨U, V, S, T, hS_supp, hT_supp, hS_ne, hT_ne, ?_⟩
  -- Prove U * (A⁄F).LFunction = V * (A.LFunction * D.LFunction)
  haveI : Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) :=
    OMA_BSD_H1.northcott_card_residueField K
  have hEA_tends : ∀ n, ∀ᶠ p in Filter.cofinite, EA p n = (1 : ArithmeticFunction ℤ) n :=
    OMA_BSD_H1.tendsTo_one_of_northcott _ _ (fun p ↦ OMA_BSD_H1.localEulerFactor_const_one _)
  have hED_tends : ∀ n, ∀ᶠ p in Filter.cofinite, ED p n = (1 : ArithmeticFunction ℤ) n :=
    OMA_BSD_H1.tendsTo_one_of_northcott _ _ (fun p ↦ OMA_BSD_H1.localEulerFactor_const_one _)
  have hEAF_fiber_tends : ∀ n, ∀ᶠ p in Filter.cofinite,
      ∀ P ∈ fiber p, EAF P n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have hN : Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm p.asIdeal) := by
      refine ⟨fun B' ↦ ?_⟩
      have hfin := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B'
      exact (hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn)
    refine (Filter.tendsto_atTop.mp ((northcott_iff_tendsto _).mp hN) (n + 1)).mono fun p hp P hP ↦ ?_
    have hle : Ideal.absNorm p.asIdeal ≤ Ideal.absNorm P.asIdeal := by
      have hcomap : P.asIdeal.comap ι = p.asIdeal :=
        congrArg HeightOneSpectrum.asIdeal ((hmem_fiber P p).mp hP)
      rw [← hcomap]
      exact OMA_BSD_H1.absNorm_comap_le P
    have hqP : n + 1 ≤ Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)) := by
      rw [OMA_BSD_H1.card_residueField_eq_absNorm P]; omega
    rcases n with rfl | rfl | n
    · simp
    · unfold EAF WeierstrassCurve.localEulerFactor
      simp [OMA_BSD_H1.localEulerFactor_const_one]
    · have hqi : 1 < Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)) := by omega
      unfold EAF WeierstrassCurve.localEulerFactor
      rw [ArithmeticFunction.ofPowerSeries_apply hqi, Function.extend_apply', Pi.zero_apply,
        ArithmeticFunction.one_apply_ne (by omega)]
      rintro ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h; simp [h] at hk
      have hpow : Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)) ≤
          Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)) ^ k :=
        Nat.le_self_pow hk0 _
      omega
  have hFAF_tends : ∀ n, ∀ᶠ p in Filter.cofinite,
      (∏ P ∈ fiber p, EAF P) n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have hall : ∀ᶠ p in Filter.cofinite, ∀ k ∈ Finset.Iic n,
        ∀ P ∈ fiber p, EAF P k = (1 : ArithmeticFunction ℤ) k :=
      (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦ hEAF_fiber_tends k
    refine hall.mono fun p hp ↦ ?_
    exact OMA_BSD_H1.finset_prod_eq_one_le (fiber p) EAF n
      (fun P hP k hk ↦ hp k (Finset.mem_Iic.mpr hk) P hP) n le_rfl
  have hEAD_tends : ∀ n, ∀ᶠ p in Filter.cofinite,
      (EA p * ED p) n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have h1 := (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦ hEA_tends k
    have h2 := (Finset.eventually_all (Finset.Iic n)).mpr fun k _ ↦ hED_tends k
    refine (h1.and h2).mono fun p ⟨hp1, hp2⟩ ↦ ?_
    rw [ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction ℤ),
      ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : q.1 ≤ n := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hq)
    have hq2 : q.2 ≤ n := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hq)
    rw [hp1 q.1 (Finset.mem_Iic.mpr hq1), hp2 q.2 (Finset.mem_Iic.mpr hq2)]
  have hU_cancel : U * (∏ p ∈ B, ∏ P ∈ fiber p, EAF P) = 1 := by
    dsimp only [U]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun P _ ↦ ?_
    exact OMA_BSD_H1.localEulerInv_mul_localEulerFactor _
  have hV_cancel : V * (∏ p ∈ B, EA p * ED p) = 1 := by
    dsimp only [V]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    calc (OMA_BSD_H1.localEulerInv (R := p.adicCompletionIntegers K) (A.baseChange (p.adicCompletion K)) *
          OMA_BSD_H1.localEulerInv (R := p.adicCompletionIntegers K) (D.baseChange (p.adicCompletion K))) *
          (EA p * ED p)
        = (OMA_BSD_H1.localEulerInv (R := p.adicCompletionIntegers K) (A.baseChange (p.adicCompletion K)) * EA p) *
          (OMA_BSD_H1.localEulerInv (R := p.adicCompletionIntegers K) (D.baseChange (p.adicCompletion K)) * ED p) := by
          ring
      _ = 1 * 1 := by
          rw [OMA_BSD_H1.localEulerInv_mul_localEulerFactor _,
            OMA_BSD_H1.localEulerInv_mul_localEulerFactor _]
      _ = 1 := one_mul 1
  have htail_eq :
      (fun p ↦ if p ∈ B then (1 : ArithmeticFunction ℤ) else ∏ P ∈ fiber p, EAF P) =
      (fun p ↦ if p ∈ B then (1 : ArithmeticFunction ℤ) else EA p * ED p) := by
    funext p
    by_cases hp : p ∈ B
    · simp [hp]
    · simp only [hp, ite_false]
      exact hgood_match p hp
  have hLHS : U * (A⁄F).LFunction =
      ArithmeticFunction.eulerProduct (fun p ↦ if p ∈ B then 1 else ∏ P ∈ fiber p, EAF P) := by
    change U * ArithmeticFunction.eulerProduct EAF = _
    rw [OMA_BSD_H1.eulerProduct_fiberwise π fiber hmem_fiber EAF hEAF_fiber_tends,
      OMA_BSD_H1.eulerProduct_split_finset _ hFAF_tends B, ← mul_assoc, hU_cancel, one_mul]
  have hRHS : V * (A.LFunction * D.LFunction) =
      ArithmeticFunction.eulerProduct (fun p ↦ if p ∈ B then 1 else EA p * ED p) := by
    change V * (ArithmeticFunction.eulerProduct EA * ArithmeticFunction.eulerProduct ED) = _
    rw [OMA_BSD_H1.eulerProduct_mul EA ED hEA_tends hED_tends,
      OMA_BSD_H1.eulerProduct_split_finset _ hEAD_tends B, ← mul_assoc, hV_cancel, one_mul]
  rw [hLHS, hRHS, htail_eq]


