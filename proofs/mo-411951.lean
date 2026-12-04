import OMAStatements.S_mo_411951
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-411951`: Height-2 principal ideal in a rank-2 valuation ring does not descend

Let `Γ = ℤ ×ₗ ℤ` (lexicographically ordered) and let `A` be the valuation subring
`{x ∈ ℚ⟦Γ⟧ | 0 ≤ x.orderTop}` of the Hahn series field `K = ℚ⟦Γ⟧`. As a `ValuationSubring`, `A`
is an integrally closed domain. Let `u = single (0, 1) 1 ∈ A`, `A₀ = ℤ[u]`, and `I₀ = (u) ⊆ A₀`.

In `A`, the ideal `P₁ = {x ∈ A | ∀ g, x.orderTop = g → 0 < (ofLex g).1}` is a nonzero prime ideal
(containing `v = single (1, 0) 1`) satisfying `P₁ ⊆ (u)` and `u ∉ P₁`. Consequently every minimal
prime `P` over `I₀ A = (u)` sits above the strictly ascending chain `⊥ < P₁ < P`, giving
`2 ≤ (I₀ A).height`. However, any finitely generated `ℤ`-subalgebra `S` with `A₀ ≤ S ≤ A` is
Noetherian (`Subalgebra.isNoetherianRing_of_fg`), and `I₀ S = (u)` is a proper principal ideal in
`S`, so Krull's principal ideal theorem (`Ideal.height_span_singleton_le_one`) forces
`(I₀ S).height ≤ 1 < 2`.
-/

namespace OMA.S_mo_411951.ProofAux

private abbrev Γ : Type := ℤ ×ₗ ℤ
private abbrev K : Type := HahnSeries Γ ℚ

private noncomputable def valSubring : ValuationSubring K where
  carrier := {x : K | ((0 : Γ) : WithTop Γ) ≤ x.orderTop}
  zero_mem' := by
    show ((0 : Γ) : WithTop Γ) ≤ (0 : K).orderTop
    rw [HahnSeries.orderTop_zero]
    exact le_top
  one_mem' := by
    show ((0 : Γ) : WithTop Γ) ≤ (1 : K).orderTop
    rw [HahnSeries.orderTop_one]
    exact le_rfl
  add_mem' {x y} hx hy := by
    show ((0 : Γ) : WithTop Γ) ≤ (x + y).orderTop
    exact le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_add
  neg_mem' {x} hx := by
    show ((0 : Γ) : WithTop Γ) ≤ (-x).orderTop
    rwa [HahnSeries.orderTop_neg]
  mul_mem' {x y} hx hy := by
    show ((0 : Γ) : WithTop Γ) ≤ (x * y).orderTop
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul, HahnSeries.orderTop_zero]
      exact le_top
    by_cases hy0 : y = 0
    · rw [hy0, mul_zero, HahnSeries.orderTop_zero]
      exact le_top
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hx0,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hy0, ← WithTop.coe_add]
    change ((0 : Γ) : WithTop Γ) ≤ x.orderTop at hx
    change ((0 : Γ) : WithTop Γ) ≤ y.orderTop at hy
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0] at hx
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0] at hy
    exact WithTop.coe_le_coe.mpr (add_nonneg (WithTop.coe_le_coe.mp hx) (WithTop.coe_le_coe.mp hy))
  mem_or_inv_mem' x := by
    by_cases hx0 : x = 0
    · left
      show ((0 : Γ) : WithTop Γ) ≤ x.orderTop
      rw [hx0, HahnSeries.orderTop_zero]
      exact le_top
    have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hmul : (x * x⁻¹).orderTop = (1 : K).orderTop := by rw [mul_inv_cancel₀ hx0]
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hx0,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hinv0, ← WithTop.coe_add] at hmul
    have hsum : x.order + x⁻¹.order = 0 := WithTop.coe_eq_zero.mp hmul
    rcases le_total (0 : Γ) x.order with hge | hle
    · left
      show ((0 : Γ) : WithTop Γ) ≤ x.orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0]
      exact WithTop.coe_le_coe.mpr hge
    · right
      show ((0 : Γ) : WithTop Γ) ≤ x⁻¹.orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hinv0]
      apply WithTop.coe_le_coe.mpr
      have heq : x⁻¹.order = -x.order := eq_neg_of_add_eq_zero_right hsum
      rw [heq]
      exact neg_nonneg.mpr hle

private abbrev A : Type := valSubring

private def gU : Γ := toLex ((0 : ℤ), (1 : ℤ))
private def gV : Γ := toLex ((1 : ℤ), (0 : ℤ))

private noncomputable def uK : K := HahnSeries.single gU (1 : ℚ)
private noncomputable def vK : K := HahnSeries.single gV (1 : ℚ)

private noncomputable def u : A :=
  ⟨uK, by
    show ((0 : Γ) : WithTop Γ) ≤ uK.orderTop
    rw [uK, HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.mpr (Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, by decide⟩))⟩

private noncomputable def v : A :=
  ⟨vK, by
    show ((0 : Γ) : WithTop Γ) ≤ vK.orderTop
    rw [vK, HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.mpr (Prod.Lex.le_iff.mpr (Or.inl (by decide)))⟩

private noncomputable def P1 : Ideal A where
  carrier := {x : A | ∀ g : Γ, x.1.orderTop = (g : WithTop Γ) → (0 : ℤ) < (ofLex g).1}
  zero_mem' := by
    intro g hg
    change (0 : K).orderTop = (g : WithTop Γ) at hg
    rw [HahnSeries.orderTop_zero] at hg
    exact absurd hg.symm WithTop.coe_ne_top
  add_mem' {x y} hx hy := by
    intro g hxy
    have hmin : min x.1.orderTop y.1.orderTop ≤ (g : WithTop Γ) :=
      hxy ▸ HahnSeries.min_orderTop_le_orderTop_add
    rcases min_le_iff.mp hmin with hxle | hyle
    · have hxne : x.1 ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.orderTop_zero] at hxle
        exact WithTop.coe_ne_top (WithTop.top_le_iff.mp hxle)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hxne] at hxle
      have hpos : (0 : ℤ) < (ofLex x.1.order).1 :=
        hx x.1.order (HahnSeries.order_eq_orderTop_of_ne_zero hxne).symm
      exact lt_of_lt_of_le hpos (Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp hxle))
    · have hyne : y.1 ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.orderTop_zero] at hyle
        exact WithTop.coe_ne_top (WithTop.top_le_iff.mp hyle)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hyne] at hyle
      have hpos : (0 : ℤ) < (ofLex y.1.order).1 :=
        hy y.1.order (HahnSeries.order_eq_orderTop_of_ne_zero hyne).symm
      exact lt_of_lt_of_le hpos (Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp hyle))
  smul_mem' r {x} hx := by
    intro g hrx
    change (r.1 * x.1).orderTop = (g : WithTop Γ) at hrx
    have hrne : r.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, HahnSeries.orderTop_zero] at hrx
      exact WithTop.coe_ne_top hrx.symm
    have hxne : x.1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, HahnSeries.orderTop_zero] at hrx
      exact WithTop.coe_ne_top hrx.symm
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hrne,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hxne, ← WithTop.coe_add] at hrx
    have hsum : r.1.order + x.1.order = g := WithTop.coe_eq_coe.mp hrx
    have hr0 : (0 : Γ) ≤ r.1.order := by
      have hrp := r.2
      change ((0 : Γ) : WithTop Γ) ≤ r.1.orderTop at hrp
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hrne] at hrp
      exact WithTop.coe_le_coe.mp hrp
    have hr_fst : (0 : ℤ) ≤ (ofLex r.1.order).1 := Prod.Lex.monotone_fst _ _ hr0
    have hx_fst : (0 : ℤ) < (ofLex x.1.order).1 :=
      hx x.1.order (HahnSeries.order_eq_orderTop_of_ne_zero hxne).symm
    rw [← hsum, ofLex_add, Prod.fst_add]
    linarith

private lemma mem_P1_iff (x : A) :
    x ∈ P1 ↔ ∀ g : Γ, x.1.orderTop = (g : WithTop Γ) → (0 : ℤ) < (ofLex g).1 :=
  Iff.rfl

private lemma P1_isPrime : P1.IsPrime where
  ne_top' := by
    intro htop
    have h1 : (1 : A) ∈ P1 := htop ▸ Submodule.mem_top
    have hpos : (0 : ℤ) < (ofLex (0 : Γ)).1 := h1 0 HahnSeries.orderTop_one
    exact absurd hpos (by decide)
  mem_or_mem' {x y} hxy := by
    by_contra h
    push Not at h
    rcases h with ⟨hx, hy⟩
    rw [mem_P1_iff] at hx hy
    push Not at hx hy
    obtain ⟨gx, hgx, hgx_le⟩ := hx
    obtain ⟨gy, hgy, hgy_le⟩ := hy
    have hgx_ge : (0 : ℤ) ≤ (ofLex gx).1 := by
      have h2 := x.2
      change ((0 : Γ) : WithTop Γ) ≤ x.1.orderTop at h2
      rw [hgx] at h2
      exact Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp h2)
    have hgy_ge : (0 : ℤ) ≤ (ofLex gy).1 := by
      have h2 := y.2
      change ((0 : Γ) : WithTop Γ) ≤ y.1.orderTop at h2
      rw [hgy] at h2
      exact Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp h2)
    have hprod : (x.1 * y.1).orderTop = ((gx + gy : Γ) : WithTop Γ) := by
      rw [HahnSeries.orderTop_mul, hgx, hgy, WithTop.coe_add]
    have hpos : (0 : ℤ) < (ofLex (gx + gy)).1 := hxy (gx + gy) hprod
    rw [ofLex_add, Prod.fst_add] at hpos
    linarith

private lemma P1_le_span_u : P1 ≤ Ideal.span ({u} : Set A) := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]
    exact Submodule.zero_mem _
  have hxne : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hpos : (0 : ℤ) < (ofLex x.1.order).1 :=
    hx x.1.order (HahnSeries.order_eq_orderTop_of_ne_zero hxne).symm
  have hy_ord : (x.1 * uK⁻¹).orderTop = ((x.1.order + -gU : Γ) : WithTop Γ) := by
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hxne,
      uK, HahnSeries.inv_single, inv_one, HahnSeries.orderTop_single one_ne_zero,
      ← WithTop.coe_add]
  have hy_mem : x.1 * uK⁻¹ ∈ valSubring := by
    show ((0 : Γ) : WithTop Γ) ≤ (x.1 * uK⁻¹).orderTop
    rw [hy_ord]
    apply WithTop.coe_le_coe.mpr
    apply Prod.Lex.le_iff.mpr
    left
    change (0 : ℤ) < (ofLex (x.1.order + -gU)).1
    rw [ofLex_add, Prod.fst_add]
    change (0 : ℤ) < (ofLex x.1.order).1 + -(0 : ℤ)
    omega
  let y : A := ⟨x.1 * uK⁻¹, hy_mem⟩
  have hyu : y * u = x := by
    apply Subtype.ext
    change x.1 * uK⁻¹ * uK = x.1
    rw [mul_assoc, inv_mul_cancel₀ (HahnSeries.single_ne_zero one_ne_zero), mul_one]
  rw [← hyu]
  exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton u))

private lemma u_not_unit : ¬ IsUnit u := by
  rintro ⟨⟨a, b, hab, _⟩, ha⟩
  change a = u at ha
  subst ha
  have h1 : (u.1 * b.1).orderTop = (1 : K).orderTop := congrArg (fun z : A => z.1.orderTop) hab
  have hu_ne : u.1 ≠ 0 := HahnSeries.single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0)
  have hb_ne : b.1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, HahnSeries.orderTop_zero, HahnSeries.orderTop_one] at h1
    exact WithTop.top_ne_zero h1
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hb_ne, ← WithTop.coe_add] at h1
  have hsum : u.1.order + b.1.order = 0 := WithTop.coe_eq_zero.mp h1
  have hb0 : (0 : Γ) ≤ b.1.order := by
    have hbp := b.2
    change ((0 : Γ) : WithTop Γ) ≤ b.1.orderTop at hbp
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hb_ne] at hbp
    exact WithTop.coe_le_coe.mp hbp
  have hu_eq : u.1.order = gU := by
    have hu_ord : u.1.orderTop = (gU : WithTop Γ) :=
      HahnSeries.orderTop_single (one_ne_zero : (1 : ℚ) ≠ 0)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne] at hu_ord
    exact WithTop.coe_eq_coe.mp hu_ord
  have hgu_pos : (0 : Γ) < gU := Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩)
  have hlt : (0 : Γ) < u.1.order + b.1.order := by
    rw [hu_eq]
    exact add_pos_of_pos_of_nonneg hgu_pos hb0
  rw [hsum] at hlt
  exact lt_irrefl 0 hlt

private lemma bot_lt_P1 : (⊥ : Ideal A) < P1 := by
  refine lt_of_le_of_ne bot_le ?_
  intro heq
  have hv_mem : v ∈ P1 := by
    intro g hg
    change vK.orderTop = (g : WithTop Γ) at hg
    rw [vK, HahnSeries.orderTop_single one_ne_zero] at hg
    have hge : gV = g := WithTop.coe_eq_coe.mp hg
    rw [← hge]
    decide
  rw [← heq, Ideal.mem_bot] at hv_mem
  have hv_ne : v ≠ 0 := fun h =>
    HahnSeries.single_ne_zero (a := gV) one_ne_zero (congrArg Subtype.val h)
  exact hv_ne hv_mem

private lemma u_not_mem_P1 : u ∉ P1 := by
  intro hu
  have hpos : (0 : ℤ) < (ofLex gU).1 := hu gU (HahnSeries.orderTop_single one_ne_zero)
  exact absurd hpos (by decide)

private lemma two_le_height_span_u : 2 ≤ (Ideal.span ({u} : Set A)).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP => ?_
  have : P.IsPrime := hP.1.1
  have : P1.IsPrime := P1_isPrime
  have hP1_le : P1 ≤ P := le_trans P1_le_span_u hP.1.2
  have hP1_lt : P1 < P := lt_of_le_of_ne hP1_le fun heq =>
    u_not_mem_P1 (heq ▸ hP.1.2 (Ideal.subset_span (Set.mem_singleton u)))
  have h1 : (1 : ℕ∞) ≤ P1.height := by
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime bot_lt_P1
    have h01 : (1 : ℕ∞) ≤ (⊥ : Ideal A).height + 1 := le_add_self
    exact le_trans h01 hstep
  have h2 : P1.height + 1 ≤ P.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hP1_lt
  calc
    (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ P1.height + 1 := add_le_add h1 le_rfl
    _ ≤ P.height := h2

lemma main_disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro hmain
  let A₀ : Subalgebra ℤ A := Algebra.adjoin ℤ ({u} : Set A)
  have hA₀_fg : A₀.FG := ⟨{u}, by simp [A₀]⟩
  let u₀ : A₀ := ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  let I₀ : Ideal A₀ := Ideal.span ({u₀} : Set A₀)
  have hI₀_fg : I₀.FG := ⟨{u₀}, by simp [I₀]⟩
  have hmapA : I₀.map A₀.val.toRingHom = Ideal.span ({u} : Set A) := by
    simp only [I₀, Ideal.map_span, Set.image_singleton]
    rfl
  have hne_top : I₀.map A₀.val.toRingHom ≠ ⊤ := by
    rw [hmapA, ne_eq, Ideal.span_singleton_eq_top]
    exact u_not_unit
  have hhtA : 2 ≤ (I₀.map A₀.val.toRingHom).height := by
    rw [hmapA]
    exact two_le_height_span_u
  obtain ⟨S, hle, hSFG, hhtS⟩ := hmain A A₀ hA₀_fg I₀ hI₀_fg hne_top hhtA
  have : IsNoetherianRing S := isNoetherianRing_of_fg hSFG
  let uS : S := Subalgebra.inclusion hle u₀
  have hmapS : I₀.map (Subalgebra.inclusion hle).toRingHom = Ideal.span ({uS} : Set S) := by
    simp only [I₀, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hmapS] at hhtS
  have huS_not_unit : ¬ IsUnit uS := by
    intro huS
    have hu_unit : IsUnit u := by
      have hm := huS.map S.val.toRingHom
      exact hm
    exact u_not_unit hu_unit
  have hle1 : (Ideal.span ({uS} : Set S)).height ≤ 1 :=
    Ideal.height_span_singleton_le_one huS_not_unit
  have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans hhtS hle1
  rw [Nat.cast_le] at h21
  omega

end OMA.S_mo_411951.ProofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) :=
  OMA.S_mo_411951.ProofAux.main_disproof
