import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe34d20b2fc6e839c86a24f1d4ddf104d9d307e/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H1.lean (via LTS Wiki)
/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H1: Mordell-Weil theorem over Q.
Credit: @nijv
Shorter version (2026-11-30, @palvimaki, agent claude-code, model glm-5.4): same theorem statement, same proof term.
This version removes 159 declarations that the final theorem does not use. The text of the kept lines is not changed.

Adapted from github.com/MichaelStollBayreuth/EllipticCurves (commit 2164fb57f067b75cd515029cddb2be50fd059983),
(c) 2026 Michael Stoll, Apache-2.0 (Mordell-Weil theorem, weak Mordell-Weil, Selmer groups);
plus the naive height and approximate parallelogram law for elliptic curves from Mathlib
(v4.36.0, (c) Michael Stoll and Mathlib contributors, Apache-2.0), backported to the Mathlib pin
as in proofs/EllipticCurveRank.WeierstrassCurve.thirtyone_le_rank_claudeAlpogeHowell31.lean.
-/

abbrev IsMulFG (M : Type*) [Group M] : Prop := Group.FG M
abbrev IsAddFG (M : Type*) [AddGroup M] : Prop := AddGroup.FG M

noncomputable def Ideal.ramIdxU {S : Type*} [CommRing S] (P : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] : ℕ := Ideal.ramificationIdx' (P.under R) P

instance numberFieldUnitsGroupFG (K : Type*) [Field K] [NumberField K] :
    Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]


lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]


lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner


lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h


end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]


lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]


lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]


lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end MLPoint
end Point

section MLQ
variable {F : Type*} [Field F] {W : Affine F}
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_setOf_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this


end MLQ
end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)


open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}


lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring


lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]


private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩


lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight


noncomputable def Point.mwHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.mwHeight_eq_logHeight, Q.mwHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]


theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end NaiveHeight

section Northcott

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.mwHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.mwHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]


end Northcott

end WeierstrassCurve.Affine


section M0


section


section Group

variable {G H : Type*} [Group G] [Group H]


def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group


lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.2⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congrArg Subtype.val h


instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Group

section Units

variable {α : Type*} [Monoid α]

lemma IsUnit.exists_pow_eq_unit_iff {a : α} (h : IsUnit a) (n : ℕ) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩


end Units

section modPow


abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range


def QuotientGroup.congrRangePowMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩

namespace Units.modPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}

open QuotientGroup

lemma unit_eq_one_iff (ha : IsUnit a) (n : ℕ) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.exists_pow_eq_unit_iff]

lemma unit_mul_unit_mul_unit_eq_one_iff (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : ℕ) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact unit_eq_one_iff ((ha.mul hb).mul hc) n

lemma mk_eq_one_iff {u : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp

lemma mk_eq_mk_iff {u v : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩⟩


@[simp]
lemma pow_eq_one {n : ℕ} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩


def congr (e : α ≃* β) (n : ℕ) : Units.modPow α n ≃* Units.modPow β n :=
  congrRangePowMonoidHom (Units.mapEquiv e) n


noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (congrRangePowMonoidHom MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i ↦ (α i)ˣ) n


end Units.modPow

end modPow

section Ideal


end Ideal

section LinearAlgebra


end LinearAlgebra

section Valuation

open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b : L}


lemma Valuation.eq_one_of_mul_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a * b) = 1) :
    v a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = v a * v b := by rw [← map_mul, hab]
    _ ≤ v a * 1 := by gcongr
    _ = v a := mul_one _


lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (ht : 1 < v t) :
    v (p.eval t) = v t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < v (t ^ n) := by
    rw [map_pow]
    refine v.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc v (p.coeff i * t ^ i) ≤ 1 * v t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = v t ^ i := one_mul _
      _ < v t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, v.map_add_eq_of_lt_right hlt, map_pow]


lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    v t ≤ 1 := by
  by_contra! hlt
  have h := v.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h


lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]


lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]


variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]


def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}


instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.under R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.under R, hw, rfl⟩⟩
  rwa [show w.under R = v from HeightOneSpectrum.ext hva.symm]


lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)


def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)


namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]


variable {A}


end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]


variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]


end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}


lemma Monic.resultant_congr_right (hg : g.Monic) {p : R[X]} {n₁ n₂ : ℕ}
    (h₁ : p.natDegree ≤ n₁) (h₂ : n₁ ≤ n₂) :
    g.resultant p g.natDegree n₂ = g.resultant p g.natDegree n₁ := by
  rw [← Nat.add_sub_cancel' h₂, resultant_add_right_deg _ _ _ _ _ h₁, hg.coeff_natDegree,
    one_pow, one_mul]


lemma Monic.resultant_deriv {f : R[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hf.leadingCoeff, mul_one]

private lemma resultant_X_sub_C_add_mul_derivative (hdeg : 0 < g.natDegree) (x : R) :
    (X - C x).resultant (g + (X - C x) * derivative g) 1 g.natDegree = g.eval x := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [resultant_add_mul_right _ _ _ _ _ hd' (natDegree_X_sub_C_le x),
    resultant_X_sub_C_left _ _ _ le_rfl]

private lemma resultant_add_mul_derivative [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    g.resultant (g + (X - C x) * derivative g) g.natDegree g.natDegree =
      (-1) ^ g.natDegree * g.eval x *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [show g + (X - C x) * derivative g = (X - C x) * derivative g + g * 1 by ring,
    resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl,
    hg.resultant_congr_right natDegree_mul_le (by rw [natDegree_X_sub_C]; lia),
    resultant_mul_right g (X - C x) (derivative g) g.natDegree le_rfl, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ le_rfl,
    ← hg.resultant_congr_right (n₂ := g.natDegree - 1) le_rfl (natDegree_derivative_le g)]


private lemma resultant_derivative_X_sub_C_mul [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).resultant (derivative ((X - C x) * g)) (g.natDegree + 1) g.natDegree =
      (-1) ^ g.natDegree * g.eval x ^ 2 *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hder : derivative ((X - C x) * g) = g + (X - C x) * derivative g := by
    simp [derivative_mul]
  have hDle : (g + (X - C x) * derivative g).natDegree ≤ g.natDegree := by
    have h := natDegree_derivative_le ((X - C x) * g)
    rw [hder, (monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C] at h
    lia
  have h := resultant_mul_left (X - C x) g (g + (X - C x) * derivative g) g.natDegree hDle
  rw [natDegree_X_sub_C, add_comm 1 g.natDegree, resultant_X_sub_C_add_mul_derivative hdeg x,
    resultant_add_mul_derivative hg hdeg x] at h
  rw [hder, h]; ring


theorem discr_X_sub_C_mul (hg : g.Monic) (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).discr = g.discr * g.eval x ^ 2 := by
  nontriviality R
  have hN : ((X - C x) * g).natDegree = g.natDegree + 1 := by
    rw [(monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C, add_comm]
  have h := ((monic_X_sub_C x).mul hg).resultant_deriv (by rw [hN]; lia)
  rw [hN, Nat.triangle_succ, pow_add, Nat.add_sub_cancel,
    resultant_derivative_X_sub_C_mul hg hdeg x, hg.resultant_deriv hdeg] at h
  refine (isUnit_neg_one.pow (g.natDegree * (g.natDegree - 1) / 2 + g.natDegree)).mul_left_cancel ?_
  linear_combination -h


section

variable [Nontrivial R] {q : R[X]} {n : ℕ}

lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]


lemma eq_zero_of_monic_dvd_of_degree_lt (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd


end

section Sylvester

open Module LinearMap LinearEquiv

variable [Nontrivial R] {p : R[X]} {n : ℕ}


end Sylvester


end Polynomial

open Polynomial LinearMap LinearEquiv

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

@[simp]
lemma mk_modByMonic (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)

lemma exists_degree_lt_mk_eq [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (mk_modByMonic hg q).symm⟩

lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h ↦ h ▸ rfl⟩


section Map

variable {S : Type*} [CommRing S] (σ : R →+* S)


end Map

end AdjoinRoot


section EtaleDecomposition


open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}


abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}

namespace Factors

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2


lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd


lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (mem_normalizedFactors_iff hf).mpr hp).injective


lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h ↦ hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h

lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  
  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x ↦ by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x ↦ x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf


lemma span_eq_iInf_span (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm


end Factors

end Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _


lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]


open IntermediateField in

lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h


noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦ Factors.isCoprime_span hpq)
    fun _ ↦ rfl


noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (equivPiFactors hf hsq).toRingEquiv.toRingHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl


noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (equivPiFactors hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n


@[simp]
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (projFactor hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)


end AdjoinRoot

end EtaleDecomposition


section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective


theorem isIntegralClosure_int_integralClosure :
    IsIntegralClosure (integralClosure (𝓞 K) L) ℤ L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact ⟨⟨x, IsIntegral.tower_top (A := 𝓞 K) hx⟩, rfl⟩
  · have hyint : IsIntegral (𝓞 K) (y : L) := y.2
    have := isIntegral_trans (R := ℤ) (y : L) hyint
    rwa [show (y : L) = x from hy] at this

variable [NumberField K] [FiniteDimensional K L]


theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have := isIntegralClosure_int_integralClosure K L
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ L
    (S := integralClosure (𝓞 K) L) AbsoluteValue.absIsAdmissible
  exact Finite.of_fintype _


theorem NumberField.fg_units_integralClosure :
    IsMulFG (integralClosure (𝓞 K) L)ˣ := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] (𝓞 L) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  exact Group.fg_of_surjective (f := (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).toMonoidHom) (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).surjective


end NumberField


section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]


end Discriminant

end
end M0
section M1


section


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal


section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]


lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩


lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩


end PrincipalIdeal

variable [IsDedekindDomain R]


noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl


noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl


noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]


lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]


theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring


theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]


section NthRoot

variable (R K)


def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

variable {R K} in
lemma mem_nDivisible {n : ℕ} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ nDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl


noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]


noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl


lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]


end NthRoot


section NthRootClass


variable (R K)


def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

variable {R K} in
lemma mem_unitsNDivisible {n : ℕ} {u : Kˣ} :
    u ∈ unitsNDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [unitsNDivisible, Subgroup.mem_comap, mem_nDivisible]
  simp only [coe_toPrincipalIdeal]


def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx ↦ hx

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl


noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl


lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
end M1
section M2


section


open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]


abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

section IdealExtension

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [IsDedekindDomain R]


theorem Ideal.map_eq_top_of_inv_subset {A : Subalgebra R K} {I : Ideal R} (hI : I ≠ ⊥)
    (h : (((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) : Set K) ⊆ A) :
    Ideal.map (algebraMap R A) I = ⊤ := by
  set M := Ideal.map (algebraMap R A) I
  have key : (1 : Submodule R K) ≤ (M.restrictScalars R).map A.val.toLinearMap := by
    rw [← FractionalIdeal.coe_one, ← mul_inv_cancel₀ (show ((I : FractionalIdeal R⁰ K)) ≠ 0 by simpa using hI),
      FractionalIdeal.coe_mul]
    refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    exact ⟨algebraMap R A a * ⟨y, h hy⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), rfl⟩
  exact (Ideal.eq_top_iff_one M).mpr (by simpa using Submodule.one_le.mp key)

end IdealExtension

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))


lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv


example : IsFractionRing (S.integer K) K := inferInstance


instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property


lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)


lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2


lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ :=
  Ideal.map_eq_top_of_inv_subset v.ne_bot fun _ hy ↦ mem_integer_of_mem_inv K S hv hy


lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩


lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this


lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))


theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K)
  set J := Ideal.map f (I.comap f)
  
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J := by
    obtain ⟨s, hs⟩ := (mem_denomIdeal_iff K).mp hd
    have hfx : f d * x = f s := Subtype.ext (by simpa [f] using hs)
    exact hfx ▸ Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ J.colon {x} :=
    Ideal.map_le_iff_le_comap.mpr fun d hd ↦ Submodule.mem_colon_singleton.mpr (key d hd)
  simpa using hsub ((Ideal.eq_top_iff_one _).mp (map_denomIdeal_eq_top K S x.property))


instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))


lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])


instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]


instance isDedekindDomain : IsDedekindDomain (S.integer K) where


lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set i : S.integer K →+* (v.valuation K).valuationSubring :=
    Subring.inclusion (toSubring_le_valuationSubring K S hv)
  refine ne_top_of_le_ne_top (Ideal.comap_ne_top i (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  exact (v.valuation K).mem_maximalIdeal_iff.mpr ((v.valuation_lt_one_iff_mem a).mpr ha)

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM


lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]


noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl


noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1


noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal


lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]


lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))


lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]


instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)


lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))


instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)


instance subsingleton_classGroup [Subsingleton (ClassGroup R)] :
    Subsingleton (ClassGroup (S.integer K)) :=
  (extendedHom_surjective K S).subsingleton


end IsDedekindDomain.SInteger

end
end M2
section M3


section


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors


theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : IsMulFG G :=
  (GroupFG.iff_add_fg).mpr (Module.Finite.iff_addGroup_fg.mp h)


theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [IsMulFG G] (H : Subgroup G) :
    IsMulFG H :=
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)


theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : IsMulFG φ.ker) (hrange : IsMulFG φ.range) : IsMulFG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hker)
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hrange)
  
  obtain ⟨V, -, hVfin, hTV⟩ := (Set.exists_subset_image_finite_and (s := Set.univ)).mp
    ⟨T, fun t ht ↦ by simpa using hT.le (Subgroup.subset_closure ht), hTfin, subset_rfl⟩
  refine Group.fg_iff.mpr ⟨V ∪ S, ?_, hVfin.union hSfin⟩
  refine Subgroup.map_injective_of_ker_le φ
    (hS.ge.trans (Subgroup.closure_mono Set.subset_union_right)) le_top
    (le_antisymm (Subgroup.map_mono le_top) ?_)
  rw [← MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Set.image_union]
  exact Subgroup.closure_mono (hTV.trans Set.subset_union_left)


namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]


variable (S : Set (HeightOneSpectrum R))


noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl


theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm


theorem fg_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective


section Rank

open Module


variable [Finite (ClassGroup R)]


end Rank


variable (S : Set (HeightOneSpectrum R)) (n : ℕ)


noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl


noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩


lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]


lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mem_unitsNDivisible, ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right,
    Subtype.forall]
  exact forall₂_congr fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      ← SInteger.valuationOfNeZero_heightOneSpectrumEquiv K S ⟨v, hv⟩,
      toAdd_valuationOfNeZero, Int.dvd_neg]


noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩


lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩


noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl


theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    Units.modPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, coe_unitEquivUnitsInteger_symm,
    eq_comm]


variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker


section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)


variable {A : Type*} [CommRing A]


end Etale


section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)


end NumberField

end IsDedekindDomain

end
end M3
section M4


section


namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)


lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field


lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field


lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h


namespace Point

variable [W.IsElliptic]


def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]


def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl


def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]


def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }


end Point

end WeierstrassCurve.Affine

end
end M4
section M5


section


section CommRing

variable {R : Type*} [CommRing R]


lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h


lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner

end CommRing

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)


open Polynomial


noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma natDegree_f : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!

lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!

lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero

lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, natDegree_f]; rfl


lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma Δ_eq_discr_f [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring

lemma discr_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h ↦
  W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_discr_f, h, mul_zero])


protected lemma two_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : (2 : K) ≠ 0 := fun h2 ↦
  W.isUnit_Δ.ne_zero <| by rw [Δ_eq_discr_f]; grind [W.discr_f_ne_zero]

lemma derivative_f : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring


lemma aeval_f_mul_add_aeval_derivative_f_mul_eq_discr {A : Type*} [CommRing A] [Algebra K A]
    (t : A) :
    aeval t W.f * ((18 * algebraMap K A W.a₄ - 6 * algebraMap K A W.a₂ ^ 2) * t
        + (15 * algebraMap K A W.a₂ * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₂ ^ 3
          - 27 * algebraMap K A W.a₆))
      + aeval t (derivative W.f) * ((2 * algebraMap K A W.a₂ ^ 2 - 6 * algebraMap K A W.a₄) * t ^ 2
        + (2 * algebraMap K A W.a₂ ^ 3 - 7 * algebraMap K A W.a₂ * algebraMap K A W.a₄
          + 9 * algebraMap K A W.a₆) * t
        + (algebraMap K A W.a₂ ^ 2 * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₄ ^ 2
          + 3 * algebraMap K A W.a₂ * algebraMap K A W.a₆)) = algebraMap K A W.f.discr := by
  rw [derivative_f, discr_f]
  simp only [f, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X]
  ring

lemma separable_f [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (X : K[X])
  simp only [aeval_X_left, AlgHom.id_apply, algebraMap_eq] at h
  obtain ⟨d, c, h⟩ : ∃ d c : K[X], W.f * d + derivative W.f * c = C W.f.discr := ⟨_, _, h⟩
  refine ⟨C W.f.discr⁻¹ * d, C W.f.discr⁻¹ * c, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm d, mul_comm c, h, ← C_mul,
    inv_mul_cancel₀ W.discr_f_ne_zero, C_1]

lemma squarefree_f [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (separable_f W).squarefree

lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]

lemma map_eval_f {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]

lemma equation_iff_eval_f_eq_sq [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]

@[simp]
lemma negY_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring


lemma slope_self_of_isCharNeTwoNF [DecidableEq K] [W.IsCharNeTwoNF] {x y : K}
    (hy : y ≠ W.negY x y) :
    W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) := by
  rw [slope_of_Y_ne rfl hy, negY_of_isCharNeTwoNF, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
    sub_neg_eq_add, ← two_mul]


lemma ne_zero_of_eval_f_ne_zero [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 ↦ hx <| by simp [(equation_iff_eval_f_eq_sq W x y).mp h, h0]


noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)

lemma natDegree_fCofactor (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!

lemma monic_fCofactor (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!

lemma eval_fCofactor_self (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring

lemma fCofactor_mul_eq (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra


lemma C_sub_X_mul_eq_C_sub_fCofactor (x : K) :
    (C x - X) * (X + C (2 * x + W.a₂)) = C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) - W.fCofactor x := by
  simp only [fCofactor, C_eq_algebraMap]
  algebra

lemma f_eq_mul_of_eval_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [fCofactor_mul_eq, hx]

lemma discr_fCofactor (x : K) :
    (W.fCofactor x).discr = (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) := by
  have hdeg : (W.fCofactor x).degree = 2 := by
    rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, W.natDegree_fCofactor x]; rfl
  rw [discr_of_degree_eq_two hdeg]
  simp only [fCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma discr_f_eq_discr_fCofactor_mul_sq {x : K} (hx : W.f.eval x = 0) :
    W.f.discr = (W.fCofactor x).discr * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx, mul_comm]
  rw [discr_X_sub_C_mul (W.monic_fCofactor x) (by rw [W.natDegree_fCofactor]; norm_num) x,
    W.eval_fCofactor_self x]


private lemma f_dvd_of_fCofactor_dvd {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨C (r⁻¹ ^ 2) * q, ?_⟩
  rw [W.f_eq_mul_of_eval_eq_zero hx]
  simp only [div_eq_mul_inv, map_mul, map_neg, one_mul, map_pow]
  grobner


private lemma mk_sq_ne_mk_C_sub_X {g : K[X]} (hg : g.Monic) (hg2 : 2 ≤ g.natDegree) {q : K[X]}
    (hq : 2 * q.natDegree < g.natDegree) (x : K) :
    AdjoinRoot.mk g q ^ 2 ≠ AdjoinRoot.mk g (C x - X) := by
  have hx : (C x - X).natDegree = 1 := by compute_degree!
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_mk_iff_of_degree_lt hg
    (degree_lt_degree (natDegree_pow_le.trans_lt hq)) (degree_lt_degree (by lia))]
  intro h
  have := congrArg natDegree h
  rw [natDegree_pow, hx] at this
  lia

lemma fCofactor_eq_of_f_eq {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.f_eq_mul_of_eval_eq_zero h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩


lemma deriv_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply, hx, zero_mul, zero_add,
    derivative_f, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
  exact left_ne_zero_of_mul (h ▸ W.discr_f_ne_zero)


abbrev A : Type _ := AdjoinRoot W.f


lemma exists_mk_eq (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, natDegree_f] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩

lemma exists_X_sub_C_mul_eq (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  refine ⟨C r, ?_⟩
  simp only [f, div_eq_mul_inv, map_sub, map_add, map_mul, map_pow, map_neg]
  grobner


abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)

lemma exists_mk_eq' {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (W.monic_fCofactor x) a
  rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, natDegree_fCofactor] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩


noncomputable def equivProdA' [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.f_eq_mul_of_eval_eq_zero hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.f_eq_mul_of_eval_eq_zero hx ▸ separable_f W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)

lemma equivProdA'_apply [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.equivProdA' hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl


lemma isUnit_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.equivProdA' hx
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.equivProdA'_apply hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.equivProdA'_apply hx]

variable {W}

lemma isUnit_mk_sub_X_of_eval_f_ne_zero {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.fCofactor_mul_eq x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]

section

variable [W.IsCharNeTwoNF]

lemma y_eq_zero_of_eval_f_eq_zero {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [equation_iff_eval_f_eq_sq, hf, eq_comm, sq_eq_zero_iff] at h

variable [W.IsElliptic]

lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  have H : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := deriv_f_ne_zero W h
  rw [isUnit_mk_iff W h, map_add, AdjoinRoot.mk_self, add_zero]
  refine ⟨?_, .of_mul_eq_one (AdjoinRoot.mk _
    (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂)))) ?_⟩
  · simpa [isUnit_iff_ne_zero, W.eval_fCofactor_self] using H
  · rw [← map_mul, mul_left_comm, W.C_sub_X_mul_eq_C_sub_fCofactor, mul_sub, ← C_mul]
    simp [inv_mul_cancel₀ H]


end


abbrev M : Type _ := Units.modPow W.A 2

lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m

lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]


variable [DecidableEq K] [W.IsCharNeTwoNF]

section μ₀

variable [W.IsElliptic]


noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
    else (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit

@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit := by
  simp only [μX, dif_pos hx]

@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
  simp only [μX, dif_neg hx]


noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x

@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl

@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl

end μ₀


lemma Point.exists_eq_f_sub_sq_of_add_add_eq_zero {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree

open Point in
private lemma xQ_ne_xP_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [y_eq_zero_of_eval_f_eq_zero hP.1 h, y_eq_zero_of_eval_f_eq_zero hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR

open Point in

private lemma f_eq_prod_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := xQ_ne_xP_of_eval_f_eq_zero hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol


private lemma exists_pol_of_eq_two_smul {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP 
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩

variable [W.IsElliptic]

section μ₀_helper_lemmas

open Point

lemma μ₀_mul_eq_one (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]

variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)

include hPQR

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := f_eq_prod_of_eval_f_eq_zero hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.fCofactor_eq_of_f_eq hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← sq_add_add_eq_mul_mul_of_mul_mul_eq_zero <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩


private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact exists_eq_C_mul_X_sub_C_of_natDegree_le_one hpol₁ (by simpa using hpol)
  rw [W.f_eq_mul_of_eval_eq_zero h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← sq_add_mul_eq_mul_mul_of_mul_eq_zero (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← f_eq_mul_of_eval_eq_zero W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hR hQ hPQR h hR₀
  exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne hP hQ hR hPQR h hQ₀ hR₀

lemma μX_mul_mul_eq_one : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp

end μ₀_helper_lemmas

lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, μ₀_mul_eq_one]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, μ₀_mul_eq_one]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact μX_mul_mul_eq_one hP hQ hR hPQR


noncomputable def μ : Multiplicative W.Point →* W.M :=
  .ofMapMulMulEqOne (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' ↦ by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact μ₀_mul_mul_eq_one_of_add_add_eq_zero

@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl

@[simp]
lemma μ₀_two_nsmul (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]


private lemma exists_eq_two_smul_of_identities {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  
  have hy₀ : l * ξ + m ≠ 0 := fun h0 ↦ W.deriv_f_ne_zero (x := ξ)
    (by rw [eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀ + (l * ξ + m) * h0)
    (by linear_combination 2 * ξ * H₂ - H₁ + 2 * l * h0)
  have h2y : 2 * (l * ξ + m) ≠ 0 := mul_ne_zero W.two_ne_zero hy₀
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) :=
    sub_ne_zero.mp <| by rwa [negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul]
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    rw [W.slope_self_of_isCharNeTwoNF hy, div_eq_iff h2y]
    linear_combination 2 * ξ * H₂ - H₁
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp <| by
    rw [equation_iff_eval_f_eq_sq, eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂


lemma exists_eq_two_smul_iff {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ ↦ exists_pol_of_eq_two_smul h hP, fun ⟨ξ, l, m, H⟩ ↦ ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p ↦ p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact exists_eq_two_smul_of_identities h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))


lemma exists_eq_two_smul_iff' {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [exists_eq_two_smul_iff]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [natDegree_f]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf

section kernel

variable {x y : K} (h : W.Nonsingular x y)

include h

private lemma eq_two_smul_of_μ_eq_one_of_ne (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, rfl⟩ := W.exists_mk_eq z
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz
    exact mk_sq_ne_mk_C_sub_X W.monic_f (by rw [natDegree_f]; norm_num)
      (by have := natDegree_linear_le (a := s) (b := t); rw [natDegree_f]; lia) x hz
  obtain ⟨ξ, l, m, H⟩ := W.exists_X_sub_C_mul_eq r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p ↦ AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring

private lemma eq_two_smul_of_μ_eq_one_of_eq (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.exists_mk_eq' (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.f_eq_mul_of_eval_eq_zero hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz'
    exact mk_sq_ne_mk_C_sub_X (W.monic_fCofactor x) (W.natDegree_fCofactor x).ge
      (by rw [natDegree_fCofactor, natDegree_C]; norm_num) x hz'
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.f_dvd_of_fCofactor_dvd hx hr₀ hz')⟩

lemma eq_two_smul_of_μ_eq_one (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact eq_two_smul_of_μ_eq_one_of_eq h hμ hx
  · exact eq_two_smul_of_μ_eq_one_of_ne h hμ hx

end kernel


lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ ↦ ⟨0, by simp⟩
    | .some x y h => exact fun hμ ↦ (eq_two_smul_of_μ_eq_one h hμ).imp fun Q hQ ↦ hQ.symm
  · rintro ⟨Q, rfl⟩
    exact μ₀_two_nsmul Q


lemma finite_index_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

end WeierstrassCurve.Affine


section Cubic


open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t s a b c : L}

private lemma Valuation.map_cubic_deriv_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (ht : v t ≤ 1) :
    v (3 * t ^ 2 + 2 * a * t + b) ≤ 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  (3 * t' ^ 2 + 2 * a' * t' + b').prop

private lemma Valuation.map_cubic_deriv_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {δ : L} (hδ : v δ = 1)
    (hmul : (3 * t ^ 2 + 2 * a * t + b) * ((2 * a ^ 2 - 6 * b) * t ^ 2
      + (2 * a ^ 3 - 7 * a * b + 9 * c) * t + (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c)) = δ) :
    v (3 * t ^ 2 + 2 * a * t + b) = 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  let c' : v.integer := ⟨c, hc⟩
  v.eq_one_of_mul_eq_one (v.map_cubic_deriv_le_one ha hb ht)
    ((2 * a' ^ 2 - 6 * b') * t' ^ 2 + (2 * a' ^ 3 - 7 * a' * b' + 9 * c') * t'
      + (a' ^ 2 * b' - 4 * b' ^ 2 + 3 * a' * c')).prop (hmul ▸ hδ)

private lemma Valuation.map_cofactor_eq_one (ha : v a ≤ 1) (ht : v t ≤ 1) (hs : v s ≤ 1)
    (hlt : v (s - t) < 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1) :
    v (s ^ 2 + t * s + t ^ 2 + a * (s + t) + b) = 1 := by
  have h2t : v (s + 2 * t + a) ≤ 1 :=
    let t' : v.integer := ⟨t, ht⟩
    let a' : v.integer := ⟨a, ha⟩
    let s' : v.integer := ⟨s, hs⟩
    (s' + 2 * t' + a').prop
  have hlt' : v ((s - t) * (s + 2 * t + a)) < v (3 * t ^ 2 + 2 * a * t + b) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + a * (s + t) + b
      = (s - t) * (s + 2 * t + a) + (3 * t ^ 2 + 2 * a * t + b) by ring,
    v.map_add_eq_of_lt_right hlt', hderiv]

private lemma Valuation.map_sub_eq_one_or_eq_map_sq (ha : v a ≤ 1) (ht : v t ≤ 1) {x y : L}
    (hx : v x ≤ 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1)
    (hfac : (x - t) * (x ^ 2 + t * x + t ^ 2 + a * (x + t) + b) = y ^ 2) :
    v (x - t) = 1 ∨ v (x - t) = v y ^ 2 := by
  by_cases h1 : v (x - t) = 1
  · exact .inl h1
  refine .inr ?_
  have hlt : v (x - t) < 1 := lt_of_le_of_ne ((v.map_sub x t).trans (max_le hx ht)) h1
  rw [← map_pow, ← hfac, map_mul, v.map_cofactor_eq_one ha ht hx hlt hderiv, mul_one]

variable [Nontrivial L]

private lemma cubic_coeff_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      v ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma Valuation.map_cubic_of_one_lt (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : 1 < v t) :
    v (t ^ 3 + a * t ^ 2 + b * t + c) = v t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := v.map_eval_eq_of_one_lt hp (cubic_coeff_le_one v ha hb hc) ht
  rw [hdeg] at h
  simpa using h

private lemma Valuation.le_one_of_root_cubic (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    v t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine v.le_one_of_root_monic hp (cubic_coeff_le_one v ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq

private lemma Valuation.map_sub_add_cofactor_eq_one [NoZeroDivisors L] (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hs : s ^ 3 + a * s ^ 2 + b * s + c = 0) (ht : t ^ 3 + a * t ^ 2 + b * t + c = 0)
    (hderiv : v (3 * s ^ 2 + 2 * a * s + b) = 1) :
    v (s - t + (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b))) = 1 := by
  have hs1 : v s ≤ 1 := v.le_one_of_root_cubic ha hb hc hs
  have ht1 : v t ≤ 1 := v.le_one_of_root_cubic ha hb hc ht
  have hprod : (s - t) * (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b)) = 0 := by
    linear_combination hs - ht
  rcases mul_eq_zero.mp hprod with h0 | h0
  · 
    rw [h0, zero_add,
      show t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b) = 3 * s ^ 2 + 2 * a * s + b by
        linear_combination -(t + 2 * s + a) * h0, hderiv]
  · 
    rw [h0, add_zero]
    have h2t : v (2 * s + t + a) ≤ 1 :=
      let t' : v.integer := ⟨t, ht1⟩
      let a' : v.integer := ⟨a, ha⟩
      let s' : v.integer := ⟨s, hs1⟩
      (2 * s' + t' + a').prop
    refine v.eq_one_of_mul_eq_one ((v.map_sub s t).trans (max_le hs1 ht1)) h2t ?_
    rw [show (s - t) * (2 * s + t + a) = 3 * s ^ 2 + 2 * a * s + b by linear_combination -h0,
      hderiv]

end Cubic

section CubicField

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b c : L}

private lemma Valuation.map_sub_eq_map_div_sq (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {x y : L} (hx : 1 < v x) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) :
    v (x - t) = v (y / x) ^ 2 := by
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hval : v y ^ 2 = v x ^ 3 := by rw [← map_pow, heq, v.map_cubic_of_one_lt ha hb hc hx]
  rw [v.map_sub_eq_of_lt_left (ht.trans_lt hx), map_div₀, div_pow, hval, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]

end CubicField

namespace WeierstrassCurve

variable {K Γ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]


structure IsIntegralAt (W : WeierstrassCurve K) (v : Valuation K Γ) : Prop where
  a₁ : v W.a₁ ≤ 1
  a₂ : v W.a₂ ≤ 1
  a₃ : v W.a₃ ≤ 1
  a₄ : v W.a₄ ≤ 1
  a₆ : v W.a₆ ≤ 1


lemma isIntegralAt_of_isCharNeTwoNF {W : WeierstrassCurve K} [W.IsCharNeTwoNF] {v : Valuation K Γ}
    (ha₂ : v W.a₂ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : W.IsIntegralAt v :=
  ⟨by simp [a₁_of_isCharNeTwoNF], ha₂, by simp [a₃_of_isCharNeTwoNF], ha₄, ha₆⟩


end WeierstrassCurve

namespace WeierstrassCurve.Affine

open IsDedekindDomain Polynomial UniqueFactorizationMonoid


variable {K : Type*} [Field K] (W : Affine K)


def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆


lemma finite_badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.two_ne_zero).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)

section BadPrimes

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

lemma valuation_a₂_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma isIntegralAt_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    W.IsIntegralAt (v.valuation K) :=
  isIntegralAt_of_isCharNeTwoNF (W.valuation_a₂_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₄_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₆_le_one_of_notMem_badPrimes R hv)

lemma valuation_Δ_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inr hne))))

lemma valuation_two_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inl hne))))


lemma valuation_discr_eq_one_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.valuation_two_eq_one_of_notMem_badPrimes R hv, one_pow]
  have hΔ := W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  rwa [W.Δ_eq_discr_f, map_mul, h16, one_mul] at hΔ

end BadPrimes

section DerivativeUnit


open WithZero in
private lemma eq_one_of_le_one_of_exp_neg_one_le_sq {t : ℤᵐ⁰} (h1 : t ≤ 1)
    (h2 : exp (-1) ≤ t ^ 2) : t = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h2
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_nsmul, two_nsmul] at h2
  rw [← exp_zero] at h1
  rw [exp_eq_one]
  have e1 := exp_le_exp.mp h1
  have e2 := exp_le_exp.mp h2
  omega

open WithZero in

lemma valuation_deriv_eval_eq_one {v : Valuation K ℤᵐ⁰} {x : K} (hx : W.f.eval x = 0)
    (hW : W.IsIntegralAt v) (hd : exp (-1) ≤ v W.f.discr) :
    v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx1 : v x ≤ 1 := by
    rw [eval_f] at hx
    exact v.le_one_of_root_cubic hW.a₂ hW.a₄ hW.a₆ hx
  have hfx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∈ v.integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) hW.a₂) hx1)) hW.a₄
  have hcd' : (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) ∈ v.integer :=
    sub_mem (pow_mem (add_mem hx1 hW.a₂) 2) (mul_mem (ofNat_mem _ 4)
      (add_mem (add_mem (pow_mem hx1 2) (mul_mem hW.a₂ hx1)) hW.a₄))
  have hcd : v (W.fCofactor x).discr ≤ 1 := by rw [W.discr_fCofactor x]; exact hcd'
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hx, map_mul, map_pow] at hd
  exact eq_one_of_le_one_of_exp_neg_one_le_sq hfx (hd.trans (mul_le_of_le_one_left' hcd))

end DerivativeUnit

section RingOfIntegers

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]


noncomputable abbrev ringOfIntegersFactor (p : W.f.Factors) : Type _ :=
  integralClosure R (AdjoinRoot (p : K[X]))


instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.ringOfIntegersFactor R p) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isDedekindDomain R K (AdjoinRoot (p : K[X])) _


instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K (AdjoinRoot (p : K[X])) _


instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.ringOfIntegersFactor R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R (AdjoinRoot (p : K[X]))) := by
    rw [IsScalarTower.algebraMap_eq R K (AdjoinRoot (p : K[X]))]
    exact (algebraMap K (AdjoinRoot (p : K[X]))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)


lemma valuation_algebraMap_eq [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) (z : K) :
    (w.under R).valuation K z ^ w.asIdeal.ramIdxU R =
      w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z


lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) {z : K}
    (hz : (w.under R).valuation K z ≤ 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) ≤ 1 := by
  rw [← W.valuation_algebraMap_eq R p w z]
  simpa using pow_le_pow_left' hz _


lemma under_notMem_of_notMem_primesAbove [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
    (hw : w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) : w.under R ∉ S :=
  fun hv ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff R _ _ w).mpr hv)


lemma root_cubic_eq_zero (p : W.f.Factors) :
    AdjoinRoot.root (p : K[X]) ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz


lemma deriv_root_mul_eq_discr_f (p : W.f.Factors) :
    (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄)
        * ((2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 - 6 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄) * AdjoinRoot.root (p : K[X]) ^ 2
          + (2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 3 - 7 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ + 9 * algebraMap K (AdjoinRoot (p : K[X])) W.a₆) * AdjoinRoot.root (p : K[X])
          + (algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ - 4 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ ^ 2 + 3 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₆)) =
      algebraMap K (AdjoinRoot (p : K[X])) W.f.discr := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (AdjoinRoot.root (p : K[X]))
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr p.dvd, zero_mul,
    zero_add, derivative_f] at h
  simpa only [map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq] using h


lemma mk_fCofactor_eq (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      AdjoinRoot.root (p : K[X]) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₂) * AdjoinRoot.root (p : K[X]) + (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]

variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
  (hW : W.IsIntegralAt ((w.under R).valuation K)) (hd : (w.under R).valuation K W.f.discr = 1)
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include hW in

lemma valuation_root_le_one : w.valuation (AdjoinRoot (p : K[X])) (AdjoinRoot.root (p : K[X])) ≤ 1 :=
  Valuation.le_one_of_root_cubic _
    (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄)
    (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.root_cubic_eq_zero p)


lemma valuation_algebraMap_eq_one {z : K} (hz : (w.under R).valuation K z = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) = 1 := by
  rw [← W.valuation_algebraMap_eq R p w z, hz, one_pow]


include hW hd in

lemma valuation_deriv_root_eq_one :
    w.valuation (AdjoinRoot (p : K[X])) (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1 :=
  Valuation.map_cubic_deriv_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.valuation_root_le_one R p hW) (W.valuation_algebraMap_eq_one R p hd)
    (W.deriv_root_mul_eq_discr_f p)


include hW in

lemma valuation_projFactor_torsion_eq_one {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.under R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.mk_fCofactor_eq p x]
  refine Valuation.map_sub_add_cofactor_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (by rw [← W.map_eval_f, hx, map_zero]) (W.root_cubic_eq_zero p) ?_
  simpa only [map_add, map_mul, map_pow, map_ofNat] using
    W.valuation_algebraMap_eq_one R p (w := w) hdx

end RingOfIntegers

section Core

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.ringOfIntegersFactor R p))
  (hW : W.IsIntegralAt ((w.under R).valuation K))
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include h hx hu hW


lemma even_valuationOfNeZero_sub_root_of_one_lt
    (hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hx0 : algebraMap K (AdjoinRoot (p : K[X])) x ≠ 0 := (w.valuation (AdjoinRoot (p : K[X]))).ne_zero_iff.mp (zero_lt_one.trans hx').ne'
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hkey : w.valuation (AdjoinRoot (p : K[X])) u = w.valuation (AdjoinRoot (p : K[X])) (Units.mk0 _ (div_ne_zero hy0 hx0)) ^ 2 := by
    rw [hu, Units.val_mk0]
    exact Valuation.map_sub_eq_map_div_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
      (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
      (W.valuation_root_le_one R p hW) hx' heq
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root_of_le_one
    (hx' : w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x) ≤ 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hfac : (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + AdjoinRoot.root (p : K[X]) * algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]))
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 := by
    linear_combination -W.root_cubic_eq_zero p - heq
  rcases Valuation.map_sub_eq_one_or_eq_map_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_root_le_one R p hW) hx' hderiv hfac with h1 | h1
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
      (by rw [Units.val_one, map_one, one_pow, hu, h1])
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := Units.mk0 _ hy0)
      (by simpa [hu] using h1)

include hderiv in

lemma even_valuationOfNeZero_sub_root :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)
  · exact W.even_valuationOfNeZero_sub_root_of_one_lt R p h hx u hu w hW hx'
  · exact W.even_valuationOfNeZero_sub_root_of_le_one R p h hx u hu w hW hderiv
      (not_lt.mp hx')

end Core

section Selmer


variable [W.IsElliptic] [W.IsCharNeTwoNF]


lemma projFactor_mk_C_sub_X (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (AdjoinRoot.mk W.f (C x - X)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) := by
  rw [AdjoinRoot.projFactor_mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]


lemma projFactor_mk_C_sub_X_add_fCofactor (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.projFactor_mk, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))


noncomputable def selmerGroupFactor (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  IsDedekindDomain.selmerGroupAbove R (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) S 2


noncomputable def selmerGroupPi :
    Subgroup ((p : W.f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  Subgroup.pi Set.univ (W.selmerGroupFactor R S)


noncomputable def selmerGroupA : Subgroup W.M :=
  (W.selmerGroupPi R S).comap
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toMonoidHom

lemma mem_selmerGroupA_iff (m : W.M) :
    m ∈ W.selmerGroupA R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m p ∈
        W.selmerGroupFactor R S p := by
  simp [selmerGroupA, selmerGroupPi, Subgroup.mem_pi]


lemma mem_selmerGroupFactor_unit_iff (p : W.f.Factors) (u : (AdjoinRoot (p : K[X]))ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p ↔
      ∀ w : HeightOneSpectrum (W.ringOfIntegersFactor R p),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff w 2 u


variable (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K)) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_ne_zero {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  refine W.even_valuationOfNeZero_sub_root R p h hx _ ?_ w (hS _ hv)
    (W.valuation_deriv_root_eq_one R p (hS _ hv) (hSd _ hv))
  exact W.projFactor_mk_C_sub_X x p

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit with hudef
  have hd1 : WithZero.exp (-1 : ℤ) ≤ (w.under R).valuation K W.f.discr := by
    rw [hSd _ hv]
    exact (WithZero.exp_le_exp.mpr (by lia)).trans_eq WithZero.exp_zero
  have hval : w.valuation (AdjoinRoot (p : K[X])) (u : AdjoinRoot (p : K[X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.projFactor_mk_C_sub_X_add_fCofactor x p]
    exact W.valuation_projFactor_torsion_eq_one R p (hS _ hv) hx
      (W.valuation_deriv_eval_eq_one hx (hS _ hv) hd1)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

section

variable [DecidableEq K]

include hS hSd in

lemma μX_component_mem_selmerGroupFactor {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 (W.μX x) p ∈
      W.selmerGroupFactor R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_eq_zero R S hS hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_ne_zero R S hS hSd h hx p

include hS hSd in

theorem range_μ_le_selmerGroupA : (μ (W := W)).range ≤ W.selmerGroupA R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, mem_selmerGroupA_iff]
    exact fun p ↦ W.μX_component_mem_selmerGroupFactor R S hS hSd h.1 p

end


section Step7

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ]


theorem finite_selmerGroupFactor (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.selmerGroupFactor R S p) :=
  finite_selmerGroup (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X]))
    (HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) 2
    (HeightOneSpectrum.primesAbove_finite R (W.ringOfIntegersFactor R p) hS)


theorem finite_selmerGroupA (hS : S.Finite) : Finite (W.selmerGroupA R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  have : Finite (W.selmerGroupPi R S) := Subgroup.instFinitePi
  exact Subgroup.finite_comap_of_injective
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (W.selmerGroupPi R S)

variable [DecidableEq K]

include R in

theorem finite_index_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [finite_index_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.badPrimes R) (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (W.badPrimes R)
      (fun _ hv ↦ W.isIntegralAt_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes R hv))).to_subtype

end Step7

end Selmer

end WeierstrassCurve.Affine

end
end M5
section M6


section


namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F}

section Northcott

open Height

variable [AdmissibleAbsValues F] [Northcott (logHeight₁ (K := F))] [DecidableEq F]
  [W.toAffine.IsElliptic]


theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.mwHeight := by
    rw [Point.mwHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC


theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open _root_.NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]


theorem fg_point_of_numberField : IsAddFG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    _root_.NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    _root_.NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end
end M6

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe34d20b2fc6e839c86a24f1d4ddf104d9d307e/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean (via LTS Wiki)
/-
Finiteness of `Sha(E/ℚ)[2]` for all elliptic curves over `ℚ`.

Self-contained 2-descent proof over the 2-torsion splitting field `K = ℚ(e₁, e₂, e₃)`:
1. Admissible `VariableChange ℚ` invariance of `Sha[2]` and reduction to short integral models.
2. Short Weierstrass 2-descent algebra (`surj_two`, `chi1`, `r1_identities`).
3. Continuous 1-cocycles via `homologyIsCokernel` and quadratic Kummer theory.
4. Local completions, Galois lifts, and even valuations outside bad primes.
5. Finiteness of `K(S, 2)` via Dirichlet units and class group finiteness.
-/

namespace OMA_Sha2

open AlgebraicClosure (isAlgebraic isAlgClosed)
open CategoryTheory ContinuousCohomology ContRepresentation IsDedekindDomain Limits
  NumberField Polynomial TopRep WeierstrassCurve WeierstrassCurve.Affine
open Classical (choose choose_spec)
open ConcreteCategory (congr_hom bijective_of_isIso)
open Field.absoluteGaloisGroup (mul_toAlgHom)
open FractionalIdeal (spanSingleton spanSingleton_inv spanSingleton_pow spanSingleton_mul_spanSingleton
  spanSingleton_ne_zero_iff mem_spanSingleton_self coeIdeal_ne_zero canonicalEquiv canonicalEquiv_spanSingleton mem_one_iff)
open HeightOneSpectrum (valuation_of_algebraMap valuedAdicCompletion_eq_valuation' valuation_lt_one_iff_dvd)
open IntermediateField (adjoin subset_adjoin fixingSubgroup_isOpen adjoin_le_iff le_normalClosure
  finiteDimensional_adjoin fixingSubgroupEquiv normalClosure fixedField mem_bot)
open IsScalarTower (algebraMap_apply)
open QuotientGroup (mk_surjective map_mk mk_mul)
open Units (val_inv_eq_inv_val val_mul val_pow_eq_pow_val)
open scoped Classical Pointwise nonZeroDivisors

abbrev Kbar := AlgebraicClosure ℚ
abbrev Gℚ := Field.absoluteGaloisGroup ℚ
abbrev AC (F : Type) [Field F] := AlgebraicClosure F
abbrev Gal (F : Type) [Field F] := Field.absoluteGaloisGroup F
noncomputable abbrev gMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) := Field.absoluteGaloisGroup.map f
abbrev Spec (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev FId (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

/- Section 1: `VariableChange` invariance of `Sha[2]` and short integral models -/

section VariableChange

variable {F : Type*} [Field F]

abbrev tx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
abbrev ty (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_eq_iff (W : Affine F) (C : VariableChange F) (x y : F) :
    W.Equation (tx C x) (ty C x y) ↔ (C • W).Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  have hrel : ty C x y ^ 2 + W.a₁ * tx C x * ty C x y + W.a₃ * ty C x y -
      (tx C x ^ 3 + W.a₂ * tx C x ^ 2 + W.a₄ * tx C x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_ns_iff (W : Affine F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.Nonsingular (tx C x) (ty C x y) ↔ (C • W).Nonsingular x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular]; exact vc_eq_iff W C x y

lemma vc_negY (W : Affine F) (C : VariableChange F) (x y : F) :
    W.negY (tx C x) (ty C x y) = ty C x ((C • W).negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [tx, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring

lemma vc_slope (W : Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) = (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    subst hy12
    have hden : y₁ - (C • W).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    set D := 2 * (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * (W.a₁ + 2 * C.s) * x₁ + (W.a₃ + C.r * W.a₁ + 2 * C.t)
    have h2 : y₁ - (C • W).negY x₁ y₁ = D / (C.u : F) ^ 3 := by
      simp only [D, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have hd : D ≠ 0 := fun h0 => hden (by rw [h2, h0, zero_div])
    have hy' : ty C x₁ y₁ ≠ W.negY (tx C x₁) (ty C x₁ y₁) := fun heq => hden <| by
      rw [vc_negY] at heq
      exact (mul_eq_zero.mp (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) = 0 by
        simp only [ty] at heq; linear_combination heq)).resolve_left (pow_ne_zero 3 hu)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, vc_negY, h2]
    have h1 : ty C x₁ y₁ - ty C x₁ ((C • W).negY x₁ y₁) = D := by
      simp only [D, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have h3 : 3 * tx C x₁ ^ 2 + 2 * W.a₂ * tx C x₁ + W.a₄ - W.a₁ * ty C x₁ y₁ =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) + C.s * D := by
      simp only [D, tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [h1, h3]; field_simp [hu, hd]
  · have hx' : tx C x₁ ≠ tx C x₂ := fun heq => hx <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at heq; linear_combination heq)).resolve_left (pow_ne_zero 2 hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, show tx C x₁ - tx C x₂ = (C.u : F) ^ 2 * (x₁ - x₂) by simp only [tx]; ring]
    simp only [ty]; field_simp [hu, sub_ne_zero.mpr hx]; ring

noncomputable def vcPointHom (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    (C • W).Point →+ W.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (tx C x) (ty C x y) ((vc_ns_iff W C x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => simp only [← Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp only [← Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [Point.add_of_Y_eq rfl rfl, Point.add_of_Y_eq rfl (vc_negY W C x₁ y₂).symm]; rfl
        · have hxy' : ¬(tx C x₁ = tx C x₂ ∧ ty C x₁ y₁ = W.negY (tx C x₂) (ty C x₂ y₂)) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at hx; linear_combination hx)).resolve_left (pow_ne_zero 2 hu)
            subst hx'; rw [vc_negY] at hy
            exact hxy ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₂) = 0 by
                simp only [ty] at hy; linear_combination hy)).resolve_left (pow_ne_zero 3 hu)⟩
          rw [Point.add_some hxy, Point.add_some hxy']
          dsimp only; rw [Point.some.injEq, vc_slope W C h₁.1 h₂.1 hxy]
          set m := (C • W).slope x₁ x₂ y₁ y₂
          have hX : tx C ((C • W).addX x₁ x₂ m) = W.addX (tx C x₁) (tx C x₂) ((C.u : F) * m + C.s) := by
            simp only [tx, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
          refine ⟨hX, ?_⟩
          rw [addY, addY, ← hX, show W.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u : F) * m + C.s) =
            ty C ((C • W).addX x₁ x₂ m) ((C • W).negAddY x₁ x₂ y₁ m) by simp only [negAddY, ← hX, tx, ty]; ring, vc_negY]

noncomputable def vcPointMap (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂) :
    W₂.Point →+ W₁.Point := hW ▸ vcPointHom W₁ C

lemma vcPointMap_some (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂)
    (x y : F) (h : W₂.Nonsingular x y) :
    vcPointMap W₁ W₂ C hW (.some x y h) = .some (tx C x) (ty C x y) ((vc_ns_iff W₁ C x y).mpr (hW ▸ h)) := by
  subst hW; rfl

noncomputable def vcTopRepHom (E₁ E₂ : Affine ℚ) [E₁.IsElliptic] [E₂.IsElliptic] (C : VariableChange ℚ) (hC : C • E₁ = E₂) :
    E₂.galoisRepresentation ⟶ E₁.galoisRepresentation := by
  have : (E₁⁄(AlgebraicClosure ℚ)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  let CK := C.baseChange (AlgebraicClosure ℚ)
  have hsmul : CK • (E₁⁄(AlgebraicClosure ℚ)) = E₂⁄(AlgebraicClosure ℚ) :=
    (WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AlgebraicClosure ℚ)) hC)
  let A := E₂.galoisRepresentation; let B := E₁.galoisRepresentation
  let e0 := vcPointMap (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ)) CK hsmul
  let e : A →+ B := ⟨⟨e0, e0.map_zero⟩, e0.map_add⟩
  have : DiscreteTopology A := ⟨rfl⟩
  let fCLM : A →L[ℤ] B := ⟨e.toIntLinearMap, continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ Gℚ) (X := A) (Y := B) ⟨fCLM, fun σ => ?_⟩
  ext P; cases P with
  | zero => change e0 (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (e0 0); rw [map_zero, map_zero, map_zero]
  | some x y h =>
    let φ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ := σ.toAlgHom
    change e0 (Point.map φ (.some x y h)) = Point.map φ (e0 (.some x y h))
    have h1 := vcPointMap_some (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ)) CK hsmul x y h
    dsimp only [e0]; rw [Point.map_some, vcPointMap_some, h1, Point.map_some, Point.some.injEq]
    simp only [tx, ty, map_add, map_mul, map_pow, show φ (CK.u : AlgebraicClosure ℚ) = (CK.u : AlgebraicClosure ℚ) from φ.commutes (C.u : ℚ),
      show φ CK.r = CK.r from φ.commutes C.r, show φ CK.s = CK.s from φ.commutes C.s,
      show φ CK.t = CK.t from φ.commutes C.t, and_self]

lemma vcTopRepHom_some (E₁ E₂ : Affine ℚ) [E₁.IsElliptic] [E₂.IsElliptic] (C : VariableChange ℚ) (hC : C • E₁ = E₂)
    (x y : AlgebraicClosure ℚ) (h : (E₂⁄(AlgebraicClosure ℚ)).Nonsingular x y) :
    ∃ h', (vcTopRepHom E₁ E₂ C hC).hom (Point.some x y h : E₂.galoisRepresentation) =
      Point.some (tx (C.baseChange (AlgebraicClosure ℚ)) x) (ty (C.baseChange (AlgebraicClosure ℚ)) x y) h' := by
  have : (E₁⁄(AlgebraicClosure ℚ)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  exact ⟨_, vcPointMap_some (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ)) (C.baseChange (AlgebraicClosure ℚ))
    ((WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AlgebraicClosure ℚ)) hC)) x y h⟩

def resIdHom {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X Y : TopRep ℤ H} (u : X ⟶ Y) :
    TopRep.res (ContinuousMonoidHom.id H : H →* H) X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep ℤ H) (X := TopRep.res (ContinuousMonoidHom.id H : H →* H) X) (Y := Y) u.hom

lemma finite_sha2_of_vc (E : Affine ℚ) [E.IsElliptic] (C : VariableChange ℚ)
    (h : Finite {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0}) :
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := by
  have : (C • E).IsElliptic := inferInstance
  let f := vcTopRepHom (C • E) E C⁻¹ (inv_smul_smul C E)
  let g := vcTopRepHom E (C • E) C rfl
  have hgf : ∀ P : E.galoisRepresentation, g.hom (f.hom P) = P := fun P => by
    cases P with
    | zero => change g.hom (f.hom 0) = 0; simp
    | some x y h =>
      obtain ⟨h1, hh1⟩ := vcTopRepHom_some (C • E) E C⁻¹ (inv_smul_smul C E) x y h
      obtain ⟨h2, hh2⟩ := vcTopRepHom_some E (C • E) C rfl _ _ h1
      rw [hh1, hh2]; refine (Point.some.injEq _ _ _ _ _ _).mpr ?_
      let CK := C.baseChange (AlgebraicClosure ℚ)
      have hinv : C⁻¹.baseChange (AlgebraicClosure ℚ) = CK⁻¹ := (VariableChange.mapHom _).map_inv C
      change tx CK (tx (C⁻¹.baseChange (AlgebraicClosure ℚ)) x) = x ∧
        ty CK (tx (C⁻¹.baseChange (AlgebraicClosure ℚ)) x) (ty (C⁻¹.baseChange (AlgebraicClosure ℚ)) x y) = y
      rw [hinv, VariableChange.inv_def]; simp only [tx, ty, val_inv_eq_inv_val]
      constructor <;> (field_simp [CK.u.ne_zero]; ring)
  let F1 := ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resIdHom f) 1
  let G1 := ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resIdHom g) 1
  have hGF : CategoryStruct.comp F1 G1 = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_id]; congr 1; ext P; exact hgf P
  have hsha : ∀ x : E.tateShafarevich, F1.hom x.1 ∈ (C • E).tateShafarevich := fun x => by
    have hnat : ∀ (L : Type) [Field L] [Algebra ℚ L],
        (ContinuousCohomology.map (gMap (algebraMap ℚ L)) (𝟙 _) 1).hom x.1 = 0 →
        (ContinuousCohomology.map (gMap (algebraMap ℚ L)) (𝟙 _) 1).hom (F1.hom x.1) = 0 := fun L _ _ hx0 => by
      let φ := gMap (algebraMap ℚ L)
      have hcomm : CategoryStruct.comp F1 (ContinuousCohomology.map φ (𝟙 _) 1) =
          CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 _) 1)
            (ContinuousCohomology.map (ContinuousMonoidHom.id _) (resIdHom ((resFunctor (φ : Gal L →* Gℚ)).map f)) 1) := by
        rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]; congr 1
      have hc := congr_hom hcomm x.1; simp only [ConcreteCategory.comp_apply] at hc; rw [hc, hx0, map_zero]
    exact ⟨(mem_tateShafarevich _ _ _ _).mpr fun v => hnat v.Completion ((mem_tateShafarevich _ _ _ _).mp x.2.1 v),
      (mem_tateShafarevich _ _ _ _).mpr fun v => hnat (v.adicCompletion ℚ) ((mem_tateShafarevich _ _ _ _).mp x.2.2 v)⟩
  refine Finite.of_injective (fun x : {x : E.tateShafarevich // (2 : ℕ) • x = 0} =>
      (⟨⟨F1.hom x.1.1, hsha x.1⟩, Subtype.ext (by
        change (2 : ℕ) • F1.hom x.1.1 = 0
        rw [← map_nsmul, show (2 : ℕ) • x.1.1 = 0 from congrArg Subtype.val x.2, map_zero])⟩ :
      {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0})) fun x₁ x₂ h12 => Subtype.ext (Subtype.ext ?_)
  have h1 := congr_hom hGF x₁.1.1; have h2 := congr_hom hGF x₂.1.1
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2
  exact h1.symm.trans ((congrArg G1.hom (congrArg (fun z => z.1.1) h12)).trans h2)

lemma exists_short_integral_model (E : Affine ℚ) [E.IsElliptic] :
    ∃ (C : VariableChange ℚ) (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • E = (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ) := by
  let C₁ : VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩; let E₁ := C₁ • E
  have h1a1 : E₁.a₁ = 0 := by simp [E₁, C₁, variableChange_def]; ring
  have h1a3 : E₁.a₃ = 0 := by simp [E₁, C₁, variableChange_def]; ring
  let C₂ : VariableChange ℚ := ⟨1, -E₁.a₂ / 3, 0, 0⟩; let E₂ := C₂ • E₁
  have h2a1 : E₂.a₁ = 0 := by simp [E₂, C₂, variableChange_def, h1a1]
  have h2a2 : E₂.a₂ = 0 := by simp [E₂, C₂, variableChange_def, h1a1]; ring
  have h2a3 : E₂.a₃ = 0 := by simp [E₂, C₂, variableChange_def, h1a1, h1a3]
  let d : ℕ := E₂.a₄.den * E₂.a₆.den
  let u : ℚˣ := Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos E₂.a₄.pos E₂.a₆.pos).ne'))
  let C₃ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  let A : ℤ := E₂.a₄.num * (E₂.a₄.den : ℤ) ^ 3 * (E₂.a₆.den : ℤ) ^ 4
  let B : ℤ := E₂.a₆.num * (E₂.a₄.den : ℤ) ^ 6 * (E₂.a₆.den : ℤ) ^ 5
  have hA : (d : ℚ) ^ 4 * E₂.a₄ = (A : ℚ) := by simp only [d, A]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hB : (d : ℚ) ^ 6 * E₂.a₆ = (B : ℚ) := by simp only [d, B]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  let C := C₃ * C₂ * C₁
  have hCE : C • E = (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ) := by
    rw [show C • E = C₃ • E₂ by simp [C, E₂, E₁, mul_smul]]
    ext <;> simp [C₃, variableChange_def, h2a1, h2a2, h2a3, u, hA, hB]
  refine ⟨C, A, B, fun h0 => ?_, hCE⟩
  have hne : (C • E).Δ ≠ 0 := ((C • E).isElliptic_iff.mp inferInstance).ne_zero
  rw [hCE] at hne; apply hne
  have hq : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = 0 := by exact_mod_cast h0
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; linear_combination -16 * hq

end VariableChange

/- Section 2: Short Weierstrass 2-descent algebra -/

section ShortWeierstrass

variable (A B : ℤ)

abbrev curve : Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩

structure RootTriple where
  e₁ : Kbar
  e₂ : Kbar
  e₃ : Kbar
  h12 : e₁ ≠ e₂
  h13 : e₁ ≠ e₃
  h23 : e₂ ≠ e₃
  hsum : e₁ + e₂ + e₃ = 0
  hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar)
  hB : e₁ * e₂ * e₃ = -(B : Kbar)

lemma curve_bc : (curve A B)⁄Kbar = (⟨0, 0, 0, (A : Kbar), (B : Kbar)⟩ : Affine Kbar) := by
  ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma eq_short (x y : Kbar) :
    ((curve A B)⁄Kbar).Equation x y ↔ y ^ 2 = x ^ 3 + (A : Kbar) * x + (B : Kbar) := by
  rw [equation_iff, curve_bc]; simp

lemma negY_short (x y : Kbar) : ((curve A B)⁄Kbar).negY x y = -y := by rw [negY, curve_bc]; simp

lemma curve_Δ_ne (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : ((curve A B)⁄Kbar).Δ ≠ 0 := by
  rw [curve_bc]; simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) ≠ 0 := by exact_mod_cast hΔ
  convert mul_ne_zero (by norm_num : (-16 : Kbar) ≠ 0) hcast using 1; push_cast; ring

lemma ns_short (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (x y : Kbar) :
    ((curve A B)⁄Kbar).Nonsingular x y ↔ y ^ 2 = x ^ 3 + (A : Kbar) * x + (B : Kbar) := by
  rw [← eq_short]; exact (equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne A B hΔ)).symm

lemma exists_root_deg {p : Polynomial Kbar} {n : ℕ} (hp : p.natDegree = n) (hn : n ≠ 0 := by decide) :
    ∃ x, p.eval x = 0 :=
  IsAlgClosed.exists_root p <| by
    rw [degree_eq_natDegree (fun h => hn (by rw [h, natDegree_zero] at hp; exact hp.symm)), hp]; exact_mod_cast hn

lemma exists_cubic_roots (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : Nonempty (RootTriple A B) := by
  obtain ⟨e₁, he₁⟩ := exists_root_deg (p := X ^ 3 + C (A : Kbar) * X + C (B : Kbar)) (n := 3) (by compute_degree!)
  have hpe₁ : e₁ ^ 3 + (A : Kbar) * e₁ + (B : Kbar) = 0 := by simpa using he₁
  obtain ⟨e₂, he₂⟩ := exists_root_deg (p := X ^ 2 + C e₁ * X + C (e₁ ^ 2 + (A : Kbar))) (n := 2) (by compute_degree!)
  have hqe₂ : e₂ ^ 2 + e₁ * e₂ + e₁ ^ 2 + (A : Kbar) = 0 := by
    have : e₂ ^ 2 + e₁ * e₂ + (e₁ ^ 2 + (A : Kbar)) = 0 := by simpa using he₂
    linear_combination this
  let e₃ : Kbar := -(e₁ + e₂)
  have hA : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : Kbar) := by dsimp [e₃]; linear_combination -hqe₂
  have hB : e₁ * e₂ * e₃ = -(B : Kbar) := by dsimp [e₃]; linear_combination hpe₁ - e₁ * hqe₂
  have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) ≠ 0 := by exact_mod_cast hΔ
  have hdisc : ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = -((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) := by
    push_cast; rw [← hA, show (B : Kbar) = -(e₁ * e₂ * e₃) by linear_combination hB]; dsimp [e₃]; ring
  have hne : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := fun h0 => hcast <| by
    rw [h0, zero_pow two_ne_zero] at hdisc; linear_combination hdisc
  exact ⟨⟨e₁, e₂, e₃, sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    sub_ne_zero.mp (right_ne_zero_of_mul hne), by ring, hA, hB⟩⟩

lemma cubic_factored (R : RootTriple A B) (x : Kbar) :
    x ^ 3 + (A : Kbar) * x + (B : Kbar) = (x - R.e₁) * (x - R.e₂) * (x - R.e₃) := by
  linear_combination x ^ 2 * R.hsum - x * R.hA + R.hB

lemma surj_two (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Function.Surjective (fun P : ((curve A B)⁄Kbar).Point => (2 : ℕ) • P) := by
  rintro (_ | ⟨x₀, y₀, h₀⟩)
  · exact ⟨0, by change (2 : ℕ) • (0 : ((curve A B)⁄Kbar).Point) = 0; rw [two_nsmul, zero_add]⟩
  · let f : Polynomial Kbar := X ^ 4 - C (4 * x₀) * X ^ 3 - C (2 * (A : Kbar)) * X ^ 2 -
      C (8 * (B : Kbar) + 4 * (A : Kbar) * x₀) * X + C ((A : Kbar) ^ 2 - 4 * (B : Kbar) * x₀)
    obtain ⟨x, hx⟩ := exists_root_deg (p := f) (n := 4) (by dsimp [f]; compute_degree!)
    have hfx : x ^ 4 - 4 * x₀ * x ^ 3 - 2 * (A : Kbar) * x ^ 2 -
        (8 * (B : Kbar) + 4 * (A : Kbar) * x₀) * x + ((A : Kbar) ^ 2 - 4 * (B : Kbar) * x₀) = 0 := by
      simpa [f] using hx
    obtain ⟨y, hy⟩ := exists_root_deg (p := X ^ 2 - C (x ^ 3 + (A : Kbar) * x + (B : Kbar))) (n := 2) (by compute_degree!)
    have hy2 : y ^ 2 = x ^ 3 + (A : Kbar) * x + (B : Kbar) := by
      have : y ^ 2 - (x ^ 3 + (A : Kbar) * x + (B : Kbar)) = 0 := by simpa using hy
      linear_combination this
    have hns : ((curve A B)⁄Kbar).Nonsingular x y := (ns_short A B hΔ x y).mpr hy2
    have hy0 : y ≠ 0 := fun h0 => (by exact_mod_cast hΔ : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : Kbar) ≠ 0) <| by
      have hx3 : x ^ 3 + (A : Kbar) * x + (B : Kbar) = 0 := by rw [← hy2, h0]; ring
      have h3x2 : 3 * x ^ 2 + (A : Kbar) = 0 := sq_eq_zero_iff.mp <| by
        linear_combination hfx + (8 * x + 4 * x₀) * hx3
      push_cast; linear_combination (27 * (B : Kbar) - 27 * x ^ 3 - 27 * (A : Kbar) * x) * hx3 +
        (9 * x ^ 4 + 15 * (A : Kbar) * x ^ 2 + 4 * (A : Kbar) ^ 2) * h3x2
    have hy_ne : y ≠ ((curve A B)⁄Kbar).negY x y := fun e => hy0 <| by
      rw [negY_short] at e; exact (mul_eq_zero.mp (show (2 : Kbar) * y = 0 by linear_combination e)).resolve_left (by norm_num)
    let P : ((curve A B)⁄Kbar).Point := .some x y hns
    have h2P : (2 : ℕ) • P = .some _ _ (nonsingular_add hns hns fun h => hy_ne h.2) := by
      rw [two_nsmul, Point.add_self_of_Y_ne hy_ne]
    have haddX : ((curve A B)⁄Kbar).addX x x (((curve A B)⁄Kbar).slope x x y y) = x₀ := by
      rw [addX, slope_of_Y_ne rfl hy_ne, negY_short, curve_bc]
      simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
      rw [show y + y = 2 * y by ring]; field_simp [mul_ne_zero (by norm_num : (2 : Kbar) ≠ 0) hy0]
      linear_combination hfx - (8 * x + 4 * x₀) * hy2
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := (2 : ℕ) • P) (Q := .some x₀ y₀ h₀) (by
        rw [h2P, Point.xRep_some, Point.xRep_some, haddX]) with e | e
    · exact ⟨P, e⟩
    · exact ⟨-P, by dsimp; rw [two_nsmul, ← neg_add, ← two_nsmul, e, neg_neg]⟩

lemma two_torsion_cases (R : RootTriple A B) (T : ((curve A B)⁄Kbar).Point) (hT : (2 : ℕ) • T = 0) :
    T = 0 ∨ (∃ h, T = .some R.e₁ 0 h) ∨ (∃ h, T = .some R.e₂ 0 h) ∨ (∃ h, T = .some R.e₃ 0 h) := by
  cases T with
  | zero => exact Or.inl rfl
  | some x y h =>
    have hneg : Point.some x y h = -(Point.some x y h) :=
      eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hT)
    rw [Point.neg_some, Point.some.injEq, negY_short] at hneg
    have hy0 : y = 0 := (mul_eq_zero.mp (show (2 : Kbar) * y = 0 by linear_combination hneg.2)).resolve_left (by norm_num)
    have hcub : (x - R.e₁) * (x - R.e₂) * (x - R.e₃) = 0 := by
      have heq := (eq_short A B x y).mp h.1
      rw [hy0, zero_pow two_ne_zero, cubic_factored A B R] at heq; exact heq.symm
    rcases mul_eq_zero.mp hcub with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hx := sub_eq_zero.mp h1; subst hx hy0; exact Or.inr (Or.inl ⟨h, rfl⟩)
      · have hx := sub_eq_zero.mp h2; subst hx hy0; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · have hx := sub_eq_zero.mp h3; subst hx hy0; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))

lemma fix_two_torsion (R : RootTriple A B) (σ : Gℚ)
    (hσ : σ.toAlgHom R.e₁ = R.e₁ ∧ σ.toAlgHom R.e₂ = R.e₂ ∧ σ.toAlgHom R.e₃ = R.e₃)
    (T : (curve A B).galoisRepresentation) (hT : (2 : ℕ) • T = 0) :
    (curve A B).galoisRepresentation.ρ σ T = T := by
  rcases two_torsion_cases A B R T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rfl
  · change Point.map σ.toAlgHom (.some R.e₁ 0 h) = .some R.e₁ 0 h; rw [Point.map_some]; simp [hσ.1]
  · change Point.map σ.toAlgHom (.some R.e₂ 0 h) = .some R.e₂ 0 h; rw [Point.map_some]; simp [hσ.2.1]
  · change Point.map σ.toAlgHom (.some R.e₃ 0 h) = .some R.e₃ 0 h; rw [Point.map_some]; simp [hσ.2.2]

noncomputable def chi1 (e₁ : Kbar) (T : ((curve A B)⁄Kbar).Point) : ℤˣ :=
  match T with | .zero => 1 | .some x _ _ => if x = e₁ then 1 else -1

noncomputable abbrev chi1K (e₁ : Kbar) (T : ((curve A B)⁄Kbar).Point) : Kbar := ((chi1 A B e₁ T : ℤ) : Kbar)

lemma chi1K_ne_zero (e₁ : Kbar) (T : ((curve A B)⁄Kbar).Point) : chi1K A B e₁ T ≠ 0 := by
  cases T with
  | zero => simp [chi1K, chi1]
  | some x _ _ => simp only [chi1K, chi1]; split_ifs <;> norm_num

lemma chi1_add (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (R : RootTriple A B)
    {T₁ T₂ : ((curve A B)⁄Kbar).Point} (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0) :
    chi1 A B R.e₁ (T₁ + T₂) = chi1 A B R.e₁ T₁ * chi1 A B R.e₁ T₂ := by
  have hadd : ∀ {a b c : Kbar} (hab : a ≠ b) (_ : a + b + c = 0)
      (ha : ((curve A B)⁄Kbar).Nonsingular a 0) (hb : ((curve A B)⁄Kbar).Nonsingular b 0)
      (hc : ((curve A B)⁄Kbar).Nonsingular c 0),
      Point.some a 0 ha + Point.some b 0 hb = Point.some c 0 hc := fun {a b c} hab hsum' ha hb hc => by
    rw [Point.add_some (fun h => hab h.1), Point.some.injEq]
    have hsl : ((curve A B)⁄Kbar).slope a b 0 0 = 0 := by rw [slope_of_X_ne hab]; simp
    exact ⟨by rw [addX, hsl, curve_bc]; simp; linear_combination -hsum', by rw [addY, negAddY, hsl, negY_short]; simp⟩
  have hns : ∀ e : Kbar, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → ((curve A B)⁄Kbar).Nonsingular e 0 := fun e he => by
    rw [ns_short A B hΔ, cubic_factored A B R]; rcases he with rfl | rfl | rfl <;> ring
  have h1 := hns R.e₁ (Or.inl rfl); have h2 := hns R.e₂ (Or.inr (Or.inl rfl)); have h3 := hns R.e₃ (Or.inr (Or.inr rfl))
  have hself : ∀ T : ((curve A B)⁄Kbar).Point, (2 : ℕ) • T = 0 → T + T = 0 := fun T hT => by simpa [two_nsmul] using hT
  rcases two_torsion_cases A B R T₁ hT₁ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases two_torsion_cases A B R T₂ hT₂ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals
    try first
      | rw [hself _ hT₁]
      | rw [hadd R.h12 R.hsum _ _ h3]
      | rw [hadd R.h13 (by linear_combination R.hsum) _ _ h2]
      | rw [hadd R.h12.symm (by linear_combination R.hsum) _ _ h3]
      | rw [hadd R.h23 (by linear_combination R.hsum) _ _ h1]
      | rw [hadd R.h13.symm (by linear_combination R.hsum) _ _ h2]
      | rw [hadd R.h23.symm (by linear_combination R.hsum) _ _ h1]
    simp [chi1, R.h12.symm, R.h13.symm]

lemma eq_of_chi1_eq (R : RootTriple A B) {T₁ T₂ : ((curve A B)⁄Kbar).Point}
    (hT₁ : (2 : ℕ) • T₁ = 0) (hT₂ : (2 : ℕ) • T₂ = 0)
    (h1 : chi1 A B R.e₁ T₁ = chi1 A B R.e₁ T₂) (h2 : chi1 A B R.e₂ T₁ = chi1 A B R.e₂ T₂) : T₁ = T₂ := by
  rcases two_torsion_cases A B R T₁ hT₁ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases two_torsion_cases A B R T₂ hT₂ with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals first | rfl | (simp [chi1, R.h12, R.h12.symm, R.h13.symm, R.h23.symm] at h1 h2)

lemma r1_identities (R : RootTriple A B) {xQ yQ xP yP : Kbar}
    (hQ : ((curve A B)⁄Kbar).Nonsingular xQ yQ) (hP : ((curve A B)⁄Kbar).Nonsingular xP yP)
    (h2Q : (2 : ℕ) • (Point.some xQ yQ hQ) = .some xP yP hP) :
    let r1 (x y : Kbar) := ((x - R.e₁) ^ 2 - (R.e₁ - R.e₂) * (R.e₁ - R.e₃)) / (2 * y)
    r1 xQ yQ ^ 2 = xP - R.e₁ ∧
    (xP = R.e₁ → (xQ - R.e₁) ^ 2 = (R.e₁ - R.e₂) * (R.e₁ - R.e₃)) ∧
    (∀ T : ((curve A B)⁄Kbar).Point, (2 : ℕ) • T = 0 →
      ∃ x' y' h', Point.some xQ yQ hQ + T = .some x' y' h' ∧
        r1 x' y' = chi1K A B R.e₁ T * r1 xQ yQ ∧
        (xP = R.e₁ → x' - R.e₁ = chi1K A B R.e₁ T * (xQ - R.e₁))) := by
  intro r1
  have hyQ : yQ ≠ 0 := fun h0 => Point.some_ne_zero _ <|
    h2Q.symm.trans (by rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [negY_short, h0, neg_zero]))
  have h2yQ : (2 : Kbar) * yQ ≠ 0 := mul_ne_zero (by norm_num) hyQ
  have hyQ2 : yQ ^ 2 = (xQ - R.e₁) * (xQ - R.e₂) * (xQ - R.e₃) := by
    rw [← cubic_factored A B R]; exact (eq_short A B xQ yQ).mp hQ.1
  have hxQ1 : xQ ≠ R.e₁ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx]; ring))
  have hxQ2 : xQ ≠ R.e₂ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx]; ring))
  have hxQ3 : xQ ≠ R.e₃ := fun hx => hyQ (sq_eq_zero_iff.mp (by rw [hyQ2, hx]; ring))
  have hxP_eq : xP = ((3 * xQ ^ 2 + (A : Kbar)) / (2 * yQ)) ^ 2 - 2 * xQ := by
    have hne : ¬(xQ = xQ ∧ yQ = ((curve A B)⁄Kbar).negY xQ yQ) := by
      rw [negY_short]; rintro ⟨_, h⟩
      exact hyQ ((mul_eq_zero.mp (show (2 : Kbar) * yQ = 0 by linear_combination h)).resolve_left (by norm_num))
    rw [two_nsmul, Point.add_some hne, Point.some.injEq] at h2Q
    rw [← h2Q.1, addX, slope_of_Y_ne rfl (fun h => hne ⟨rfl, h⟩), negY_short, curve_bc]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
    rw [show yQ + yQ = 2 * yQ by ring]; ring
  have hr1_sq : r1 xQ yQ ^ 2 = xP - R.e₁ := by
    rw [hxP_eq]; dsimp [r1]; field_simp [h2yQ]
    have he3 : R.e₃ = -(R.e₁ + R.e₂) := by linear_combination R.hsum
    rw [← R.hA]; rw [he3] at hyQ2 ⊢; linear_combination 4 * (2 * xQ + R.e₁) * hyQ2
  have hu1 : xP = R.e₁ → (xQ - R.e₁) ^ 2 = (R.e₁ - R.e₂) * (R.e₁ - R.e₃) := fun hxPe1 =>
    sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp (by rw [hr1_sq, hxPe1, sub_self]))).resolve_right h2yQ)
  have haddT : ∀ {a b c : Kbar} (ha : ((curve A B)⁄Kbar).Nonsingular a 0) (hxa : xQ ≠ a),
      a + b + c = 0 → yQ ^ 2 = (xQ - a) * (xQ - b) * (xQ - c) →
      ∃ h', Point.some xQ yQ hQ + .some a 0 ha =
        .some (a + (a - b) * (a - c) / (xQ - a)) (-((a - b) * (a - c) * yQ) / (xQ - a) ^ 2) h' := fun {a b c} ha hxa hsum' hy' => by
    have hne : ¬(xQ = a ∧ yQ = ((curve A B)⁄Kbar).negY a 0) := fun h => hxa h.1
    have hxa0 : xQ - a ≠ 0 := sub_ne_zero.mpr hxa
    have hsl : ((curve A B)⁄Kbar).slope xQ a yQ 0 = yQ / (xQ - a) := by rw [slope_of_X_ne hxa, sub_zero]
    have hx' : ((curve A B)⁄Kbar).addX xQ a (((curve A B)⁄Kbar).slope xQ a yQ 0) = a + (a - b) * (a - c) / (xQ - a) := by
      rw [addX, hsl, curve_bc]; simp only [zero_mul, add_zero, sub_zero]; field_simp [hxa0]
      have hc : c = -(a + b) := by linear_combination hsum'
      rw [hc] at hy' ⊢; linear_combination hy'
    have hy'' : ((curve A B)⁄Kbar).addY xQ a yQ (((curve A B)⁄Kbar).slope xQ a yQ 0) =
        -((a - b) * (a - c) * yQ) / (xQ - a) ^ 2 := by
      rw [addY, negAddY, negY_short, hx', hsl]; field_simp [hxa0]; ring
    exact ⟨by rw [← hx', ← hy'']; exact nonsingular_add hQ ha hne,
      by rw [Point.add_some hne, Point.some.injEq]; exact ⟨hx', hy''⟩⟩
  have hother : ∀ {b c : Kbar} (hb : ((curve A B)⁄Kbar).Nonsingular b 0),
      xQ ≠ b → b ≠ R.e₁ → b ≠ c → (R.e₁ - R.e₂) * (R.e₁ - R.e₃) = (R.e₁ - b) * (R.e₁ - c) →
      b + R.e₁ + c = 0 → yQ ^ 2 = (xQ - b) * (xQ - R.e₁) * (xQ - c) →
      ∃ x' y' h', Point.some xQ yQ hQ + .some b 0 hb = .some x' y' h' ∧
        r1 x' y' = chi1K A B R.e₁ (.some b 0 hb) * r1 xQ yQ ∧
        (xP = R.e₁ → x' - R.e₁ = chi1K A B R.e₁ (.some b 0 hb) * (xQ - R.e₁)) := fun hb hxb hb1 hbc hprod hs' hy' => by
    obtain ⟨h', hEq⟩ := haddT hb hxb hs' hy'
    refine ⟨_, _, h', hEq, ?_, fun hxPe1 => ?_⟩
    · simp only [r1, hprod, chi1K, chi1, hb1, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      field_simp [h2yQ, sub_ne_zero.mpr hxb, sub_ne_zero.mpr hb1, sub_ne_zero.mpr hbc]; ring
    · simp only [chi1K, chi1, hb1, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      field_simp [sub_ne_zero.mpr hxb]; linear_combination hu1 hxPe1 + hprod
  refine ⟨hr1_sq, hu1, fun T hT => ?_⟩
  rcases two_torsion_cases A B R T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨xQ, yQ, hQ, by simp, by simp [chi1K, chi1], fun _ => by simp [chi1K, chi1]⟩
  · obtain ⟨h', hEq⟩ := haddT h hxQ1 R.hsum hyQ2
    refine ⟨_, _, h', hEq, ?_, fun hxPe1 => ?_⟩
    · simp only [r1, chi1K, chi1, if_true, Units.val_one, Int.cast_one, one_mul]
      field_simp [h2yQ, sub_ne_zero.mpr hxQ1, sub_ne_zero.mpr R.h12, sub_ne_zero.mpr R.h13]; ring
    · simp only [chi1K, chi1, if_true, Units.val_one, Int.cast_one, one_mul]
      field_simp [sub_ne_zero.mpr hxQ1]; linear_combination -hu1 hxPe1
  · exact hother h hxQ2 R.h12.symm R.h23 rfl (by linear_combination R.hsum) (by linear_combination hyQ2)
  · exact hother (b := R.e₃) (c := R.e₂) h hxQ3 R.h13.symm R.h23.symm (by ring) (by linear_combination R.hsum) (by linear_combination hyQ2)

end ShortWeierstrass

/- Section 3: Continuous `H¹`, Kummer cocycles, and quadratic Kummer theory -/

section Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma homology1_api (A : TopRep.{0} ℤ G) :
    (∀ x : continuousCohomology 1 A, ∃ z : cocycles A 1, (π A 1).hom z = x) ∧
    (∀ z : cocycles A 1, (π A 1).hom z = 0 ↔
      ∃ f : (homogeneousCochains A).X 0, ((homogeneousCochains A).toCycles 0 1).hom f = z) ∧
    Function.Injective ((homogeneousCochains A).iCycles 1).hom := by
  let K := homogeneousCochains A; let φ := K.toCycles 0 1
  let h₁ := K.homologyIsCokernel 0 1 (by simp); let h₂ := TopModuleCat.isColimitCoker φ
  let iso := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have hπ : CategoryStruct.comp (K.homologyπ 1) iso.hom = TopModuleCat.cokerπ φ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  let isoK := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel 1 2 (by simp)) (TopModuleCat.isLimitKer (K.d 1 2))
  have hiK : CategoryStruct.comp isoK.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨fun x => ?_, fun z => ?_, fun z₁ z₂ h => ?_⟩
  · obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective φ (iso.hom x)
    exact ⟨z, (bijective_of_isIso iso.hom).1 <| (congr_hom hπ z).trans hz⟩
  · refine ⟨fun h0 => (Submodule.Quotient.mk_eq_zero (LinearMap.range φ.hom.toLinearMap)).mp ?_,
      fun ⟨f, hf⟩ => hf ▸ congr_hom (K.toCycles_comp_homologyπ 0 1) f⟩
    change TopModuleCat.cokerπ φ z = 0
    rw [← congr_hom hπ, ConcreteCategory.comp_apply]; change iso.hom ((π A 1).hom z) = 0; rw [h0, map_zero]
  · apply (bijective_of_isIso isoK.hom).1; apply Subtype.ext
    have h1 := congr_hom hiK z₁; have h2 := congr_hom hiK z₂; simp only [ConcreteCategory.comp_apply] at h1 h2
    exact h1.trans (h.trans h2.symm)

lemma cocycle1_apply_mul (A : TopRep.{0} ℤ G) (z : cocycles A 1) (σ τ : G) :
    let c := ((homogeneousCochains A).iCycles 1).hom z
    c.1 1 (σ * τ) = c.1 1 σ + A.ρ σ (c.1 1 τ) := by
  intro c
  have hc : ((homogeneousCochains A).d 1 2).hom c = 0 := by
    have := congr_hom ((homogeneousCochains A).iCycles_d 1 2) z; simp only [ConcreteCategory.comp_apply] at this; exact this
  have hd : ((d A 2).hom c.1) 1 σ (σ * τ) = 0 := by
    have h0 := congrArg Subtype.val hc; rw [homogeneousCochains.d_apply] at h0
    exact DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (DFunLike.ext_iff.1 h0 1) σ) (σ * τ)
  simp only [d_succ, d_zero, hom_sub, hom_ofHom, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.sub_apply] at hd
  have hinv : A.ρ σ (c.1 1 τ) = c.1 σ (σ * τ) := by
    simpa [mul_inv_cancel_left] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 σ) σ) (σ * τ)
  rw [hinv]; exact eq_add_of_sub_eq' (sub_eq_zero.mp hd).symm

lemma coboundary1_apply (A : TopRep.{0} ℤ G) (f : (homogeneousCochains A).X 0) (σ : G) :
    (((homogeneousCochains A).iCycles 1).hom (((homogeneousCochains A).toCycles 0 1).hom f)).1 1 σ =
      A.ρ σ (f.1 1) - f.1 1 := by
  have hd := congr_hom ((homogeneousCochains A).toCycles_i 0 1) f; simp only [ConcreteCategory.comp_apply] at hd
  rw [hd, homogeneousCochains.d_apply]
  have hinv : A.ρ σ (f.1 1) = f.1 σ := by simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (f.2 σ) σ
  rw [hinv]; simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply, coind₁ι_toFun, coind₁Map_toFun]

lemma cont_orbit (E : Affine ℚ) (Q : E.galoisRepresentation) :
    Continuous (fun σ : Gℚ => E.galoisRepresentation.ρ σ Q) := by
  let X := E.galoisRepresentation
  let : DiscreteTopology X := ⟨X.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  rw [continuous_discrete_rng]; intro R; rw [isOpen_iff_mem_nhds]; intro σ hσ
  cases Q with
  | zero =>
    filter_upwards with τ
    have h0 (g : Gℚ) : X.ρ g (0 : X) = 0 := map_zero _
    change X.ρ τ (0 : X) ∈ ({R} : Set _); rw [h0 τ]; exact h0 σ ▸ hσ
  | some x y h =>
    let F : IntermediateField ℚ Kbar := adjoin ℚ ({x, y} : Set _)
    have : FiniteDimensional ℚ F := finiteDimensional_adjoin fun z _ => ((isAlgebraic ℚ).isAlgebraic z).isIntegral
    let σ' : Gal(Kbar/ℚ) := σ
    refine Filter.mem_of_superset (((fixingSubgroup_isOpen F).leftCoset σ').mem_nhds
      ⟨1, F.fixingSubgroup.one_mem, mul_one σ'⟩) ?_
    rintro τ ⟨g, hg, rfl⟩; let g' : Gℚ := g
    have hgx : g x = x := hg ⟨x, subset_adjoin _ _ (Set.mem_insert _ _)⟩
    have hgy : g y = y := hg ⟨y, subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩
    have hs : X.ρ g' (Point.some x y h) = Point.some x y h := by change Point.some (g x) (g y) _ = _; congr 1
    change X.ρ (σ * g') (Point.some x y h) ∈ ({R} : Set _)
    rw [map_mul]; change X.ρ σ (X.ρ g' (Point.some x y h)) ∈ ({R} : Set _); rw [hs]; exact hσ

structure CocycleData (A B : ℤ) where
  z : Gℚ → (curve A B).galoisRepresentation
  mul : ∀ σ τ, z (σ * τ) = z σ + (curve A B).galoisRepresentation.ρ σ (z τ)
  two : ∀ σ, (2 : ℕ) • z σ = 0
  loc : ∀ v : Spec ℚ, ∃ Qv : (curve A B).galoisRepresentation,
    ∀ τ : Gal (v.adicCompletion ℚ),
      let σ := gMap (algebraMap ℚ (v.adicCompletion ℚ)) τ
      z σ = (curve A B).galoisRepresentation.ρ σ Qv - Qv

lemma sha_two_torsion_to_cocycle (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let E := curve A B
    ∃ Z : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → CocycleData A B,
      Function.Injective (fun x => (Z x).z) ∧ ∀ x, Continuous (Z x).z := by
  intro E
  let X := E.galoisRepresentation; let K := homogeneousCochains X; let φ := K.toCycles 0 1
  obtain ⟨hsurj, hker, hinj⟩ := homology1_api X
  have hlift : ∀ x : {x : E.tateShafarevich // (2 : ℕ) • x = 0},
      ∃ z : cocycles X 1, (π X 1).hom z = x.1.1 ∧ (2 : ℕ) • z = 0 := fun x => by
    obtain ⟨z₀, hz₀⟩ := hsurj x.1.1
    obtain ⟨b, hb⟩ := (hker ((2 : ℕ) • z₀)).mp (by rw [map_nsmul, hz₀]; exact congrArg Subtype.val x.2)
    obtain ⟨Q, hQ⟩ := surj_two A B hΔ (b.1 1)
    let Q' : X := Q; have hQ' : (2 : ℕ) • Q' = b.1 1 := hQ
    let bQ : K.X 0 := ⟨⟨fun σ => X.ρ σ Q', cont_orbit E Q'⟩, fun g => by
      ext σ; change X.ρ g (X.ρ (g⁻¹ * σ) Q') = X.ρ σ Q'
      rw [← show X.ρ (g * (g⁻¹ * σ)) Q' = X.ρ g (X.ρ (g⁻¹ * σ) Q') by rw [map_mul]; rfl, mul_inv_cancel_left]⟩
    have hbQ : (2 : ℕ) • bQ = b := by
      apply Subtype.ext; ext σ
      have hbσ : X.ρ σ (b.1 (σ⁻¹ * σ)) = b.1 σ := DFunLike.congr_fun (b.2 σ) σ
      rw [inv_mul_cancel] at hbσ; change (2 : ℕ) • X.ρ σ Q' = b.1 σ; rw [← map_nsmul, hQ', hbσ]
    have hc : (π X 1).hom (φ.hom bQ) = 0 := congr_hom (K.toCycles_comp_homologyπ 0 1) bQ
    exact ⟨z₀ - φ.hom bQ, by rw [map_sub, hz₀, hc, sub_zero], by rw [smul_sub, ← map_nsmul, hbQ, hb, sub_self]⟩
  let zOf := fun x => choose (hlift x)
  have hzπ : ∀ x, (π X 1).hom (zOf x) = x.1.1 := fun x => (choose_spec (hlift x)).1
  have hz2 : ∀ x, (2 : ℕ) • zOf x = 0 := fun x => (choose_spec (hlift x)).2
  let Z : {x : E.tateShafarevich // (2 : ℕ) • x = 0} → CocycleData A B := fun x =>
    { z := fun σ => ((K.iCycles 1).hom (zOf x)).1 1 σ
      mul := cocycle1_apply_mul X (zOf x)
      two := fun σ => by have h := congrArg (fun z => ((K.iCycles 1).hom z).1 1 σ) (hz2 x); rw [map_nsmul, map_zero] at h; exact h
      loc := fun v => by
        let φv := gMap (algebraMap ℚ (v.adicCompletion ℚ))
        let Xv := TopRep.res (φv : Gal (v.adicCompletion ℚ) →* Gℚ) X
        have hresπ : (π Xv 1).hom ((cocyclesMap φv (𝟙 Xv) 1).hom (zOf x)) = 0 := by
          have hnat := congr_hom (π_map φv (𝟙 Xv) 1) (zOf x); simp only [ConcreteCategory.comp_apply] at hnat
          rw [← hnat, hzπ x]; exact (mem_tateShafarevich _ _ _ _).mp x.1.2.2 v
        obtain ⟨fv, hfv⟩ := (homology1_api Xv).2.1 _ |>.mp hresπ
        refine ⟨fv.1 1, fun τ => ?_⟩
        have hpt := congrArg (fun z : cocycles Xv 1 => (((homogeneousCochains Xv).iCycles 1).hom z).1 1 τ) hfv
        rw [coboundary1_apply Xv fv τ] at hpt
        have hcomm := congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φv (𝟙 Xv)) 1) (zOf x)
        simp only [ConcreteCategory.comp_apply] at hcomm
        have hres := congrArg (fun c : (homogeneousCochains Xv).X 1 => c.1 1 τ) hcomm
        have hres2 : (((cochainsMap φv (𝟙 Xv)).f 1).hom ((K.iCycles 1).hom (zOf x))).1 1 τ =
            ((K.iCycles 1).hom (zOf x)).1 1 (φv τ) := by change ((K.iCycles 1).hom (zOf x)).1 (φv 1) (φv τ) = _; rw [map_one]
        exact (hpt.trans (hres.trans hres2)).symm }
  refine ⟨Z, fun x₁ x₂ heq => Subtype.ext (Subtype.ext ?_), fun x => (((K.iCycles 1).hom (zOf x)).1 1).continuous⟩
  have hci : (K.iCycles 1).hom (zOf x₁) = (K.iCycles 1).hom (zOf x₂) := by
    apply Subtype.ext; ext g₁ g₂
    have heq' : ∀ c : K.X 1, X.ρ g₁ (c.1 1 (g₁⁻¹ * g₂)) = c.1 g₁ g₂ := fun c => by
      simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 g₁) g₁) g₂
    rw [← heq', ← heq']; exact congrArg (X.ρ g₁) (congrFun heq (g₁⁻¹ * g₂))
  rw [← hzπ x₁, ← hzπ x₂, hinj hci]

lemma quadratic_kummer (K : IntermediateField ℚ Kbar) [FiniteDimensional ℚ K]
    (ψ : K.fixingSubgroup →* ℤˣ) (hψ_open : IsOpen {τ : K.fixingSubgroup | ψ τ = 1}) :
    ∃ (α : Kˣ) (s : Kbarˣ), (s : Kbar) ^ 2 = (α : Kbar) ∧
      ∀ τ : K.fixingSubgroup, τ.1 (s : Kbar) = ((ψ τ : ℤ) : Kbar) * (s : Kbar) := by
  let H := K.fixingSubgroup
  have hmem : {τ : H | ψ τ = 1} ∈ nhds (1 : H) := hψ_open.mem_nhds (by simp)
  rw [nhds_induced] at hmem; obtain ⟨U, hU, hUsub⟩ := hmem
  rw [OneMemClass.coe_one, (galGroupBasis ℚ Kbar).nhds_one_hasBasis.mem_iff] at hU
  obtain ⟨_, ⟨_, ⟨F, hF : FiniteDimensional ℚ F, rfl⟩, rfl⟩, hFsub⟩ := hU
  let L := K ⊔ F; have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K F
  let M := normalClosure ℚ L Kbar; have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ L Kbar
  have hMker : ∀ τ : H, τ.1 ∈ M.fixingSubgroup → ψ τ = 1 := fun τ hτ =>
    hUsub (hFsub (IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_normalClosure L)) hτ))
  let : Algebra K M := (IntermediateField.inclusion (le_sup_left.trans (le_normalClosure L))).toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M Kbar := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have : IsAlgClosure ℚ Kbar := ⟨isAlgClosed ℚ, isAlgebraic ℚ⟩
  have : Normal ℚ Kbar := IsAlgClosure.normal ℚ Kbar
  have : Normal K Kbar := Normal.tower_top_of_normal ℚ K Kbar
  have : Normal ℚ M := normalClosure.normal ℚ L Kbar
  have : Normal K M := Normal.tower_top_of_normal ℚ K M
  have : IsGalois K M := {}
  let G := M ≃ₐ[K] M
  let resM : H →* G := (AlgEquiv.restrictNormalHom M).comp (fixingSubgroupEquiv K).toMonoidHom
  have hresM : ∀ (τ : H) (x : M), (resM τ x : Kbar) = τ.1 (x : Kbar) := fun τ x =>
    AlgEquiv.restrictNormal_commutes (fixingSubgroupEquiv K τ) M x
  have hsurj : Function.Surjective resM := fun σ =>
    ⟨(fixingSubgroupEquiv K).symm (σ.liftNormal Kbar),
      AlgEquiv.ext fun x => Subtype.ext <| (hresM _ x).trans (σ.liftNormal_commutes Kbar x)⟩
  let liftM := fun σ => choose (hsurj σ); have hliftM : ∀ σ, resM (liftM σ) = σ := fun σ => choose_spec (hsurj σ)
  let ψbar : G → ℤˣ := fun σ => ψ (liftM σ)
  have hψbar : ∀ τ : H, ψ τ = ψbar (resM τ) := fun τ => by
    have h1 := hMker (τ⁻¹ * liftM (resM τ)) fun x => by
      change τ.1⁻¹ ((liftM (resM τ)).1 x.1) = x.1; rw [← hresM, hliftM, hresM]; exact τ.1.symm_apply_apply x.1
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  have hψbar_one : ψbar 1 = 1 := by have := hψbar 1; rw [map_one, map_one] at this; exact this.symm
  have hψbar_mul : ∀ σ₁ σ₂ : G, ψbar (σ₁ * σ₂) = ψbar σ₁ * ψbar σ₂ := fun σ₁ σ₂ => by
    have h := hψbar (liftM σ₁ * liftM σ₂); rw [map_mul, map_mul, hliftM, hliftM] at h; exact h.symm
  let c : G → M := fun σ => ((ψbar σ : ℤ) : M)
  have hlin : LinearIndependent M (fun σ : G => (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) :=
    (linearIndependent_algHom_toLinearMap K M M).comp _ AlgEquiv.coe_toAlgHom_injective
  have hne : (∑ σ : G, c σ • (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) ≠ 0 := fun h0 => by
    have h1 := linearIndependent_iff'.mp hlin Finset.univ c h0 1 (Finset.mem_univ 1)
    dsimp [c] at h1; rw [hψbar_one] at h1; simp at h1
  obtain ⟨a, ha⟩ : ∃ a : M, (∑ σ : G, c σ * σ a) ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext fun a => by simpa [LinearMap.sum_apply] using hall a)
  let s₀ : M := ∑ σ : G, c σ * σ a
  have hs₀_act : ∀ ρ : G, ρ s₀ = c ρ * s₀ := fun ρ => by
    have h1 : ρ s₀ = ∑ σ : G, c σ * (ρ * σ) a := by simp only [s₀, c, map_sum, map_mul, map_intCast]; rfl
    rw [h1, Fintype.sum_equiv (Equiv.mulLeft ρ) _ (fun σ => c (ρ⁻¹ * σ) * σ a) (fun σ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : ψbar ρ⁻¹ = ψbar ρ := mul_right_cancel <| by rw [← hψbar_mul, inv_mul_cancel, hψbar_one, Int.units_mul_self]
    dsimp [c]; rw [hψbar_mul, hinv]; push_cast; ring
  have hs₀_sq : s₀ ^ 2 ∈ fixedField (⊤ : Subgroup G) := fun ⟨ρ, _⟩ => by
    change ρ (s₀ ^ 2) = s₀ ^ 2; rw [map_pow, hs₀_act ρ, mul_pow]
    have hsq : c ρ ^ 2 = 1 := by dsimp [c]; exact_mod_cast (show ((ψbar ρ : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
    rw [hsq, one_mul]
  rw [IsGalois.fixedField_top, mem_bot] at hs₀_sq
  obtain ⟨α₀, hα₀⟩ := hs₀_sq
  refine ⟨Units.mk0 α₀ fun h0 => ha (sq_eq_zero_iff.mp (by rw [h0, map_zero] at hα₀; exact hα₀.symm)),
    Units.mk0 (s₀ : Kbar) (by exact_mod_cast ha), (congrArg (fun x : M => (x : Kbar)) hα₀).symm, fun τ => ?_⟩
  change τ.1 (s₀ : Kbar) = ((ψ τ : ℤ) : Kbar) * (s₀ : Kbar)
  rw [← hresM τ s₀, hs₀_act (resM τ)]; dsimp [c]; rw [hψbar τ]

end Cohomology

/- Section 4: Local completions, Galois lifts, and even valuations outside bad primes -/

section LocalAnalysis

lemma fixed_by_galois_mem_base (F : Type) [Field F] [CharZero F] (x : AC F)
    (hx : ∀ τ : AC F ≃ₐ[F] AC F, τ x = x) : ∃ a : F, algebraMap F (AC F) a = x := by
  let L : IntermediateField F (AC F) := adjoin F ({x} : Set _)
  have : FiniteDimensional F L := finiteDimensional_adjoin fun z _ => (isAlgebraic F).isIntegral.isIntegral z
  let M := normalClosure F L (AC F); have : FiniteDimensional F M := normalClosure.is_finiteDimensional F L (AC F)
  have : IsAlgClosure F (AC F) := ⟨isAlgClosed F, isAlgebraic F⟩
  have : Normal F (AC F) := IsAlgClosure.normal F (AC F); have : Normal F M := normalClosure.normal F L (AC F)
  have : IsGalois F M := {}
  have hxM : x ∈ M := le_normalClosure L (subset_adjoin F _ (by simp))
  have hfix : (⟨x, hxM⟩ : M) ∈ fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) := fun ⟨σ, _⟩ => Subtype.ext <| by
    change (σ ⟨x, hxM⟩ : AC F) = x
    rw [← show (σ.liftNormal (AC F)) x = (σ ⟨x, hxM⟩ : AC F) from σ.liftNormal_commutes (AC F) ⟨x, hxM⟩]; exact hx _
  rw [IsGalois.fixedField_top, mem_bot] at hfix
  obtain ⟨a, ha⟩ := hfix; exact ⟨a, congrArg (fun y : M => (y : AC F)) ha⟩

lemma intValuation_algebraMap_le (K : Type) [Field K] [NumberField K] (w : Spec K) (r : 𝓞 ℚ) :
    w.intValuation (algebraMap (𝓞 ℚ) (𝓞 K) r) ≤ (w.under (𝓞 ℚ)).intValuation r := by
  let v := w.under (𝓞 ℚ)
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hrK : algebraMap (𝓞 ℚ) (𝓞 K) r ≠ 0 := fun h0 => hr <|
    IsFractionRing.injective (𝓞 ℚ) ℚ <| (algebraMap ℚ K).injective <| by
      rw [map_zero, map_zero, ← algebraMap_apply (𝓞 ℚ) ℚ K, algebraMap_apply (𝓞 ℚ) (𝓞 K) K, h0, map_zero]
  rw [w.intValuation_if_neg hrK, v.intValuation_if_neg hr, WithZero.exp_le_exp, neg_le_neg_iff]; norm_cast
  set m := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 ℚ))).factors
  have hdvd : v.asIdeal ^ m ∣ Ideal.span {r} := by
    rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr (by simp [hr])) v.associates_irreducible).mpr le_rfl
  have hmap_le : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) (v.asIdeal ^ m) ≤ w.asIdeal ^ m := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le m
  have hdvd_w := Ideal.dvd_span_singleton.mpr (hmap_le (Ideal.mem_map_of_mem _ (Ideal.dvd_span_singleton.mp hdvd)))
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow] at hdvd_w
  exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr (by simp [hrK])) w.associates_irreducible).mp hdvd_w

lemma valuation_algebraMap_le_of_le_one (K : Type) [Field K] [NumberField K] (w : Spec K) (q : ℚ)
    (hq : (w.under (𝓞 ℚ)).valuation ℚ q ≤ 1) :
    w.valuation K (algebraMap ℚ K q) ≤ (w.under (𝓞 ℚ)).valuation ℚ q := by
  let v := w.under (𝓞 ℚ); let a : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) q.num; let b : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) (q.den : ℤ)
  have hq_div : q = algebraMap (𝓞 ℚ) ℚ a / algebraMap (𝓞 ℚ) ℚ b := by simpa [a, b] using (Rat.num_div_den q).symm
  have hb_not_mem : b ∉ v.asIdeal := fun hbv => by
    have hbv_pos : 0 < v.intValuation b := zero_lt_iff.mpr <| v.intValuation_ne_zero b fun hb0 =>
      (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0) (by simpa [b] using congrArg (algebraMap (𝓞 ℚ) ℚ) hb0)
    have hdiv_v : v.valuation ℚ q = v.intValuation a / v.intValuation b := by
      rw [hq_div, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap]
    have hav : a ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem a).mp <|
      lt_of_le_of_lt ((div_le_one₀ hbv_pos).mp (hdiv_v ▸ hq)) ((v.intValuation_lt_one_iff_mem b).mpr hbv)
    have hcop : IsCoprime q.num (q.den : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact q.reduced
    obtain ⟨x, y, hxy⟩ := hcop.map (algebraMap ℤ (𝓞 ℚ))
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (hxy ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left x hav) (v.asIdeal.mul_mem_left y hbv)) isUnit_one)
  have hqK : algebraMap ℚ K q =
      algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) a) / algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) b) := by
    rw [hq_div, map_div₀, ← algebraMap_apply (𝓞 ℚ) ℚ K, ← algebraMap_apply (𝓞 ℚ) ℚ K,
      algebraMap_apply (𝓞 ℚ) (𝓞 K) K, algebraMap_apply (𝓞 ℚ) (𝓞 K) K]
  rw [hqK, hq_div, map_div₀, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, w.intValuation_eq_one_iff.mpr hb_not_mem, v.intValuation_eq_one_iff.mpr hb_not_mem, div_one, div_one]
  exact intValuation_algebraMap_le K w a

lemma exists_adicCompletion_embedding (K : Type) [Field K] [NumberField K] (w : Spec K) :
    let v := w.under (𝓞 ℚ)
    ∃ ι : v.adicCompletion ℚ →+* w.adicCompletion K,
      ∀ q : ℚ, ι (algebraMap ℚ (v.adicCompletion ℚ) q) = algebraMap ℚ (w.adicCompletion K) q := by
  intro v; let Qv := WithVal (v.valuation ℚ); let Kv := w.adicCompletion K; let ev := WithVal.equiv (v.valuation ℚ)
  let f : WithVal (v.valuation ℚ) →+* w.adicCompletion K := (algebraMap K Kv).comp ((algebraMap ℚ K).comp ev.toRingHom)
  have hf_cont : Continuous f := by
    refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
    simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
      (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
    intro γ
    let u : WithZero (Multiplicative ℤ) := min (MonoidWithZeroHom.ValueGroup₀.embedding γ.val) 1
    have hu_ne : u ≠ 0 := ne_of_gt (lt_min (zero_lt_iff.mpr (by simp)) zero_lt_one)
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
    let m : ℤ := Multiplicative.toAdd a
    have hm : WithZero.exp m = u := by simpa [WithZero.exp, m] using ha
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    let x₀ : Qv := ev.symm ((algebraMap (𝓞 ℚ) ℚ π) ^ (-m))
    have hx₀_val : v.valuation ℚ (ev x₀) = u := by
      simp only [x₀, RingEquiv.apply_symm_apply, map_zpow₀, valuation_of_algebraMap, hπ, ← WithZero.exp_zsmul,
        smul_eq_mul, mul_neg_one, neg_neg, hm]
    have hx₀_ne : (Valued.v (R := Qv)).restrict x₀ ≠ 0 := by
      rw [Valuation.restrict_def, ne_eq, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
      change v.valuation ℚ (ev x₀) ≠ 0; rwa [hx₀_val]
    refine ⟨Units.mk0 _ hx₀_ne, fun q hq => ?_⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hq ⊢
    have hq_lt : v.valuation ℚ (ev q) < u := hx₀_val ▸ hq
    change (Valued.v (R := Kv)).restrict (f q) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding,
      show Valued.v (f q) = w.valuation K (algebraMap ℚ K (ev q)) from valuedAdicCompletion_eq_valuation' w _]
    exact lt_of_le_of_lt (valuation_algebraMap_le_of_le_one K w _ (hq_lt.le.trans (min_le_right _ _))) (hq_lt.trans_le (min_le_left _ _))
  refine ⟨(UniformSpace.Completion.extensionHom f hf_cont).comp (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom, fun q => ?_⟩
  have hcoe : (HeightOneSpectrum.adicCompletion.equiv ℚ v) (algebraMap ℚ (v.adicCompletion ℚ) q) =
      ((ev.symm q : Qv) : (v.valuation ℚ).Completion) := rfl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hcoe,
    UniformSpace.Completion.extensionHom_coe, f, RingEquiv.apply_symm_apply]
  exact (algebraMap_apply ℚ K Kv q).symm

lemma isSquare_valued_sub_of_cubic {F : Type} [Field F] [Valued F (WithZero (Multiplicative ℤ))]
    {e₁ e₂ e₃ X Y : F} (he₁ : Valued.v e₁ ≤ 1) (he₂ : Valued.v e₂ ≤ 1) (he₃ : Valued.v e₃ ≤ 1)
    (h12 : Valued.v (e₁ - e₂) = 1) (h13 : Valued.v (e₁ - e₃) = 1)
    (heq : Y ^ 2 = (X - e₁) * (X - e₂) * (X - e₃)) : IsSquare (Valued.v (X - e₁)) := by
  by_cases hX : 1 < Valued.v X
  · have hXe : ∀ e : F, Valued.v e ≤ 1 → Valued.v (X - e) = Valued.v X := fun e he => by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact lt_of_le_of_lt he hX)]
    have hval := congrArg Valued.v heq
    rw [map_pow, map_mul, map_mul, hXe e₁ he₁, hXe e₂ he₂, hXe e₃ he₃] at hval
    have hXne : Valued.v X ≠ 0 := fun h0 => not_lt_of_ge zero_le (h0 ▸ hX)
    refine ⟨Valued.v Y / Valued.v X, ?_⟩
    rw [hXe e₁ he₁, div_mul_div_comm, ← sq, ← sq, hval, sq, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hXne hXne)]
  · push Not at hX
    rcases eq_or_lt_of_le ((Valuation.map_sub _ X e₁).trans (max_le hX he₁)) with h1 | hlt1
    · rw [h1]; exact ⟨1, by simp⟩
    · have hX2 : Valued.v (X - e₂) = 1 := by
        rw [show X - e₂ = (X - e₁) + (e₁ - e₂) by ring, Valuation.map_add_eq_of_lt_right _ (h12 ▸ hlt1), h12]
      have hX3 : Valued.v (X - e₃) = 1 := by
        rw [show X - e₃ = (X - e₁) + (e₁ - e₃) by ring, Valuation.map_add_eq_of_lt_right _ (h13 ▸ hlt1), h13]
      have hval := congrArg Valued.v heq; rw [map_pow, map_mul, map_mul, hX2, hX3, mul_one, mul_one, sq] at hval
      exact ⟨Valued.v Y, hval.symm⟩

lemma exists_ringHom_comm_galMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) :
    ∃ g : AC F₁ →+* AC F₂,
      (∀ a : F₁, g (algebraMap F₁ (AC F₁) a) = algebraMap F₂ (AC F₂) (f a)) ∧
      (∀ (τ : Gal F₂) (y : AC F₁), g ((gMap f τ).toAlgHom y) = τ.toAlgHom (g y)) := by
  let : Algebra F₁ F₂ := f.toAlgebra; let g : AC F₁ →ₐ[F₁] AC F₂ := IsAlgClosed.lift
  let : Algebra (AC F₁) (AC F₂) := g.toAlgebra
  have : IsScalarTower F₁ (AC F₁) (AC F₂) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  exact ⟨g.toRingHom, fun a => g.commutes a, fun τ y => (τ.restrictScalarsHom F₁).restrictNormal_commutes (AC F₁) y⟩

lemma local_galois_lift {A B : ℤ} (R : RootTriple A B)
    (K : IntermediateField ℚ Kbar) [FiniteDimensional ℚ K] [NumberField K]
    (hK : K = adjoin ℚ ({R.e₁, R.e₂, R.e₃} : Set Kbar)) (Z : CocycleData A B) (w : Spec K) :
    let Kw := w.adicCompletion K
    ∃ (h' : Kbar →ₐ[ℚ] AC Kw) (μOf : Gal Kw → Gℚ) (Qw : (curve A B).galoisRepresentation),
      (∀ x : K, h' (x : Kbar) = algebraMap K (AC Kw) x) ∧
      (∀ (τ : Gal Kw) (y : Kbar), h' ((μOf τ).toAlgHom y) = τ.toAlgHom (h' y)) ∧
      (∀ (τ : Gal Kw) (x : K), (μOf τ).toAlgHom (x : Kbar) = (x : Kbar)) ∧
      (∀ τ : Gal Kw, Z.z (μOf τ) = (curve A B).galoisRepresentation.ρ (μOf τ) Qw - Qw) := by
  intro Kw; let gR := (curve A B).galoisRepresentation
  have he1K : R.e₁ ∈ K := by rw [hK]; exact subset_adjoin ℚ _ (by simp)
  have he2K : R.e₂ ∈ K := by rw [hK]; exact subset_adjoin ℚ _ (by simp)
  have he3K : R.e₃ ∈ K := by rw [hK]; exact subset_adjoin ℚ _ (by simp)
  let v := w.under (𝓞 ℚ); let QvF := v.adicCompletion ℚ
  obtain ⟨ι, hι⟩ := exists_adicCompletion_embedding K w
  obtain ⟨gv, hgv_alg, hgv_comm⟩ := exists_ringHom_comm_galMap (algebraMap ℚ QvF)
  obtain ⟨ιt, hιt_alg, hιt_comm⟩ := exists_ringHom_comm_galMap ι
  let h : Kbar →ₐ[ℚ] AC Kw :=
    { toRingHom := ιt.comp gv
      commutes' := fun q => (congrArg ιt (hgv_alg q)).trans <| (hιt_alg _).trans <|
        (congrArg (algebraMap Kw (AC Kw)) (hι q)).trans (algebraMap_apply ℚ Kw (AC Kw) q).symm }
  let algK : K →ₐ[ℚ] AC Kw := (IsScalarTower.toAlgHom ℚ Kw (AC Kw)).comp (IsScalarTower.toAlgHom ℚ K Kw)
  have hcubic : ∀ e : Kbar, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → e ^ 3 + (A : Kbar) * e + (B : Kbar) = 0 := fun e he => by
    rw [cubic_factored A B R]; rcases he with rfl | rfl | rfl <;> ring
  have hmem_range : ∀ x : K, algK x ∈ h.fieldRange := by
    have hroot : ∀ e : K, (e : Kbar) ^ 3 + (A : Kbar) * (e : Kbar) + (B : Kbar) = 0 → algK e ∈ h.fieldRange := fun e he => by
      have hpolyKw : (algK e) ^ 3 + (A : AC Kw) * (algK e) + (B : AC Kw) = 0 := by
        simpa [map_add, map_mul, map_pow, map_intCast] using
          congrArg algK (Subtype.ext (by simpa using he) : e ^ 3 + (A : K) * e + (B : K) = 0)
      have hsum_h : h R.e₁ + h R.e₂ + h R.e₃ = 0 := by simpa using congrArg h R.hsum
      have hA_h : h R.e₁ * h R.e₂ + h R.e₁ * h R.e₃ + h R.e₂ * h R.e₃ = (A : AC Kw) := by simpa using congrArg h R.hA
      have hB_h : h R.e₁ * h R.e₂ * h R.e₃ = -(B : AC Kw) := by simpa using congrArg h R.hB
      have hfact : (algK e - h R.e₁) * (algK e - h R.e₂) * (algK e - h R.e₃) = 0 := by
        linear_combination hpolyKw - (algK e) ^ 2 * hsum_h + algK e * hA_h - hB_h
      rcases mul_eq_zero.mp hfact with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · exact ⟨R.e₁, (sub_eq_zero.mp h1').symm⟩
        · exact ⟨R.e₂, (sub_eq_zero.mp h2').symm⟩
      · exact ⟨R.e₃, (sub_eq_zero.mp h3').symm⟩
    let L1 : IntermediateField ℚ Kbar :=
      { carrier := {y | ∃ hy : y ∈ K, algK ⟨y, hy⟩ ∈ h.fieldRange}
        one_mem' := ⟨K.one_mem, by have h1 : (⟨1, K.one_mem⟩ : K) = 1 := rfl; rw [h1, map_one]; exact h.fieldRange.one_mem⟩
        zero_mem' := ⟨K.zero_mem, by have h0 : (⟨0, K.zero_mem⟩ : K) = 0 := rfl; rw [h0, map_zero]; exact h.fieldRange.zero_mem⟩
        algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, by
          have hq : (⟨algebraMap ℚ Kbar q, K.algebraMap_mem q⟩ : K) = algebraMap ℚ K q := rfl
          rw [hq, AlgHom.commutes]; exact h.fieldRange.algebraMap_mem q⟩
        add_mem' := fun {a b} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨K.add_mem hx hy, by
          have hm : (⟨a + b, K.add_mem hx hy⟩ : K) = ⟨a, hx⟩ + ⟨b, hy⟩ := rfl
          rw [hm, map_add]; exact h.fieldRange.add_mem hx' hy'⟩
        mul_mem' := fun {a b} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨K.mul_mem hx hy, by
          have hm : (⟨a * b, K.mul_mem hx hy⟩ : K) = ⟨a, hx⟩ * ⟨b, hy⟩ := rfl
          rw [hm, map_mul]; exact h.fieldRange.mul_mem hx' hy'⟩
        inv_mem' := fun {a} ⟨hx, hx'⟩ => ⟨K.inv_mem hx, by
          have hi : (⟨a⁻¹, K.inv_mem hx⟩ : K) = (⟨a, hx⟩ : K)⁻¹ := rfl
          rw [hi, map_inv₀]; exact h.fieldRange.inv_mem hx'⟩ }
    have hK_le : K ≤ L1 := by
      rw [hK, adjoin_le_iff]; intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨he1K, hroot ⟨R.e₁, he1K⟩ (hcubic R.e₁ (Or.inl rfl))⟩
      · exact ⟨he2K, hroot ⟨R.e₂, he2K⟩ (hcubic R.e₂ (Or.inr (Or.inl rfl)))⟩
      · exact ⟨he3K, hroot ⟨R.e₃, he3K⟩ (hcubic R.e₃ (Or.inr (Or.inr rfl)))⟩
    exact fun x => (hK_le x.2).2
  let fK : K →ₐ[ℚ] Kbar :=
    (AlgEquiv.ofInjectiveField h).symm.toAlgHom.comp (algK.codRestrict h.fieldRange.toSubalgebra hmem_range)
  have hfK : ∀ x : K, h (fK x) = algK x := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField h).apply_symm_apply ⟨algK x, hmem_range x⟩)
  have : IsAlgClosure ℚ Kbar := ⟨isAlgClosed ℚ, isAlgebraic ℚ⟩; have : Normal ℚ Kbar := IsAlgClosure.normal ℚ Kbar
  let γ0 : Gal(Kbar/ℚ) := Normal.algHomEquivAut ℚ Kbar Kbar (fK.liftNormal Kbar)
  let γ : Gℚ := γ0; let h' : Kbar →ₐ[ℚ] AC Kw := h.comp γ0.toAlgHom
  have hh'_K : ∀ x : K, h' (x : Kbar) = algebraMap K (AC Kw) x := fun x => by
    have hγeq : γ0 (x : Kbar) = (fK.liftNormal Kbar) (x : Kbar) := by
      simpa [γ0, Normal.algHomEquivAut, AlgHom.restrictNormal'] using (fK.liftNormal Kbar).restrictNormal_commutes Kbar (x : Kbar)
    change h (γ0 (x : Kbar)) = algK x
    rw [hγeq, show (fK.liftNormal Kbar) (x : Kbar) = fK x by simpa using fK.liftNormal_commutes Kbar x, hfK x]
  let σOf : Gal Kw → Gℚ := fun τ => gMap (algebraMap ℚ QvF) (gMap ι τ)
  let μOf : Gal Kw → Gℚ := fun τ => γ⁻¹ * σOf τ * γ
  have hconj : ∀ τ, γ * μOf τ = σOf τ * γ := fun τ => by dsimp [μOf]; group
  have hμ_comm : ∀ (τ : Gal Kw) (y : Kbar), h' ((μOf τ).toAlgHom y) = τ.toAlgHom (h' y) := fun τ y => by
    have h1 : γ0 ((μOf τ).toAlgHom y) = (σOf τ).toAlgHom (γ0 y) := by
      have := congrArg (fun g : Gℚ => g.toAlgHom y) (hconj τ); simp only [mul_toAlgHom, AlgHom.comp_apply] at this; exact this
    change ιt (gv (γ0 ((μOf τ).toAlgHom y))) = τ.toAlgHom (ιt (gv (γ0 y)))
    rw [h1, hgv_comm (gMap ι τ) (γ0 y), hιt_comm τ (gv (γ0 y))]
  have hμ_fix : ∀ (τ : Gal Kw) (x : K), (μOf τ).toAlgHom (x : Kbar) = (x : Kbar) := fun τ x =>
    h'.injective <| by
      change h' ((μOf τ).toAlgHom (x : Kbar)) = h' (x : Kbar)
      rw [hμ_comm τ (x : Kbar), hh'_K x, algebraMap_apply K Kw (AC Kw) x]; exact τ.toAlgHom.commutes _
  have hγinv_roots : ∀ e : Kbar, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → γ0.symm e ∈ K := fun e he => by
    have hroot : (γ0.symm e) ^ 3 + (A : Kbar) * (γ0.symm e) + (B : Kbar) = 0 := by
      simpa [map_add, map_mul, map_pow, map_intCast] using congrArg γ0.symm (hcubic e he)
    rw [cubic_factored A B R] at hroot
    rcases mul_eq_zero.mp hroot with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · rw [sub_eq_zero.mp h1']; exact he1K
      · rw [sub_eq_zero.mp h2']; exact he2K
    · rw [sub_eq_zero.mp h3']; exact he3K
  obtain ⟨Qv, hQv⟩ := Z.loc v; let Qw : gR := gR.ρ γ⁻¹ Qv
  refine ⟨h', μOf, Qw, hh'_K, hμ_comm, hμ_fix, fun τ => ?_⟩
  have hone : ∀ e : Kbar, (e = R.e₁ ∨ e = R.e₂ ∨ e = R.e₃) → (σOf τ).toAlgHom e = e := fun e he => by
    have hrel := congrArg (fun g : Gℚ => g.toAlgHom (γ0.symm e)) (hconj τ)
    simp only [mul_toAlgHom, AlgHom.comp_apply, hμ_fix τ ⟨γ0.symm e, hγinv_roots e he⟩] at hrel
    have hc : γ.toAlgHom (γ0.symm e) = e := γ0.apply_symm_apply e; rw [hc] at hrel; exact hrel.symm
  have h1 := Z.mul γ (μOf τ); have h2 := Z.mul (σOf τ) γ; rw [hconj τ] at h1
  rw [fix_two_torsion A B R (σOf τ) ⟨hone R.e₁ (Or.inl rfl), hone R.e₂ (Or.inr (Or.inl rfl)),
    hone R.e₃ (Or.inr (Or.inr rfl))⟩ (Z.z γ) (Z.two γ), add_comm] at h2
  have happ := congrArg (gR.ρ γ⁻¹) ((add_left_cancel (h1.symm.trans h2)).trans (hQv (gMap ι τ)))
  have hρ_mul : ∀ (g₁ g₂ : Gℚ) (P : gR), gR.ρ g₁ (gR.ρ g₂ P) = gR.ρ (g₁ * g₂) P := fun g₁ g₂ P =>
    (congrArg (fun m => m P) (map_mul gR.ρ g₁ g₂)).symm
  rw [hρ_mul, inv_mul_cancel, map_one, map_sub] at happ; change Z.z (μOf τ) = _ at happ
  change Z.z (μOf τ) = gR.ρ (μOf τ) (gR.ρ γ⁻¹ Qv) - Qw
  rw [happ, hρ_mul, hρ_mul]; congr 2; dsimp [μOf, σOf, QvF]; group

lemma eq_one_of_le_one_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  ha.eq_or_lt.resolve_right fun hlt => lt_irrefl 1 <| h ▸
    ((mul_le_mul_of_nonneg_left hb zero_le).trans_eq (mul_one a)).trans_lt hlt

lemma local_even_valuation_step {A B : ℤ} (R : RootTriple A B)
    (K : IntermediateField ℚ Kbar) [FiniteDimensional ℚ K] [NumberField K]
    (hK : K = adjoin ℚ ({R.e₁, R.e₂, R.e₃} : Set Kbar))
    (Z : CocycleData A B) (α : Kˣ) (s : Kbarˣ) (hs_sq : (s : Kbar) ^ 2 = (α : Kbar))
    (hs_act : ∀ τ : K.fixingSubgroup, τ.1 (s : Kbar) = chi1K A B R.e₁ (Z.z τ.1) * (s : Kbar))
    (w : Spec K) (hw_good : w.valuation K (algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ)) = 1) :
    IsSquare (w.valuation K (α : K)) := by
  let gR := (curve A B).galoisRepresentation
  let e1K : K := ⟨R.e₁, by rw [hK]; exact subset_adjoin ℚ _ (by simp)⟩
  let e2K : K := ⟨R.e₂, by rw [hK]; exact subset_adjoin ℚ _ (by simp)⟩
  let e3K : K := ⟨R.e₃, by rw [hK]; exact subset_adjoin ℚ _ (by simp)⟩
  let Kw := w.adicCompletion K; let ιK := algebraMap K Kw; let val := Valued.v (R := Kw)
  let E1 := ιK e1K; let E2 := ιK e2K; let E3 := ιK e3K
  have : CharZero Kw := charZero_of_injective_algebraMap ιK.injective
  obtain ⟨h', μOf, Qw, hh'_K, hμ_comm, hμ_fix, hQw_cob⟩ := local_galois_lift R K hK Z w
  have hval_coe : ∀ k : K, val (ιK k) = w.valuation K k := valuedAdicCompletion_eq_valuation' w
  have hK_ac : ∀ k : K, algebraMap Kw (AC Kw) (ιK k) = h' (k : Kbar) := fun k =>
    (algebraMap_apply K Kw (AC Kw) k).symm.trans (hh'_K k).symm
  have he_le1 : ∀ e : K, ((e : Kbar) = R.e₁ ∨ (e : Kbar) = R.e₂ ∨ (e : Kbar) = R.e₃) → val (ιK e) ≤ 1 := fun e he => by
    rw [hval_coe e]
    refine w.valuation_le_one (⟨e, ⟨X ^ 3 + C A * X + C B, ?_, Subtype.ext ?_⟩⟩ : 𝓞 K)
    · rw [show (X ^ 3 + C A * X + C B : Polynomial ℤ) = X ^ 3 + (C A * X + C B) by ring]
      exact (monic_X_pow 3).add_of_left (by compute_degree!)
    · simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X]
      change (e : Kbar) ^ 3 + (A : Kbar) * (e : Kbar) + (B : Kbar) = 0
      rw [cubic_factored A B R]; rcases he with h | h | h <;> rw [h] <;> ring
  have he1_le1 := he_le1 e1K (Or.inl rfl); have he2_le1 := he_le1 e2K (Or.inr (Or.inl rfl))
  have he3_le1 := he_le1 e3K (Or.inr (Or.inr rfl))
  let v12 := val (E1 - E2); let v13 := val (E1 - E3); let v23 := val (E2 - E3)
  have hle12 : v12 ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le he1_le1 he2_le1)
  have hle13 : v13 ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le he1_le1 he3_le1)
  have hle23 : v23 ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le he2_le1 he3_le1)
  have hprod_sq : (v12 * v13 * v23) ^ 2 = 1 := by
    have hdiscK : ((e1K - e2K) * (e1K - e3K) * (e2K - e3K)) ^ 2 =
        -algebraMap ℚ K ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := Subtype.ext <| by
      change ((R.e₁ - R.e₂) * (R.e₁ - R.e₃) * (R.e₂ - R.e₃)) ^ 2 =
        -(algebraMap ℚ Kbar ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ))
      rw [map_intCast]; push_cast
      rw [← R.hA, show (B : Kbar) = -(R.e₁ * R.e₂ * R.e₃) by linear_combination R.hB,
        show R.e₃ = -(R.e₁ + R.e₂) by linear_combination R.hsum]; ring
    have hv := congrArg (w.valuation K) hdiscK
    rw [Valuation.map_neg, hw_good, map_pow, map_mul, map_mul,
      show w.valuation K (e1K - e2K) = v12 by rw [← hval_coe, map_sub],
      show w.valuation K (e1K - e3K) = v13 by rw [← hval_coe, map_sub],
      show w.valuation K (e2K - e3K) = v23 by rw [← hval_coe, map_sub]] at hv
    exact hv
  have hprod_le : v12 * v13 * v23 ≤ 1 := by simpa using mul_le_mul' (mul_le_mul' hle12 hle13) hle23
  have hprod_eq : v12 * v13 * v23 = 1 := eq_one_of_le_one_mul_eq_one hprod_le hprod_le (by rwa [← sq])
  have hv12 : val (E1 - E2) = 1 :=
    eq_one_of_le_one_mul_eq_one hle12 (by simpa using mul_le_mul' hle13 hle23) (by rw [← mul_assoc]; exact hprod_eq)
  have hv13 : val (E1 - E3) = 1 :=
    eq_one_of_le_one_mul_eq_one hle13 (by simpa using mul_le_mul' hle12 hle23) (by rw [mul_comm, ← mul_right_comm]; exact hprod_eq)
  rw [← hval_coe (α : K)]
  let Pw : gR := (2 : ℕ) • Qw
  have hPw_fix : ∀ τ : Gal Kw, gR.ρ (μOf τ) Pw = Pw := fun τ => by
    dsimp [Pw]; rw [map_nsmul, eq_add_of_sub_eq' (hQw_cob τ).symm, smul_add, Z.two, add_zero]
  have hbase : ∀ y : Kbar, (∀ τ : Gal Kw, (μOf τ).toAlgHom y = y) →
      ∃ c : Kw, algebraMap Kw (AC Kw) c = h' y := fun y hy =>
    fixed_by_galois_mem_base Kw (h' y) fun τ0 => by
      let τ : Gal Kw := τ0; change τ.toAlgHom (h' y) = h' y; rw [← hμ_comm τ y, hy τ]
  have hratio : ∀ u : Kbar, (∀ τ : Gal Kw, (μOf τ).toAlgHom u = chi1K A B R.e₁ (Z.z (μOf τ)) * u) →
      ∃ c : Kw, algebraMap Kw (AC Kw) c = h' ((s : Kbar) / u) := fun u hu =>
    hbase _ fun τ => by
      have hμs : (μOf τ).toAlgHom (s : Kbar) = chi1K A B R.e₁ (Z.z (μOf τ)) * (s : Kbar) := hs_act ⟨μOf τ, hμ_fix τ⟩
      rw [map_div₀, hμs, hu τ]; exact mul_div_mul_left _ _ (chi1K_ne_zero A B R.e₁ (Z.z (μOf τ)))
  cases hPw : (Pw : ((curve A B)⁄Kbar).Point) with
  | zero =>
    obtain ⟨c, hc⟩ := hratio 1 fun τ => by
      have hz0 : Z.z (μOf τ) = 0 := by
        rw [hQw_cob τ, fix_two_torsion A B R (μOf τ) ⟨hμ_fix τ e1K, hμ_fix τ e2K, hμ_fix τ e3K⟩ Qw hPw, sub_self]
      rw [hz0, map_one]; change (1 : Kbar) = ((1 : ℤ) : Kbar) * 1; simp
    rw [div_one] at hc
    have hα_eq : ιK (α : K) = c ^ 2 := (algebraMap Kw (AC Kw)).injective <| by rw [hK_ac, map_pow, hc, ← map_pow, hs_sq]
    rw [hα_eq, map_pow, sq]; exact ⟨val c, rfl⟩
  | some xP yP hP =>
    cases hQw : (Qw : ((curve A B)⁄Kbar).Point) with
    | zero => exfalso; have h0 : (Pw : ((curve A B)⁄Kbar).Point) = 0 := by change (2 : ℕ) • Qw = 0; rw [hQw]; exact smul_zero 2
              rw [hPw] at h0; cases h0
    | some xQ yQ hQ =>
      have h2Q : (2 : ℕ) • (Point.some xQ yQ hQ) = .some xP yP hP := by rw [← hQw]; exact hPw
      obtain ⟨hr1_sq, hu1, htrans⟩ := r1_identities A B R hQ hP h2Q
      let r1 (x y : Kbar) := ((x - R.e₁) ^ 2 - (R.e₁ - R.e₂) * (R.e₁ - R.e₃)) / (2 * y)
      have hμQ_xy : ∀ (τ : Gal Kw) {x' y' : Kbar} {h' : ((curve A B)⁄Kbar).Nonsingular x' y'},
          (Qw : gR) + Z.z (μOf τ) = (.some x' y' h' : ((curve A B)⁄Kbar).Point) →
          (μOf τ).toAlgHom xQ = x' ∧ (μOf τ).toAlgHom yQ = y' := fun τ {x' y' h'} hadd => by
        have hμQ := (eq_add_of_sub_eq' (hQw_cob τ).symm).trans hadd
        change Point.map (μOf τ).toAlgHom (Qw : ((curve A B)⁄Kbar).Point) = .some x' y' h' at hμQ
        rw [hQw, Point.map_some] at hμQ; exact Point.some.inj hμQ
      by_cases hxP : xP = R.e₁
      · obtain ⟨c, hc⟩ := hratio (xQ - R.e₁) fun τ => by
          obtain ⟨x', y', h', hadd, _, hx'⟩ := htrans (Z.z (μOf τ)) (Z.two (μOf τ))
          rw [map_sub, hμ_fix τ e1K, (hμQ_xy τ (by rw [hQw]; exact hadd)).1, hx' hxP]
        have hα_eq : ιK (α : K) = (E1 - E2) * (E1 - E3) * c ^ 2 := (algebraMap Kw (AC Kw)).injective <| by
          rw [map_mul, map_mul, map_sub, map_sub, map_pow, hc, hK_ac, hK_ac, hK_ac, hK_ac]
          simp only [← map_sub, ← map_mul, ← map_pow]; congr 1
          change (α : Kbar) = (R.e₁ - R.e₂) * (R.e₁ - R.e₃) * ((s : Kbar) / (xQ - R.e₁)) ^ 2
          rw [div_pow, hs_sq, hu1 hxP, mul_div_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr R.h12) (sub_ne_zero.mpr R.h13))]
        rw [hα_eq, map_mul, map_mul, hv12, hv13, one_mul, one_mul, map_pow, sq]; exact ⟨val c, rfl⟩
      · have hPxy : ∀ τ : Gal Kw, (μOf τ).toAlgHom xP = xP ∧ (μOf τ).toAlgHom yP = yP := fun τ => by
          have h := hPw_fix τ; change Point.map (μOf τ).toAlgHom (Pw : ((curve A B)⁄Kbar).Point) = Pw at h
          rw [hPw, Point.map_some] at h; exact Point.some.inj h
        obtain ⟨X, hX⟩ := hbase xP fun τ => (hPxy τ).1
        obtain ⟨Y, hY⟩ := hbase yP fun τ => (hPxy τ).2
        obtain ⟨c, hc⟩ := hratio (r1 xQ yQ) fun τ => by
          obtain ⟨x', y', h', hadd, hr', _⟩ := htrans (Z.z (μOf τ)) (Z.two (μOf τ))
          obtain ⟨hμx, hμy⟩ := hμQ_xy τ (by rw [hQw]; exact hadd)
          dsimp only [r1]
          rw [map_div₀, map_sub, map_pow, map_sub, map_mul, map_sub, map_sub, map_mul, map_ofNat,
            hμ_fix τ e1K, hμ_fix τ e2K, hμ_fix τ e3K, hμx, hμy]; exact hr'
        have hα_eq : ιK (α : K) = (X - E1) * c ^ 2 := (algebraMap Kw (AC Kw)).injective <| by
          rw [map_mul, map_sub, map_pow, hX, hc, hK_ac, hK_ac]; simp only [← map_sub, ← map_mul, ← map_pow]; congr 1
          change (α : Kbar) = (xP - R.e₁) * ((s : Kbar) / r1 xQ yQ) ^ 2
          rw [div_pow, hs_sq, hr1_sq]; field_simp [sub_ne_zero.mpr hxP]
        have hcubKw : Y ^ 2 = (X - E1) * (X - E2) * (X - E3) := (algebraMap Kw (AC Kw)).injective <| by
          rw [map_pow, map_mul, map_mul, map_sub, map_sub, map_sub, hX, hY, hK_ac, hK_ac, hK_ac]
          simp only [← map_sub, ← map_mul, ← map_pow]; congr 1
          rw [← cubic_factored A B R]; exact (eq_short A B xP yP).mp hP.1
        obtain ⟨u, hu⟩ := isSquare_valued_sub_of_cubic he1_le1 he2_le1 he3_le1 hv12 hv13 hcubKw
        rw [hα_eq, map_mul, map_pow, sq, hu]; exact ⟨u * val c, by rw [mul_mul_mul_comm]⟩

end LocalAnalysis

/- Section 5: Finiteness of `K(S, 2)` and main theorem -/

section KS2AndMain

lemma finite_units_mod_squares (K : Type) [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  let sq : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  obtain ⟨n, bgen, hbgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := Additive (𝓞 K)ˣ)
  let f : (Fin n → ℤ) →ₗ[ℤ] Additive (𝓞 K)ˣ := Fintype.linearCombination ℤ bgen
  have hf : Function.Surjective f := by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hbgen]
  refine Finite.of_surjective (fun b : Fin n → Bool =>
      QuotientGroup.mk (s := sq) (Additive.toMul (f fun i => if b i then 1 else 0))) fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q; obtain ⟨v, hv⟩ := hf (Additive.ofMul u)
  let qv : Fin n → ℤ := fun i => v i / 2; let rv : Fin n → ℤ := fun i => v i % 2
  have hv_eq : v = (2 : ℤ) • qv + rv := funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qv, rv]; omega
  have hu : u = Additive.toMul (f qv) ^ 2 * Additive.toMul (f rv) := by
    have h1 := congrArg Additive.toMul hv.symm
    rwa [toMul_ofMul, hv_eq, map_add, map_smul, toMul_add, toMul_zsmul] at h1
  refine ⟨fun i => (rv i == 1), ?_⟩
  have hrv : (fun i => if (rv i == 1) then (1 : ℤ) else 0) = rv := funext fun i => by
    have h0 : 0 ≤ rv i := Int.emod_nonneg (v i) (by norm_num); have h2 : rv i < 2 := Int.emod_lt_of_pos (v i) (by norm_num)
    by_cases h1 : rv i = 1
    · simp [h1]
    · have h0' : rv i = 0 := by omega
      simp [h0']
  dsimp only; rw [hrv, hu, QuotientGroup.eq]
  exact ⟨Additive.toMul (f qv), by change Additive.toMul (f qv) ^ 2 = _; rw [mul_comm (Additive.toMul (f qv) ^ 2), ← mul_assoc, inv_mul_cancel, one_mul]⟩

lemma finite_count_support (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (Function.support fun w : Spec K => (Associates.mk w.asIdeal).count (Associates.mk I).factors).Finite := by
  have hmk_inj : Function.Injective (fun w : Spec K => Associates.mk w.asIdeal) := fun _ _ h => by
    rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
    rw [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu; exact HeightOneSpectrum.ext hu
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hI))
  refine ((s.map Subtype.val).toFinset.finite_toSet.preimage hmk_inj.injOn).subset fun w hw => ?_
  simp only [Function.mem_support, ne_eq, ← hs] at hw
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨_, Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible]), rfl⟩

lemma isSquare_exp_iff (m : ℤ) : IsSquare (WithZero.exp m : WithZero (Multiplicative ℤ)) ↔ Even m := by
  constructor
  · rintro ⟨u, hu⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp at hu
    · obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hu0
      exact ⟨Multiplicative.toAdd a, by simpa [toAdd_mul] using congrArg Multiplicative.toAdd (WithZero.coe_injective hu)⟩
  · rintro ⟨k, rfl⟩; exact ⟨WithZero.exp k, (WithZero.exp_add k k).symm⟩

lemma finite_KS2 (K : Type) [Field K] [NumberField K] (S : Finset (Spec K)) :
    Finite {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range //
      ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))} := by
  let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))}
  let p : Spec K → FId K := fun w => w.asIdeal
  have hp0 : ∀ w : Spec K, p w ≠ 0 := fun w => coeIdeal_ne_zero.mpr w.ne_bot
  have hrep : ∀ α : Kˣ, ∃ (I : (FId K)ˣ) (r : S → Fin 2),
      (∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))) →
      spanSingleton (𝓞 K)⁰ (α : K) = (I : FId K) ^ 2 * ∏ w : S, p w.1 ^ ((r w : ℕ) : ℤ) := fun α => by
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ (α : K); dsimp only at hnd
    have hn : n ≠ 0 := fun h0 => α.ne_zero (hnd.symm.trans (by rw [h0, IsLocalization.mk'_zero]))
    have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let e : Spec K → ℤ := fun w =>
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {n} : Ideal (𝓞 K))).factors : ℤ) -
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K))).factors : ℤ)
    have hfin_e : (Function.mulSupport fun w : Spec K => p w ^ e w).Finite :=
      ((finite_count_support K (Ideal.span {n}) (by simp [hn])).union
        (finite_count_support K (Ideal.span {(d : 𝓞 K)}) (by simp [hd]))).subset fun w hw => by
          by_contra hnot; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
          have he0 : e w = 0 := by dsimp [e]; rw [hnot.1, hnot.2, sub_self]
          exact hw (by dsimp only; rw [he0]; simp)
    let T : Finset (Spec K) := hfin_e.toFinset ∪ S
    let I0 : FId K := ∏ w ∈ T, p w ^ (e w / 2)
    have hI0_ne : I0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (hp0 w)
    let r : S → Fin 2 := fun w => ⟨(e w.1 % 2).toNat, by
      have := Int.emod_nonneg (e w.1) (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (e w.1) (by norm_num : (0 : ℤ) < 2); omega⟩
    refine ⟨Units.mk0 I0 hI0_ne, r, fun heven => ?_⟩
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction (K := K) hn d
    rw [hnd] at hfac; rw [← hfac]
    have hrem : ∀ w : Spec K, w ∉ S → e w % 2 = 0 := fun w hw => by
      have hsq := heven w hw
      rw [← hnd, HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
        div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add, isSquare_exp_iff] at hsq
      obtain ⟨k, hk⟩ := hsq; dsimp [e]; omega
    change (∏ᶠ w : Spec K, p w ^ e w) = I0 ^ 2 * _
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun w hw => Finset.mem_coe.mpr (Finset.mem_union_left S (hfin_e.mem_toFinset.mpr hw))),
      show (∏ w ∈ T, p w ^ e w) = (∏ w ∈ T, (p w ^ (e w / 2)) ^ (2 : ℕ)) * ∏ w ∈ T, p w ^ (e w % 2) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ => by rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hp0 w)]; congr 1; omega,
      Finset.prod_pow]
    congr 1
    rw [← Finset.prod_subset Finset.subset_union_right (fun w _ hw => by simp [hrem w hw]), ← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun w _ => by
      congr 1; have := Int.emod_nonneg (e w.1) (by norm_num : (2 : ℤ) ≠ 0); change e w.1 % 2 = ((e w.1 % 2).toNat : ℤ); omega
  let pick := fun q : KS2 => choose (mk_surjective q.1)
  have hpick : ∀ q : KS2, QuotientGroup.mk (pick q) = q.1 := fun q => choose_spec (mk_surjective q.1)
  let Iof := fun q : KS2 => choose (hrep (pick q))
  let rof := fun q : KS2 => choose (choose_spec (hrep (pick q)))
  have hfac_of : ∀ q : KS2, spanSingleton (𝓞 K)⁰ ((pick q : Kˣ) : K) = (Iof q : FId K) ^ 2 * ∏ w : S, p w.1 ^ ((rof q w : ℕ) : ℤ) :=
    fun q => choose_spec (choose_spec (hrep (pick q))) (q.2 (pick q) (hpick q))
  let Φ : KS2 → (S → Fin 2) × ClassGroup (𝓞 K) := fun q => (rof q, ClassGroup.mk K (Iof q))
  have hfib : ∀ y, Finite {q : KS2 // Φ q = y} := fun y => by
    by_cases hne : Nonempty {q : KS2 // Φ q = y}
    · obtain ⟨⟨q₀, hq₀⟩⟩ := hne
      let sqO : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
      have : Finite ((𝓞 K)ˣ ⧸ sqO) := finite_units_mod_squares K
      let mapO : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK :=
        QuotientGroup.map sqO sqK (Units.map (algebraMap (𝓞 K) K).toMonoidHom) fun _ ⟨u, hu⟩ =>
          ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u, by rw [← hu]; simp [powMonoidHom]⟩
      let ψ : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK := fun u => q₀.1 * mapO u
      have hsub : ∀ q : {q : KS2 // Φ q = y}, q.1.1 ∈ Set.range ψ := fun ⟨q, hq⟩ => by
        have hreq : rof q = rof q₀ := congrArg Prod.fst (hq.trans hq₀.symm)
        have hceq : ClassGroup.mk K (Iof q) = ClassGroup.mk K (Iof q₀) := congrArg Prod.snd (hq.trans hq₀.symm)
        have hquot_one : ClassGroup.mk K (Iof q * (Iof q₀)⁻¹) = 1 := by rw [map_mul, map_inv, hceq, mul_inv_cancel]
        rw [ClassGroup.mk_def] at hquot_one
        change QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K))).range _ = 1 at hquot_one
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, MonoidHom.mem_range] at hquot_one
        obtain ⟨β', hβ'⟩ := hquot_one
        let eK : K ≃+* FractionRing (𝓞 K) := (IsLocalization.algEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))).toRingEquiv
        let β : Kˣ := Units.map eK.symm.toMonoidHom β'
        have hβ : ((Iof q * (Iof q₀)⁻¹ : (FId K)ˣ) : FId K) = spanSingleton (𝓞 K)⁰ (β : K) := by
          let cEq := canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K)); apply cEq.injective
          rw [canonicalEquiv_spanSingleton]
          have h1 : spanSingleton (𝓞 K)⁰ (β' : FractionRing (𝓞 K)) = cEq ((Iof q * (Iof q₀)⁻¹ : (FId K)ˣ) : FId K) := by
            simpa [coe_toPrincipalIdeal] using congrArg Units.val hβ'
          rw [← h1]; congr 1; exact (eK.apply_symm_apply _).symm
        let uK : Kˣ := pick q * (pick q₀)⁻¹ * (β ^ 2)⁻¹
        have hspan1 : spanSingleton (𝓞 K)⁰ (uK : K) = 1 := by
          have hJ_ne : (∏ w : S, p w.1 ^ ((rof q₀ w : ℕ) : ℤ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (hp0 w.1)
          have hdiv : spanSingleton (𝓞 K)⁰ ((pick q * (pick q₀)⁻¹ : Kˣ) : K) = spanSingleton (𝓞 K)⁰ ((β : K) ^ 2) := by
            rw [← spanSingleton_pow, ← hβ, val_mul, val_inv_eq_inv_val, ← spanSingleton_mul_spanSingleton,
              ← spanSingleton_inv, hfac_of q, hreq, hfac_of q₀, mul_inv, mul_assoc, mul_left_comm (∏ w : S, _),
              ← mul_assoc, mul_inv_cancel₀ hJ_ne, mul_one, val_mul, val_inv_eq_inv_val, mul_pow, inv_pow]
          rw [show (uK : K) = ((pick q * (pick q₀)⁻¹ : Kˣ) : K) * (((β : K) ^ 2)⁻¹) by simp [uK],
            ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv, hdiv,
            mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr (pow_ne_zero 2 β.ne_zero))]
        have hmem1 : ∀ x : Kˣ, spanSingleton (𝓞 K)⁰ (x : K) = 1 → ∃ u : 𝓞 K, algebraMap (𝓞 K) K u = (x : K) := fun x hx =>
          (mem_one_iff (𝓞 K)⁰).mp (hx ▸ mem_spanSingleton_self (𝓞 K)⁰ (x : K))
        obtain ⟨uO, huO⟩ := hmem1 uK hspan1
        obtain ⟨vO, hvO⟩ := hmem1 uK⁻¹ (by rw [val_inv_eq_inv_val, ← spanSingleton_inv, hspan1, inv_one])
        have huv : uO * vO = 1 := IsFractionRing.injective (𝓞 K) K <| by
          rw [map_mul, map_one, huO, hvO, val_inv_eq_inv_val, mul_inv_cancel₀ uK.ne_zero]
        refine ⟨QuotientGroup.mk ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩, ?_⟩
        dsimp only [ψ, mapO]; rw [← hpick q₀, ← hpick q, map_mk, ← mk_mul, QuotientGroup.eq]
        refine ⟨β, Units.ext ?_⟩; change (β : K) ^ 2 = _
        have hu_eq : (Units.map (algebraMap (𝓞 K) K).toMonoidHom ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩ : K) = (uK : K) := huO
        simp only [val_mul, val_inv_eq_inv_val, hu_eq, uK, val_pow_eq_pow_val]; field_simp [β.ne_zero, (pick q₀).ne_zero]
      have : Finite (Set.range ψ) := Set.finite_range ψ
      exact Finite.of_injective (fun q : {q : KS2 // Φ q = y} => (⟨q.1.1, hsub q⟩ : Set.range ψ))
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Set.range ψ => x.1) h))
    · rw [not_nonempty_iff] at hne; exact inferInstance
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv Φ)

lemma finite_sha2_short (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Finite {x : (curve A B).tateShafarevich // (2 : ℕ) • x = 0} := by
  let E := curve A B; let gR := E.galoisRepresentation; let Sha2 := {x : E.tateShafarevich // (2 : ℕ) • x = 0}
  obtain ⟨R⟩ := exists_cubic_roots A B hΔ
  let K : IntermediateField ℚ Kbar := adjoin ℚ ({R.e₁, R.e₂, R.e₃} : Set Kbar)
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin fun y _ => (isAlgebraic ℚ).isIntegral.isIntegral y
  have : NumberField K := ⟨⟩
  have he1K : R.e₁ ∈ K := subset_adjoin ℚ _ (by simp)
  have he2K : R.e₂ ∈ K := subset_adjoin ℚ _ (by simp)
  have he3K : R.e₃ ∈ K := subset_adjoin ℚ _ (by simp)
  obtain ⟨Z, hZ_inj, hZ_cont⟩ := sha_two_torsion_to_cocycle A B hΔ
  let Galℚ := Gal(Kbar/ℚ); let H := K.fixingSubgroup
  let Z' : Sha2 → Galℚ → gR := fun x σ => (Z x).z σ
  have hZ'_mul : ∀ x (σ τ : Galℚ), Z' x (σ * τ) = Z' x σ + gR.ρ σ (Z' x τ) := fun x => (Z x).mul
  have hZ_one : ∀ x, Z' x 1 = 0 := fun x => by have h1 := (Z x).mul 1 1; rw [mul_one, map_one] at h1; exact left_eq_add.mp h1
  have hquot_fin : Finite (Galℚ ⧸ H) := by
    let desc : (Galℚ ⧸ H) → (K →ₐ[ℚ] Kbar) :=
      Quotient.lift (fun σ : Galℚ => σ.toAlgHom.comp K.val) fun σ₁ σ₂ hrel => by
        ext x; have h1 : (σ₁⁻¹ * σ₂) (x : Kbar) = (x : Kbar) := (QuotientGroup.leftRel_apply.mp hrel) x
        change σ₁ (x : Kbar) = σ₂ (x : Kbar); simpa [AlgEquiv.mul_apply] using (congrArg σ₁ h1).symm
    refine Finite.of_injective desc fun q₁ q₂ hq => ?_
    obtain ⟨σ₁, rfl⟩ := mk_surjective q₁; obtain ⟨σ₂, rfl⟩ := mk_surjective q₂
    rw [QuotientGroup.eq]; intro x
    have hx : σ₁ (x : Kbar) = σ₂ (x : Kbar) := AlgHom.congr_fun hq x
    change σ₁⁻¹ (σ₂ (x : Kbar)) = (x : Kbar); rw [← hx]; exact σ₁.symm_apply_apply _
  let E2 := {T : gR // (2 : ℕ) • T = 0}
  have hE2_fin : Finite E2 := by
    let fE2 : E2 → Fin 4 := fun T => match (T.1 : (E⁄Kbar).Point) with
      | .zero => 0 | .some x _ _ => if x = R.e₁ then 1 else if x = R.e₂ then 2 else 3
    refine Finite.of_injective fE2 fun T₁ T₂ h => Subtype.ext ?_
    rcases two_torsion_cases A B R T₁.1 T₁.2 with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases two_torsion_cases A B R T₂.1 T₂.2 with h2 | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    all_goals dsimp [fE2] at h; rw [h1, h2] at h; first
      | exact h1.trans h2.symm
      | (simp only [R.h12.symm, R.h13.symm, R.h23.symm, ↓reduceIte] at h; contradiction)
  let dQ : ℚ := ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ); let dO : 𝓞 K := algebraMap ℤ (𝓞 K) (4 * A ^ 3 + 27 * B ^ 2)
  have hdO_cast : algebraMap (𝓞 K) K dO = algebraMap ℚ K dQ := by
    change algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) _) = _; rw [← algebraMap_apply ℤ (𝓞 K) K]; simp [dQ]
  have hdO_ne : dO ≠ 0 := fun h0 => hΔ <| by
    have : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) = 0 :=
      (algebraMap ℚ K).injective (by change algebraMap ℚ K dQ = algebraMap ℚ K 0; rw [← hdO_cast, h0, map_zero, map_zero])
    exact_mod_cast this
  have hS_fin : {w : Spec K | w.valuation K (algebraMap ℚ K dQ) < 1}.Finite :=
    (finite_count_support K (Ideal.span {dO}) (by simp [hdO_ne])).subset fun w hw => by
      simp only [Set.mem_ofPred_eq] at hw; rw [← hdO_cast, valuation_lt_one_iff_dvd] at hw
      exact (Associates.count_ne_zero_iff_dvd (by simp [hdO_ne]) (Associates.irreducible_mk.mp w.associates_irreducible)).mpr hw
  let S := hS_fin.toFinset; let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))}
  have : Finite KS2 := finite_KS2 K S
  have hgood : ∀ w : Spec K, w ∉ S → w.valuation K (algebraMap ℚ K dQ) = 1 := fun w hw =>
    le_antisymm (hdO_cast ▸ w.valuation_le_one dO) (not_lt.mp fun hlt => hw (hS_fin.mem_toFinset.mpr hlt))
  have hK_fix_E2 : ∀ (τ : H) (T : gR), (2 : ℕ) • T = 0 → gR.ρ τ.1 T = T :=
    fun τ => fix_two_torsion A B R τ.1 ⟨τ.2 ⟨R.e₁, he1K⟩, τ.2 ⟨R.e₂, he2K⟩, τ.2 ⟨R.e₃, he3K⟩⟩
  have hkummer : ∀ (R' : RootTriple A B), K = adjoin ℚ ({R'.e₁, R'.e₂, R'.e₃} : Set Kbar) →
      ∃ qOf : Sha2 → KS2, ∀ x₁ x₂, qOf x₁ = qOf x₂ → ∀ τ : H, chi1 A B R'.e₁ (Z' x₁ τ.1) = chi1 A B R'.e₁ (Z' x₂ τ.1) := by
    intro R' hK'
    let ψ : Sha2 → (H →* ℤˣ) := fun x =>
      { toFun := fun τ => chi1 A B R'.e₁ (Z' x τ.1)
        map_one' := by change chi1 A B R'.e₁ (Z' x 1) = 1; rw [hZ_one x]; rfl
        map_mul' := fun τ₁ τ₂ => by
          change chi1 A B R'.e₁ (Z' x (τ₁.1 * τ₂.1)) = chi1 A B R'.e₁ (Z' x τ₁.1) * chi1 A B R'.e₁ (Z' x τ₂.1)
          rw [hZ'_mul x τ₁.1 τ₂.1, hK_fix_E2 τ₁ _ ((Z x).two τ₂.1)]
          exact chi1_add A B hΔ R' ((Z x).two τ₁.1) ((Z x).two τ₂.1) }
    have hkum : ∀ x, ∃ (α : Kˣ) (s : Kbarˣ), (s : Kbar) ^ 2 = (α : Kbar) ∧
        ∀ τ : H, τ.1 (s : Kbar) = ((ψ x τ : ℤ) : Kbar) * (s : Kbar) := fun x => by
      have : DiscreteTopology gR := ⟨rfl⟩
      exact quadratic_kummer K (ψ x) <|
        (isOpen_discrete {T : gR | chi1 A B R'.e₁ T = 1}).preimage ((hZ_cont x).comp continuous_subtype_val)
    let αOf := fun x => choose (hkum x); let sOf := fun x => choose (choose_spec (hkum x))
    have hs_sq : ∀ x, (sOf x : Kbar) ^ 2 = (αOf x : Kbar) := fun x => (choose_spec (choose_spec (hkum x))).1
    have hs_act : ∀ x (τ : H), τ.1 (sOf x : Kbar) = chi1K A B R'.e₁ ((Z x).z τ.1) * (sOf x : Kbar) :=
      fun x τ => (choose_spec (choose_spec (hkum x))).2 τ
    refine ⟨fun x => ⟨QuotientGroup.mk (αOf x), fun α' hα' w hw => ?_⟩, fun x₁ x₂ hq τ => ?_⟩
    · obtain ⟨u, hu⟩ := local_even_valuation_step R' K hK' (Z x) (αOf x) (sOf x) (hs_sq x) (hs_act x) w (hgood w hw)
      obtain ⟨β, hβ⟩ := QuotientGroup.eq.mp hα'.symm
      have heq : (α' : K) = (αOf x : K) * (β : K) ^ 2 := by
        simpa using congrArg Units.val (eq_mul_of_inv_mul_eq hβ.symm)
      rw [heq, map_mul, map_pow, hu, sq]; exact ⟨u * w.valuation K (β : K), (mul_mul_mul_comm _ _ _ _).symm⟩
    · obtain ⟨β, hβ⟩ := QuotientGroup.eq.mp (congrArg Subtype.val hq)
      have hα2 : (αOf x₂ : Kbar) = (αOf x₁ : Kbar) * (β : Kbar) ^ 2 := by
        simpa using congrArg (fun u : Kˣ => ((u : K) : Kbar)) (eq_mul_of_inv_mul_eq hβ.symm)
      have hsq : (sOf x₂ : Kbar) ^ 2 = ((sOf x₁ : Kbar) * (β : Kbar)) ^ 2 := by rw [mul_pow, hs_sq, hs_sq, hα2]
      have hβ_fix : τ.1 (β : Kbar) = (β : Kbar) := τ.2 (β : K)
      have hne : (sOf x₁ : Kbar) * (β : Kbar) ≠ 0 := mul_ne_zero (sOf x₁).ne_zero (by exact_mod_cast β.ne_zero)
      apply Units.ext; exact_mod_cast (show chi1K A B R'.e₁ (Z' x₁ τ.1) = chi1K A B R'.e₁ (Z' x₂ τ.1) by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;>
          (have h1 := hs_act x₂ τ; rw [h] at h1; simp only [map_neg, map_mul, hs_act x₁ τ, hβ_fix] at h1)
        · exact mul_right_cancel₀ hne (by linear_combination h1)
        · exact mul_right_cancel₀ hne (by linear_combination -h1))
  let R2 : RootTriple A B := ⟨R.e₂, R.e₁, R.e₃, R.h12.symm, R.h23, R.h13,
    by linear_combination R.hsum, by linear_combination R.hA, by linear_combination R.hB⟩
  obtain ⟨q1Of, hq1_inj⟩ := hkummer R rfl
  obtain ⟨q2Of, hq2_inj⟩ := hkummer R2
    (by dsimp [K, R2]; congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  let rep := fun c : Galℚ ⧸ H => choose (mk_surjective c)
  have hrep : ∀ c, QuotientGroup.mk (s := H) (rep c) = c := fun c => choose_spec (mk_surjective c)
  let Φ : Sha2 → ((Galℚ ⧸ H) → E2) × KS2 × KS2 := fun x => (fun c => ⟨Z' x (rep c), (Z x).two (rep c)⟩, q1Of x, q2Of x)
  refine Finite.of_injective Φ fun x₁ x₂ hΦ => hZ_inj <| funext fun σ => ?_
  let σ' : Galℚ := σ; let c := QuotientGroup.mk (s := H) σ'
  let τ : H := ⟨(rep c)⁻¹ * σ', by rw [← QuotientGroup.eq, hrep c]⟩
  have hσ_eq : σ' = rep c * τ.1 := by change σ' = rep c * ((rep c)⁻¹ * σ'); group
  have h1 : Z' x₁ (rep c) = Z' x₂ (rep c) := congrArg Subtype.val (congrFun (congrArg Prod.fst hΦ) c)
  have h2 : Z' x₁ τ.1 = Z' x₂ τ.1 := eq_of_chi1_eq A B R ((Z x₁).two τ.1) ((Z x₂).two τ.1)
    (hq1_inj x₁ x₂ (congrArg (fun p => p.2.1) hΦ) τ) (hq2_inj x₁ x₂ (congrArg (fun p => p.2.2) hΦ) τ)
  change Z' x₁ σ' = Z' x₂ σ'; rw [hσ_eq, hZ'_mul x₁, hZ'_mul x₂, h1, h2]

theorem finite_sha2_all (E : Affine ℚ) [E.IsElliptic] :
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := by
  obtain ⟨C, A, B, hΔ, hCE⟩ := exists_short_integral_model E
  exact finite_sha2_of_vc E C (hCE ▸ finite_sha2_short A B hΔ)

end KS2AndMain

end OMA_Sha2

private theorem two_power_kernels_stabilize (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ A] : ∃ b : ℕ, ∀ x : A,
    (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0 := by
  let kernel (n : ℕ) : Submodule ℤ A :=
    LinearMap.ker ((2 ^ n : ℕ) • (LinearMap.id : A →ₗ[ℤ] A))
  have mem_kernel (n : ℕ) (x : A) : x ∈ kernel n ↔ (2 ^ n : ℕ) • x = 0 := by
    simp only [kernel, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
  have increasing : Monotone kernel := monotone_nat_of_le_succ fun n x hx => by
    rw [mem_kernel] at hx ⊢
    rw [pow_succ', mul_smul, hx, smul_zero]
  obtain ⟨b, hb⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance)
    (⟨kernel, increasing⟩ : ℕ →o Submodule ℤ A)
  refine ⟨b, fun x hx => (mem_kernel b x).mp ?_⟩
  have stable : kernel b = kernel (b + 1) := hb (b + 1) (Nat.le_succ b)
  rw [stable]
  exact (mem_kernel (b + 1) x).mpr hx

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1.H1 := by
  intro E _
  let _ : AddGroup.FG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  let _ : Module.Finite ℤ E.Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mp
    (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg E.Point (n := 2) (by decide)),
    OMA_Sha2.finite_sha2_all E, two_power_kernels_stabilize E.Point⟩
