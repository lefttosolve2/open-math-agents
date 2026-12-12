import OMAStatements.S_mo_361991
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace OMA.P361991

open OMA.S_mo_361991

theorem xcancel {K : Type*} [CommRing K] {a b : ChartRing K} (h : X * a = X * b) : a = b :=
  isRegular_X.left h

theorem dvd_aux {K : Type*} [CommRing K] (p : ChartRing K) (h : p.eval 0 = 0) :
    p = X * divX p := by
  have := divX_mul_X_add p
  rw [coeff_zero_eq_eval_zero, h, map_zero, add_zero] at this
  rw [mul_comm]; exact this.symm

theorem part1a {K : Type*} [CommRing K] :
    ((∀ α₁ β₁ α₂ β₂ : ChartRing K, dBeta0 α₁ β₁ = dBeta0 α₂ β₂ → α₁ = α₂ ∧ β₁ = β₂) ∧
        (∀ p : Polynomial K, ∃ fg : ChartRing K × ChartRing K, q0 fg = p) ∧
        (∀ fg : ChartRing K × ChartRing K, q0 fg = 0 ↔ ∃ α β : ChartRing K, dBeta0 α β = fg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α₁ β₁ α₂ β₂ h
    simp only [dBeta0, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact ⟨rfl, xcancel (add_left_cancel h2)⟩
  · intro p
    refine ⟨(0, C p), ?_⟩
    simp [q0]
  · intro fg
    constructor
    · intro h
      refine ⟨fg.1, divX (fg.2 - C X * fg.1), ?_⟩
      have h0 : (fg.2 - C X * fg.1).eval 0 = 0 := by
        simp only [q0] at h
        simp only [eval_sub, eval_mul, eval_C]
        exact h
      have := dvd_aux _ h0
      simp only [dBeta0]
      rw [← this]
      ext <;> simp
    · rintro ⟨α, β, rfl⟩
      simp [q0, dBeta0]

theorem part1b {K : Type*} [CommRing K] :
    ((∀ γ₁ δ₁ γ₂ δ₂ : ChartRing K, dBeta1 γ₁ δ₁ = dBeta1 γ₂ δ₂ → γ₁ = γ₂ ∧ δ₁ = δ₂) ∧
        (∀ p : Polynomial K, ∃ fg : ChartRing K × ChartRing K, q1 fg = p) ∧
        (∀ fg : ChartRing K × ChartRing K, q1 fg = 0 ↔ ∃ γ δ : ChartRing K, dBeta1 γ δ = fg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α₁ β₁ α₂ β₂ h
    simp only [dBeta1, Prod.mk.injEq] at h
    obtain ⟨h2, h1⟩ := h
    subst h1
    exact ⟨rfl, xcancel (add_left_cancel h2)⟩
  · intro p
    refine ⟨(C (-p), 0), ?_⟩
    simp [q1]
  · intro fg
    constructor
    · intro h
      refine ⟨fg.2, divX (fg.1 - C X * fg.2), ?_⟩
      have h0 : (fg.1 - C X * fg.2).eval 0 = 0 := by
        simp only [q1] at h
        simp only [eval_sub, eval_mul, eval_C]
        rw [← neg_eq_zero, neg_sub]; exact h
      have := dvd_aux _ h0
      simp only [dBeta1]
      rw [← this]
      ext <;> simp
    · rintro ⟨α, β, rfl⟩
      simp [q1, dBeta1]

theorem part2 {K : Type*} [CommRing K] (a b c d : K) :
    (q0 (constVec c d) = sectionU0 a b ∧ q1 (constVec c d) = sectionU1 a b) ↔
          (c = -b ∧ d = a) := by
  simp only [q0, q1, constVec, sectionU0, sectionU1, eval_C]
  constructor
  · rintro ⟨h1, -⟩
    have e0 := congrArg (fun p => Polynomial.coeff p 0) h1
    have e1 := congrArg (fun p => Polynomial.coeff p 1) h1
    simp at e0 e1
    exact ⟨by rw [← e1]; ring, e0⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · simp only [C_neg]; ring
    · simp only [C_neg]; ring

theorem dual_ext {K : Type*} {z w : DualNum K} (h1 : z.re = w.re) (h2 : z.eps = w.eps) : z = w := by
  cases z; cases w; simp_all

theorem dual_iff {K : Type*} {z w : DualNum K} : z = w ↔ z.re = w.re ∧ z.eps = w.eps :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => dual_ext h.1 h.2⟩

theorem part3 {K : Type*} [CommRing K] :
      ((∀ c₁ d₁ c₂ d₂ : K, ∀ p : DualNum K × DualNum K,
          infTranslate c₁ d₁ (infTranslate c₂ d₂ p) = infTranslate (c₁ + c₂) (d₁ + d₂) p) ∧
       (∀ c d : K, ∀ p : DualNum K × DualNum K,
          infTranslate c d (infTranslate (-c) (-d) p) = p ∧
          infTranslate (-c) (-d) (infTranslate c d p) = p) ∧
       (∀ c d : K, ∀ x' y' X Y : DualNum K,
          movingBlowupEq c d (infTranslate c d (x', y')).1 (infTranslate c d (x', y')).2 X Y ↔
            trivialBlowupEq x' y' X Y) ∧
       (∀ c d : K, ∀ x y X Y : DualNum K,
          movingBlowupEq c d x y X Y → x.re * Y.re = y.re * X.re) ∧
       (∀ a b x y u v : K,
          (movingBlowupEq (-b) a ⟨x, 0⟩ ⟨y, a + b * u⟩ (dualOfBase 1) (dualOfBase u) ↔ y = x * u) ∧
          (movingBlowupEq (-b) a ⟨x, -(a * v + b)⟩ ⟨y, 0⟩ (dualOfBase v) (dualOfBase 1) ↔
            x = y * v))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro c₁ d₁ c₂ d₂ ⟨p1, p2⟩
    simp only [infTranslate, dualAdd, dualEps, Prod.mk.injEq]
    constructor <;> apply dual_ext <;> simp <;> ring
  · rintro c d ⟨p1, p2⟩
    simp only [infTranslate, dualAdd, dualEps, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply dual_ext <;> simp
  · intro c d x' y' X Y
    have h1 : dualSub (infTranslate c d (x', y')).1 (dualEps c) = x' := by
      apply dual_ext <;> simp [infTranslate, dualSub, dualAdd, dualEps]
    have h2 : dualSub (infTranslate c d (x', y')).2 (dualEps d) = y' := by
      apply dual_ext <;> simp [infTranslate, dualSub, dualAdd, dualEps]
    simp only [movingBlowupEq, trivialBlowupEq, h1, h2]
  · intro c d x y X Y h
    have := congrArg DualNum.re h
    simpa [dualMul, dualSub, dualEps] using this
  · intro a b x y u v
    constructor
    · simp only [movingBlowupEq, dual_iff, dualMul, dualSub, dualEps, dualOfBase]
      constructor
      · rintro ⟨h, -⟩; linear_combination -h
      · rintro rfl; constructor <;> ring
    · simp only [movingBlowupEq, dual_iff, dualMul, dualSub, dualEps, dualOfBase]
      constructor
      · rintro ⟨h, -⟩; linear_combination h
      · rintro rfl; constructor <;> ring

theorem part4 {K : Type*} [CommRing K] (c d : K) :
    (∃ α β : ChartRing K, dBeta0 α β = constVec c d) ↔ (c = 0 ∧ d = 0) := by
  constructor
  · rintro ⟨α, β, h⟩
    simp only [dBeta0, constVec, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have e := congrArg (fun p => Polynomial.eval 0 p) h2
    simp only [eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero] at e
    have e0 := congrArg (fun p => Polynomial.coeff p 0) e
    have e1 := congrArg (fun p => Polynomial.coeff p 1) e
    simp at e0 e1
    exact ⟨e1, e0.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 0, by simp [dBeta0, constVec]⟩

theorem overlap {K : Type*} [CommRing K] :
    ∀ f g u v X Y : K, Y = u * X → v * u = 1 → (v * g - f) * Y = (g - u * f) * X := by
  intro f g u v X Y hY hv
  subst hY
  linear_combination (g * X) * hv

end OMA.P361991

theorem OMA.solution : type_of% @OMA.S_mo_361991.main := by
  intro K _
  exact ⟨⟨OMA.P361991.part1a, OMA.P361991.part1b, OMA.P361991.overlap⟩,
    OMA.P361991.part2, OMA.P361991.part3, OMA.P361991.part4⟩
