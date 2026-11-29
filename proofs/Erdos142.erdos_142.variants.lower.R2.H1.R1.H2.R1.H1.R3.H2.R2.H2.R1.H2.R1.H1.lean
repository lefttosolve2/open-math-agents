import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R2.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W66P_Erdos142_variantslowerR2H1R1H2R1H1R3H2R2H2R1H2R1H1

open scoped BigOperators

private lemma gvn_u4_quadrilinear (q : ℕ) [Fact q.Prime]
    (g₀ g₁ g₂ g₃ g₄ : ZMod q → ℝ) (c₁ c₂ c₃ c₄ : ZMod q)
    (hc₄ : c₄ ≠ 0) (hc₄₁ : c₄ - c₁ ≠ 0) (hc₄₂ : c₄ - c₂ ≠ 0) (hc₄₃ : c₄ - c₃ ≠ 0)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) (hg₃ : ∀ x, |g₃ x| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q,
      g₀ x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d)) ^ 16 ≤
      (q : ℝ) ^ 27 *
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (g₄ x * g₄ (x + h₁) * g₄ (x + h₂) * g₄ (x + h₁ + h₂)) *
          (g₄ (x + h₃) * g₄ (x + h₁ + h₃) * g₄ (x + h₂ + h₃) * g₄ (x + h₁ + h₂ + h₃)) *
          ((g₄ (x + h₄) * g₄ (x + h₁ + h₄) * g₄ (x + h₂ + h₄) * g₄ (x + h₁ + h₂ + h₄)) *
           (g₄ (x + h₃ + h₄) * g₄ (x + h₁ + h₃ + h₄) * g₄ (x + h₂ + h₃ + h₄) * g₄ (x + h₁ + h₂ + h₃ + h₄))) := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hsq1 : ∀ {a : ℝ}, |a| ≤ 1 → a ^ 2 ≤ 1 := fun {a} ha => by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have habs_mul : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let D1 (f : ZMod q → ℝ) (a₁ h₁ x : ZMod q) : ℝ := f x * f (x + a₁ * h₁)
  let D2 (f : ZMod q → ℝ) (a₁ a₂ h₁ h₂ x : ZMod q) : ℝ :=
    D1 f a₁ h₁ x * D1 f a₁ h₁ (x + a₂ * h₂)
  let D3 (f : ZMod q → ℝ) (a₁ a₂ a₃ h₁ h₂ h₃ x : ZMod q) : ℝ :=
    D2 f a₁ a₂ h₁ h₂ x * D2 f a₁ a₂ h₁ h₂ (x + a₃ * h₃)
  let D4 (f : ZMod q → ℝ) (a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ x : ZMod q) : ℝ :=
    D3 f a₁ a₂ a₃ h₁ h₂ h₃ x * D3 f a₁ a₂ a₃ h₁ h₂ h₃ (x + a₄ * h₄)
  let I : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    g₀ x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d)
  let S₁ : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, ∑ h₁ : ZMod q,
    D1 g₁ c₁ h₁ (x + c₁ * d) * D1 g₂ c₂ h₁ (x + c₂ * d) *
    D1 g₃ c₃ h₁ (x + c₃ * d) * D1 g₄ c₄ h₁ (x + c₄ * d)
  let S₂ : ℝ := ∑ h₁ : ZMod q, ∑ y : ZMod q, ∑ d : ZMod q, ∑ h₂ : ZMod q,
    D2 g₂ c₂ (c₂ - c₁) h₁ h₂ (y + (c₂ - c₁) * d) *
    D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (y + (c₃ - c₁) * d) *
    D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (y + (c₄ - c₁) * d)
  let S₃ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ z : ZMod q, ∑ d : ZMod q, ∑ h₃ : ZMod q,
    D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) h₁ h₂ h₃ (z + (c₃ - c₂) * d) *
    D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (z + (c₄ - c₂) * d)
  let S₄ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ w : ZMod q, ∑ d : ZMod q, ∑ h₄ : ZMod q,
    D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ (w + (c₄ - c₃) * d)
  -- Step 1: CS over x to eliminate g₀
  have hstep1 : I ^ 2 ≤ (q : ℝ) * S₁ := by
    have hIeq : I = ∑ x : ZMod q, g₀ x *
        (∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d)) := by
      dsimp only [I]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q)) g₀
      (fun x => ∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d))
    have hg0sq : ∑ x : ZMod q, g₀ x ^ 2 ≤ (q : ℝ) := by
      calc ∑ x : ZMod q, g₀ x ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => hsq1 (hg₀ x)
        _ = (q : ℝ) := by simp [ZMod.card q]
    have hsum1 : ∑ x : ZMod q,
        (∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d)) ^ 2 = S₁ := by
      dsimp only [S₁]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.addRight d)
        (fun h₁ => (g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d)) *
          (g₁ (x + c₁ * (h₁ + d)) * g₂ (x + c₂ * (h₁ + d)) * g₃ (x + c₃ * (h₁ + d)) * g₄ (x + c₄ * (h₁ + d))))
        (fun d' => (g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d) * g₄ (x + c₄ * d)) *
          (g₁ (x + c₁ * d') * g₂ (x + c₂ * d') * g₃ (x + c₃ * d') * g₄ (x + c₄ * d')))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      dsimp only [D1]
      have a1 : x + c₁ * (h₁ + d) = x + c₁ * d + c₁ * h₁ := by ring
      have a2 : x + c₂ * (h₁ + d) = x + c₂ * d + c₂ * h₁ := by ring
      have a3 : x + c₃ * (h₁ + d) = x + c₃ * d + c₃ * h₁ := by ring
      have a4 : x + c₄ * (h₁ + d) = x + c₄ * d + c₄ * h₁ := by ring
      rw [a1, a2, a3, a4]; ring
    rw [hIeq, ← hsum1]
    exact hcs.trans (mul_le_mul_of_nonneg_right hg0sq (Finset.sum_nonneg fun x _ => sq_nonneg _))
  -- Step 2: CS over (h₁, y) to eliminate D1 g₁
  have hstep2 : S₁ ^ 2 ≤ (q : ℝ) ^ 2 * S₂ := by
    have hS1eq : S₁ = ∑ h₁ : ZMod q, ∑ y : ZMod q,
        D1 g₁ c₁ h₁ y *
          (∑ d : ZMod q,
            D1 g₂ c₂ h₁ (y + (c₂ - c₁) * d) *
            D1 g₃ c₃ h₁ (y + (c₃ - c₁) * d) *
            D1 g₄ c₄ h₁ (y + (c₄ - c₁) * d)) := by
      have hre : S₁ = ∑ d : ZMod q, ∑ h₁ : ZMod q, ∑ y : ZMod q,
          D1 g₁ c₁ h₁ y * D1 g₂ c₂ h₁ (y + (c₂ - c₁) * d) *
          D1 g₃ c₃ h₁ (y + (c₃ - c₁) * d) * D1 g₄ c₄ h₁ (y + (c₄ - c₁) * d) := by
        dsimp only [S₁]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [← Fintype.sum_equiv (Equiv.addRight (c₁ * d))
          (fun x => D1 g₁ c₁ h₁ (x + c₁ * d) * D1 g₂ c₂ h₁ (x + c₁ * d + (c₂ - c₁) * d) *
            D1 g₃ c₃ h₁ (x + c₁ * d + (c₃ - c₁) * d) * D1 g₄ c₄ h₁ (x + c₁ * d + (c₄ - c₁) * d))
          (fun y => D1 g₁ c₁ h₁ y * D1 g₂ c₂ h₁ (y + (c₂ - c₁) * d) *
            D1 g₃ c₃ h₁ (y + (c₃ - c₁) * d) * D1 g₄ c₄ h₁ (y + (c₄ - c₁) * d))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have b2 : x + c₁ * d + (c₂ - c₁) * d = x + c₂ * d := by ring
        have b3 : x + c₁ * d + (c₃ - c₁) * d = x + c₃ * d := by ring
        have b4 : x + c₁ * d + (c₄ - c₁) * d = x + c₄ * d := by ring
        rw [b2, b3, b4]
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => D1 g₁ c₁ p.1 p.2)
      (fun p => ∑ d : ZMod q,
        D1 g₂ c₂ p.1 (p.2 + (c₂ - c₁) * d) *
        D1 g₃ c₃ p.1 (p.2 + (c₃ - c₁) * d) *
        D1 g₄ c₄ p.1 (p.2 + (c₄ - c₁) * d))
    have hD1sq : ∑ p : ZMod q × ZMod q, (D1 g₁ c₁ p.1 p.2) ^ 2 ≤ (q : ℝ) ^ 2 := by
      calc ∑ p : ZMod q × ZMod q, (D1 g₁ c₁ p.1 p.2) ^ 2
          ≤ ∑ _p : ZMod q × ZMod q, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => hsq1 (habs_mul (hg₁ _) (hg₁ _))
        _ = (q : ℝ) ^ 2 := by simp [ZMod.card q, sq]
    have hsum2 : ∑ p : ZMod q × ZMod q,
        (∑ d : ZMod q,
          D1 g₂ c₂ p.1 (p.2 + (c₂ - c₁) * d) *
          D1 g₃ c₃ p.1 (p.2 + (c₃ - c₁) * d) *
          D1 g₄ c₄ p.1 (p.2 + (c₄ - c₁) * d)) ^ 2 = S₂ := by
      rw [Fintype.sum_prod_type]
      dsimp only [S₂]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun y _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.addRight d)
        (fun h₂ => (D1 g₂ c₂ h₁ (y + (c₂ - c₁) * d) * D1 g₃ c₃ h₁ (y + (c₃ - c₁) * d) * D1 g₄ c₄ h₁ (y + (c₄ - c₁) * d)) *
          (D1 g₂ c₂ h₁ (y + (c₂ - c₁) * (h₂ + d)) * D1 g₃ c₃ h₁ (y + (c₃ - c₁) * (h₂ + d)) * D1 g₄ c₄ h₁ (y + (c₄ - c₁) * (h₂ + d))))
        (fun d' => (D1 g₂ c₂ h₁ (y + (c₂ - c₁) * d) * D1 g₃ c₃ h₁ (y + (c₃ - c₁) * d) * D1 g₄ c₄ h₁ (y + (c₄ - c₁) * d)) *
          (D1 g₂ c₂ h₁ (y + (c₂ - c₁) * d') * D1 g₃ c₃ h₁ (y + (c₃ - c₁) * d') * D1 g₄ c₄ h₁ (y + (c₄ - c₁) * d')))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      dsimp only [D2]
      have a2 : y + (c₂ - c₁) * (h₂ + d) = y + (c₂ - c₁) * d + (c₂ - c₁) * h₂ := by ring
      have a3 : y + (c₃ - c₁) * (h₂ + d) = y + (c₃ - c₁) * d + (c₃ - c₁) * h₂ := by ring
      have a4 : y + (c₄ - c₁) * (h₂ + d) = y + (c₄ - c₁) * d + (c₄ - c₁) * h₂ := by ring
      rw [a2, a3, a4]; ring
    simp_rw [Fintype.sum_prod_type] at hcs hsum2 hD1sq
    rw [hS1eq, ← hsum2]
    exact hcs.trans (mul_le_mul_of_nonneg_right hD1sq (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Step 3: CS over (h₁, h₂, z) to eliminate D2 g₂
  have hstep3 : S₂ ^ 2 ≤ (q : ℝ) ^ 3 * S₃ := by
    have hS2eq : S₂ = ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ z : ZMod q,
        D2 g₂ c₂ (c₂ - c₁) h₁ h₂ z *
          (∑ d : ZMod q,
            D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * d) *
            D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * d)) := by
      dsimp only [S₂]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      have hre : ∑ y : ZMod q, ∑ d : ZMod q, ∑ h₂ : ZMod q,
            D2 g₂ c₂ (c₂ - c₁) h₁ h₂ (y + (c₂ - c₁) * d) *
            D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (y + (c₃ - c₁) * d) *
            D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (y + (c₄ - c₁) * d) =
          ∑ d : ZMod q, ∑ h₂ : ZMod q, ∑ z : ZMod q,
            D2 g₂ c₂ (c₂ - c₁) h₁ h₂ z *
            D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * d) *
            D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [← Fintype.sum_equiv (Equiv.addRight ((c₂ - c₁) * d))
          (fun y => D2 g₂ c₂ (c₂ - c₁) h₁ h₂ (y + (c₂ - c₁) * d) *
            D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (y + (c₂ - c₁) * d + (c₃ - c₂) * d) *
            D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (y + (c₂ - c₁) * d + (c₄ - c₂) * d))
          (fun z => D2 g₂ c₂ (c₂ - c₁) h₁ h₂ z *
            D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * d) *
            D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * d))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have b3 : y + (c₂ - c₁) * d + (c₃ - c₂) * d = y + (c₃ - c₁) * d := by ring
        have b4 : y + (c₂ - c₁) * d + (c₄ - c₂) * d = y + (c₄ - c₁) * d := by ring
        rw [b3, b4]
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q × ZMod q))
      (fun p => D2 g₂ c₂ (c₂ - c₁) p.1 p.2.1 p.2.2)
      (fun p => ∑ d : ZMod q,
        D2 g₃ c₃ (c₃ - c₁) p.1 p.2.1 (p.2.2 + (c₃ - c₂) * d) *
        D2 g₄ c₄ (c₄ - c₁) p.1 p.2.1 (p.2.2 + (c₄ - c₂) * d))
    have hD2sq : ∑ p : ZMod q × ZMod q × ZMod q, (D2 g₂ c₂ (c₂ - c₁) p.1 p.2.1 p.2.2) ^ 2 ≤ (q : ℝ) ^ 3 := by
      calc ∑ p : ZMod q × ZMod q × ZMod q, (D2 g₂ c₂ (c₂ - c₁) p.1 p.2.1 p.2.2) ^ 2
          ≤ ∑ _p : ZMod q × ZMod q × ZMod q, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => hsq1 (habs_mul (habs_mul (hg₂ _) (hg₂ _)) (habs_mul (hg₂ _) (hg₂ _)))
        _ = (q : ℝ) ^ 3 := by simp [ZMod.card q]; ring
    have hsum3 : ∑ p : ZMod q × ZMod q × ZMod q,
        (∑ d : ZMod q,
          D2 g₃ c₃ (c₃ - c₁) p.1 p.2.1 (p.2.2 + (c₃ - c₂) * d) *
          D2 g₄ c₄ (c₄ - c₁) p.1 p.2.1 (p.2.2 + (c₄ - c₂) * d)) ^ 2 = S₃ := by
      simp_rw [Fintype.sum_prod_type]
      dsimp only [S₃]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun z _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.addRight d)
        (fun h₃ => (D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * d) * D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * d)) *
          (D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * (h₃ + d)) * D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * (h₃ + d))))
        (fun d' => (D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * d) * D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * d)) *
          (D2 g₃ c₃ (c₃ - c₁) h₁ h₂ (z + (c₃ - c₂) * d') * D2 g₄ c₄ (c₄ - c₁) h₁ h₂ (z + (c₄ - c₂) * d')))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      dsimp only [D3]
      have a3 : z + (c₃ - c₂) * (h₃ + d) = z + (c₃ - c₂) * d + (c₃ - c₂) * h₃ := by ring
      have a4 : z + (c₄ - c₂) * (h₃ + d) = z + (c₄ - c₂) * d + (c₄ - c₂) * h₃ := by ring
      rw [a3, a4]; ring
    simp_rw [Fintype.sum_prod_type] at hcs hsum3 hD2sq
    rw [hS2eq, ← hsum3]
    exact hcs.trans (mul_le_mul_of_nonneg_right hD2sq
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Step 4: CS over ((h₁, h₂), (h₃, w)) to eliminate D3 g₃
  have hstep4 : S₃ ^ 2 ≤ (q : ℝ) ^ 4 * S₄ := by
    have hS3eq : S₃ = ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ w : ZMod q,
        D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) h₁ h₂ h₃ w *
          (∑ d : ZMod q, D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * d)) := by
      dsimp only [S₃]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      have hre : ∑ z : ZMod q, ∑ d : ZMod q, ∑ h₃ : ZMod q,
            D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) h₁ h₂ h₃ (z + (c₃ - c₂) * d) *
            D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (z + (c₄ - c₂) * d) =
          ∑ d : ZMod q, ∑ h₃ : ZMod q, ∑ w : ZMod q,
            D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) h₁ h₂ h₃ w *
            D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        rw [← Fintype.sum_equiv (Equiv.addRight ((c₃ - c₂) * d))
          (fun z => D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) h₁ h₂ h₃ (z + (c₃ - c₂) * d) *
            D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (z + (c₃ - c₂) * d + (c₄ - c₃) * d))
          (fun w => D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) h₁ h₂ h₃ w *
            D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * d))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun z _ => ?_
        have b4 : z + (c₃ - c₂) * d + (c₄ - c₃) * d = z + (c₄ - c₂) * d := by ring
        rw [b4]
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((ZMod q × ZMod q) × (ZMod q × ZMod q)))
      (fun p => D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) p.1.1 p.1.2 p.2.1 p.2.2)
      (fun p => ∑ d : ZMod q, D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) p.1.1 p.1.2 p.2.1 (p.2.2 + (c₄ - c₃) * d))
    have hD3sq : ∑ p : (ZMod q × ZMod q) × (ZMod q × ZMod q),
        (D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) p.1.1 p.1.2 p.2.1 p.2.2) ^ 2 ≤ (q : ℝ) ^ 4 := by
      calc ∑ p : (ZMod q × ZMod q) × (ZMod q × ZMod q),
            (D3 g₃ c₃ (c₃ - c₁) (c₃ - c₂) p.1.1 p.1.2 p.2.1 p.2.2) ^ 2
          ≤ ∑ _p : (ZMod q × ZMod q) × (ZMod q × ZMod q), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => hsq1 (habs_mul
              (habs_mul (habs_mul (hg₃ _) (hg₃ _)) (habs_mul (hg₃ _) (hg₃ _)))
              (habs_mul (habs_mul (hg₃ _) (hg₃ _)) (habs_mul (hg₃ _) (hg₃ _))))
        _ = (q : ℝ) ^ 4 := by simp [ZMod.card q]; ring
    have hsum4 : ∑ p : (ZMod q × ZMod q) × (ZMod q × ZMod q),
        (∑ d : ZMod q, D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) p.1.1 p.1.2 p.2.1 (p.2.2 + (c₄ - c₃) * d)) ^ 2 = S₄ := by
      simp_rw [Fintype.sum_prod_type]
      dsimp only [S₄]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun w _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.addRight d)
        (fun h₄ => D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * d) *
          D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * (h₄ + d)))
        (fun d' => D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * d) *
          D3 g₄ c₄ (c₄ - c₁) (c₄ - c₂) h₁ h₂ h₃ (w + (c₄ - c₃) * d'))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₄ _ => ?_
      dsimp only [D4]
      have a4 : w + (c₄ - c₃) * (h₄ + d) = w + (c₄ - c₃) * d + (c₄ - c₃) * h₄ := by ring
      rw [a4]
    simp_rw [Fintype.sum_prod_type] at hcs hsum4 hD3sq
    rw [hS3eq, ← hsum4]
    exact hcs.trans (mul_le_mul_of_nonneg_right hD3sq
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Step 5: Reindex S₄ = q * U4(g₄)
  have hS₄_eq : S₄ = (q : ℝ) *
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (g₄ x * g₄ (x + h₁) * g₄ (x + h₂) * g₄ (x + h₁ + h₂)) *
        (g₄ (x + h₃) * g₄ (x + h₁ + h₃) * g₄ (x + h₂ + h₃) * g₄ (x + h₁ + h₂ + h₃)) *
        ((g₄ (x + h₄) * g₄ (x + h₁ + h₄) * g₄ (x + h₂ + h₄) * g₄ (x + h₁ + h₂ + h₄)) *
         (g₄ (x + h₃ + h₄) * g₄ (x + h₁ + h₃ + h₄) * g₄ (x + h₂ + h₃ + h₄) * g₄ (x + h₁ + h₂ + h₃ + h₄))) := by
    have hdropd : S₄ = (q : ℝ) *
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ x := by
      dsimp only [S₄]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ d : ZMod q, ∑ w : ZMod q, ∑ h₄ : ZMod q,
            D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ (w + (c₄ - c₃) * d) =
          ∑ h₄ : ZMod q, ∑ x : ZMod q,
            D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ x := by
        intro d
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₄ _ => ?_
        exact Fintype.sum_equiv (Equiv.addRight ((c₄ - c₃) * d))
          (fun w => D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ (w + (c₄ - c₃) * d))
          (fun x => D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ x)
          (fun _ => rfl)
      simp_rw [hinner]
      simp [ZMod.card q]
    rw [hdropd]
    congr 1
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ c₄ hc₄)
      (fun h₁ => ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        D4 g₄ c₄ (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) h₁ h₂ h₃ h₄ x)
      (fun u₁ => ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        D4 g₄ 1 (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) u₁ h₂ h₃ h₄ x)
      (fun h₁ => Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ =>
        Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun x _ => by
          simp only [D4, D3, D2, D1, Equiv.mulLeft₀_apply, one_mul])]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ (c₄ - c₁) hc₄₁)
      (fun h₂ => ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        D4 g₄ 1 (c₄ - c₁) (c₄ - c₂) (c₄ - c₃) u₁ h₂ h₃ h₄ x)
      (fun u₂ => ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        D4 g₄ 1 1 (c₄ - c₂) (c₄ - c₃) u₁ u₂ h₃ h₄ x)
      (fun h₂ => Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun x _ => by
          simp only [D4, D3, D2, D1, Equiv.mulLeft₀_apply, one_mul])]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ (c₄ - c₂) hc₄₂)
      (fun h₃ => ∑ h₄ : ZMod q, ∑ x : ZMod q,
        D4 g₄ 1 1 (c₄ - c₂) (c₄ - c₃) u₁ u₂ h₃ h₄ x)
      (fun u₃ => ∑ h₄ : ZMod q, ∑ x : ZMod q,
        D4 g₄ 1 1 1 (c₄ - c₃) u₁ u₂ u₃ h₄ x)
      (fun h₃ => Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun x _ => by
          simp only [D4, D3, D2, D1, Equiv.mulLeft₀_apply, one_mul])]
    refine Finset.sum_congr rfl fun u₃ _ => ?_
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ (c₄ - c₃) hc₄₃)
      (fun h₄ => ∑ x : ZMod q, D4 g₄ 1 1 1 (c₄ - c₃) u₁ u₂ u₃ h₄ x)
      (fun u₄ => ∑ x : ZMod q, D4 g₄ 1 1 1 1 u₁ u₂ u₃ u₄ x)
      (fun h₄ => Finset.sum_congr rfl fun x _ => by
          simp only [D4, D3, D2, D1, Equiv.mulLeft₀_apply, one_mul])]
    refine Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [D4, D3, D2, D1, one_mul]
    have e11 : x + u₄ + u₃ + u₂ + u₁ = x + u₁ + u₂ + u₃ + u₄ := by ring
    have e10 : x + u₄ + u₃ + u₂ = x + u₂ + u₃ + u₄ := by ring
    have e9  : x + u₄ + u₃ + u₁ = x + u₁ + u₃ + u₄ := by ring
    have e8  : x + u₄ + u₂ + u₁ = x + u₁ + u₂ + u₄ := by ring
    have e7  : x + u₃ + u₂ + u₁ = x + u₁ + u₂ + u₃ := by ring
    have e6  : x + u₄ + u₃ = x + u₃ + u₄ := by ring
    have e5  : x + u₄ + u₂ = x + u₂ + u₄ := by ring
    have e4  : x + u₄ + u₁ = x + u₁ + u₄ := by ring
    have e3  : x + u₃ + u₂ = x + u₂ + u₃ := by ring
    have e2  : x + u₃ + u₁ = x + u₁ + u₃ := by ring
    have e1  : x + u₂ + u₁ = x + u₁ + u₂ := by ring
    rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; ring
  -- Combine Steps 1, 2, 3, 4
  have hI4 : I ^ 4 ≤ (q : ℝ) ^ 4 * S₂ := by
    have h1 := pow_le_pow_left₀ (sq_nonneg I) hstep1 2
    have h2 := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg (q : ℝ))
    linarith [show I ^ 4 = (I ^ 2) ^ 2 by ring,
              show ((q : ℝ) * S₁) ^ 2 = (q : ℝ) ^ 2 * S₁ ^ 2 by ring,
              show (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * S₂) = (q : ℝ) ^ 4 * S₂ by ring]
  have hI8 : I ^ 8 ≤ (q : ℝ) ^ 11 * S₃ := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ I ^ 4) hI4 2
    have h2 := mul_le_mul_of_nonneg_left hstep3 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 8)
    linarith [show I ^ 8 = (I ^ 4) ^ 2 by ring,
              show ((q : ℝ) ^ 4 * S₂) ^ 2 = (q : ℝ) ^ 8 * S₂ ^ 2 by ring,
              show (q : ℝ) ^ 8 * ((q : ℝ) ^ 3 * S₃) = (q : ℝ) ^ 11 * S₃ by ring]
  have hI16 : I ^ 16 ≤ (q : ℝ) ^ 26 * S₄ := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ I ^ 8) hI8 2
    have h2 := mul_le_mul_of_nonneg_left hstep4 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 22)
    linarith [show I ^ 16 = (I ^ 8) ^ 2 by ring,
              show ((q : ℝ) ^ 11 * S₃) ^ 2 = (q : ℝ) ^ 22 * S₃ ^ 2 by ring,
              show (q : ℝ) ^ 22 * ((q : ℝ) ^ 4 * S₄) = (q : ℝ) ^ 26 * S₄ by ring]
  rw [hS₄_eq] at hI16
  linarith [show (q : ℝ) ^ 26 * ((q : ℝ) *
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (g₄ x * g₄ (x + h₁) * g₄ (x + h₂) * g₄ (x + h₁ + h₂)) *
        (g₄ (x + h₃) * g₄ (x + h₁ + h₃) * g₄ (x + h₂ + h₃) * g₄ (x + h₁ + h₂ + h₃)) *
        ((g₄ (x + h₄) * g₄ (x + h₁ + h₄) * g₄ (x + h₂ + h₄) * g₄ (x + h₁ + h₂ + h₄)) *
         (g₄ (x + h₃ + h₄) * g₄ (x + h₁ + h₃ + h₄) * g₄ (x + h₂ + h₃ + h₄) * g₄ (x + h₁ + h₂ + h₃ + h₄)))) =
      (q : ℝ) ^ 27 *
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (g₄ x * g₄ (x + h₁) * g₄ (x + h₂) * g₄ (x + h₁ + h₂)) *
        (g₄ (x + h₃) * g₄ (x + h₁ + h₃) * g₄ (x + h₂ + h₃) * g₄ (x + h₁ + h₂ + h₃)) *
        ((g₄ (x + h₄) * g₄ (x + h₁ + h₄) * g₄ (x + h₂ + h₄) * g₄ (x + h₁ + h₂ + h₄)) *
         (g₄ (x + h₃ + h₄) * g₄ (x + h₁ + h₃ + h₄) * g₄ (x + h₂ + h₃ + h₄) * g₄ (x + h₁ + h₂ + h₃ + h₄))) by ring]

private lemma gvn_u4_5ap_direct_core (q : ℕ) [Fact q.Prime] (hq7 : 7 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) ^ 16 ≤
      (4 : ℝ) ^ 16 * (q : ℝ) ^ 27 *
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
           (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  dsimp only
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let ind : ZMod q → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod q → ℝ := fun x => ind x - α
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hqpos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have hind_le : ∀ x, |ind x| ≤ 1 := fun x => by dsimp only [ind]; split_ifs <;> norm_num
  have h1_le : ∀ _x : ZMod q, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hsum_f : ∑ x : ZMod q, f x = 0 := by
    have hsum_ind : ∑ x : ZMod q, ind x = (E.card : ℝ) := by
      dsimp only [ind]; rw [Finset.sum_boole]; simp
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
    have : (q : ℝ) * α = (E.card : ℝ) := mul_div_cancel₀ _ hqpos.ne'
    linarith
  have hcount : ∑ x : ZMod q, ∑ d : ZMod q,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) = (E.card : ℝ) := by
    have hinner : ∀ x : ZMod q, ∑ d : ZMod q,
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · simp [ind]; split_ifs <;> ring
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h1 : x + d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h2 : x + 2 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h3 : x + 3 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h4 : x + 4 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
        · simpa using h4
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ind]; rw [Finset.sum_boole]; simp
  let T₀ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * ind (y + (-3 : ZMod q) * d) * f (y + (-4 : ZMod q) * d)
  let T₁ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * (1 : ℝ) * f (y + (-3 : ZMod q) * d)
  let T₂ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * (1 : ℝ) * (1 : ℝ) * f (y + (-2 : ZMod q) * d)
  let T₃ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    (1 : ℝ) * ind (y + (4 : ZMod q) * d) * (1 : ℝ) * (1 : ℝ) * f (y + (3 : ZMod q) * d)
  have htelesc : (E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2 = T₀ + α * T₁ + α ^ 2 * T₂ + α ^ 3 * T₃ := by
    have hconst : α ^ 5 * (q : ℝ) ^ 2 = ∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 5 := by
      simp [ZMod.card q]; ring
    have hT0 : T₀ = ∑ x : ZMod q, ∑ d : ZMod q, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) := by
      dsimp only [T₀]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (4 * d))
        (fun x => ind (x + 4 * d) * ind (x + 4 * d + (-1 : ZMod q) * d) *
          ind (x + 4 * d + (-2 : ZMod q) * d) * ind (x + 4 * d + (-3 : ZMod q) * d) * f (x + 4 * d + (-4 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) *
          ind (y + (-3 : ZMod q) * d) * f (y + (-4 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 4 * d + (-1 : ZMod q) * d = x + 3 * d := by ring
      have a2 : x + 4 * d + (-2 : ZMod q) * d = x + 2 * d := by ring
      have a3 : x + 4 * d + (-3 : ZMod q) * d = x + d := by ring
      have a4 : x + 4 * d + (-4 : ZMod q) * d = x := by ring
      rw [a1, a2, a3, a4]; ring
    have hT1 : T₁ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) := by
      dsimp only [T₁]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (4 * d))
        (fun x => ind (x + 4 * d) * ind (x + 4 * d + (-1 : ZMod q) * d) *
          ind (x + 4 * d + (-2 : ZMod q) * d) * (1 : ℝ) * f (x + 4 * d + (-3 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * (1 : ℝ) * f (y + (-3 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 4 * d + (-1 : ZMod q) * d = x + 3 * d := by ring
      have a2 : x + 4 * d + (-2 : ZMod q) * d = x + 2 * d := by ring
      have a3 : x + 4 * d + (-3 : ZMod q) * d = x + d := by ring
      rw [a1, a2, a3]; ring
    have hT2 : T₂ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) := by
      dsimp only [T₂]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (4 * d))
        (fun x => ind (x + 4 * d) * ind (x + 4 * d + (-1 : ZMod q) * d) * (1 : ℝ) * (1 : ℝ) * f (x + 4 * d + (-2 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * (1 : ℝ) * (1 : ℝ) * f (y + (-2 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 4 * d + (-1 : ZMod q) * d = x + 3 * d := by ring
      have a2 : x + 4 * d + (-2 : ZMod q) * d = x + 2 * d := by ring
      rw [a1, a2]; ring
    have hT3 : T₃ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + 3 * d) * ind (x + 4 * d) := by
      dsimp only [T₃]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    have hT4 : ∑ x : ZMod q, ∑ d : ZMod q, f (x + 4 * d) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Fintype.sum_equiv (Equiv.addRight (4 * d)) (fun x => f (x + 4 * d)) f (fun _ => rfl)]
      exact hsum_f
    rw [← hcount, hconst, hT0, hT1, hT2, hT3]
    have hcomb : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) -
        (∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 5) =
        (∑ x : ZMod q, ∑ d : ZMod q, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) +
        α * (∑ x : ZMod q, ∑ d : ZMod q, f (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) +
        α ^ 2 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) +
        α ^ 3 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 3 * d) * ind (x + 4 * d)) +
        α ^ 4 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 4 * d)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [f]; ring
    rw [hcomb, hT4]; ring
  have hzn : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → (k : ZMod q) ≠ 0 := by
    intro k hk1 hk4 h0
    have hd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1ne : (1 : ZMod q) ≠ 0 := by simpa using hzn 1 (by omega) (by omega)
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using hzn 2 (by omega) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := by simpa using hzn 3 (by omega) (by omega)
  have h4ne : (4 : ZMod q) ≠ 0 := by simpa using hzn 4 (by omega) (by omega)
  let U4f : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
    (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
    (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
    ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
     (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))
  have hB0 : T₀ ^ 16 ≤ (q : ℝ) ^ 27 * U4f :=
    gvn_u4_quadrilinear q ind ind ind ind f (-1) (-2) (-3) (-4)
      (neg_ne_zero.mpr h4ne)
      (by rw [show (-4 : ZMod q) - (-1) = -(3 : ZMod q) by ring]; exact neg_ne_zero.mpr h3ne)
      (by rw [show (-4 : ZMod q) - (-2) = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (by rw [show (-4 : ZMod q) - (-3) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      hind_le hind_le hind_le hind_le
  have hB1 : T₁ ^ 16 ≤ (q : ℝ) ^ 27 * U4f :=
    gvn_u4_quadrilinear q ind ind ind (fun _ => 1) f (-1) (-2) (-4) (-3)
      (neg_ne_zero.mpr h3ne)
      (by rw [show (-3 : ZMod q) - (-1) = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (by rw [show (-3 : ZMod q) - (-2) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (-3 : ZMod q) - (-4) = (1 : ZMod q) by ring]; exact h1ne)
      hind_le hind_le hind_le h1_le
  have hB2 : T₂ ^ 16 ≤ (q : ℝ) ^ 27 * U4f :=
    gvn_u4_quadrilinear q ind ind (fun _ => 1) (fun _ => 1) f (-1) (-3) (-4) (-2)
      (neg_ne_zero.mpr h2ne)
      (by rw [show (-2 : ZMod q) - (-1) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (-2 : ZMod q) - (-3) = (1 : ZMod q) by ring]; exact h1ne)
      (by rw [show (-2 : ZMod q) - (-4) = (2 : ZMod q) by ring]; exact h2ne)
      hind_le hind_le h1_le h1_le
  have hB3 : T₃ ^ 16 ≤ (q : ℝ) ^ 27 * U4f :=
    gvn_u4_quadrilinear q (fun _ => 1) ind (fun _ => 1) (fun _ => 1) f 4 1 2 3
      h3ne
      (by rw [show (3 : ZMod q) - 4 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (3 : ZMod q) - 1 = (2 : ZMod q) by ring]; exact h2ne)
      (by rw [show (3 : ZMod q) - 2 = (1 : ZMod q) by ring]; exact h1ne)
      h1_le hind_le h1_le h1_le
  let M := max (max |T₀| |T₁|) (max |T₂| |T₃|)
  have habs_le : |(E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2| ≤ 4 * M := by
    rw [htelesc]
    have htri : |T₀ + α * T₁ + α ^ 2 * T₂ + α ^ 3 * T₃| ≤ |T₀| + |α * T₁| + |α ^ 2 * T₂| + |α ^ 3 * T₃| := by
      linarith [abs_add_le (T₀ + α * T₁ + α ^ 2 * T₂) (α ^ 3 * T₃),
                abs_add_le (T₀ + α * T₁) (α ^ 2 * T₂),
                abs_add_le T₀ (α * T₁)]
    have ha1 : |α * T₁| ≤ |T₁| := by
      rw [abs_mul, abs_of_nonneg hα0]
      exact (mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)).trans_eq (one_mul _)
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    have ha2 : |α ^ 2 * T₂| ≤ |T₂| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
      exact (mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)).trans_eq (one_mul _)
    have hα3 : α ^ 3 ≤ 1 := by nlinarith
    have ha3 : |α ^ 3 * T₃| ≤ |T₃| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 3)]
      exact (mul_le_mul_of_nonneg_right hα3 (abs_nonneg _)).trans_eq (one_mul _)
    have h0 : |T₀| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have h1 : |T₁| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : |T₂| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : |T₃| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hM16 : M ^ 16 ≤ (q : ℝ) ^ 27 * U4f := by
    have habs16 : ∀ x : ℝ, |x| ^ 16 = x ^ 16 := fun x => by
      have : |x| ^ 16 = (|x| ^ 2) ^ 8 := by ring
      rw [this, sq_abs]; ring
    dsimp only [M]
    rcases le_total (max |T₀| |T₁|) (max |T₂| |T₃|) with h01 | h10
    · rw [max_eq_right h01]
      rcases le_total |T₂| |T₃| with h23 | h32
      · rw [max_eq_right h23, habs16]; exact hB3
      · rw [max_eq_left h32, habs16]; exact hB2
    · rw [max_eq_left h10]
      rcases le_total |T₀| |T₁| with h01' | h10'
      · rw [max_eq_right h01', habs16]; exact hB1
      · rw [max_eq_left h10', habs16]; exact hB0
  have hpow : ((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) ^ 16 ≤ (4 * M) ^ 16 := by
    have hlhs : ((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) ^ 16 = |(E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2| ^ 16 := by
      have : |(E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2| ^ 16 = (|(E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2| ^ 2) ^ 8 := by ring
      rw [this, sq_abs]; ring
    rw [hlhs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 16
  calc ((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) ^ 16
      ≤ (4 * M) ^ 16 := hpow
    _ = (4 : ℝ) ^ 16 * M ^ 16 := by ring
    _ ≤ (4 : ℝ) ^ 16 * ((q : ℝ) ^ 27 * U4f) := mul_le_mul_of_nonneg_left hM16 (by positivity)
    _ = (4 : ℝ) ^ 16 * (q : ℝ) ^ 27 * U4f := by ring

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro q hq E hfree
  dsimp only
  intro hth
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqprime : q.Prime := Fact.out
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqprime.pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hqpos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  by_cases hq7 : 7 ≤ q
  · have hdir := gvn_u4_5ap_direct_core q hq7 E hfree
    dsimp only at hdir
    have hEeq : (E.card : ℝ) = α * (q : ℝ) := (div_mul_cancel₀ _ hqpos.ne').symm
    have hEq_le : (E.card : ℝ) ≤ α ^ 5 * (q : ℝ) ^ 2 / 2 := by
      have hmul : 2 * (α * (q : ℝ)) ≤ (α ^ 4 * (q : ℝ)) * (α * (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hth (mul_nonneg hα0 hqpos.le)
      linarith [show (α ^ 4 * (q : ℝ)) * (α * (q : ℝ)) = α ^ 5 * (q : ℝ) ^ 2 by ring]
    have hdiff : α ^ 5 * (q : ℝ) ^ 2 / 2 ≤ α ^ 5 * (q : ℝ) ^ 2 - (E.card : ℝ) := by linarith
    have hpow : (α ^ 5 * (q : ℝ) ^ 2 / 2) ^ 16 ≤ ((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) ^ 16 := by
      have hneg : ((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) ^ 16 = (α ^ 5 * (q : ℝ) ^ 2 - (E.card : ℝ)) ^ 16 := by ring
      rw [hneg]
      exact pow_le_pow_left₀ (div_nonneg (mul_nonneg (pow_nonneg hα0 5) (sq_nonneg _)) (by norm_num)) hdiff 16
    have hcomb : (α ^ 5 * (q : ℝ) ^ 2 / 2) ^ 16 ≤
        (4 : ℝ) ^ 16 * (q : ℝ) ^ 27 *
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
            (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
            (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
            ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
             (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) :=
      hpow.trans hdir
    have h4le5 : (4 : ℝ) ^ 16 * (q : ℝ) ^ 27 * ((q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) ≤
        (α ^ 5 * (q : ℝ) ^ 2 / 2) ^ 16 := by
      have h1 : (4 : ℝ) ^ 16 * (q : ℝ) ^ 27 * ((q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) =
          (4 : ℝ) ^ 16 * (q : ℝ) ^ 32 * (α ^ 5 / 10) ^ 16 := by ring
      have h2 : (α ^ 5 * (q : ℝ) ^ 2 / 2) ^ 16 = (5 : ℝ) ^ 16 * (q : ℝ) ^ 32 * (α ^ 5 / 10) ^ 16 := by ring
      rw [h1, h2]
      have h45 : (4 : ℝ) ^ 16 ≤ (5 : ℝ) ^ 16 := by norm_num
      have hnn : 0 ≤ (q : ℝ) ^ 32 * (α ^ 5 / 10) ^ 16 :=
        mul_nonneg (pow_nonneg hqpos.le 32) (pow_nonneg (div_nonneg (pow_nonneg hα0 5) (by norm_num)) 16)
      nlinarith
    exact le_of_mul_le_mul_left (h4le5.trans hcomb) (mul_pos (by norm_num) (pow_pos hqpos 27))
  · have hqle6 : q ≤ 6 := by omega
    have hq2 : 2 ≤ q := hqprime.two_le
    have hEne_univ : E ≠ Finset.univ := by
      intro huniv
      refine hfree ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
      rw [huniv]; exact Finset.mem_univ _
    have hElt : E.card < q := by
      have hsub : E ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hEne_univ
      exact (Finset.card_lt_card hsub).trans_eq (ZMod.card q)
    have hq5 : q = 5 := by
      have h4 : ¬ Nat.Prime 4 := by decide
      have h6 : ¬ Nat.Prime 6 := by decide
      have hne4 : q ≠ 4 := fun h => h4 (h ▸ hqprime)
      have hne6 : q ≠ 6 := fun h => h6 (h ▸ hqprime)
      have hq_or : q = 2 ∨ q = 3 ∨ q = 5 := by omega
      rcases hq_or with h2 | h3 | h5
      · exfalso
        have hqr : (q : ℝ) = 2 := by exact_mod_cast h2
        have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
        have hαle : α ≤ 1 / 2 := by dsimp only [α]; rw [hqr]; linarith
        have hpow4 : α ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hα0 hαle 4
        have hth' : 2 ≤ α ^ 4 * 2 := by simpa [α, hqr] using hth
        linarith [show (1 / 2 : ℝ) ^ 4 * 2 = 1 / 8 by norm_num]
      · exfalso
        have hqr : (q : ℝ) = 3 := by exact_mod_cast h3
        have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
        have hαle : α ≤ 2 / 3 := by dsimp only [α]; rw [hqr]; linarith
        have hpow4 : α ^ 4 ≤ (2 / 3) ^ 4 := pow_le_pow_left₀ hα0 hαle 4
        have hth' : 2 ≤ α ^ 4 * 3 := by simpa [α, hqr] using hth
        linarith [show (2 / 3 : ℝ) ^ 4 * 3 = 16 / 27 by norm_num]
      · exact h5
    have hqr : (q : ℝ) = 5 := by exact_mod_cast hq5
    have hE4 : E.card = 4 := by
      have hE3 : ¬ E.card ≤ 3 := by
        intro hle3
        have hEr : (E.card : ℝ) ≤ 3 := by exact_mod_cast hle3
        have hαle : α ≤ 3 / 5 := by dsimp only [α]; rw [hqr]; linarith
        have hpow4 : α ^ 4 ≤ (3 / 5) ^ 4 := pow_le_pow_left₀ hα0 hαle 4
        have hth' : 2 ≤ α ^ 4 * 5 := by simpa [α, hqr] using hth
        linarith [show (3 / 5 : ℝ) ^ 4 * 5 = 81 / 125 by norm_num]
      omega
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ZMod q, x₀ ∉ E := by
      by_contra hall; push_neg at hall
      exact hEne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hinner_sq : ∀ h₁ h₂ h₃ : ZMod q,
        ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
           (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) =
        (∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))) ^ 2 := by
      intro h₁ h₂ h₃
      let G : ZMod q → ℝ := fun x =>
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))
      have hG : ∀ h₄ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
           (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) =
          G x * G (x + h₄) := by
        intro h₄ x
        dsimp only [G]
        have k1 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
        have k2 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
        have k3 : x + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₄ := by ring
        have k4 : x + h₄ + h₃ = x + h₃ + h₄ := by ring
        have k5 : x + h₄ + h₁ + h₃ = x + h₁ + h₃ + h₄ := by ring
        have k6 : x + h₄ + h₂ + h₃ = x + h₂ + h₃ + h₄ := by ring
        have k7 : x + h₄ + h₁ + h₂ + h₃ = x + h₁ + h₂ + h₃ + h₄ := by ring
        rw [k7, k6, k5, k4, k3, k2, k1]
      simp_rw [hG]
      rw [Finset.sum_comm]
      have hshift : ∀ x : ZMod q, ∑ h₄ : ZMod q, G x * G (x + h₄) = G x * ∑ y : ZMod q, G y := by
        intro x
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft x) (fun h₄ => G (x + h₄)) G (fun _ => rfl)
      simp_rw [hshift]
      rw [← Finset.sum_mul, sq]
    change (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
         (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))
    simp_rw [hinner_sq]
    have h000_le :
        (∑ x : ZMod q,
          (f x * f (x + 0) * f (x + 0) * f (x + 0 + 0)) *
          (f (x + 0) * f (x + 0 + 0) * f (x + 0 + 0) * f (x + 0 + 0 + 0))) ^ 2 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          (∑ x : ZMod q,
            (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
            (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))) ^ 2 := by
      let F : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ =>
        (∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))) ^ 2
      have hFnn : ∀ h₁ h₂ h₃, 0 ≤ F h₁ h₂ h₃ := fun _ _ _ => sq_nonneg _
      have h1 : F 0 0 0 ≤ ∑ h₃ : ZMod q, F 0 0 h₃ :=
        Finset.single_le_sum (f := F 0 0) (fun h₃ _ => hFnn 0 0 h₃) (Finset.mem_univ (0 : ZMod q))
      have h2 : ∑ h₃ : ZMod q, F 0 0 h₃ ≤ ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, F 0 h₂ h₃ :=
        Finset.single_le_sum (f := fun h₂ => ∑ h₃ : ZMod q, F 0 h₂ h₃)
          (fun h₂ _ => Finset.sum_nonneg fun h₃ _ => hFnn 0 h₂ h₃) (Finset.mem_univ (0 : ZMod q))
      have h3 : ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, F 0 h₂ h₃ ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, F h₁ h₂ h₃ :=
        Finset.single_le_sum (f := fun h₁ => ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, F h₁ h₂ h₃)
          (fun h₁ _ => Finset.sum_nonneg fun h₂ _ => Finset.sum_nonneg fun h₃ _ => hFnn h₁ h₂ h₃)
          (Finset.mem_univ (0 : ZMod q))
      exact h1.trans (h2.trans h3)
    have hfx0 : f x₀ = -α := by dsimp only [f]; simp [hx₀]
    have hterm_eq : ∀ x : ZMod q,
        (f x * f (x + 0) * f (x + 0) * f (x + 0 + 0)) *
        (f (x + 0) * f (x + 0 + 0) * f (x + 0 + 0) * f (x + 0 + 0 + 0)) = f x ^ 8 := by
      intro x; simp only [add_zero]; ring
    simp_rw [hterm_eq] at h000_le
    have hfx0_le : f x₀ ^ 8 ≤ ∑ x : ZMod q, f x ^ 8 :=
      Finset.single_le_sum (fun x _ => by positivity : ∀ x ∈ (Finset.univ : Finset (ZMod q)), 0 ≤ f x ^ 8) (Finset.mem_univ x₀)
    have hα16_le : α ^ 16 ≤ (∑ x : ZMod q, f x ^ 8) ^ 2 := by
      have h1 : (f x₀ ^ 8) ^ 2 ≤ (∑ x : ZMod q, f x ^ 8) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfx0_le 2
      have h2 : (f x₀ ^ 8) ^ 2 = α ^ 16 := by rw [hfx0]; ring
      linarith
    have hnum : (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤ α ^ 16 := by
      have hαeq : α = 4 / 5 := by dsimp only [α]; rw [hE4, hqr]; norm_num
      rw [hqr, hαeq]; norm_num
    exact hnum.trans (hα16_le.trans h000_le)

end W66P_Erdos142_variantslowerR2H1R1H2R1H1R3H2R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1.H1 :=
  W66P_Erdos142_variantslowerR2H1R1H2R1H1R3H2R2H2R1H2R1H1.sol
