import OMAStatements.S_mo_148816
import Mathlib

namespace OMA.X_mo_148816
open OMA.S_mo_148816

variable {p : ℕ} [NeZero p]

noncomputable def l1 (f : ZMod p → ℝ) : ℝ := ∑ x, |f x|

theorem sum_shift (g : ZMod p → ℝ) (y : ZMod p) : ∑ x, |g (x - y)| = ∑ x, |g x| :=
  Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

theorem l1_conv (f g : ZMod p → ℝ) : l1 (conv f g) ≤ l1 f * l1 g := by
  unfold l1 conv
  calc ∑ x, |∑ y, f y * g (x - y)| ≤ ∑ x, ∑ y, |f y| * |g (x - y)| := by
        apply Finset.sum_le_sum; intro x _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ = ∑ y, |f y| * ∑ x, |g (x - y)| := by
        rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ = ∑ y, |f y| * ∑ x, |g x| := by simp [sum_shift]
    _ = (∑ y, |f y|) * ∑ x, |g x| := by rw [Finset.sum_mul]

theorem conv_unif_right (D : ZMod p → ℝ) (hD : ∑ x, D x = 0) : conv D (unif p) = 0 := by
  funext x; simp [conv, unif, ← Finset.sum_mul, hD]

theorem sum_unif : ∑ x : ZMod p, unif p x = 1 := by
  simp [unif, ZMod.card]

theorem conv_unif_left (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) : conv (unif p) μ = unif p := by
  funext x
  simp only [conv, unif]
  rw [← Finset.mul_sum]
  have : ∑ i, μ (x - i) = ∑ i, μ i := Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  rw [this, hμ, mul_one]

theorem conv_add_left (f g h : ZMod p → ℝ) : conv (f + g) h = conv f h + conv g h := by
  funext x; simp [conv, add_mul, Finset.sum_add_distrib]

theorem conv_add_right (f g h : ZMod p → ℝ) : conv f (g + h) = conv f g + conv f h := by
  funext x; simp [conv, mul_add, Finset.sum_add_distrib]

theorem sum_conv (f g : ZMod p → ℝ) : ∑ x, conv f g x = (∑ y, f y) * ∑ x, g x := by
  simp only [conv]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y _
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

theorem lawSum_one (μ : ZMod p → ℝ) : lawSum μ 1 = μ := by
  funext x
  simp [lawSum, conv, Pi.single_apply]

theorem decomp (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : ZMod p → ℝ, lawSum μ n = unif p + D ∧ ∑ x, D x = 0 ∧
      l1 D ≤ l1 (μ - unif p) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨μ - unif p, by rw [lawSum_one]; abel, ?_, by simp⟩
    simp [Finset.sum_sub_distrib, hμ, sum_unif]
  | succ n hn ih =>
    obtain ⟨D, hD, hD0, hDl⟩ := ih
    refine ⟨conv D (μ - unif p), ?_, ?_, ?_⟩
    · show conv (lawSum μ n) μ = _
      rw [hD, conv_add_left, conv_unif_left μ hμ]
      have : μ = unif p + (μ - unif p) := by abel
      conv_lhs => rw [this]
      rw [conv_add_right, conv_unif_right D hD0, zero_add]
    · rw [sum_conv, hD0, zero_mul]
    · calc l1 (conv D (μ - unif p)) ≤ l1 D * l1 (μ - unif p) := l1_conv _ _
        _ ≤ l1 (μ - unif p) ^ n * l1 (μ - unif p) := by
          gcongr
          exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        _ = _ := by ring

theorem part1 (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) (hn : 1 ≤ n) :
    tv (lawSum μ n) (unif p) ≤ (2 * tv μ (unif p)) ^ n / 2 := by
  obtain ⟨D, hD, _, hDl⟩ := decomp μ hμ n hn
  have h1 : tv (lawSum μ n) (unif p) = l1 D / 2 := by
    simp [tv, hD, l1]
  have h2 : 2 * tv μ (unif p) = l1 (μ - unif p) := by
    simp [tv, l1]; ring
  rw [h1, h2]
  linarith

noncomputable def ν (δ : ℝ) : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 2 + δ else 1 / 2 - δ

theorem univ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem sum2 (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [univ2, Finset.sum_pair (by decide)]

theorem lawSum_ν (δ : ℝ) (n : ℕ) (x : ZMod 2) :
    lawSum (ν δ) n x = 1 / 2 + (if x = 0 then (2 * δ) ^ n / 2 else -((2 * δ) ^ n / 2)) := by
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have h11 : (1 : ZMod 2) - 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hx2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  induction n generalizing x with
  | zero =>
    rcases hx2 x with rfl | rfl
    · simp only [lawSum, Pi.single_eq_same, if_true]; norm_num
    · simp only [lawSum, Pi.single_eq_of_ne h10, h10, if_false]; norm_num
  | succ n ih =>
    show conv (lawSum (ν δ) n) (ν δ) x = _
    simp only [conv, sum2, ih]
    rcases hx2 x with rfl | rfl
    · simp only [ν, sub_zero, h01, h10, if_true, if_false]; ring
    · simp only [ν, sub_zero, sub_self, h10, if_true, if_false]; ring

theorem unif2 (x : ZMod 2) : unif 2 x = 1 / 2 := by simp [unif]

end OMA.X_mo_148816

open OMA.X_mo_148816 OMA.S_mo_148816 in
theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  refine ⟨fun p _ μ _ hμ n hn => part1 μ hμ n hn, ?_⟩
  intro δ hδ0 hδ1
  refine ⟨ν δ, ?_, ?_, ?_, ?_⟩
  · intro x; simp only [ν]; split_ifs <;> linarith
  · rw [sum2]; simp [ν, show (1 : ZMod 2) ≠ 0 by decide]; ring
  · simp only [tv, sum2, unif2, ν, show (1 : ZMod 2) ≠ 0 by decide, if_true, if_false]
    rw [show 1 / 2 + δ - 1 / 2 = δ by ring, show 1 / 2 - δ - 1 / 2 = -δ by ring, abs_neg, abs_of_nonneg hδ0]
    ring
  · intro n
    have hp : 0 ≤ (2 * δ) ^ n / 2 := by positivity
    simp only [tv, sum2, unif2, lawSum_ν, show (1 : ZMod 2) ≠ 0 by decide, if_true, if_false]
    rw [show 1 / 2 + (2 * δ) ^ n / 2 - 1 / 2 = (2 * δ) ^ n / 2 by ring,
      show 1 / 2 + -((2 * δ) ^ n / 2) - 1 / 2 = -((2 * δ) ^ n / 2) by ring, abs_neg, abs_of_nonneg hp]
    ring
