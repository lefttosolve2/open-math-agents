import OMAStatements.S_arxiv_2501_09693
import Mathlib

/-!
Abel summation by parts. The tails satisfy `β n = μ n + β (n + 1)`, which gives a finite identity
for the partial sums with error term `α N * β N`. Since `α` is bounded and `β N → 0`, that error
tends to zero, so the nonnegative partial sums converge to `∑' n, μ n * α n - α 0 * β 0`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_09693.main := by
  intro α ℓ hmono hℓ μ hμ0 hμ β hβ
  have hs : ∀ n, Summable (fun j => μ (n + j)) := fun n =>
    ((summable_nat_add_iff n).2 hμ).congr (fun j => by rw [Nat.add_comm])
  have hrec : ∀ n, β n = μ n + β (n + 1) := by
    intro n
    rw [hβ n, hβ (n + 1), (hs n).tsum_eq_zero_add, Nat.add_zero]
    congr 1
    exact tsum_congr (fun j => by congr 1; omega)
  have hβnn : ∀ n, 0 ≤ β n := fun n => by
    rw [hβ n]
    exact tsum_nonneg (fun j => hμ0 _)
  have hfin : ∀ N, α 0 * β 0 + ∑ n ∈ Finset.range N, (α (n + 1) - α n) * β (n + 1)
      = ∑ n ∈ Finset.range N, μ n * α n + α N * β N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
      linear_combination (α N) * hrec N
  have hβ0 : Tendsto β atTop (𝓝 0) :=
    Tendsto.congr (fun i => by rw [hβ i]; exact tsum_congr (fun k => by rw [Nat.add_comm]))
      (tendsto_sum_nat_add μ)
  set C := max |α 0| |ℓ| with hCdef
  have hC : ∀ N, |α N| ≤ C := by
    intro N
    have h1 := hmono (show 0 ≤ N by omega)
    have h2 := hℓ N
    have h3 := neg_abs_le (α 0)
    have h4 := le_abs_self ℓ
    have h5 := le_max_left |α 0| |ℓ|
    have h6 := le_max_right |α 0| |ℓ|
    rw [abs_le]
    constructor <;> linarith
  have hαβ : Tendsto (fun N => α N * β N) atTop (𝓝 0) :=
    bdd_le_mul_tendsto_zero' C (Eventually.of_forall hC) hβ0
  have hsum : Summable (fun n => μ n * α n) := by
    refine Summable.of_norm_bounded (hμ.mul_left C) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 n), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC n) (hμ0 n)
  have hS := hsum.hasSum.tendsto_sum_nat
  have hT : Tendsto (fun N => ∑ n ∈ Finset.range N, (α (n + 1) - α n) * β (n + 1)) atTop
      (𝓝 ((∑' n, μ n * α n) - α 0 * β 0)) := by
    have h := (hS.add hαβ).sub_const (α 0 * β 0)
    rw [add_zero] at h
    refine Tendsto.congr (fun N => ?_) h
    linarith [hfin N]
  have hnn : ∀ n, 0 ≤ (α (n + 1) - α n) * β (n + 1) := fun n =>
    mul_nonneg (sub_nonneg.2 (hmono (Nat.le_succ n))) (hβnn (n + 1))
  have hH := (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 hT
  exact ⟨hH.summable, by rw [hH.tsum_eq]; ring⟩
