import OMAStatements.S_mo_436641
import Mathlib

/-!
# mo-436641: the tail of `∏ |1 - p^(-s)|` is uniformly close to 1 in `t`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/436641

Proof. Write the `k`-th factor as `1 + f k`. Since `‖p^(-s)‖ = p^(-σ)` and the `m`-th prime
(indexed from zero) exceeds `m`, we get `|f k| ≤ g (k + n)` with `g m = (m + 1)^(-σ)`,
independently of `t`. As `g` is summable (`σ > 1`), the product is multipliable and
`|∏' (1 + f k) - 1| ≤ exp (∑' |f k|) - 1 ≤ exp (∑' g (k + n)) - 1`, and the right side tends
to `0` as `n → ∞` because tails of a convergent series tend to `0`.
-/

open Filter Topology

namespace OMA.P436641

/-- The dominating sequence `(m + 1)^(-σ)`. -/
noncomputable def g (σ : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (-σ)

lemma summable_g {σ : ℝ} (hσ : 1 < σ) : Summable (g σ) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr fun m => ?_
  simp [g]

lemma lt_nth (m : ℕ) : m < Nat.nth Nat.Prime m := by
  induction m with
  | zero => exact (Nat.prime_nth_prime 0).pos
  | succ m ih =>
    have h : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
    omega

lemma bound {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (n k : ℕ) :
    ‖‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ - 1‖
      ≤ g σ (k + n) := by
  have hp : 0 < Nat.nth Nat.Prime (k + n) := (Nat.prime_nth_prime _).pos
  have hlt := lt_nth (k + n)
  have h1 : ‖(Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖
      = (Nat.nth Nat.Prime (k + n) : ℝ) ^ (-σ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp]
    simp
  have h2 := abs_norm_sub_norm_le
    (1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))) 1
  rw [norm_one, sub_sub_cancel_left, norm_neg, h1] at h2
  rw [Real.norm_eq_abs]
  refine h2.trans ?_
  unfold g
  have hc : ((k + n : ℕ) : ℝ) + 1 ≤ (Nat.nth Nat.Prime (k + n) : ℝ) := by
    exact_mod_cast hlt
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hc (by linarith)

end OMA.P436641

open OMA.P436641 in
theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  have hs := summable_g hσ
  have ht : Tendsto (fun i => ∑' k, g σ (k + i)) atTop (𝓝 0) := tendsto_sum_nat_add (g σ)
  have h2 : Tendsto (fun i => Real.exp (∑' k, g σ (k + i)) - 1) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp ht).sub_const 1
    simpa using this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn t => lt_of_le_of_lt ?_ (hN n hn)⟩
  set f : ℕ → ℝ := fun k =>
    ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ - 1 with hfdef
  have hf : ∀ k, ‖f k‖ ≤ g σ (k + n) := fun k => bound hσ t n k
  have hsn : Summable (fun k => g σ (k + n)) := (summable_nat_add_iff n).mpr hs
  have hsf : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hsn
  have hm : Multipliable (fun k => 1 + f k) := multipliable_one_add_of_summable hsf
  have heq : (fun k : ℕ =>
      ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖)
      = fun k => 1 + f k := by
    funext k
    simp [hfdef]
  rw [heq, ← Real.norm_eq_abs]
  have hle : Real.exp (∑' k, ‖f k‖) - 1 ≤ Real.exp (∑' k, g σ (k + n)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (hsf.tsum_le_tsum hf hsn)) 1
  refine le_trans ?_ hle
  have hlim : Tendsto (fun s : Finset ℕ => ‖∏ i ∈ s, (1 + f i) - 1‖) atTop
      (𝓝 ‖∏' k, (1 + f k) - 1‖) := (hm.hasProd.sub_const 1).norm
  refine le_of_tendsto' hlim fun s => ?_
  refine (s.norm_prod_one_add_sub_one_le f).trans ?_
  exact sub_le_sub_right
    (Real.exp_le_exp.mpr (hsf.sum_le_tsum s (fun _ _ => norm_nonneg _))) 1
