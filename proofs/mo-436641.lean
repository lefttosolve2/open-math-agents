import OMAStatements.S_mo_436641
import Mathlib

lemma aux436641 (ε : ℝ) (z : ℕ → ℂ) (g : ℕ → ℝ) (hg : ∀ k, ‖z k‖ = g k) (hs : Summable g)
    (hT : ∑' k, g k < min (1 / 2) (ε / 4)) : |(∏' k, ‖1 - z k‖) - 1| < ε := by
  have hgnn : ∀ k, 0 ≤ g k := fun k => by rw [← hg]; exact norm_nonneg _
  have hle : ∀ k, g k ≤ ∑' j, g j := fun k => hs.le_tsum k (fun j _ => hgnn j)
  have hTnn : 0 ≤ ∑' j, g j := tsum_nonneg hgnn
  have hT1 : ∑' k, g k < 1 / 2 := hT.trans_le (min_le_left _ _)
  have hT2 : ∑' k, g k < ε / 4 := hT.trans_le (min_le_right _ _)
  have hzhalf : ∀ k, ‖z k‖ ≤ 1 / 2 := fun k => by
    rw [hg]; exact (hle k).trans hT1.le
  have hapos : ∀ k, 0 < ‖1 - z k‖ := by
    intro k
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have h1 := hzhalf k
    rw [← h] at h1
    norm_num at h1
  have hlog : ∀ k, |Real.log ‖1 - z k‖| ≤ 3 / 2 * g k := by
    intro k
    have h1 := Complex.norm_log_one_add_half_le_self (z := -z k)
      (by rw [norm_neg]; exact hzhalf k)
    rw [norm_neg, hg] at h1
    have h2 : Real.log ‖1 - z k‖ = (Complex.log (1 + -z k)).re := by
      rw [Complex.log_re, sub_eq_add_neg]
    rw [h2]
    exact (Complex.abs_re_le_norm _).trans h1
  have hLsum : Summable (fun k => Real.log ‖1 - z k‖) :=
    Summable.of_norm_bounded (hs.mul_left (3 / 2)) (fun k => by
      rw [Real.norm_eq_abs]; exact hlog k)
  rw [← Real.rexp_tsum_eq_tprod hapos hLsum]
  have hS : |∑' k, Real.log ‖1 - z k‖| ≤ 3 / 2 * ∑' k, g k := by
    have h1 := norm_tsum_le_tsum_norm hLsum.norm
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [← tsum_mul_left]
    exact hLsum.norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hlog k)
      (hs.mul_left _)
  have hS1 : |∑' k, Real.log ‖1 - z k‖| ≤ 1 := by linarith
  have h3 := Real.abs_exp_sub_one_le hS1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  have hgnn : ∀ m : ℕ, 0 ≤ (Nat.nth Nat.Prime m : ℝ) ^ (-σ) := fun m =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : Summable (fun m : ℕ => (Nat.nth Nat.Prime m : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ (-σ)) :=
      (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.2 (by linarith))
    refine Summable.of_nonneg_of_le hgnn (fun m => ?_) h1
    have h2 : m + 2 ≤ Nat.nth Nat.Prime m := Nat.add_two_le_nth_prime m
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h2) (by linarith)
  have hδ : (0 : ℝ) < min (1 / 2) (ε / 4) := lt_min (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_sum_nat_add (fun m : ℕ => (Nat.nth Nat.Prime m : ℝ) ^ (-σ))).eventually_lt_const hδ)
  refine ⟨N, fun n hn t => ?_⟩
  refine aux436641 ε (fun k => (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I)))
    (fun k => (Nat.nth Nat.Prime (k + n) : ℝ) ^ (-σ)) (fun k => ?_)
    ((summable_nat_add_iff n).2 hsum) (hN n hn)
  have hp : 0 < Nat.nth Nat.Prime (k + n) := (Nat.prime_nth_prime _).pos
  beta_reduce
  rw [Complex.norm_natCast_cpow_of_pos hp]
  simp
