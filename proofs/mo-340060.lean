import OMAStatements.S_mo_340060
import Mathlib

-- Problem: mo-340060
-- Upstream: https://mathoverflow.net/questions/340060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux340060

open ArithmeticFunction

lemma moebius_sum (n : ℕ) :
    ∑' k : ℕ, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2)
      = 1 / (riemannZeta (2 * ((n : ℂ) + 1))).re := by
  set s : ℂ := 2 * ((n : ℂ) + 1) with hs_def
  have hs_nat : s = ((2 * n + 2 : ℕ) : ℂ) := by rw [hs_def]; push_cast; ring
  have hs : 1 < s.re := by
    rw [hs_nat, Complex.natCast_re]; push_cast; linarith
  have h1 := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h1
  set R := ∑' k : ℕ, ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2) with hR
  have hL : LSeries (fun k => ((moebius k : ℤ) : ℂ)) s = (R : ℂ) := by
    rw [LSeries, hR, Complex.ofReal_tsum]
    congr 1
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hk, hs_nat, Complex.cpow_natCast]
      push_cast
      rfl
  rw [hL] at h1
  have hR0 : R ≠ 0 := by
    rintro h; rw [h] at h1; simp at h1
  have : riemannZeta s = ((1 / R : ℝ) : ℂ) := by
    push_cast
    exact eq_div_of_mul_eq (by exact_mod_cast hR0) h1
  rw [this, Complex.ofReal_re]
  field_simp

noncomputable def g (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((moebius p.1 : ℤ) : ℝ) / (p.1 : ℝ) ^ 2 * ((-x / (p.1 : ℝ) ^ 2) ^ p.2 / (p.2.factorial : ℝ))

lemma summable_g (x : ℝ) : Summable (g x) := by
  have hA : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hB : Summable (fun n : ℕ => |x| ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial |x|
  have hAB : Summable (fun p : ℕ × ℕ => 1 / (p.1 : ℝ) ^ 2 * (|x| ^ p.2 / (p.2.factorial : ℝ))) :=
    Summable.mul_of_nonneg (f := fun k : ℕ => 1 / (k : ℝ) ^ 2)
      (g := fun n : ℕ => |x| ^ n / (n.factorial : ℝ)) hA hB
      (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_norm_bounded hAB ?_
  · rintro ⟨k, n⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [g]
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hμ : |((moebius k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      calc ‖g x (k, n)‖ = |((moebius k : ℤ) : ℝ)| / (k:ℝ)^2 * ((|x| / (k:ℝ)^2)^n / n.factorial) := by
            simp only [g, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast]
        _ ≤ 1 / (k:ℝ)^2 * (|x|^n / n.factorial) := by
          gcongr
          exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith))

lemma fiber_k (x : ℝ) (k : ℕ) :
    HasSum (fun n => g x (k, n))
      (((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * Real.exp (-x / (k : ℝ) ^ 2)) := by
  have := (NormedSpace.expSeries_div_hasSum_exp (-x / (k : ℝ) ^ 2)).mul_left
    (((moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at this
  exact this

lemma g_eq (x : ℝ) (k n : ℕ) :
    g x (k, n) = ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2) * ((-x) ^ n / n.factorial) := by
  simp only [g, div_pow]
  ring

lemma fiber_n (x : ℝ) (n : ℕ) :
    HasSum (fun k => g x (k, n))
      ((-x) ^ n / n.factorial * (1 / (riemannZeta (2 * ((n : ℂ) + 1))).re)) := by
  have hs : Summable (fun k : ℕ => ((moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 1 / (k:ℝ) ^ (2 * n + 2))
      (Real.summable_one_div_nat_pow.mpr (by omega)) ?_
    intro k
    have hμ : |((moebius k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hμ (by positivity)
  rw [← moebius_sum, mul_comm, ← hs.tsum_mul_right]
  simp_rw [g_eq]
  exact (hs.mul_right _).hasSum

end OMA.Aux340060

open OMA.Aux340060 in
theorem OMA.solution : type_of% @OMA.S_mo_340060.main := by
  intro x
  have hsum := summable_g x
  have h1 := hsum.hasSum.prod_fiberwise (fiber_k x)
  have hswap : Summable (fun p : ℕ × ℕ => g x p.swap) := hsum.prod_symm
  have h2 := hswap.hasSum.prod_fiberwise (fun n => fiber_n x n)
  have heq : ∑' p : ℕ × ℕ, g x p.swap = ∑' p : ℕ × ℕ, g x p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (g x)
  rw [heq, h1.tsum_eq.symm] at h2
  refine ⟨h1.summable, ?_⟩
  have h3 := h2.mul_left (-x)
  have hf : (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
      ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1))) =
      fun n : ℕ => -x * ((-x) ^ n / (n.factorial : ℝ) * (1 / (riemannZeta (2 * ((n : ℂ) + 1))).re)) := by
    funext n
    rw [Real.Gamma_nat_eq_factorial]
    ring
  rw [hf]
  exact h3
