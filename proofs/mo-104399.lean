import OMAStatements.S_mo_104399

/-!
Source: user21167, Euler divergent series (-1)^n n! in R and Q_p,
MathOverflow question 104399, https://mathoverflow.net/questions/104399
(unrefereed forum post), which explicitly recalls the convergence fact.
All valuation-bound, limit and nonarchimedean summability assembly and Lean
are authored here, using generic Mathlib Legendre and summability ingredients.
No external target proof code, merged code or other agent mathematical note
is used. This proves the complete registered p-adic convergence root, not
relations among sums at different primes or the real Borel sum.
-/

namespace OwnPadicFactorial
open Filter
open scoped Topology

lemma whole : ∀ (p : ℕ) [Fact p.Prime],
    ∃ s : ℚ_[p],HasSum (fun n : ℕ => (-1 : ℚ_[p])^n*(n.factorial : ℚ_[p])) s := by
  intro p hp
  have hv (n : ℕ) : n/p ≤ padicValNat p n.factorial := by
    rw [← padicValNat_mul_div_factorial n,padicValNat_factorial_mul]
    omega
  have hd (n : ℕ) : (p : ℤ)^(n/p) ∣ (n.factorial : ℤ) := by
    exact_mod_cast (padicValNat_dvd_iff_le (p:=p) n.factorial_ne_zero).mpr (hv n)
  have hb (n : ℕ) : ‖(-1 : ℚ_[p])^n*(n.factorial : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹)^(n/p) := by
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    have h := (Padic.norm_int_le_pow_iff_dvd (p:=p) (n.factorial : ℤ) (n/p)).mpr (hd n)
    simpa only [Int.cast_natCast,zpow_neg,zpow_natCast,inv_pow] using h
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hl : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹)^(n/p)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hpR)).comp
      (Nat.tendsto_div_const_atTop hp.out.ne_zero)
  have ht : Tendsto (fun n : ℕ => (-1 : ℚ_[p])^n*(n.factorial : ℚ_[p])) atTop (𝓝 0) :=
    squeeze_zero_norm hb hl
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by simpa only [Nat.cofinite_eq_atTop] using ht)
end OwnPadicFactorial

theorem OMA.solution : type_of% @OMA.S_mo_104399.main := OwnPadicFactorial.whole
