import OMAReductions.R_Erdos394_erdos_394_variants_hall_conjecture_R1
import Mathlib

-- Proof of Erdos394.erdos_394.variants.hall_conjecture.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos394.erdos_394.variants.hall_conjecture.R1.H1`

1. Proves $t_2(p) = p - 1$ for every prime $p$ via `t_eq_of` and Euclid's lemma (`hp.dvd_mul`).
2. Proves $t_2(n) \le n - 1$ for every $n \ge 2$ via `Nat.sInf_le`.
3. Reduces $c < \log 2$ to $0 < c < \log 2$ using `(log x)^c ≤ (log x)^(log 2 / 2)` for
   $x \ge e$ when $c \le 0$.
-/

namespace OMA.P_Erdos394_erdos_394_variants_hall_conjecture_R1_H1

open Filter Finset Erdos394
open scoped Asymptotics

private lemma prod_range_two (m : ℕ) : (∏ i ∈ range 2, (m + i)) = m * (m + 1) := by
  simp [Finset.prod_range_succ]

private lemma t_two_prime {p : ℕ} (hp : p.Prime) : t 2 p = p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  apply t_eq_of (by omega)
  · rw [prod_range_two, show p - 1 + 1 = p by omega]
    exact dvd_mul_left p (p - 1)
  · intro m hm hmpos hdvd
    rw [Finset.mem_range] at hm
    rw [prod_range_two] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd hmpos h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega

private lemma t_two_le_pred {n : ℕ} (hn : 2 ≤ n) : t 2 n ≤ n - 1 := by
  unfold t
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  rw [prod_range_two, show n - 1 + 1 = n by omega]
  exact dvd_mul_left n (n - 1)

theorem proof : OMA.R_Erdos394_erdos_394_variants_hall_conjecture_R1.H1 := by
  refine ⟨fun p hp => t_two_prime hp, fun n hn => t_two_le_pred hn, ?_⟩
  constructor
  · intro h c _ hlt
    exact h c hlt
  · intro h c hlt
    by_cases hpos : 0 < c
    · exact h c hpos hlt
    · set c' := Real.log 2 / 2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc' : 0 < c' := by positivity
      have hc'lt : c' < Real.log 2 := by dsimp [c']; linarith
      have ho : (fun x => ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) =o[atTop]
          (fun x => x ^ 2 / (Real.log x) ^ c') := h c' hc' hc'lt
      have hO : (fun x => x ^ 2 / (Real.log x) ^ c') =O[atTop]
          (fun x => x ^ 2 / (Real.log x) ^ c) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
        have hlog1 : 1 ≤ Real.log x := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
        have hlog_pos : 0 < Real.log x := by linarith
        have hpow_le : (Real.log x) ^ c ≤ (Real.log x) ^ c' :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
        have hdiv : x ^ 2 / (Real.log x) ^ c' ≤ x ^ 2 / (Real.log x) ^ c :=
          div_le_div_of_nonneg_left (sq_nonneg x) (Real.rpow_pos_of_pos hlog_pos c) hpow_le
        have h1 : 0 ≤ x ^ 2 / (Real.log x) ^ c' := by positivity
        have h2 : 0 ≤ x ^ 2 / (Real.log x) ^ c := by positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2, one_mul]
        exact hdiv
      exact ho.trans_isBigO hO

end OMA.P_Erdos394_erdos_394_variants_hall_conjecture_R1_H1

theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_hall_conjecture_R1.H1 :=
  OMA.P_Erdos394_erdos_394_variants_hall_conjecture_R1_H1.proof
