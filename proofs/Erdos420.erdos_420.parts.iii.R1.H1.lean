import OMAReductions.R_Erdos420_erdos_420_parts_iii_R1
import Mathlib

namespace OMA.Aux_Erdos420_erdos_420_parts_iii_R1_H1

open scoped ArithmeticFunction.sigma

lemma tau_factorial (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p + 1)) =
      σ 0 n.factorial := by
  have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hd, -⟩
      exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hd⟩, hp⟩
    · rintro ⟨⟨-, hle⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hle, Nat.factorial_ne_zero n⟩
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors (Nat.factorial_ne_zero n), hpf]

lemma rat_nat (q : ℚ) (hq : 0 < q) : ∃ a b : ℕ, 0 < b ∧ (q : ℝ) = (a : ℝ) / (b : ℝ) := by
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_⟩
  have h0 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)
  have h1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast h0
  rw [h1]
  exact Rat.cast_def q

end OMA.Aux_Erdos420_erdos_420_parts_iii_R1_H1

open OMA.Aux_Erdos420_erdos_420_parts_iii_R1_H1 in
theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R1.H1 := by
  intro h f hmono hlog htend x hx
  simp only [Set.mem_Ioi] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hg0 : ⌊f 0⌋₊ = 0 := by
    have := hlog 0
    simp at this
    exact Nat.floor_eq_zero.mpr (by linarith)
  have hgm : Monotone (fun n => ⌊f n⌋₊) := fun a b hab => Nat.floor_mono (hmono hab)
  have hge : ∀ n : ℕ, 1 ≤ n → Real.exp ((⌊f n⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hle : ((⌊f n⌋₊ : ℕ) : ℝ) ≤ Real.log n := by
      rcases le_or_gt 0 (f n) with h0 | h0
      · exact (Nat.floor_le h0).trans (hlog n)
      · rw [Nat.floor_of_nonpos h0.le]
        simpa using hlogn
    calc Real.exp ((⌊f n⌋₊ : ℕ) : ℝ) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hle
      _ = n := Real.exp_log hn'
  have hgu : ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ ⌊f n⌋₊ := by
    intro M
    have := htend.eventually_ge_atTop (M : ℝ)
    rw [Filter.eventually_atTop] at this
    obtain ⟨N, hN⟩ := this
    exact ⟨N, fun n hn => Nat.le_floor (hN n hn)⟩
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show max 1 (x - ε) < x from max_lt hx (by linarith))
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show x < x + ε by linarith)
  have hq1one : (1 : ℝ) < q1 := lt_of_le_of_lt (le_max_left _ _) hq1a
  have hq1eps : x - ε < q1 := lt_of_le_of_lt (le_max_right _ _) hq1a
  have hq1pos : (0 : ℚ) < q1 := by
    have : (0 : ℝ) < q1 := by linarith
    exact_mod_cast this
  have hq2pos : (0 : ℚ) < q2 := by
    have : (0 : ℝ) < q2 := by linarith
    exact_mod_cast this
  obtain ⟨a, b, hb, hab⟩ := rat_nat q1 hq1pos
  obtain ⟨c, d, hd, hcd⟩ := rat_nat q2 hq2pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hba : b ≤ a := by
    have h1 : (1 : ℝ) < (a : ℝ) / b := by rw [← hab]; exact hq1one
    rw [one_lt_div hbR] at h1
    exact_mod_cast h1.le
  have hadcb : a * d < c * b := by
    have h1 : (a : ℝ) / b < (c : ℝ) / d := by rw [← hab, ← hcd]; linarith
    rw [div_lt_div_iff₀ hbR hdR] at h1
    exact_mod_cast h1
  obtain ⟨n, h1, h2⟩ := h (fun n => ⌊f n⌋₊) hg0 hgm hge hgu a b c d hb hd hba hadcb
  simp only [tau_factorial] at h1 h2
  refine ⟨Erdos420.F f n, ⟨n, rfl⟩, ?_⟩
  have hT : (0 : ℝ) < ((ArithmeticFunction.sigma 0 n.factorial : ℕ) : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)
  have hlo : (a : ℝ) / b < Erdos420.F f n := by
    rw [Erdos420.F, div_lt_div_iff₀ hbR hT]
    have : ((a * ArithmeticFunction.sigma 0 n.factorial : ℕ) : ℝ) < ((b * ArithmeticFunction.sigma 0 (n + ⌊f n⌋₊).factorial : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at this
    linarith
  have hhi : Erdos420.F f n < (c : ℝ) / d := by
    rw [Erdos420.F, div_lt_div_iff₀ hT hdR]
    have : ((d * ArithmeticFunction.sigma 0 (n + ⌊f n⌋₊).factorial : ℕ) : ℝ) < ((c * ArithmeticFunction.sigma 0 n.factorial : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at this
    linarith
  rw [Real.dist_eq, abs_lt]
  rw [← hab] at hlo
  rw [← hcd] at hhi
  constructor <;> linarith
