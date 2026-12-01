import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1
import Mathlib

/-!
# Choosing s with (m+1)^p ≤ 2^s and s^C ≤ m

Step H2 of reduction R50.H1.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for all C, p, t,
eventually in m there is s ≥ t with (m + 1)^p ≤ 2^s and s^C ≤ m. Elementary.

Proof. take s = p l + p + t with l = log₂ m (floor). Then m + 1 ≤ 2^(l+1) gives (m + 1)^p ≤ 2^s,
and s^C ≤ 2^l ≤ m once l is large, because a polynomial in l is eventually at most 2^l (lemma gen,
from m^C / 2^m → 0).
-/

/-- A polynomial in `m` is eventually at most `2 ^ m`. -/
theorem OMAGen.gen (a b C : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, (a * m + b) ^ C ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((a : ℝ) + b + 1) ^ C := by positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨max m₁ 1, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h2 : (a * m + b) ^ C ≤ ((a + b + 1) * m) ^ C := Nat.pow_le_pow_left (by nlinarith) C
  have h3 : ((((a : ℝ) + b + 1) * m) ^ C : ℝ) ≤ 2 ^ m := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    rw [mul_pow]
    linarith
  exact h2.trans (by exact_mod_cast h3)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1.H2 := by
  intro C p t
  obtain ⟨m₀, hm₀⟩ := OMAGen.gen p (p + t) C
  filter_upwards [Filter.eventually_ge_atTop (2 ^ m₀), Filter.eventually_ge_atTop 1] with m hm hm1
  have hl : m₀ ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hpl : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨l, hldef⟩ : ∃ l, l = Nat.log 2 m := ⟨_, rfl⟩
  rw [← hldef] at hl hlt hpl
  refine ⟨p * l + (p + t), by omega, ?_, (hm₀ l hl).trans hpl⟩
  calc (m + 1) ^ p ≤ (2 ^ (l + 1)) ^ p := Nat.pow_le_pow_left (by omega) p
    _ = 2 ^ ((l + 1) * p) := (pow_mul 2 (l + 1) p).symm
    _ ≤ 2 ^ (p * l + (p + t)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
