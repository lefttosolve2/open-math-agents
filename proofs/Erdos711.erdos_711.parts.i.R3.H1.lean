import OMAReductions.R_Erdos711_erdos_711_parts_i_R3
import Mathlib

-- READY step Erdos711.erdos_711.parts.i.R3.H1 | PR 115797 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics

namespace LB3s10x

lemma key (n L k : ℕ) (hk : 0 < k) (hn : 1 ≤ n) (h : L ^ k ≤ n ^ (k + 1)) :
    (L : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have h2 : (L : ℝ) ^ k ≤ ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k := by
    rw [e]; exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hn0.le _) hk.ne').1 h2

lemma diag (P : ℕ → ℕ → ℕ → Prop)
    (H : ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L, P n m L ∧ L ^ j ≤ n ^ (j + 1)) :
    ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop, ∀ m, ∃ L,
      P n m L ∧ (L : ℝ) ≤ Real.rpow n (1 + error n) := by
  choose N hN using fun i : ℕ => H (i + 1) (by omega)
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun j => ∀ i ≤ j, N i ≤ n) n
  have hKt : Tendsto K atTop atTop := by
    rw [tendsto_atTop]
    intro J
    refine (eventually_ge_atTop (max J ((Finset.range (J + 1)).sup N))).mono ?_
    intro n hn
    have hJn : J ≤ n := le_trans (le_max_left _ _) hn
    exact Nat.le_findGreatest hJn (fun i hi =>
      le_trans (Finset.le_sup (f := N) (Finset.mem_range.2 (by omega))) (le_trans (le_max_right _ _) hn))
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), ?_, ?_⟩
  · rw [isLittleO_one_iff]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hKt
  · filter_upwards [eventually_ge_atTop (max 1 (N 0))] with n hn m
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hN0 : N 0 ≤ n := le_trans (le_max_right _ _) hn
    have hspec : ∀ i ≤ K n, N i ≤ n :=
      Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, N i ≤ n) (Nat.zero_le n)
        (fun i hi => by have : i = 0 := by omega
                        subst this; exact hN0)
    obtain ⟨L, hL, hLb⟩ := hN (K n) n (hspec (K n) le_rfl) m
    refine ⟨L, hL, ?_⟩
    have := key n L (K n + 1) (Nat.succ_pos _) hn1 hLb
    simpa [Real.rpow_eq_pow] using this

end LB3s10x

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3.H1 := by
  intro h
  exact LB3s10x.diag (fun n m L => Erdos711.HasDivisibleDistinctTuple n m L) h
