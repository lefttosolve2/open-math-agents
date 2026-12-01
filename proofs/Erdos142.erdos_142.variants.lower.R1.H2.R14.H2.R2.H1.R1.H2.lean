import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1
import Mathlib
namespace Go2

lemma tele (N : ℕ) : ∑ t ∈ Finset.range N, (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))
    = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

lemma term_le (n : ℕ) : ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ)
    ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (Nat.log 2 n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 h.ne'
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

lemma shell (A c t : ℕ) (h : c * (t + 1) ^ 5 ≤ A * 2 ^ t) :
    (c : ℝ) * ((t : ℝ) ^ 3 / (2 : ℝ) ^ t)
      ≤ (A : ℝ) * (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) := by
  have h' : (c : ℝ) * ((t : ℝ) + 1) ^ 5 ≤ (A : ℝ) * 2 ^ t := by exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  have ht : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have hc : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have h3 : (t : ℝ) ^ 3 * (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ ((t : ℝ) + 1) ^ 5 := by
    have e : ((t : ℝ) + 1) ^ 5 - (t : ℝ) ^ 3 * (((t : ℝ) + 1) * ((t : ℝ) + 2))
        = 2 * (t : ℝ) ^ 4 + 8 * (t : ℝ) ^ 3 + 10 * (t : ℝ) ^ 2 + 5 * (t : ℝ) + 1 := by ring
    have p : (0 : ℝ) ≤ 2 * (t : ℝ) ^ 4 + 8 * (t : ℝ) ^ 3 + 10 * (t : ℝ) ^ 2 + 5 * (t : ℝ) + 1 := by
      positivity
    linarith
  have h4 : (c : ℝ) * ((t : ℝ) ^ 3 * (((t : ℝ) + 1) * ((t : ℝ) + 2))) ≤ (A : ℝ) * 2 ^ t :=
    le_trans (mul_le_mul_of_nonneg_left h3 hc) h'
  rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ h2 (by positivity)]
  linarith

lemma main (A : ℕ) (S : Finset ℕ)
    (h : ∀ t : ℕ, (S.filter (fun n => Nat.log 2 n = t)).card * (t + 1) ^ 5 ≤ A * 2 ^ t) :
    ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) ≤ 2 * (A : ℝ) := by
  have hmaps : ∀ n ∈ S, Nat.log 2 n ∈ Finset.range (S.sup (Nat.log 2) + 1) := by
    intro n hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := Nat.log 2) hn)
  have hA : (0 : ℝ) ≤ (A : ℝ) := by positivity
  calc ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ)
      ≤ ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (Nat.log 2 n) :=
        Finset.sum_le_sum (fun n _ => term_le n)
    _ = ∑ t ∈ Finset.range (S.sup (Nat.log 2) + 1),
          ∑ n ∈ S.filter (fun n => Nat.log 2 n = t),
            ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (Nat.log 2 n) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ t ∈ Finset.range (S.sup (Nat.log 2) + 1),
          ((S.filter (fun n => Nat.log 2 n = t)).card : ℝ) * ((t : ℝ) ^ 3 / (2 : ℝ) ^ t) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_congr rfl (g := fun _ => (t : ℝ) ^ 3 / (2 : ℝ) ^ t)]
        · simp
        · intro n hn
          rw [(Finset.mem_filter.mp hn).2]
    _ ≤ ∑ t ∈ Finset.range (S.sup (Nat.log 2) + 1),
          (A : ℝ) * (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) :=
        Finset.sum_le_sum (fun t _ => shell A _ t (h t))
    _ = (A : ℝ) * (1 - 1 / (((S.sup (Nat.log 2) + 1 : ℕ) : ℝ) + 1)) := by
        rw [← Finset.mul_sum, tele]
    _ ≤ 2 * (A : ℝ) := by
        have h0 : (0 : ℝ) ≤ 1 / (((S.sup (Nat.log 2) + 1 : ℕ) : ℝ) + 1) := by positivity
        nlinarith

end Go2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1.H2 := by
  intro A S h
  exact Go2.main A S h
