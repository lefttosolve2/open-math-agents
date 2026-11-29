import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# A popular residue of the step modulo 12

Step H1 of reduction R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1 of Erdős 142 (reduction by
@drdedge): if A has more than N pairs (a, d), 1 ≤ d ≤ N, with a, a + d, a + 2d in A, then for some
residue r mod 12 more than N/12 of these pairs have d ≡ r. Elementary pigeonhole.

Proof. the pairs split into twelve classes by d mod 12; if twelve times each class were at most N,
twelve times the total would be at most 12 N.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro N A h
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT⟩ : ∃ T, T = (A ×ˢ Finset.Icc 1 N).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A) := ⟨_, rfl⟩
  rw [← hT] at h
  have hsum : T.card = ∑ r ∈ Finset.range 12, (T.filter (fun p : ℕ × ℕ => p.2 % 12 = r)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hr : ∀ r, r < 12 → 12 * (T.filter (fun p : ℕ × ℕ => p.2 % 12 = r)).card ≤ N := by
    intro r hr
    have e : T.filter (fun p : ℕ × ℕ => p.2 % 12 = r)
        = (A ×ˢ Finset.Icc 1 N).filter
            (fun p : ℕ × ℕ => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r) := by
      rw [hT, Finset.filter_filter]
      exact Finset.filter_congr (fun p _ => by rw [and_assoc])
    rw [e]
    exact hcon ⟨r, hr⟩
  have hle : ∑ r ∈ Finset.range 12, 12 * (T.filter (fun p : ℕ × ℕ => p.2 % 12 = r)).card
      ≤ ∑ _r ∈ Finset.range 12, N :=
    Finset.sum_le_sum (fun r hr' => hr r (Finset.mem_range.mp hr'))
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  omega
