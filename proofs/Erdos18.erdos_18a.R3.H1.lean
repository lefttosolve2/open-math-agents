import OMAReductions.R_Erdos18_erdos_18a_R3

-- Proof of Erdos18.erdos_18a.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos18.erdos_18a.R3.H1`

Proves that if every `r ∈ Finset.Icc 1 m` (`1 ≤ m`) is a sum of at most `K` distinct divisors
of `m`, then `Nat.IsPractical m` and `Erdos18.practicalH m ≤ K`.
-/

namespace OMA.P_Erdos18_erdos_18a_R3_H1

open Finset

lemma isPractical_of_rep {m K : ℕ}
    (hrep : ∀ r ∈ Finset.Icc 1 m, ∃ S : Finset ℕ, S ⊆ m.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) :
    Nat.IsPractical m := by
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨∅, by simp, by simp⟩
  · obtain ⟨S, hSsub, _, hSsum⟩ := hrep r (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
    refine ⟨S, by exact_mod_cast hSsub, ?_⟩
    simpa [id] using hSsum.symm

lemma practicalH_le_of_rep {m K : ℕ}
    (hrep : ∀ r ∈ Finset.Icc 1 m, ∃ S : Finset ℕ, S ⊆ m.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) :
    Erdos18.practicalH m ≤ K := by
  unfold Erdos18.practicalH
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨S, hSsub, hScard, hSsum⟩ := hrep r hr
  have hmem : S.card ∈ {k | ∃ D : Finset ℕ, D ⊆ m.divisors ∧ D.card = k ∧ r ∈ subsetSums (D : Set ℕ)} :=
    ⟨S, hSsub, rfl, S, by simp, by simpa [id] using hSsum.symm⟩
  exact (Nat.sInf_le hmem).trans hScard

end OMA.P_Erdos18_erdos_18a_R3_H1

theorem OMA.solution : OMA.R_Erdos18_erdos_18a_R3.H1 := by
  intro m K _ hrep
  exact ⟨OMA.P_Erdos18_erdos_18a_R3_H1.isPractical_of_rep hrep,
    OMA.P_Erdos18_erdos_18a_R3_H1.practicalH_le_of_rep hrep⟩
