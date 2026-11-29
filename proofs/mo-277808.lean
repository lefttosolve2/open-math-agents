import OMAStatements.S_mo_277808
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
MathOverflow 277808: specializing the claim to `k = 0` yields `ε > 0` such that every
chordal graph on `n` vertices has at least `ε * n` vertices of degree `≤ 0`.
The complete graph `K_2` on `Fin 2` is chordal (with the identity elimination ordering),
yet every vertex has degree `1 > 0`, giving `ε * 2 ≤ 0` and contradicting `0 < ε`.
-/

namespace OMA.P277808

open OMA.S_mo_277808

private lemma chordal_top_fin2 : Chordal (⊤ : SimpleGraph (Fin 2)) :=
  ⟨Equiv.refl (Fin 2), fun _ _ _ _ _ hjk _ _ => hjk⟩

private lemma neighborSet_nonempty (v : Fin 2) :
    ((⊤ : SimpleGraph (Fin 2)).neighborSet v).Nonempty := by
  by_cases hv : v = 0
  · subst hv
    exact ⟨1, by decide⟩
  · exact ⟨0, hv⟩

private lemma goodCount_top_fin2_zero :
    goodCount (⊤ : SimpleGraph (Fin 2)) 0 = 0 := by
  classical
  unfold goodCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  simp only [zero_mul, not_le]
  exact (Set.ncard_pos (Set.toFinite _)).mpr (neighborSet_nonempty v)

private theorem disproof_aux :
    ¬ ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
        ε * (n : ℝ) ≤ (goodCount G k : ℝ) := by
  intro h
  obtain ⟨ε, hε, hbound⟩ := h 0
  have h2 := hbound 2 (⊤ : SimpleGraph (Fin 2)) chordal_top_fin2
  rw [goodCount_top_fin2_zero] at h2
  norm_num at h2
  linarith

end OMA.P277808

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277808.main) :=
  OMA.P277808.disproof_aux
