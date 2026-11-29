import OMAStatements.S_mo_179549
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Proof of MO 179549

We disprove submodularity of the Laplacian spectral gap (even when the edge intersection is
connected) using two graphs `G` and `H` on `Fin 4`:

- `G` is the star centered at `0` together with the edge `1 - 2`.
- `H` is the star centered at `0` together with the edge `1 - 3`.

Then `G ⊓ H` is the star `S₄` (which is connected) and `G ⊔ H` is the diamond graph `K₄ - {2, 3}`.
Their spectral gaps are `1`, `1`, `1`, and `2` respectively, violating `c + d ≤ a + b` since
`1 + 2 = 3 > 2 = 1 + 1`.
-/

namespace OMA.P_mo_179549

open OMA.S_mo_179549

/-- Star centered at `0` on `Fin 4` plus the edge `{1, 2}`. -/
private def G : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- Star centered at `0` on `Fin 4` plus the edge `{1, 3}`. -/
private def H : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private lemma energy_inf (x : Fin 4 → ℝ) :
    energy (G ⊓ H) x = 2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2) := by
  unfold energy
  simp only [Fin.sum_univ_four, SimpleGraph.inf_adj, G, H]
  norm_num [Fin.ext_iff]
  ring

private lemma energy_G (x : Fin 4 → ℝ) :
    energy G x =
      2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 2) ^ 2) := by
  unfold energy
  simp only [Fin.sum_univ_four, G]
  norm_num [Fin.ext_iff]
  ring

private lemma energy_H (x : Fin 4 → ℝ) :
    energy H x =
      2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 3) ^ 2) := by
  unfold energy
  simp only [Fin.sum_univ_four, H]
  norm_num [Fin.ext_iff]
  ring

private lemma energy_sup (x : Fin 4 → ℝ) :
    energy (G ⊔ H) x =
      2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 +
        (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2) := by
  unfold energy
  simp only [Fin.sum_univ_four, SimpleGraph.sup_adj, G, H]
  norm_num [Fin.ext_iff]
  ring

private lemma connected_inf : (G ⊓ H).Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 4, (G ⊓ H).Reachable w 0 := fun w => by
    by_cases hw : w = 0
    · rw [hw]
    · exact SimpleGraph.Adj.reachable ⟨Or.inr (Or.inl ⟨rfl, hw⟩), Or.inr (Or.inl ⟨rfl, hw⟩)⟩
  exact (h0 u).trans (h0 v).symm

private lemma isGap_inf : IsGap (G ⊓ H) 1 := by
  refine ⟨fun x hx => ?_, ![0, 1, -1, 0], ?_, ?_, ?_⟩
  · rw [energy_inf]
    simp only [Fin.sum_univ_four] at hx ⊢
    have hx3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
    rw [hx3]
    nlinarith [sq_nonneg (x 0)]
  · intro h
    have h1 := congr_fun h 1
    simp at h1
  · simp [Fin.sum_univ_four]
  · rw [energy_inf]
    simp [Fin.sum_univ_four]

private lemma isGap_G : IsGap G 1 := by
  refine ⟨fun x hx => ?_, ![0, 1, 1, -2], ?_, ?_, ?_⟩
  · rw [energy_G]
    simp only [Fin.sum_univ_four] at hx ⊢
    have hx3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
    rw [hx3]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 2)]
  · intro h
    have h1 := congr_fun h 1
    simp at h1
  · simp [Fin.sum_univ_four]
    norm_num
  · rw [energy_G]
    simp [Fin.sum_univ_four]

private lemma isGap_H : IsGap H 1 := by
  refine ⟨fun x hx => ?_, ![0, 1, -2, 1], ?_, ?_, ?_⟩
  · rw [energy_H]
    simp only [Fin.sum_univ_four] at hx ⊢
    have hsq := sq_nonneg (x 1 - x 3)
    have hx3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
    rw [hx3] at hsq ⊢
    nlinarith [sq_nonneg (x 0)]
  · intro h
    have h1 := congr_fun h 1
    simp at h1
  · simp [Fin.sum_univ_four]
    norm_num
  · rw [energy_H]
    simp [Fin.sum_univ_four]

private lemma isGap_sup : IsGap (G ⊔ H) 2 := by
  refine ⟨fun x hx => ?_, ![0, 0, 1, -1], ?_, ?_, ?_⟩
  · rw [energy_sup]
    simp only [Fin.sum_univ_four] at hx ⊢
    have hx3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
    rw [hx3]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · intro h
    have h2 := congr_fun h 2
    simp at h2
  · simp [Fin.sum_univ_four]
  · rw [energy_sup]
    simp [Fin.sum_univ_four]
    norm_num

end OMA.P_mo_179549

theorem OMA.solution : type_of% @OMA.S_mo_179549.main := by
  intro h
  have hle := h 4 (by omega) OMA.P_mo_179549.G OMA.P_mo_179549.H
    OMA.P_mo_179549.connected_inf 1 1 1 2
    OMA.P_mo_179549.isGap_G OMA.P_mo_179549.isGap_H
    OMA.P_mo_179549.isGap_inf OMA.P_mo_179549.isGap_sup
  norm_num at hle
