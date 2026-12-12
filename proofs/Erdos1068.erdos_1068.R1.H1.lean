import OMAReductions.R_Erdos1068_erdos_1068_R1
import Mathlib

-- Proof of Erdos1068.erdos_1068.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos1068.erdos_1068.R1.H1`

Establishes `G.chromaticCardinal ≤ #C` whenever `G.Coloring C` is nonempty via `csInf_le'`,
then applies this to `C = V` (via the identity coloring), `C = ℕ`, and `C = Fin n` against
`ℵ₀ < ℵ_ 1`.
-/

namespace OMA.P_Erdos1068_erdos_1068_R1_H1

open Cardinal SimpleGraph Erdos1068

private lemma chromaticCardinal_le_of_coloring {V C : Type} {G : SimpleGraph V}
    (c : G.Coloring C) : G.chromaticCardinal ≤ #C := by
  unfold SimpleGraph.chromaticCardinal
  exact csInf_le' ⟨C, rfl, ⟨c⟩⟩

theorem proof : OMA.R_Erdos1068_erdos_1068_R1.H1 := by
  intro V G hG
  have hlt : ℵ₀ < (ℵ_ 1 : Cardinal.{0}) := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hid : G.Coloring V := SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h
  have hVle : G.chromaticCardinal ≤ #V := chromaticCardinal_le_of_coloring hid
  have hV : ℵ₀ < #V := lt_of_lt_of_le (hG ▸ hlt) hVle
  have hN : IsEmpty (G.Coloring ℕ) := ⟨fun c => by
    have hle := chromaticCardinal_le_of_coloring c
    rw [hG, Cardinal.mk_nat] at hle
    exact not_lt_of_ge hle hlt⟩
  have hfin : ∀ n : ℕ, IsEmpty (G.Coloring (Fin n)) := fun n => ⟨fun c => by
    have hle := chromaticCardinal_le_of_coloring c
    rw [hG, Cardinal.mk_fin] at hle
    have hnat : (n : Cardinal.{0}) < ℵ₀ := Cardinal.natCast_lt_aleph0
    exact not_lt_of_ge hle (lt_trans hnat hlt)⟩
  exact ⟨hV, hN, hfin⟩

end OMA.P_Erdos1068_erdos_1068_R1_H1

theorem OMA.solution : OMA.R_Erdos1068_erdos_1068_R1.H1 :=
  OMA.P_Erdos1068_erdos_1068_R1_H1.proof
