import OMAStatements.S_mo_358276
import Mathlib

namespace OMA.P_mo_358276

open OMA.S_mo_358276 Set

theorem disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have h11 : 2 ^ 1 ∣ regionCount 1 1 := h 1 1 le_rfl le_rfl
  -- Show uncutInterior 1 1 = openCube 1 1
  have heq : uncutInterior 1 1 = openCube 1 1 := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx, fun p hp _ hmem => ?_⟩
      have hx0 : 0 < x 0 ∧ x 0 < 1 := by
        have h := hx 0 trivial
        simpa using h
      have hrange : range p = {p 0} := by
        ext y
        simp only [mem_range, mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rw [Fin.eq_zero i]
        · rintro rfl
          exact ⟨0, rfl⟩
      rw [hrange] at hmem
      have hxp : x = p 0 := by simpa using hmem
      obtain ⟨a, ha, ⟨i, hi⟩⟩ := hp 0
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hxval : x 0 = (a 0 : ℝ) := by rw [hxp, (ha 0).2]
      rcases hi with h0 | h1
      · rw [h0, Nat.cast_zero] at hxval; linarith
      · rw [h1, Nat.cast_one] at hxval; linarith
  -- openCube 1 1 is convex, hence connected, hence ConnectedComponents has card 1
  have hconv : Convex ℝ (openCube 1 1) := by
    simpa [openCube] using convex_pi fun (_ : Fin 1) _ => convex_Ioo (0 : ℝ) (1 : ℝ)
  have hne : (openCube 1 1).Nonempty := ⟨fun _ => (1 / 2 : ℝ), fun _ _ => by norm_num⟩
  have hconn : IsConnected (openCube 1 1) := ⟨hne, hconv.isPreconnected⟩
  have hconn_sub : ConnectedSpace (uncutInterior 1 1) := by
    rw [heq]
    exact isConnected_iff_connectedSpace.mp hconn
  have hsub : Subsingleton (ConnectedComponents (uncutInterior 1 1)) :=
    @ConnectedComponents.subsingleton (uncutInterior 1 1) _ hconn_sub.toPreconnectedSpace
  have hne_cc : Nonempty (ConnectedComponents (uncutInterior 1 1)) := by
    obtain ⟨x, hx⟩ := hne
    rw [← heq] at hx
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩⟩
  have hcard : regionCount 1 1 = 1 := by
    unfold regionCount
    let _ : Unique (ConnectedComponents (uncutInterior 1 1)) := uniqueOfSubsingleton (Classical.choice hne_cc)
    exact Nat.card_unique
  rw [hcard] at h11
  norm_num at h11

end OMA.P_mo_358276

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) :=
  OMA.P_mo_358276.disproof
