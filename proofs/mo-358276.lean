import OMAStatements.S_mo_358276
import Mathlib

namespace OMA.X_mo_358276
open Set OMA.S_mo_358276

lemma uncut_eq : uncutInterior 1 1 = openCube 1 1 := by
  apply Subset.antisymm (fun x hx => hx.1)
  intro x hx
  refine ⟨hx, ?_⟩
  intro p hp _ hmem
  have hr : range p = {p 0} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
      rfl
    · intro h
      rw [mem_singleton_iff] at h
      exact ⟨0, h.symm⟩
  rw [hr, AffineSubspace.mem_affineSpan_singleton] at hmem
  obtain ⟨a, ha, i, hi⟩ := hp 0
  have hx0 : x 0 ∈ Ioo (0 : ℝ) (1 : ℕ) := hx 0 (mem_univ _)
  rw [hmem, (ha 0).2] at hx0
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  simp only [Nat.cast_one, mem_Ioo] at hx0
  rcases hi with h | h
  · rw [h] at hx0; norm_num at hx0
  · rw [h] at hx0; norm_num at hx0

lemma count_one : regionCount 1 1 = 1 := by
  unfold regionCount
  have hc : IsConnected (uncutInterior 1 1) := by
    rw [uncut_eq]
    refine ⟨⟨fun _ => (1 / 2 : ℝ), ?_⟩, ?_⟩
    · intro i _
      simp only [Nat.cast_one, mem_Ioo]
      norm_num
    · apply Convex.isPreconnected
      exact convex_pi (fun i _ => convex_Ioo _ _)
  have := isConnected_iff_connectedSpace.mp hc
  haveI : Nonempty (ConnectedComponents (uncutInterior 1 1)) := inferInstance
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

end OMA.X_mo_358276

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have := h 1 1 le_rfl le_rfl
  rw [OMA.X_mo_358276.count_one] at this
  norm_num at this
