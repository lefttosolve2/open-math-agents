import OMAStatements.S_mo_389546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B L S hA hB hL hS hdeg f g
  let h0 : V → Fin 3 := fun v => if v ∈ L then f v else g v
  have pick : ∀ v, ∃ c : Fin 3, v ∈ S → ∀ w, G.Adj v w → c ≠ h0 w := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨a, b, hab⟩ := hdeg v hv
      have : ∃ c : Fin 3, c ≠ h0 a ∧ c ≠ h0 b := by
        revert a b; intro a b _; generalize h0 a = x; generalize h0 b = y; revert x y; decide
      obtain ⟨c, hca, hcb⟩ := this
      exact ⟨c, fun _ w hw => by rcases hab w hw with rfl | rfl <;> assumption⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using pick
  let h1 : V → Fin 3 := fun v => if v ∈ S then c v else h0 v
  refine ⟨SimpleGraph.Coloring.mk h1 ?_, ?_, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ S
    · have hw := hS hvw hv
      simp only [h1, hv, hw, if_true, if_false]
      exact hc v hv w hvw
    · by_cases hw : w ∈ S
      · have := hS hvw.symm hw
        simp only [h1, hv, hw, if_true, if_false]
        exact (hc w hw v hvw.symm).symm
      · simp only [h1, hv, hw, if_false, h0]
        have hiff := hL hvw hv hw
        by_cases hvL : v ∈ L
        · have hwL := hiff.mp hvL
          simp only [hvL, hwL, if_true]; exact f.valid hvw
        · have hwL : w ∉ L := fun h => hvL (hiff.mpr h)
          simp only [hvL, hwL, if_false]; exact g.valid hvw
  · intro v hv
    obtain ⟨h1L, h1S⟩ := hA hv
    change (if v ∈ S then c v else h0 v) = f v
    simp [h0, h1L, h1S]
  · intro v hv
    obtain ⟨h1L, h1S⟩ := hB hv
    simp only [Set.mem_compl_iff] at h1L
    change (if v ∈ S then c v else h0 v) = g v
    simp [h0, h1L, h1S]
