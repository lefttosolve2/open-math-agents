import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hdisj
  let e : Fin M.card ≃ M := M.equivFin.symm
  refine ⟨fun j => (e j).1.1, fun j => (e j).1.2, ?_, fun j => (e j).2⟩
  rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
  dsimp only at h
  have hj : j₁ = j₂ := by
    by_contra hne_j
    have he_ne : (e j₁).1 ≠ (e j₂).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hne_j)
    have hd := hdisj (e j₁).1 (e j₁).2 (e j₂).1 (e j₂).2 he_ne
    have hm1 : (if b₁ then (e j₁).1.1 else (e j₁).1.2) ∈ ({(e j₁).1.1, (e j₁).1.2} : Set V) := by
      cases b₁
      · exact Set.mem_insert_of_mem _ rfl
      · exact Set.mem_insert _ _
    have hm2 : (if b₂ then (e j₂).1.1 else (e j₂).1.2) ∈ ({(e j₂).1.1, (e j₂).1.2} : Set V) := by
      cases b₂
      · exact Set.mem_insert_of_mem _ rfl
      · exact Set.mem_insert _ _
    rw [h] at hm1
    exact Set.disjoint_left.mp hd hm1 hm2
  subst hj
  have h12 : (e j₁).1.1 ≠ (e j₁).1.2 := hne (e j₁).1 (e j₁).2
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd h.symm h12
  · exact absurd h h12
  · rfl
