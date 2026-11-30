import OMAStatements.S_arxiv_2605_24933
import Mathlib

open OMA.S_arxiv_2605_24933

/-- In a path cover the edges and the paths together count the vertices. -/
private theorem cover_card_eq {V : Type} [Fintype V] {G : SimpleGraph V} (C : PathCover G) :
    ∑ i, C.length i + C.count = Fintype.card V := by
  rw [← Fintype.card_congr C.vertices, Fintype.card_sigma]
  simp [Finset.sum_add_distrib]

/-- The cover by single vertices. -/
private noncomputable def trivialCover {V : Type} [Fintype V] (G : SimpleGraph V) : PathCover G where
  count := Fintype.card V
  length := fun _ => 0
  vertices :=
    { toFun := fun x => (Fintype.equivFin V).symm x.1
      invFun := fun v => ⟨Fintype.equivFin V v, 0⟩
      left_inv := by
        rintro ⟨i, j⟩
        have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hj
        simp
      right_inv := fun v => by simp }
  step := fun _ j => j.elim0

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_24933.main := by
  intro V _ _ G
  have hne : {p | ∃ C : PathCover G, p = C.count}.Nonempty := ⟨_, trivialCover G, rfl⟩
  obtain ⟨C₀, hC₀⟩ := Nat.sInf_mem hne
  have hgreat : IsGreatest {e | ∃ C : PathCover G, e = ∑ i, C.length i}
      (Fintype.card V - pathCoveringNumber G) := by
    constructor
    · refine ⟨C₀, ?_⟩
      have := cover_card_eq C₀
      unfold pathCoveringNumber
      omega
    · rintro e ⟨C, rfl⟩
      have h1 := cover_card_eq C
      have h2 : pathCoveringNumber G ≤ C.count := Nat.sInf_le ⟨C, rfl⟩
      omega
  exact hgreat.csSup_eq
