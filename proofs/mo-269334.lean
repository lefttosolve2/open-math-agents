import OMAStatements.S_mo_269334
import Mathlib

theorem OMA.bridge {m n N : ℕ} (left : Fin m → Finset (Fin N))
    (right : Fin n → Finset (Fin N)) :
    OMA.S_mo_269334.induced left right =
      Finset.univ.biUnion fun i => (Finset.univ.filter fun x => i ∈ left x) ×ˢ
        (Finset.univ.filter fun y => i ∈ right y) := by
  ext ⟨x, y⟩
  simp [OMA.S_mo_269334.induced, Finset.Nonempty]

theorem OMA.bridge2 {m n N : ℕ} (A : Fin N → Finset (Fin m)) (B : Fin N → Finset (Fin n)) :
    OMA.S_mo_269334.induced (fun x => Finset.univ.filter fun i => x ∈ A i)
      (fun y => Finset.univ.filter fun i => y ∈ B i) =
      Finset.univ.biUnion fun i => A i ×ˢ B i := by
  ext ⟨x, y⟩
  simp [OMA.S_mo_269334.induced, Finset.Nonempty]

theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intro m n N E k
  unfold OMA.S_mo_269334.minimumAdded
  rw [Finset.inf_le_iff (show ((k : ℕ) : WithTop ℕ) < ⊤ from by simp)]
  constructor
  · rintro ⟨⟨l, r⟩, hmem, hle⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨_, _, _, hmem, ?_, OMA.bridge l r⟩
    exact_mod_cast hle
  · rintro ⟨F, A, B, hEF, hcard, rfl⟩
    refine ⟨((fun x => Finset.univ.filter fun i => x ∈ A i),
      (fun y => Finset.univ.filter fun i => y ∈ B i)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [OMA.bridge2]; exact hEF
    · simp only
      rw [OMA.bridge2]
      exact_mod_cast hcard
