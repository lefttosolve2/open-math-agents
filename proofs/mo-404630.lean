import OMAStatements.S_mo_404630
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open CategoryTheory OMA.S_mo_404630

theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  classical
  rintro ⟨m, faithful, surj⟩
  obtain ⟨f, hf⟩ := surj (fun i => 𝟙 (m i))
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset f.support
  have hz : 𝟙 (m i) = 0 := by
    have h : f i = 𝟙 (m i) := congrFun hf i
    rw [← h]
    exact not_not.mp (fun hne => hi (DFinsupp.mem_support_iff.mpr hne))
  let V : Families := fun _ => ModuleCat.of ℚ ℚ
  let p : V ⟶ V := fun j => if j = i then 𝟙 (V j) else 0
  let zero : V ⟶ V := fun _ => 0
  have hp : p = zero := by
    apply (coyoneda.obj (Opposite.op m)).map_injective
    ext g
    change g ≫ p = g ≫ zero
    funext j
    change g j ≫ (if j = i then 𝟙 (V j) else 0) = g j ≫ 0
    split_ifs with h
    · subst j
      have hg : g i = 0 := by
        calc g i = 𝟙 (m i) ≫ g i := (Category.id_comp _).symm
             _ = 0 := by simp [hz]
      simp [hg]
    · rfl
  have h := congrArg (fun q : V ⟶ V => (q i).hom (1 : ℚ)) hp
  change ((if i = i then 𝟙 (V i) else 0) : V i ⟶ V i).hom 1 = (0 : V i ⟶ V i).hom 1 at h
  simp [V] at h
