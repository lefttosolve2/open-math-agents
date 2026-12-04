import OMAStatements.S_mo_490553

namespace OMA.S_mo_490553

open CategoryTheory CategoryTheory.Limits

private theorem hom_ext {A B : Obj} {f g : A ⟶ B} (h : labels f = labels g) : f = g :=
  Arrow.eqOfLabels h

private theorem target_all_high {n : ℕ} {B : Obj} (f : ones n ⟶ B) (j : Fin B.width) :
    B.color j = true := by
  cases hj : B.color j with
  | true => rfl
  | false =>
      obtain ⟨i, hi, _⟩ := (show Arrow (ones n) B from f).cover j hj
      simp at hi

private def merge {B : Obj} (f g : ones 1 ⟶ B) : ones 2 ⟶ B :=
  ⟨Fin.cases (labels f 0) (fun _ => labels g 0), fun j hj => by
    rw [target_all_high f j] at hj
    contradiction⟩

def doubleIsColimit : IsColimit doubleCofan := by
  apply BinaryCofan.isColimitMk (fun s => merge s.inl s.inr)
  · intro s
    apply hom_ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    rfl
  · intro s
    apply hom_ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    rfl
  · intro s m h₀ h₁
    apply hom_ext
    funext i
    have e₀ := congrFun (congrArg labels h₀) (0 : Fin 1)
    have e₁ := congrFun (congrArg labels h₁) (0 : Fin 1)
    fin_cases i
    · exact e₀
    · exact e₁

theorem countDiagram_no_colimit : ¬ HasColimit countDiagram := by
  classical
  intro hc
  let _ : HasColimit countDiagram := hc
  let t : Cofan (fun _ : ℕ => ones 1) := colimit.cocone countDiagram
  let u (i : ℕ) : Fin t.pt.width := labels (t.inj i) 0
  have h : ¬ Function.Injective u := not_injective_infinite_finite u
  simp only [Function.Injective, not_forall, exists_prop] at h
  obtain ⟨i, j, heq, hne⟩ := h
  let s : Cofan (fun _ : ℕ => ones 1) :=
    Cofan.mk (ones 2) fun k => intoOnes _ _ (fun _ => if k = i then 0 else 1)
  let hl : IsColimit t := colimit.isColimit countDiagram
  let a := hl.desc s
  have hfac (k : ℕ) :
      labels a (u k) = if k = i then (0 : Fin 2) else 1 := by
    exact congrFun (congrArg labels (hl.fac s ⟨k⟩)) (0 : Fin 1)
  have hi := hfac i
  have hj := hfac j
  rw [if_pos rfl] at hi
  rw [if_neg (Ne.symm hne)] at hj
  rw [heq, hj] at hi
  exact (by decide : (1 : Fin 2) ≠ 0) hi

theorem prepend_not_preserves : ¬ PreservesColimit (pair (ones 1) (ones 1)) prependOne := by
  classical
  intro hp
  let _ : PreservesColimit (pair (ones 1) (ones 1)) prependOne := hp
  have h := isColimitOfPreserves prependOne doubleIsColimit
  let s : Cocone (pair (ones 1) (ones 1) ⋙ prependOne) :=
    { pt := ones 2
      ι := Discrete.natTrans (fun j => intoOnes _ 2
        (fun _ => if j.as = WalkingPair.left then 0 else 1)) }
  have h₀ := congrFun (congrArg labels (h.fac s ⟨WalkingPair.left⟩)) (0 : Fin 2)
  have h₁ := congrFun (congrArg labels (h.fac s ⟨WalkingPair.right⟩)) (0 : Fin 2)
  change labels (h.desc s) (0 : Fin 3) = (if WalkingPair.left = WalkingPair.left then 0 else 1) at h₀
  change labels (h.desc s) (0 : Fin 3) = (if WalkingPair.right = WalkingPair.left then 0 else 1) at h₁
  rw [if_pos rfl] at h₀
  rw [if_neg (by decide : WalkingPair.right ≠ WalkingPair.left)] at h₁
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

end OMA.S_mo_490553

open OMA.S_mo_490553

theorem OMA.solution : type_of% @OMA.S_mo_490553.main :=
  ⟨countDiagram_no_colimit, ⟨⟨doubleCofan, doubleIsColimit⟩⟩, prepend_not_preserves⟩
