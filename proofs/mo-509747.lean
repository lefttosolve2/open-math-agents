import OMAStatements.S_mo_509747
import Mathlib
namespace D8Disappearing
open Set
abbrev H := Fin 0 → ℝ
def Valid (t : unitInterval) (b : Bool) : Prop := b=false ∨ (t : ℝ)<1
abbrev Fiber (t : unitInterval) := {b : Bool // Valid t b}
noncomputable def point (t : unitInterval) (b : Bool) : Fiber t := by
  classical
  exact if h : Valid t b then ⟨b,h⟩ else ⟨false,Or.inl rfl⟩
lemma point_val (t : unitInterval) (b : Bool) (hb : Valid t b) : (point t b).val=b := by
  simp [point,hb]

noncomputable def chart (t : unitInterval) (b : Bool) : OpenPartialHomeomorph (Fiber t) H where
  toPartialEquiv :=
    { toFun := fun _=>0
      invFun := fun _=>point t b
      source := {x | x.val=b}
      target := {y | Valid t b}
      map_source' := by
        intro x hx
        change Valid t b
        simpa only [show x.val=b from hx] using x.property
      map_target' := by
        intro y hy
        exact point_val t b hy
      left_inv' := by
        intro x hx
        exact Subtype.ext ((point_val t b (by simpa only [show x.val=b from hx] using x.property)).trans hx.symm)
      right_inv' := by
        intro y _
        exact Subsingleton.elim _ _ }
  open_source := isOpen_discrete _
  open_target := by
    by_cases h : Valid t b <;> simp [h]
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

lemma covers (t : unitInterval) (x : Fiber t) : ∃ j : Bool,x ∈ (chart t j).source :=
  ⟨x.val,rfl⟩
lemma overlap (i j : Bool) (q : H × unitInterval) :
    (q.1 ∈ (chart q.2 j).target ∧ (chart q.2 j).symm q.1 ∈ (chart q.2 i).source) ↔
      i=j ∧ Valid q.2 j := by
  change (Valid q.2 j ∧ (point q.2 j).val=i) ↔ i=j ∧ Valid q.2 j
  constructor
  · rintro ⟨hj,hp⟩
    exact ⟨hp.symm.trans (point_val _ _ hj),hj⟩
  · rintro ⟨rfl,hj⟩
    exact ⟨hj,point_val _ _ hj⟩
lemma transitions (i j : Bool) :
    let S : Set (H × unitInterval) := {q | q.1 ∈ (chart q.2 j).target ∧
      (chart q.2 j).symm q.1 ∈ (chart q.2 i).source}
    IsOpen S ∧ ContinuousOn (fun q : H × unitInterval=>((chart q.2 i) ((chart q.2 j).symm q.1),q.2)) S := by
  dsimp only
  constructor
  · have he : {q : H × unitInterval | q.1 ∈ (chart q.2 j).target ∧
        (chart q.2 j).symm q.1 ∈ (chart q.2 i).source} = {q | i=j ∧ Valid q.2 j} := by
      ext q
      exact overlap i j q
    rw [he]
    by_cases hij : i=j
    · subst i
      cases j
      · simpa [Valid] using (isOpen_univ : IsOpen (Set.univ : Set (H × unitInterval)))
      · simpa [Valid] using isOpen_lt (continuous_subtype_val.comp continuous_snd) (continuous_const : Continuous (fun _ : H × unitInterval=>(1:ℝ)))
    · simp [hij]
  · change ContinuousOn (fun q : H × unitInterval=>((0:H),q.2)) _
    exact (continuous_const.prodMk continuous_snd).continuousOn
lemma no_endpoint_homeomorphism : ¬Nonempty (Fiber 0 ≃ₜ Fiber 1) := by
  rintro ⟨e⟩
  let a : Fiber 0 := ⟨false,Or.inl rfl⟩
  let b : Fiber 0 := ⟨true,Or.inr (by norm_num)⟩
  have hone : ∀ x : Fiber 1,x.val=false := by
    intro x
    rcases x.property with h|h
    · exact h
    · norm_num at h
  have heq : e a=e b := Subtype.ext ((hone _).trans (hone _).symm)
  have hh:=congrArg Subtype.val (e.injective heq)
  norm_num [a,b] at hh

end D8Disappearing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  intro h
  exact D8Disappearing.no_endpoint_homeomorphism
    (@h 0 D8Disappearing.Fiber (fun t=>inferInstance) (fun t=>inferInstance)
      (fun t=>inferInstance) (fun t=>inferInstance) Bool D8Disappearing.chart
      D8Disappearing.covers D8Disappearing.transitions)
