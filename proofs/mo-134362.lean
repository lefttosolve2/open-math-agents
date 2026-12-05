import OMAStatements.S_mo_134362
import Mathlib

open OMA.S_mo_134362
open scoped TensorProduct

private theorem commBar {V H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup H] [Module ℚ H]
    (i : V →ₗ[ℚ] H) (z : Cx V) : i.baseChange ℂ (bar z) = bar (i.baseChange ℂ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a x => simp [bar, LinearMap.baseChange_tmul]

private theorem restrictCx {V H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup H] [Module ℚ H]
    (i : V →ₗ[ℚ] H) (Q : LinearMap.BilinForm ℚ H) (z w : Cx V) :
    (LinearMap.BilinForm.baseChange ℂ (LinearMap.compl₁₂ Q i i)) z w =
      Q.baseChange ℂ (i.baseChange ℂ z) (i.baseChange ℂ w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.map_add, LinearMap.add_apply]
    rw [hx, hy]
  | tmul a x =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [LinearMap.map_add, LinearMap.add_apply]
      rw [hu, hv]
    | tmul b y =>
      simp [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]

theorem OMA.solution : type_of% @OMA.S_mo_134362.main := by
  intro n H V _ _ _ _ _ _ h v i _ hinj compat ⟨Q, sym, orth, pos⟩
  let q : LinearMap.BilinForm ℚ V := LinearMap.compl₁₂ Q i i
  refine ⟨q, (fun x y => sym (i x) (i y)), ?_, ?_⟩
  · intro p r hn z hz w hw
    rw [show q.baseChange ℂ z w =
      Q.baseChange ℂ (i.baseChange ℂ z) (i.baseChange ℂ w) by
        exact restrictCx i Q z w]
    exact orth p r hn _ (compat p z hz) _ (compat r w hw)
  · intro p z hz hn
    rw [show q.baseChange ℂ z (bar z) =
      Q.baseChange ℂ (i.baseChange ℂ z) (i.baseChange ℂ (bar z)) by
        exact restrictCx i Q z (bar z), commBar]
    apply pos p _ (compat p z hz)
    intro he
    exact hn (hinj (by simpa using he))
