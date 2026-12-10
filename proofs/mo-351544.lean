import OMAStatements.S_mo_351544
import Mathlib
open OMA.S_mo_351544 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_351544.main := by
  intro R G V W _ _ _ _ _ _ H a x ha M N _ _ _ _ b c q hq s hs hsh f hf
  obtain ⟨l, el, hl⟩ := ha _ _ (x.linHom b) (x.linHom c) (.llcomp R W M N q) (fun g k => by ext; exact hq g _) (.llcomp R W N M s) (fun k => by ext; simp [hs]) (fun h k => by ext; simp [hsh]) (curry f) (fun g v => by ext w; simpa [Representation.tprod_apply] using hf g (v ⊗ₜ x g⁻¹ w))
  refine ⟨lift l, fun g z => ?_, fun z => ?_⟩
  · induction z using TensorProduct.induction_on <;> simp_all [el g, Representation.tprod_apply]
  induction z using TensorProduct.induction_on with
  | tmul v w => exact LinearMap.congr_fun (hl v) w
  | _ => simp_all
