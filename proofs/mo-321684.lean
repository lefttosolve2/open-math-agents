import OMAStatements.S_mo_321684
import Mathlib
open OMA.S_mo_321684
noncomputable def shear (x : U) : V ≃ₗ[ℂ] V where
  toFun v := (v.1 + v.2 / x.val, v.2)
  invFun v := (v.1 - v.2 / x.val, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by ext <;> simp [add_div] <;> ring
  map_smul' c v := by ext <;> simp [mul_add, mul_div_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro h
  have hd : Continuous (fun p : U × V => p.2.2 / p.1.val) :=
    (continuous_snd.comp continuous_snd).div (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property)
  obtain ⟨a,b,ha,hb,hr,ht⟩ := h shear ((continuous_fst.comp continuous_snd |>.add hd).prodMk (continuous_snd.comp continuous_snd)) ((continuous_fst.comp continuous_snd |>.sub hd).prodMk (continuous_snd.comp continuous_snd)) (by intro x z; simp [shear]) (by intros; rfl)
  have hc : Continuous (fun x : ℂ => x * ((b x 1).1 - (a x 1).1)) := continuous_id.mul ((continuous_fst.comp (hb.comp (continuous_id.prodMk continuous_const))).sub (continuous_fst.comp (ha.comp (continuous_id.prodMk continuous_const))))
  have he := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc (continuous_const (y := (1 : ℂ))) (by
    intro x hx
    have hn : x ≠ 0 := hx
    have e := congrArg Prod.fst (ht ⟨x,hn⟩ 1)
    change (a x 1).1 + (a x 1).2 / x = (b x 1).1 at e
    change x * ((b x 1).1 - (a x 1).1) = 1
    rw [← e, (hr x 1).1]
    field_simp
    <;> ring)
  simpa using congrFun he 0
