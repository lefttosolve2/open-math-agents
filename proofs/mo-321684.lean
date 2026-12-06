import OMAStatements.S_mo_321684
import Mathlib

namespace OMA.Aux321684
open OMA.S_mo_321684

noncomputable def T (x : U) : V ≃ₗ[ℂ] V where
  toFun v := (v.1 + v.2 / x.val, v.2)
  invFun v := (v.1 - v.2 / x.val, v.2)
  map_add' v w := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c v := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv v := by
    refine Prod.ext ?_ rfl
    simp
  right_inv v := by
    refine Prod.ext ?_ rfl
    simp

theorem cT : Continuous (fun p : U × V => T p.1 p.2) := by
  have h1 : Continuous (fun p : U × V => p.2.2 / p.1.val) :=
    (continuous_snd.snd).div (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property)
  exact ((continuous_snd.fst).add h1).prodMk continuous_snd.snd

theorem cTs : Continuous (fun p : U × V => (T p.1).symm p.2) := by
  have h1 : Continuous (fun p : U × V => p.2.2 / p.1.val) :=
    (continuous_snd.snd).div (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property)
  exact ((continuous_snd.fst).sub h1).prodMk continuous_snd.snd

end OMA.Aux321684

open OMA.Aux321684 OMA.S_mo_321684 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hab, hT⟩ := h T cT cTs
    (fun x z => Prod.ext (by show z + 0 / x.val = z; simp) rfl) (fun x v => rfl)
  have hα : Continuous (fun x : ℂ => (a x 1).1) :=
    (ha.comp (Continuous.prodMk continuous_id continuous_const)).fst
  have hβ : Continuous (fun x : ℂ => (b x 1).1) :=
    (hb.comp (Continuous.prodMk continuous_id continuous_const)).fst
  have key : ∀ x : ℂ, x ≠ 0 → x * ((b x 1).1 - (a x 1).1) = 1 := by
    intro x hx
    have h1 := hT ⟨x, hx⟩ 1
    have h2 := congrArg Prod.fst h1
    have h3 : (a x 1).2 = 1 := (hab x 1).1
    change (a x 1).1 + (a x 1).2 / x = (b x 1).1 at h2
    rw [h3] at h2
    rw [← h2]
    field_simp
    ring
  have hcont : Continuous (fun x : ℂ => x * ((b x 1).1 - (a x 1).1)) :=
    continuous_id.mul (hβ.sub hα)
  have heq : (fun x : ℂ => x * ((b x 1).1 - (a x 1).1)) = fun _ => 1 :=
    Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont continuous_const
      (fun x hx => key x hx)
  have h0 := congrFun heq 0
  simp at h0
