import OMAStatements.S_mo_321684

namespace OMA.X_mo_321684
open OMA.S_mo_321684

noncomputable def shear (x : U) : V ≃ₗ[ℂ] V where
  toFun v := (v.1 + v.2 / x.val, v.2)
  invFun v := (v.1 - v.2 / x.val, v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

lemma shear_apply (x : U) (v : V) : shear x v = (v.1 + v.2 / x.val, v.2) := rfl
lemma shear_symm_apply (x : U) (v : V) : (shear x).symm v = (v.1 - v.2 / x.val, v.2) := rfl

end OMA.X_mo_321684

open OMA.X_mo_321684 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro h
  have hden : ∀ p : OMA.S_mo_321684.U × OMA.S_mo_321684.V, p.1.val ≠ 0 := fun p => p.1.2
  obtain ⟨a, b, ha, hb, hsnd, hab⟩ := h shear
    (by
      simp only [shear_apply]
      exact ((continuous_snd.fst).add ((continuous_snd.snd).div
        (continuous_subtype_val.comp continuous_fst) hden)).prodMk continuous_snd.snd)
    (by
      simp only [shear_symm_apply]
      exact ((continuous_snd.fst).sub ((continuous_snd.snd).div
        (continuous_subtype_val.comp continuous_fst) hden)).prodMk continuous_snd.snd)
    (by intro x z; simp [shear_apply])
    (by intro x v; simp [shear_apply])
  have hA : Continuous fun x : ℂ => (a x 1).1 :=
    (ha.comp (continuous_id.prodMk continuous_const)).fst
  have hB : Continuous fun x : ℂ => (b x 1).1 :=
    (hb.comp (continuous_id.prodMk continuous_const)).fst
  set g : ℂ → ℂ := fun x => ((b x 1).1 - (a x 1).1) * x with hg
  have hgc : Continuous g := (hB.sub hA).mul continuous_id
  have key : Set.EqOn g (fun _ => (1:ℂ)) {0}ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have := hab ⟨x, hx0⟩ 1
    rw [shear_apply] at this
    have h1 := congrArg Prod.fst this
    have hs : (a x 1).2 = 1 := (hsnd x 1).1
    simp only at h1
    rw [hs] at h1
    simp only [hg]
    rw [← h1]
    field_simp
    ring
  have hall := Continuous.ext_on (dense_compl_singleton (0:ℂ)) hgc continuous_const key
  have h0 := congrFun hall 0
  simp [hg] at h0
