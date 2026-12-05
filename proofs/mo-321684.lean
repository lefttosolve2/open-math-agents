import OMAStatements.S_mo_321684
open OMA.S_mo_321684
namespace OMAAux_S_mo_321684

theorem main_aux : ¬ (∀ T : U → (V ≃ₗ[ℂ] V),
    Continuous (fun p : U × V => T p.1 p.2) →
    Continuous (fun p : U × V => (T p.1).symm p.2) →
    (∀ x z, T x (z,0) = (z,0)) → (∀ x v, (T x v).2 = v.2) →
    ∃ a b : ℂ → (ℂ →ₗ[ℂ] V),
      Continuous (fun p : ℂ × ℂ => a p.1 p.2) ∧
      Continuous (fun p : ℂ × ℂ => b p.1 p.2) ∧
      (∀ x z, (a x z).2 = z ∧ (b x z).2 = z) ∧
      ∀ (x : U) z, T x (a x.val z) = b x.val z) := by
  intro h
  let T : U → (V ≃ₗ[ℂ] V) := fun x =>
    { toFun := fun v => (v.1 + (x.1)⁻¹ * v.2, v.2)
      invFun := fun v => (v.1 - (x.1)⁻¹ * v.2, v.2)
      map_add' := fun a b => by
        refine Prod.ext ?_ rfl
        show a.1 + b.1 + (x.1)⁻¹ * (a.2 + b.2) = (a.1 + (x.1)⁻¹ * a.2) + (b.1 + (x.1)⁻¹ * b.2)
        ring
      map_smul' := fun c a => by
        refine Prod.ext ?_ rfl
        show c * a.1 + (x.1)⁻¹ * (c * a.2) = c * (a.1 + (x.1)⁻¹ * a.2)
        ring
      left_inv := fun v => by
        refine Prod.ext ?_ rfl
        show v.1 + (x.1)⁻¹ * v.2 - (x.1)⁻¹ * v.2 = v.1
        ring
      right_inv := fun v => by
        refine Prod.ext ?_ rfl
        show v.1 - (x.1)⁻¹ * v.2 + (x.1)⁻¹ * v.2 = v.1
        ring }
  have hinv : Continuous (fun p : U × V => (p.1.1)⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ fun p => p.1.2
  have c1 : Continuous (fun p : U × V => T p.1 p.2) := by
    show Continuous (fun p : U × V => (p.2.1 + (p.1.1)⁻¹ * p.2.2, p.2.2))
    exact ((continuous_fst.comp continuous_snd).add
      (hinv.mul (continuous_snd.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  have c2 : Continuous (fun p : U × V => (T p.1).symm p.2) := by
    show Continuous (fun p : U × V => (p.2.1 - (p.1.1)⁻¹ * p.2.2, p.2.2))
    exact ((continuous_fst.comp continuous_snd).sub
      (hinv.mul (continuous_snd.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  obtain ⟨a, b, ha, hb, h2, h3⟩ := h T c1 c2
    (fun x z => by
      show (z + (x.1)⁻¹ * 0, (0:ℂ)) = (z, 0)
      rw [mul_zero, add_zero])
    (fun x v => rfl)
  set g : ℂ → ℂ := fun x => (b x 1).1 - (a x 1).1 with hg
  have hgc : Continuous g := by
    have h1 : Continuous (fun x : ℂ => b x 1) := hb.comp (continuous_id.prodMk continuous_const)
    have h4 : Continuous (fun x : ℂ => a x 1) := ha.comp (continuous_id.prodMk continuous_const)
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h4)
  have key : ∀ x : ℂ, x ≠ 0 → x * g x = 1 := by
    intro x hx
    have h4 := congrArg Prod.fst (h3 ⟨x, hx⟩ 1)
    change (a x 1).1 + x⁻¹ * (a x 1).2 = (b x 1).1 at h4
    rw [(h2 x 1).1, mul_one] at h4
    have : g x = x⁻¹ := by
      simp only [hg]
      rw [← h4]; ring
    rw [this, mul_inv_cancel₀ hx]
  have hlim : (fun x => x * g x) = fun _ => (1:ℂ) :=
    Continuous.ext_on (dense_compl_singleton (0:ℂ)) (continuous_id.mul hgc) continuous_const
      (fun x hx => key x hx)
  have := congrFun hlim 0
  simp at this
end OMAAux_S_mo_321684

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by exact @OMAAux_S_mo_321684.main_aux
