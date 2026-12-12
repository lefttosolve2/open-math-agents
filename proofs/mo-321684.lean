import OMAStatements.S_mo_321684
import Mathlib

open OMA.S_mo_321684 Filter Topology

noncomputable def shear (x : U) : V ≃ₗ[ℂ] V :=
  { toFun := fun v => (v.1 + x.val⁻¹ * v.2, v.2)
    invFun := fun v => (v.1 - x.val⁻¹ * v.2, v.2)
    map_add' := fun u v => by
      ext <;> simp [mul_add] <;> ring
    map_smul' := fun c v => by
      ext <;> simp [mul_left_comm] <;> ring
    left_inv := fun v => by
      ext <;> simp
    right_inv := fun v => by
      ext <;> simp }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := fun H => by
  have hc : Continuous (fun p : U × V => p.1.val⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ fun p => p.1.2
  have f : Continuous fun p : U × V => p.2.1 := continuous_fst.comp continuous_snd
  have s : Continuous fun p : U × V => p.2.2 := continuous_snd.comp continuous_snd
  obtain ⟨a, b, ha, hb, hs, hg⟩ := H shear ((f.add (hc.mul s)).prodMk s)
    ((f.sub (hc.mul s)).prodMk s) (fun x z => by simp [shear]) fun _ _ => rfl
  have hd : ∀ x : ℂ, x ≠ 0 → (b x 1).1 - (a x 1).1 = x⁻¹ := fun x hx => by
    lift x to U using hx
    have h1 := congrArg Prod.fst (hg x 1)
    simp only [shear, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [(hs x.val 1).1, mul_one] at h1
    linear_combination -h1
  have hgc : Continuous fun x : ℂ => ‖(b x 1).1 - (a x 1).1‖ :=
    ((continuous_fst.comp (hb.comp (continuous_id.prodMk continuous_const))).sub
      (continuous_fst.comp (ha.comp (continuous_id.prodMk continuous_const)))).norm
  exact not_tendsto_atTop_of_tendsto_nhds ((hgc.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).congr' (eventually_nhdsWithin_of_forall
      fun x hx => by simp only [hd x hx]))
