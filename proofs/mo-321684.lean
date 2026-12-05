import OMAStatements.S_mo_321684
import Mathlib

/-!
The statement is false. Take the shear T x v = (v.1 + v.2 / x, v.2). If continuous families a, b
existed on all of the plane, then the continuous function x ↦ (b x 1).1 - (a x 1).1 would equal 1 / x
for x ≠ 0, which is unbounded near 0: along x = 1 / (n + 1) its norm is n + 1.
-/

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro h
  let T : OMA.S_mo_321684.U → (OMA.S_mo_321684.V ≃ₗ[ℂ] OMA.S_mo_321684.V) := fun x =>
    { toFun := fun v => (v.1 + v.2 / x.val, v.2)
      invFun := fun v => (v.1 - v.2 / x.val, v.2)
      map_add' := fun v w => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.snd_add])
      map_smul' := fun c v => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply])
      left_inv := fun v => Prod.ext (show v.1 + v.2 / x.val - v.2 / x.val = v.1 by ring) rfl
      right_inv := fun v => Prod.ext (show v.1 - v.2 / x.val + v.2 / x.val = v.1 by ring) rfl }
  have hcT : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V => T p.1 p.2) := by
    show Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V =>
      ((p.2.1 + p.2.2 / p.1.val, p.2.2) : ℂ × ℂ))
    exact (continuous_snd.fst.add (continuous_snd.snd.div₀ continuous_fst.subtype_val
      fun p => p.1.property)).prodMk continuous_snd.snd
  have hcTs : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V => (T p.1).symm p.2) := by
    show Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V =>
      ((p.2.1 - p.2.2 / p.1.val, p.2.2) : ℂ × ℂ))
    exact (continuous_snd.fst.sub (continuous_snd.snd.div₀ continuous_fst.subtype_val
      fun p => p.1.property)).prodMk continuous_snd.snd
  have h3 : ∀ x z, T x (z, 0) = (z, 0) := fun x z =>
    Prod.ext (show z + 0 / x.val = z by simp) rfl
  have h4 : ∀ x v, (T x v).2 = v.2 := fun _ _ => rfl
  obtain ⟨a, b, ha, hb, hab, hT'⟩ := h T hcT hcTs h3 h4
  have hα : Continuous fun x : ℂ => (a x 1).1 :=
    (ha.comp (continuous_id.prodMk continuous_const)).fst
  have hβ : Continuous fun x : ℂ => (b x 1).1 :=
    (hb.comp (continuous_id.prodMk continuous_const)).fst
  have hg : Continuous fun x : ℂ => (b x 1).1 - (a x 1).1 := hβ.sub hα
  have hgx : ∀ x : ℂ, x ≠ 0 → (b x 1).1 - (a x 1).1 = 1 / x := by
    intro x hx
    have e : (a x 1).1 + (a x 1).2 / x = (b x 1).1 := congrArg Prod.fst (hT' ⟨x, hx⟩ 1)
    rw [(hab x 1).1] at e
    rw [← e]
    ring
  have hxs : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := ((hg.tendsto 0).comp hxs).norm
  have hval : ∀ n : ℕ, ‖(fun x : ℂ => (b x 1).1 - (a x 1).1) ((fun n : ℕ => 1 / ((n : ℂ) + 1)) n)‖
      = ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn : (1 / ((n : ℂ) + 1)) ≠ 0 := one_div_ne_zero (Nat.cast_add_one_ne_zero n)
    show ‖(b (1 / ((n : ℂ) + 1)) 1).1 - (a (1 / ((n : ℂ) + 1)) 1).1‖ = ((n + 1 : ℕ) : ℝ)
    rw [hgx _ hn, one_div_one_div, ← Nat.cast_succ, Complex.norm_natCast]
  have hlim' : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop (𝓝 _) :=
    hlim.congr fun n => hval n
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) _ hlim'
