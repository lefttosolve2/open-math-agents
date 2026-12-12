import OMAStatements.S_mo_7097
import Mathlib

open DihedralGroup Complex

abbrev OMA.E := EuclideanSpace ℂ (Fin 1)

lemma OMA.memU (z : ℂ) (h : ‖z‖ = 1) : z ∈ unitary ℂ := by
  rw [Unitary.mem_iff]; constructor <;> simp [Complex.conj_mul', Complex.mul_conj', h]

noncomputable def OMA.ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma OMA.hprim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

noncomputable def OMA.ωu : unitary ℂ := ⟨ω, memU ω (hprim.norm'_eq_one (by norm_num))⟩

lemma OMA.ωu3 : ωu ^ 3 = 1 := by
  apply Subtype.ext; simp [ωu, hprim.pow_eq_one]

lemma OMA.smul_apply' (u : unitary ℂ) (v : E) : (u • LinearIsometryEquiv.refl ℂ E) v = (u : ℂ) • v := rfl

noncomputable def OMA.psi : Multiplicative (ZMod 3) →* (E ≃ₗᵢ[ℂ] E) where
  toFun k := (ωu ^ (Multiplicative.toAdd k).val) • LinearIsometryEquiv.refl ℂ E
  map_one' := by ext v i; simp
  map_mul' a b := by
    ext v i
    have : ωu ^ (Multiplicative.toAdd (a*b)).val = ωu ^ (Multiplicative.toAdd a).val * ωu ^ (Multiplicative.toAdd b).val := by
      rw [← pow_add, toAdd_mul, ZMod.val_add]
      conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 3]
      rw [pow_add, pow_mul, ωu3, one_pow, mul_one]
    simp only [smul_apply', LinearIsometryEquiv.coe_mul, Function.comp, this]
    simp [mul_smul, mul_comm]

def OMA.f : Multiplicative (ZMod 3) →* DihedralGroup 3 where
  toFun k := r (Multiplicative.toAdd k)
  map_one' := rfl
  map_mul' _ _ := (r_mul_r _ _).symm

lemma OMA.hf : Function.Injective f := by
  intro a b h
  have h' : r (Multiplicative.toAdd a) = r (Multiplicative.toAdd b) := h
  injection h'

open OMA in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main) := by
  intro hmain
  let _ : TopologicalSpace (DihedralGroup 3) := ⊥
  have _ : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
  obtain ⟨π, -, U, hU⟩ := hmain (DihedralGroup 3) f.range 1
    (psi.comp (MonoidHom.ofInjective hf).symm.toMonoidHom)
  have key : ∀ x : Multiplicative (ZMod 3), ∀ v : E,
      π (f x) v = ((ωu ^ (Multiplicative.toAdd x).val : unitary ℂ) : ℂ) • v := by
    intro x v
    have h1 := hU (MonoidHom.ofInjective hf x) v
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.ofInjective_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1
    have h2 := congrArg U.symm h1
    rw [U.symm_apply_apply] at h2
    rw [h2]
    simp [psi]
  set e : E := EuclideanSpace.single 0 1
  have h2 := key (Multiplicative.ofAdd 2) e
  have hc : f (Multiplicative.ofAdd 2) = sr 0 * f (Multiplicative.ofAdd 1) * (sr 0)⁻¹ := by
    show r (2 : ZMod 3) = sr 0 * r 1 * (sr 0)⁻¹
    decide
  rw [hc, map_mul, map_mul, map_inv, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
    LinearIsometryEquiv.coe_inv] at h2
  simp only [Function.comp_apply, key, map_smul, LinearIsometryEquiv.apply_symm_apply] at h2
  have h3 := congrArg (fun w : E => w 0) h2
  simp [e] at h3
  have hω : (ωu : ℂ) = ω := rfl
  rw [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl, hω, pow_one] at h3
  have hne : ω ≠ 0 := hprim.ne_zero (by norm_num)
  have hω1 : ω = 1 := by
    have h4 : ω * (ω - 1) = 0 := by
      rw [mul_sub, ← sq, ← h3]; ring
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h hne
    · exact sub_eq_zero.mp h
  exact hprim.ne_one (by norm_num) hω1
