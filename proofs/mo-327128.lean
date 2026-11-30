import OMAStatements.S_mo_327128
import Mathlib

open Matrix OMA.S_mo_327128

private abbrev V2 := Fin 2 → ℂ

private def ω2 : V2 →ₗ[ℂ] V2 →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => x 0 * y 1 - x 1 * y 0
      map_add' := fun y z => by simp; ring
      map_smul' := fun c y => by simp; ring }
  map_add' x y := by ext z; simp; ring
  map_smul' c x := by ext z; simp; ring

private def L0 : Submodule ℂ V2 :=
  LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2))

private def filt : ℤ → Submodule ℂ V2 :=
  fun i => if i ≤ -1 then ⊤ else if i = 0 then L0 else ⊥

theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have hω_anti : ∀ x y : V2, ω2 x y = -(ω2 y x) := by
    intro x y; change x 0 * y 1 - x 1 * y 0 = -(y 0 * x 1 - y 1 * x 0); ring
  have hω_nondeg : ∀ x : V2, (∀ y : V2, ω2 x y = 0) → x = 0 := by
    intro x hx
    ext j
    fin_cases j
    · have h0 := hx ![0, 1]
      change x 0 * (1 : ℂ) - x 1 * 0 = 0 at h0
      simpa using h0
    · have h1 := hx ![1, 0]
      change x 0 * 0 - x 1 * (1 : ℂ) = 0 at h1
      simpa using h1
  have hbij := h V2 ω2 1 0 0 1 filt
    hω_anti
    hω_nondeg
    (fun g x y => rfl)
    (fun v l => ⟨MvPolynomial.C (l v), fun g => by simp⟩)
    (fun v l => by
      constructor
      · simpa using (hasDerivAt_const (0 : ℂ) (l v))
      · simpa using (hasDerivAt_const (0 : ℂ) (l v)))
    (by simp [filt])
    (by simp [filt])
    (by
      intro i hi1 hi2
      have hcases : i = -1 ∨ i = 0 := by omega
      rcases hcases with rfl | rfl <;> simp [filt])
    (by
      intro i hi1 hi2 v
      have hcases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp only [filt, neg_neg, show ¬((1 : ℤ) ≤ -1) by omega, show (1 : ℤ) ≠ 0 by omega,
          le_refl, ↓reduceIte, Submodule.mem_bot, Submodule.mem_top, true_implies]
        constructor
        · rintro rfl w
          change w 0 * 0 - w 1 * 0 = 0; ring
        · intro hw
          apply hω_nondeg v
          intro y
          rw [hω_anti, hw y, neg_zero]
      · simp only [filt, neg_zero, show ¬((0 : ℤ) ≤ -1) by omega, ↓reduceIte, L0,
          LinearMap.mem_ker, LinearMap.proj_apply]
        constructor
        · intro hv w hw
          change w 0 * v 1 - w 1 * v 0 = 0
          simp [hv, hw]
        · intro hw
          have h1 := hw ![1, 0] (by simp)
          change (1 : ℂ) * v 1 - 0 * v 0 = 0 at h1
          simpa using h1
      · simp only [filt, le_refl, ↓reduceIte, show ¬((1 : ℤ) ≤ -1) by omega,
          show (1 : ℤ) ≠ 0 by omega, Submodule.mem_top, Submodule.mem_bot, true_iff]
        rintro w rfl
        change 0 * v 1 - 0 * v 0 = 0; ring)
    (fun i _ _ v _ => by simp)
    (fun i _ _ v _ => by simp)
    (-1) (by omega) (by omega)
  have hsurj := hbij.2
  let v0 : V2 := ![0, 1]
  have hv0_mem : v0 ∈ filt (-1) := by simp [filt]
  obtain ⟨z, hz⟩ := hsurj (((filt (-1 + 1)).comap (filt (-1)).subtype).mkQ ⟨v0, hv0_mem⟩)
  have hz_mem : z.1 ∈ filt (-1 + 1) := by
    have hz2 := z.property.2
    simp only [show -(-1 : ℤ) - 1 = 0 by omega, show (-1 : ℤ) + 1 = 0 by omega] at hz2 ⊢
    simpa [LinearEquiv.refl_toLinearMap] using hz2
  have hz_zero : ((filt (-1 + 1)).comap (filt (-1)).subtype).mkQ ⟨z.1, z.property.1⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero ((filt (-1 + 1)).comap (filt (-1)).subtype)).mpr hz_mem
  have hv0_zero : ((filt (-1 + 1)).comap (filt (-1)).subtype).mkQ ⟨v0, hv0_mem⟩ = 0 :=
    hz.symm.trans hz_zero
  have hv0_in : v0 ∈ filt (-1 + 1) :=
    (Submodule.Quotient.mk_eq_zero ((filt (-1 + 1)).comap (filt (-1)).subtype)).mp hv0_zero
  simp only [show (-1 : ℤ) + 1 = 0 by omega, filt, show ¬((0 : ℤ) ≤ -1) by omega, ↓reduceIte,
    L0, LinearMap.mem_ker, LinearMap.proj_apply, v0, Matrix.cons_val_one] at hv0_in
  exact one_ne_zero hv0_in
