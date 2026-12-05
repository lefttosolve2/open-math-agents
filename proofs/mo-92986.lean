import OMAStatements.S_mo_92986
import Mathlib

namespace OMA.S_mo_92986

theorem pdvd (p : ℕ) : p ∣ p ^ 2 := by rw [pow_two]; exact dvd_mul_right p p

theorem incl_int (p : ℕ) (k : ℤ) :
    inclusion p ((k : ℤ) : ZMod p) = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
  unfold inclusion
  rw [ZMod.lift_coe]
  simp

theorem proj_apply (p : ℕ) (i : ZMod p) (x : ZMod (p ^ 2)) :
    projection p i x = i * ZMod.castHom (pdvd p) (ZMod p) x := rfl

theorem pmul_zero_iff (p : ℕ) [Fact p.Prime] (m : ℤ) :
    ((p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) = 0) ↔ ((m : ZMod p) = 0) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) = (((p : ℤ) * m : ℤ) : ZMod (p ^ 2)) := by
    push_cast; rfl
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_two]
  exact mul_dvd_mul_iff_left hp

theorem incl_inj (p : ℕ) [Fact p.Prime] : Function.Injective (inclusion p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [incl_int, pmul_zero_iff] at hx
  exact hx

theorem ker_fact (p : ℕ) [Fact p.Prime] {D : Type} [AddCommGroup D] (g : ZMod (p ^ 2) →+ D)
    (hg : g.comp (inclusion p) = 0) (y : ZMod (p ^ 2))
    (hy : ZMod.castHom (pdvd p) (ZMod p) y = 0) : g y = 0 := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
  obtain ⟨k, rfl⟩ := hy
  have h := DFunLike.congr_fun hg ((k : ℤ) : ZMod p)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h
  rw [incl_int] at h
  push_cast
  exact h

theorem ker_fact' (p : ℕ) [Fact p.Prime] {D : Type} [AddCommGroup D] (g : ZMod (p ^ 2) →+ D)
    (hg : g.comp (inclusion p) = 0) (y y' : ZMod (p ^ 2))
    (hy : ZMod.castHom (pdvd p) (ZMod p) y = ZMod.castHom (pdvd p) (ZMod p) y') : g y = g y' := by
  have h := ker_fact p g hg (y - y') (by rw [map_sub, hy, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

theorem cok (p : ℕ) [Fact p.Prime] (i : (ZMod p)ˣ) :
    IsCokernel (inclusion p) (projection p i) := by
  refine ⟨?_, ?_⟩
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [AddMonoidHom.comp_apply, incl_int, proj_apply]
    simp
  · intro D _ g hg
    have K' := ker_fact' p g hg
    have hσ : ∀ z : ZMod p,
        ZMod.castHom (pdvd p) (ZMod p) ((z.val : ℕ) : ZMod (p ^ 2)) = z := by
      intro z
      rw [map_natCast, ZMod.natCast_zmod_val]
    refine ⟨AddMonoidHom.mk'
      (fun z => g ((((↑i⁻¹ : ZMod p) * z).val : ℕ) : ZMod (p ^ 2))) ?_, ?_, ?_⟩
    · intro a b
      rw [← map_add]
      apply K'
      rw [map_add, hσ, hσ, hσ, mul_add]
    · apply AddMonoidHom.ext
      intro x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, proj_apply]
      apply K'
      rw [hσ, Units.inv_mul_cancel_left]
    · intro u' hu'
      apply AddMonoidHom.ext
      intro z
      obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pdvd p) ((↑i⁻¹ : ZMod p) * z)
      have h1 : projection p i x = z := by
        rw [proj_apply, hx, Units.mul_inv_cancel_left]
      have h2 := DFunLike.congr_fun hu' x
      simp only [AddMonoidHom.comp_apply] at h2
      rw [h1] at h2
      rw [h2]
      simp only [AddMonoidHom.mk'_apply]
      apply K'
      rw [hσ, hx]

theorem part3 (p : ℕ) [Fact p.Prime] (i j : (ZMod p)ˣ) :
    ∃ e : ZMod p ≃+ ZMod p, e.toAddMonoidHom.comp (projection p i) = projection p j := by
  refine ⟨{ toFun := fun z => (↑(j * i⁻¹) : ZMod p) * z
            invFun := fun z => (↑(i * j⁻¹) : ZMod p) * z
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }, ?_⟩
  · intro z
    show (↑(i * j⁻¹) : ZMod p) * ((↑(j * i⁻¹) : ZMod p) * z) = z
    rw [← mul_assoc, ← Units.val_mul]
    have : i * j⁻¹ * (j * i⁻¹) = 1 := by
      rw [mul_assoc, inv_mul_cancel_left, mul_inv_cancel]
    rw [this, Units.val_one, one_mul]
  · intro z
    show (↑(j * i⁻¹) : ZMod p) * ((↑(i * j⁻¹) : ZMod p) * z) = z
    rw [← mul_assoc, ← Units.val_mul]
    have : j * i⁻¹ * (i * j⁻¹) = 1 := by
      rw [mul_assoc, inv_mul_cancel_left, mul_inv_cancel]
    rw [this, Units.val_one, one_mul]
  · intro a b
    exact mul_add _ a b
  · apply AddMonoidHom.ext
    intro x
    show (↑(j * i⁻¹) : ZMod p) * projection p i x = projection p j x
    rw [proj_apply, proj_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel_right]

theorem part4 (p : ℕ) [Fact p.Prime] (i j : (ZMod p)ˣ) :
    (∃ e : ZMod (p ^ 2) ≃+ ZMod (p ^ 2),
          e.toAddMonoidHom.comp (inclusion p) = inclusion p ∧
          (projection p j).comp e.toAddMonoidHom = projection p i) ↔ i = j := by
  constructor
  · rintro ⟨e, hA, hB⟩
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e 1)
    have h1 : inclusion p (1 : ZMod p) = (p : ZMod (p ^ 2)) := by
      have h := incl_int p 1
      simpa using h
    have hA1 := DFunLike.congr_fun hA (1 : ZMod p)
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hA1
    rw [h1] at hA1
    have h2 : e (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * e 1 := by
      have h : (p : ZMod (p ^ 2)) = p • (1 : ZMod (p ^ 2)) := by simp
      conv_lhs => rw [h]
      rw [map_nsmul, nsmul_eq_mul]
    rw [h2, ← hm] at hA1
    have h3 : (p : ZMod (p ^ 2)) * ((m - 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      rw [mul_sub, hA1, mul_one, sub_self]
    rw [pmul_zero_iff] at h3
    have h4 : ZMod.castHom (pdvd p) (ZMod p) (e 1) = 1 := by
      rw [← hm, map_intCast]
      push_cast at h3
      exact sub_eq_zero.mp h3
    have hB1 := DFunLike.congr_fun hB (1 : ZMod (p ^ 2))
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, proj_apply] at hB1
    rw [h4, map_one, mul_one, mul_one] at hB1
    exact Units.ext hB1.symm
  · rintro rfl
    exact ⟨AddEquiv.refl _, AddMonoidHom.ext fun _ => rfl, AddMonoidHom.ext fun _ => rfl⟩

end OMA.S_mo_92986

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  haveI := hp
  exact ⟨OMA.S_mo_92986.incl_inj p, OMA.S_mo_92986.cok p,
    fun i j => ⟨OMA.S_mo_92986.part3 p i j, OMA.S_mo_92986.part4 p i j⟩⟩
