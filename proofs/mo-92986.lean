import OMAStatements.S_mo_92986
import Mathlib

namespace OMA.X_mo_92986
open OMA.S_mo_92986


theorem incl_apply (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    inclusion p x = ((p * x.val : ℕ) : ZMod (p ^ 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
  rw [inclusion, ZMod.lift_coe]
  simp [nsmul_eq_mul]

theorem proj_cast (p : ℕ) [Fact p.Prime] (i : ZMod p) (x : ZMod (p ^ 2)) :
    projection p i x = i * (ZMod.cast x : ZMod p) := rfl

theorem proj_nat (p : ℕ) [Fact p.Prime] (i : ZMod p) (n : ℕ) :
    projection p i (n : ZMod (p ^ 2)) = i * (n : ZMod p) := by
  rw [proj_cast, ZMod.cast_natCast (by rw [pow_two]; exact dvd_mul_right p p)]

theorem proj_apply (p : ℕ) [Fact p.Prime] (i : ZMod p) (x : ZMod (p ^ 2)) :
    projection p i x = i * ((x.val : ℕ) : ZMod p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [proj_nat]

theorem incl_inj (p : ℕ) [hp : Fact p.Prime] : Function.Injective (inclusion p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [incl_apply, ZMod.natCast_eq_zero_iff] at hx
  have hp0 : 0 < p := hp.out.pos
  rw [pow_two] at hx
  have h1 : p ∣ x.val := Nat.dvd_of_mul_dvd_mul_left hp0 hx
  have h2 : x.val < p := ZMod.val_lt x
  have : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 h2
  exact (ZMod.val_eq_zero x).1 this

theorem comp_zero (p : ℕ) [Fact p.Prime] (i : ZMod p) : (projection p i).comp (inclusion p) = 0 := by
  ext x
  simp only [AddMonoidHom.comp_apply, incl_apply, proj_nat, AddMonoidHom.zero_apply]
  push_cast; simp

theorem coker (p : ℕ) [hp : Fact p.Prime] (i : (ZMod p)ˣ) : IsCokernel (inclusion p) (projection p i) := by
  refine ⟨comp_zero p i, fun D _ g hg => ?_⟩
  have hgp : g (p : ZMod (p ^ 2)) = 0 := by
    have := congrArg (fun h => h 1) hg
    simp only [AddMonoidHom.comp_apply, incl_apply, AddMonoidHom.zero_apply] at this
    rw [ZMod.val_one, mul_one] at this
    exact this
  let L : ZMod p →+ D := ZMod.lift p ⟨g.comp (Int.castAddHom (ZMod (p ^ 2))), by
    show g ((p : ℤ) : ZMod (p ^ 2)) = 0
    rw [Int.cast_natCast]; exact hgp⟩
  have hL : ∀ n : ℕ, L (n : ZMod p) = g (n : ZMod (p ^ 2)) := by
    intro n
    rw [← Int.cast_natCast, ZMod.lift_coe]
    simp
  let u : ZMod p →+ D := L.comp (AddMonoidHom.mulLeft ((i⁻¹ : (ZMod p)ˣ) : ZMod p))
  have hu : u.comp (projection p i) = g := by
    refine AddMonoidHom.ext fun x => ?_
    rw [← ZMod.natCast_zmod_val x]
    simp only [u, AddMonoidHom.comp_apply, proj_nat, AddMonoidHom.coe_mulLeft, ← mul_assoc,
      Units.inv_mul, one_mul, hL]
  refine ⟨u, hu, fun u' hu' => ?_⟩
  refine AddMonoidHom.ext fun y => ?_
  have hy : projection p i ((((i⁻¹ : (ZMod p)ˣ) : ZMod p) * y).val : ZMod (p ^ 2)) = y := by
    rw [proj_nat, ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul]
  rw [← hy, ← AddMonoidHom.comp_apply, hu', ← hu, AddMonoidHom.comp_apply]

def mulEquiv (p : ℕ) (c : (ZMod p)ˣ) : ZMod p ≃+ ZMod p where
  toFun x := (c : ZMod p) * x
  invFun x := ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _

theorem part3 (p : ℕ) [hp : Fact p.Prime] (i j : (ZMod p)ˣ) :
    (∃ e : ZMod p ≃+ ZMod p, e.toAddMonoidHom.comp (projection p i) = projection p j) ∧
    ((∃ e : ZMod (p ^ 2) ≃+ ZMod (p ^ 2),
        e.toAddMonoidHom.comp (inclusion p) = inclusion p ∧
        (projection p j).comp e.toAddMonoidHom = projection p i) ↔ i = j) := by
  refine ⟨⟨mulEquiv p (j * i⁻¹), ?_⟩, ⟨?_, ?_⟩⟩
  · ext1 x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, proj_apply, mulEquiv,
      AddEquiv.coe_mk, Equiv.coe_fn_mk, Units.val_mul, ← mul_assoc]
    rw [mul_assoc (j : ZMod p), Units.inv_mul, mul_one]
  · rintro ⟨e, he1, he2⟩
    have hp1 : 1 < p := hp.out.one_lt
    have : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
    have keyn : ∀ n : ℕ, e (n : ZMod (p ^ 2)) = n * e 1 := fun n => by
      conv_lhs => rw [← nsmul_one, map_nsmul]
      rw [nsmul_eq_mul]
    have key : ∀ x : ZMod (p ^ 2), e x = x * e 1 := by
      intro x
      have := keyn x.val
      rwa [ZMod.natCast_zmod_val] at this
    set a := e 1 with ha
    have h1 := congrArg (fun h => h 1) he1
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, incl_apply, ZMod.val_one,
      mul_one, key] at h1
    have h2 := congrArg (fun h => h 1) he2
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, key, one_mul] at h2
    rw [proj_apply, proj_apply] at h2
    -- h1 : (p : ZMod (p^2)) * a = p
    have ha1 : ((a.val : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_zmod_val a] at h1
      have h3 : (((p * (a.val : ℤ) - p : ℤ)) : ZMod (p ^ 2)) = 0 := by
        push_cast; rw [h1]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      push_cast at h3
      have h4 : (p : ℤ) ∣ (a.val : ℤ) - 1 := by
        have : (p : ℤ) * p ∣ p * ((a.val : ℤ) - 1) := by
          rw [← pow_two]; convert h3 using 1; ring
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).1 this
      have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h4
      push_cast at h5
      linear_combination h5
    rw [ha1, ZMod.val_one, Nat.cast_one, mul_one, mul_one] at h2
    exact Units.ext h2.symm
  · rintro rfl
    exact ⟨AddEquiv.refl _, by ext; rfl, by ext; rfl⟩

end OMA.X_mo_92986

open OMA.S_mo_92986 OMA.X_mo_92986 in
theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  exact ⟨incl_inj p, coker p, part3 p⟩
