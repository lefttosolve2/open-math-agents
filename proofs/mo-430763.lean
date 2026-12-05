import OMAStatements.S_mo_430763

namespace MO430763Disproof

/-- Cancellative commutative monoid with a positive length grading and torsion in positive degrees. -/
def M : Type := {x : ℕ × ZMod 2 × ZMod 3 // x.1 = 0 → x.2 = (0, 0)}

instance : One M := ⟨⟨(0, (0, 0)), fun _ => rfl⟩⟩

instance : Mul M := ⟨fun a b =>
  ⟨(a.1.1 + b.1.1, (a.1.2.1 + b.1.2.1, a.1.2.2 + b.1.2.2)), by
    intro h
    have ha : a.1.1 = 0 := Nat.eq_zero_of_add_eq_zero_right h
    have hb : b.1.1 = 0 := Nat.eq_zero_of_add_eq_zero_left h
    have ha2 := a.2 ha
    have hb2 := b.2 hb
    simp [Prod.ext_iff] at ha2 hb2 ⊢
    exact ⟨by simp [ha2.1, hb2.1], by simp [ha2.2, hb2.2]⟩⟩⟩

instance : CommMonoid M where
  mul_assoc a b c := by
    apply Subtype.ext
    ext <;> dsimp [HMul.hMul, Mul.mul] <;> ring
  one_mul a := by
    apply Subtype.ext
    exact Prod.ext (zero_add a.1.1) (Prod.ext (zero_add a.1.2.1) (zero_add a.1.2.2))
  mul_one a := by
    apply Subtype.ext
    exact Prod.ext (add_zero a.1.1) (Prod.ext (add_zero a.1.2.1) (add_zero a.1.2.2))
  mul_comm a b := by
    apply Subtype.ext
    ext <;> dsimp [HMul.hMul, Mul.mul] <;> ring

instance : IsLeftCancelMul M where
  mul_left_cancel a b c h := by
    apply Subtype.ext
    have h1 : a.1.1 + b.1.1 = a.1.1 + c.1.1 := congrArg (fun z : M => z.1.1) h
    have h2 : a.1.2.1 + b.1.2.1 = a.1.2.1 + c.1.2.1 := congrArg (fun z : M => z.1.2.1) h
    have h3 : a.1.2.2 + b.1.2.2 = a.1.2.2 + c.1.2.2 := congrArg (fun z : M => z.1.2.2) h
    exact Prod.ext (add_left_cancel h1) (Prod.ext (add_left_cancel h2) (add_left_cancel h3))

instance : IsRightCancelMul M where
  mul_right_cancel a b c h := by
    dsimp only at h
    rw [mul_comm b a, mul_comm c a] at h
    exact mul_left_cancel h

instance : IsCancelMul M where

def len (a : M) : ℕ := a.1.1

def eM : M := ⟨(1, (0, 0)), by intro h; exact absurd h (by decide)⟩
def xM : M := ⟨(1, (1, 0)), by intro h; exact absurd h (by decide)⟩
def yM : M := ⟨(1, (0, 1)), by intro h; exact absurd h (by decide)⟩

lemma eM_sq_eq_xM_sq : eM * eM = xM * xM := by
  apply Subtype.ext
  decide

lemma eM_cube_eq_yM_cube : eM * eM * eM = yM * yM * yM := by
  apply Subtype.ext
  decide

noncomputable def se : MonoidAlgebra ℤ M := MonoidAlgebra.single eM 1
noncomputable def sx : MonoidAlgebra ℤ M := MonoidAlgebra.single xM 1
noncomputable def sy : MonoidAlgebra ℤ M := MonoidAlgebra.single yM 1

lemma se_sq_eq_sx_sq : se ^ 2 = sx ^ 2 := by
  simp only [pow_two, se, sx, MonoidAlgebra.single_mul_single, one_mul, eM_sq_eq_xM_sq]

lemma se_cube_eq_sy_cube : se ^ 3 = sy ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, se, sy, MonoidAlgebra.single_mul_single,
    eM_cube_eq_yM_cube]

noncomputable def pElem : MonoidAlgebra ℤ M := (se - sx) * (se - sy)
noncomputable def uElem : MonoidAlgebra ℤ M := se + sx - 2
noncomputable def vElem : MonoidAlgebra ℤ M := se ^ 2 + se * sy + sy ^ 2 - 3
noncomputable def wElem : MonoidAlgebra ℤ M := uElem - vElem

lemma wElem_mul_pElem : wElem * pElem = pElem := by
  have h2 : (uElem + 2) * (se - sx) = 0 := by
    have : (uElem + 2) * (se - sx) = se ^ 2 - sx ^ 2 := by
      unfold uElem
      ring
    rw [this, se_sq_eq_sx_sq, sub_self]
  have h3 : (vElem + 3) * (se - sy) = 0 := by
    have : (vElem + 3) * (se - sy) = se ^ 3 - sy ^ 3 := by
      unfold vElem
      ring
    rw [this, se_cube_eq_sy_cube, sub_self]
  have hp2 : (uElem + 2) * pElem = 0 := by
    unfold pElem
    rw [← mul_assoc, h2, zero_mul]
  have hp3 : (vElem + 3) * pElem = 0 := by
    unfold pElem
    calc (vElem + 3) * ((se - sx) * (se - sy))
        = (se - sx) * ((vElem + 3) * (se - sy)) := by ring
      _ = 0 := by rw [h3, mul_zero]
  have hsub : ((uElem + 2) - (vElem + 3)) * pElem = 0 := by
    rw [sub_mul, hp2, hp3, sub_self]
  have hrew : ((uElem + 2) - (vElem + 3)) * pElem = wElem * pElem - pElem := by
    unfold wElem
    ring
  rw [hrew] at hsub
  exact sub_eq_zero.mp hsub

lemma wElem_mem_augIdeal : wElem ∈ OMA.S_mo_430763.augIdeal M := by
  change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) wElem = 0
  unfold wElem uElem vElem se sx sy
  simp [map_sub, map_add, map_mul, map_pow, map_ofNat, MonoidAlgebra.lift_single]

lemma pElem_mem_idealPow : ∀ n : ℕ, pElem ∈ OMA.S_mo_430763.idealPow (OMA.S_mo_430763.augIdeal M) n
  | 0 => AddSubgroup.mem_top _
  | n + 1 =>
    AddSubgroup.subset_closure ⟨wElem, wElem_mem_augIdeal, pElem, pElem_mem_idealPow n,
      wElem_mul_pElem.symm⟩

def chi : M →* ZMod 7 where
  toFun a := (-1 : ZMod 7) ^ a.1.2.1.val * (2 : ZMod 7) ^ a.1.2.2.val
  map_one' := by decide
  map_mul' a b := by
    have hmul : ∀ (u1 v1 : ZMod 2) (u2 v2 : ZMod 3),
        (-1 : ZMod 7) ^ (u1 + v1).val * (2 : ZMod 7) ^ (u2 + v2).val =
        ((-1 : ZMod 7) ^ u1.val * (2 : ZMod 7) ^ u2.val) *
        ((-1 : ZMod 7) ^ v1.val * (2 : ZMod 7) ^ v2.val) := by decide
    exact hmul a.1.2.1 b.1.2.1 a.1.2.2 b.1.2.2

lemma pElem_ne_zero : pElem ≠ 0 := by
  intro h
  have h0 : MonoidAlgebra.lift ℤ (ZMod 7) M chi pElem = 0 := by
    rw [h, map_zero]
  have hval : MonoidAlgebra.lift ℤ (ZMod 7) M chi pElem = (5 : ZMod 7) := by
    unfold pElem se sx sy
    simp only [map_mul, map_sub, MonoidAlgebra.lift_single, one_smul]
    decide
  rw [hval] at h0
  exact absurd h0 (by decide)

end MO430763Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro hmain
  have h0 : MO430763Disproof.pElem = 0 :=
    hmain MO430763Disproof.M MO430763Disproof.len
      rfl
      (fun _ _ => rfl)
      (fun x hx => Subtype.ext (Prod.ext hx (x.2 hx)))
      MO430763Disproof.pElem
      (fun n _ => MO430763Disproof.pElem_mem_idealPow n)
  exact MO430763Disproof.pElem_ne_zero h0
