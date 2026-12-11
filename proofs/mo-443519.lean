-- Upstream: statements/mo-443519.lean (declaration OMA.S_mo_443519.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_443519
import Mathlib

open OMA.S_mo_443519

namespace SB443519

lemma idem (F : FieldCharNe2) (x : F.K) (h : x = F.add x x) : x = F.zero := by
  symm
  calc F.zero = F.add x (F.neg x) := (F.add_neg x).symm
    _ = F.add (F.add x x) (F.neg x) := congrArg (fun y => F.add y (F.neg x)) h
    _ = F.add x (F.add x (F.neg x)) := F.add_assoc _ _ _
    _ = F.add x F.zero := by rw [F.add_neg]
    _ = x := by rw [F.add_comm, F.zero_add]

lemma mz (F : FieldCharNe2) (a : F.K) : F.mul a F.zero = F.zero :=
  idem F _ (by rw [← F.left_distrib, F.zero_add])

def ag (F : FieldCharNe2) : AddCommGroup F.K :=
  letI : Zero F.K := ⟨F.zero⟩
  letI : Add F.K := ⟨F.add⟩
  letI : Neg F.K := ⟨F.neg⟩
  { add := F.add
    zero := F.zero
    neg := F.neg
    add_assoc := F.add_assoc
    zero_add := F.zero_add
    add_zero := fun a => by
      show F.add a F.zero = a
      rw [F.add_comm]; exact F.zero_add a
    neg_add_cancel := fun a => by
      show F.add (F.neg a) a = F.zero
      rw [F.add_comm]; exact F.add_neg a
    add_comm := F.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

def cr (F : FieldCharNe2) : CommRing F.K :=
  { ag F with
    mul := F.mul
    one := F.one
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := fun a => by
      show F.mul a F.one = a
      rw [F.mul_comm]; exact F.one_mul a
    left_distrib := F.left_distrib
    right_distrib := fun a b c => by
      show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
      rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
    zero_mul := fun a => by
      show F.mul F.zero a = F.zero
      rw [F.mul_comm]; exact mz F a
    mul_zero := mz F
    mul_comm := F.mul_comm }

lemma eqv (D : TangentDiffData) (u v : D.TX) (h : OrbitRel D u v) : D.dPhi u = D.dPhi v := by
  have e : u = D.addX (D.addX u (D.negX v)) v := by
    rw [D.addX_assoc, D.addX_comm (D.negX v) v, D.addX_neg, D.addX_comm, D.zero_addX]
  rw [e, D.dPhi_add, D.dPhi_orbit_zero _ h, D.zero_addW]

end SB443519

open SB443519 in
theorem OMA.solution : type_of% @OMA.S_mo_443519.main := by
  refine ⟨fun D => ?_, fun _ _ _ _ _ _ _ _ _ _ => by omega, fun F => ?_, fun F => ?_⟩
  · refine ⟨Quot.lift D.dPhi (eqv D), fun u => rfl, fun bar' h => ?_, fun hk x y hxy => ?_,
      fun hs w => ?_⟩
    · funext x
      induction x using Quot.ind with
      | mk u => exact h u
    · induction x using Quot.ind with
      | mk u =>
        induction y using Quot.ind with
        | mk v =>
          apply Quot.sound
          apply hk
          change D.dPhi u = D.dPhi v at hxy
          rw [D.dPhi_add, D.dPhi_neg, hxy, D.addW_neg]
    · obtain ⟨u, hu⟩ := hs w
      exact ⟨Quot.mk _ u, hu⟩
  · letI : CommRing F.K := cr F
    have ha : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
    have hm : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
    have hn : ∀ a : F.K, F.neg a = -a := fun _ => rfl
    have h0 : F.zero = 0 := rfl
    have h1 : F.one = 1 := rfl
    have hh : (1 + 1) * F.half = 1 := F.two_mul_half
    simp only [phiA2, coneEq, dPhiA2, dConeEq, ha, hm, hn, h0, h1]
    refine ⟨fun p => ?_, fun p => by ring, fun dp => ?_, fun dq => by ring, fun dp => by ring,
      fun dp₁ dp₂ h => ?_, fun dq h => ?_⟩
    · simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    · simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    · obtain ⟨a1, b1⟩ := dp₁
      obtain ⟨a2, b2⟩ := dp₂
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨e1, e2, -⟩ := h
      exact ⟨by linear_combination F.half * e1 - (a1 - a2) * hh, by linear_combination e2⟩
    · obtain ⟨x, y, z⟩ := dq
      refine ⟨(F.half * x, y), ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨by linear_combination x * hh, by ring, by linear_combination -h⟩
  · letI : CommRing F.K := cr F
    have ha : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
    have hm : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
    have hn : ∀ a : F.K, F.neg a = -a := fun _ => rfl
    have h0 : F.zero = 0 := rfl
    have h1 : F.one = 1 := rfl
    have hh : (1 + 1) * F.half = 1 := F.two_mul_half
    have h10 : (1 : F.K) ≠ 0 := F.one_ne_zero
    simp only [phiA1, dPhiA1, ha, hm, hn, h0, h1]
    refine ⟨fun u => by ring, fun du => by ring, fun h => ?_, fun d1 d2 e => ?_,
      fun w => ⟨F.half * w, by linear_combination w * hh⟩⟩
    · obtain ⟨du, hdu⟩ := h 1
      exact h10 (by rw [← hdu]; ring)
    · linear_combination F.half * e - (d1 - d2) * hh
