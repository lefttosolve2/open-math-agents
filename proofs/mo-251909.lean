import OMAStatements.S_mo_251909
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_251909

namespace OMA.P_mo_251909

abbrev asRing (R : CRing) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun x => (R.add_comm _ _).trans (R.add_neg x))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem cext {R : CRing} (a b : Chern4 R)
    (h₁ : a.c1 = b.c1) (h₂ : a.c2 = b.c2)
    (h₃ : a.c3 = b.c3) (h₄ : a.c4 = b.c4) : a = b := by
  cases a
  cases b
  simp_all

theorem laws (R : CRing) :
      (∀ a : Chern4 R, chernMul (chernOne R) a = a) ∧
      (∀ a b : Chern4 R, chernMul a b = chernMul b a) ∧
      (∀ a b c : Chern4 R, chernMul (chernMul a b) c = chernMul a (chernMul b c)) ∧
      (∀ a : Chern4 R, chernMul a (chernInv a) = chernOne R) ∧
      (∀ a : Chern4 R, chernDual (chernDual a) = a) ∧
      (∀ a b : Chern4 R, chernDual (chernMul a b) = chernMul (chernDual a) (chernDual b)) ∧
      (∀ a : Chern4 R, chernDual (chernInv a) = chernInv (chernDual a)) ∧
      chernDual (chernOne R) = chernOne R := by
  letI := asRing R
  have ha : ∀ x y : R.Carrier, R.add x y = x + y := fun _ _ => rfl
  have hm : ∀ x y : R.Carrier, R.mul x y = x * y := fun _ _ => rfl
  have hn : ∀ x : R.Carrier, R.neg x = -x := fun _ => rfl
  have hz : R.zero = (0 : R.Carrier) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    apply cext <;>
      simp only [chernMul, chernOne, chernInv, chernDual, ha, hm, hn, hz] <;> ring

theorem chow_ext (x y : ChowP2P2)
    (h : x.a00 = y.a00 ∧ x.a10 = y.a10 ∧ x.a01 = y.a01 ∧
      x.a20 = y.a20 ∧ x.a11 = y.a11 ∧ x.a02 = y.a02 ∧
      x.a21 = y.a21 ∧ x.a12 = y.a12 ∧ x.a22 = y.a22) : x = y := by
  cases x
  cases y
  simpa only [ChowP2P2.mk.injEq] using h

def chowRing : CRing where
  Carrier := ChowP2P2
  zero := chowZero
  one := chowOne
  add := chowAdd
  neg := chowNeg
  mul := chowMul
  add_assoc := by
    intros
    apply chow_ext
    simp only [chowAdd]
    and_intros <;> ring
  add_comm := by
    intros
    apply chow_ext
    simp only [chowAdd]
    and_intros <;> ring
  zero_add := by
    intros
    apply chow_ext
    simp only [chowZero, chowAdd]
    and_intros <;> ring
  add_neg := by
    intros
    apply chow_ext
    simp only [chowAdd, chowNeg, chowZero]
    and_intros <;> ring
  mul_assoc := by
    intros
    apply chow_ext
    simp only [chowMul]
    and_intros <;> ring
  mul_comm := by
    intros
    apply chow_ext
    simp only [chowMul]
    and_intros <;> ring
  one_mul := by
    intros
    apply chow_ext
    simp only [chowOne, chowMul]
    and_intros <;> ring
  left_distrib := by
    intros
    apply chow_ext
    simp only [chowMul, chowAdd]
    and_intros <;> ring

end OMA.P_mo_251909

open OMA.P_mo_251909

theorem OMA.solution : type_of% @OMA.S_mo_251909.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    obtain ⟨unit, comm, assoc, inv, dd, dm, di, d1⟩ := laws R
    have altD (res : List (Chern4 R)) :
        chernAltProd (res.map chernDual) = chernDual (chernAltProd res) := by
      induction res with
      | nil => exact d1.symm
      | cons a l ih =>
        simp only [List.map_cons, chernAltProd, ih, dm, di]
    have solve (c e q : Chern4 R) (h : chernMul c (chernInv e) = q) :
        c = chernMul q e := calc
      c = chernMul c (chernOne R) := by rw [comm, unit]
      _ = chernMul c (chernMul (chernInv e) e) := by rw [comm (chernInv e) e, inv]
      _ = chernMul (chernMul c (chernInv e)) e := (assoc _ _ _).symm
      _ = chernMul q e := by rw [h]
    refine ⟨unit, comm, assoc, inv, dd, dm, altD, ?_, ?_⟩
    · intro res exts c h
      rw [altD] at h
      exact solve _ _ _ h
    · intro res c h
      rw [altD] at h
      rw [solve _ _ _ h, chernAltProd, comm, unit]
  · intro E hA hD
    constructor
    · intro x y h
      obtain ⟨a, ha⟩ := E.exact_B _ (E.g_sub_zero x y h)
      rw [hA a, E.f_zero] at ha
      exact E.subB_eq_zero x y ha.symm
    · intro c
      exact E.exact_C c (hD _)
  · intro R a b h
    obtain ⟨unit, comm, assoc, inv, _, _, _, _⟩ := laws R
    rw [unit] at h
    calc
      b = chernMul b (chernOne R) := by rw [comm, unit]
      _ = chernMul b (chernMul (chernInv b) (chernInv (chernInv b))) := by rw [inv]
      _ = chernMul (chernMul b (chernInv b)) (chernInv (chernInv b)) := (assoc _ _ _).symm
      _ = chernInv (chernDual a) := by rw [inv, unit, h]
  · refine ⟨chowRing, id, id, fun _ => rfl, fun _ => rfl, rfl, rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro h
      have hh := congrArg (fun x : Chern4 chowRing => x.c2.a20) h
      change (0 : Int) = 1 at hh
      omega
