-- Upstream: statements/mo-251909.lean (declaration OMA.S_mo_251909.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_251909
import Mathlib

open OMA.S_mo_251909

namespace SB251909

section Alg
variable (R : CRing)

lemma add_zero' (a : R.Carrier) : R.add a R.zero = a := by rw [R.add_comm]; exact R.zero_add a
lemma neg_add' (a : R.Carrier) : R.add (R.neg a) a = R.zero := by rw [R.add_comm]; exact R.add_neg a
lemma mul_one' (a : R.Carrier) : R.mul a R.one = a := by rw [R.mul_comm]; exact R.one_mul a
lemma right_distrib' (a b c : R.Carrier) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
lemma zero_mul' (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
    rw [← right_distrib', R.zero_add]
  calc R.mul R.zero a = R.add (R.mul R.zero a) R.zero := (add_zero' R _).symm
    _ = R.add (R.mul R.zero a) (R.add (R.mul R.zero a) (R.neg (R.mul R.zero a))) := by rw [R.add_neg]
    _ = R.add (R.add (R.mul R.zero a) (R.mul R.zero a)) (R.neg (R.mul R.zero a)) := (R.add_assoc _ _ _).symm
    _ = R.zero := by rw [h, R.add_neg]
lemma mul_zero' (a : R.Carrier) : R.mul a R.zero = R.zero := by rw [R.mul_comm]; exact zero_mul' R a

instance toCR : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  nsmul := fun n x => Nat.rec (motive := fun _ => R.Carrier) R.zero (fun _ acc => R.add acc x) n
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z x => match z with
    | Int.ofNat n => Nat.rec (motive := fun _ => R.Carrier) R.zero (fun _ acc => R.add acc x) n
    | Int.negSucc n => R.neg (Nat.rec (motive := fun _ => R.Carrier) R.zero (fun _ acc => R.add acc x) (n + 1))
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := neg_add' R
  add_comm := R.add_comm
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := mul_one' R
  left_distrib := R.left_distrib
  right_distrib := right_distrib' R
  zero_mul := zero_mul' R
  mul_zero := mul_zero' R
  mul_comm := R.mul_comm

lemma eA (x y : R.Carrier) : R.add x y = x + y := rfl
lemma eM (x y : R.Carrier) : R.mul x y = x * y := rfl
lemma eN (x : R.Carrier) : R.neg x = -x := rfl
lemma eZ : R.zero = 0 := rfl
lemma eO : R.one = 1 := rfl

variable {R}

lemma cext {a b : Chern4 R} (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

lemma c_one_mul (a : Chern4 R) : chernMul (chernOne R) a = a := by
  apply cext <;> simp only [chernMul, chernOne, eA, eM, eN, eZ, eO] <;> ring
lemma c_mul_comm (a b : Chern4 R) : chernMul a b = chernMul b a := by
  apply cext <;> simp only [chernMul, eA, eM, eN, eZ, eO] <;> ring
lemma c_mul_assoc (a b c : Chern4 R) :
    chernMul (chernMul a b) c = chernMul a (chernMul b c) := by
  apply cext <;> simp only [chernMul, eA, eM, eN, eZ, eO] <;> ring
lemma c_mul_inv (a : Chern4 R) : chernMul a (chernInv a) = chernOne R := by
  apply cext <;> simp only [chernMul, chernInv, chernOne, eA, eM, eN, eZ, eO] <;> ring
lemma c_dual_dual (a : Chern4 R) : chernDual (chernDual a) = a := by
  apply cext <;> simp only [chernDual, eA, eM, eN, eZ, eO] <;> ring
lemma c_dual_mul (a b : Chern4 R) :
    chernDual (chernMul a b) = chernMul (chernDual a) (chernDual b) := by
  apply cext <;> simp only [chernDual, chernMul, eA, eM, eN, eZ, eO] <;> ring
lemma c_dual_inv (a : Chern4 R) : chernDual (chernInv a) = chernInv (chernDual a) := by
  apply cext <;> simp only [chernDual, chernInv, eA, eM, eN, eZ, eO] <;> ring
lemma c_dual_one : chernDual (chernOne R) = chernOne R := by
  apply cext <;> simp only [chernDual, chernOne, eA, eM, eN, eZ, eO] <;> ring

lemma c_mul_one (a : Chern4 R) : chernMul a (chernOne R) = a := by
  rw [c_mul_comm, c_one_mul]
lemma c_inv_mul (a : Chern4 R) : chernMul (chernInv a) a = chernOne R := by
  rw [c_mul_comm, c_mul_inv]
lemma c_inv_inv (a : Chern4 R) : chernInv (chernInv a) = a := by
  calc chernInv (chernInv a) = chernMul (chernInv (chernInv a)) (chernMul (chernInv a) a) := by
        rw [c_inv_mul, c_mul_one]
    _ = chernMul (chernMul (chernInv (chernInv a)) (chernInv a)) a := (c_mul_assoc _ _ _).symm
    _ = a := by rw [c_inv_mul, c_one_mul]

lemma c_alt_dual (res : List (Chern4 R)) :
    chernAltProd (res.map chernDual) = chernDual (chernAltProd res) := by
  induction res with
  | nil => exact c_dual_one.symm
  | cons x xs ih =>
    simp only [List.map_cons, chernAltProd]
    rw [ih, ← c_dual_inv, ← c_dual_mul]

lemma c_unique (res exts : List (Chern4 R)) (c : Chern4 R)
    (h : chernMul c (chernInv (chernAltProd exts)) = chernAltProd (res.map chernDual)) :
    c = chernMul (chernDual (chernAltProd res)) (chernAltProd exts) := by
  rw [c_alt_dual] at h
  calc c = chernMul c (chernMul (chernInv (chernAltProd exts)) (chernAltProd exts)) := by
        rw [c_inv_mul, c_mul_one]
    _ = chernMul (chernMul c (chernInv (chernAltProd exts))) (chernAltProd exts) :=
        (c_mul_assoc _ _ _).symm
    _ = _ := by rw [h]

end Alg

lemma chow_ext {x y : ChowP2P2} (h0 : x.a00 = y.a00) (h1 : x.a10 = y.a10) (h2 : x.a01 = y.a01)
    (h3 : x.a20 = y.a20) (h4 : x.a11 = y.a11) (h5 : x.a02 = y.a02) (h6 : x.a21 = y.a21)
    (h7 : x.a12 = y.a12) (h8 : x.a22 = y.a22) : x = y := by
  cases x; cases y; simp only at *; subst_vars; rfl

def chowCR : CRing where
  Carrier := ChowP2P2
  zero := chowZero
  one := chowOne
  add := chowAdd
  neg := chowNeg
  mul := chowMul
  add_assoc := by intro a b c; apply chow_ext <;> simp only [chowAdd] <;> ring
  add_comm := by intro a b; apply chow_ext <;> simp only [chowAdd] <;> ring
  zero_add := by intro a; apply chow_ext <;> simp only [chowAdd, chowZero] <;> ring
  add_neg := by intro a; apply chow_ext <;> simp only [chowAdd, chowNeg, chowZero] <;> ring
  mul_assoc := by intro a b c; apply chow_ext <;> simp only [chowMul] <;> ring
  mul_comm := by intro a b; apply chow_ext <;> simp only [chowMul] <;> ring
  one_mul := by intro a; apply chow_ext <;> simp only [chowMul, chowOne] <;> ring
  left_distrib := by intro a b c; apply chow_ext <;> simp only [chowMul, chowAdd] <;> ring

end SB251909

open SB251909 in
theorem OMA.solution : type_of% @OMA.S_mo_251909.main := by
  refine ⟨fun R => ⟨c_one_mul, c_mul_comm, c_mul_assoc, c_mul_inv, c_dual_dual, c_dual_mul,
    c_alt_dual, c_unique, fun res c h => ?_⟩, fun E hA hD => ⟨fun b1 b2 h => ?_, fun c => E.exact_C c (hD _)⟩,
    fun R cIZ cExt1 h => ?_, ⟨chowCR, id, id, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, ?_⟩⟩
  · have := c_unique res [] c h
    rw [this]; exact c_mul_one _
  · apply E.subB_eq_zero
    obtain ⟨a, ha⟩ := E.exact_B _ (E.g_sub_zero _ _ h)
    rw [← ha, hA a, E.f_zero]
  · rw [c_one_mul] at h
    rw [← h, c_inv_inv]
  · intro u cE1 cE2 cID cExt1
    refine ⟨?_, ?_, ?_⟩
    · apply cext <;> apply chow_ext <;> rfl
    · apply cext <;> apply chow_ext <;> rfl
    · intro h
      have h' := congrArg (fun c => c.c2.a20) h
      exact absurd (show (0 : Int) = 1 from h') (by decide)
