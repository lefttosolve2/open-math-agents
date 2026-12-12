import OMAStatements.S_mo_387194
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.FinCases

/- Both normalization identities come from multiplying by the constant dual inverse.
   The crux is the following statement.
   ∀ (R : Type) (cR : CRing R) (n d : Nat) (rho : GLRep cR n d)
     (g0 g1 s0 : Mat n R), IsMatInv cR g0 s0 →
     matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).eps =
       dRep rho (matMul cR s0 g1) ∧
     matMul cR (rho.mapDual ⟨g0, g1⟩).eps (rho.map0 s0) =
       dRep rho (matMul cR g1 s0)
-/

open OMA.S_mo_387194
open scoped BigOperators

private abbrev ringOf {R : Type} (cR : CRing R) : CommRing R :=
  letI : Add R := ⟨cR.add⟩
  letI : Mul R := ⟨cR.mul⟩
  letI : Neg R := ⟨cR.neg⟩
  letI : Zero R := ⟨cR.zero⟩
  letI : One R := ⟨cR.one⟩
  CommRing.ofMinimalAxioms cR.add_assoc cR.zero_add
    (fun a => (cR.add_comm (cR.neg a) a).trans (cR.add_neg a))
    cR.mul_assoc cR.mul_comm cR.one_mul cR.left_distrib

private theorem finSum_eq_sum {R : Type} (cR : CRing R) {n : Nat} (f : Fin n → R) :
    let _ : CommRing R := ringOf cR
    finSum cR f = ∑ i, f i := by
  let _ : CommRing R := ringOf cR
  change finSum cR f = ∑ i, f i
  induction n with
  | zero =>
    change (0 : R) = ∑ i : Fin 0, f i
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change finSum cR (fun i => f i.castSucc) + f (Fin.last n) =
      (∑ i : Fin n, f i.castSucc) + f (Fin.last n)
    rw [ih]

section
variable {R : Type} (cR : CRing R) {n : Nat}

private theorem mul_zero_mat (A : Mat n R) : matMul cR A (matZero cR) = matZero cR := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matMul, finSum_eq_sum]
  change (∑ k : Fin n, A i k * 0) = 0
  simp

private theorem zero_mul_mat (A : Mat n R) : matMul cR (matZero cR) A = matZero cR := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matMul, finSum_eq_sum]
  change (∑ k : Fin n, 0 * A k j) = 0
  simp

private theorem add_zero_mat (A : Mat n R) : matAdd cR A (matZero cR) = A := by
  let _ : CommRing R := ringOf cR
  funext i j
  exact add_zero (A i j)

private theorem zero_add_mat (A : Mat n R) : matAdd cR (matZero cR) A = A := by
  funext i j
  exact cR.zero_add (A i j)

private theorem mul_one_mat (A : Mat n R) : matMul cR A (matOne cR) = A := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matMul, finSum_eq_sum]
  change (∑ k : Fin n, A i k * (if k = j then 1 else 0)) = A i j
  simp [mul_ite]

private theorem one_mul_mat (A : Mat n R) : matMul cR (matOne cR) A = A := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matMul, finSum_eq_sum]
  change (∑ k : Fin n, (if i = k then 1 else 0) * A k j) = A i j
  simp [ite_mul]

end

section
variable {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)

private theorem normalize_eps (g0 g1 s0 : Mat n R) (hg : IsMatInv cR g0 s0) :
    matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).eps =
      dRep rho (matMul cR s0 g1) ∧
    matMul cR (rho.mapDual ⟨g0, g1⟩).eps (rho.map0 s0) =
      dRep rho (matMul cR g1 s0) := by
  have hs : ∃ A, IsMatInv cR s0 A := ⟨g0, hg.2, hg.1⟩
  constructor
  · have heps := congrArg DualMat.eps
      (rho.mapDual_mul ⟨s0, matZero cR⟩ ⟨g0, g1⟩ hs ⟨s0, hg⟩)
    simpa only [rho.mapDual_const s0 hs, dualMatMul, hg.2, zero_mul_mat, add_zero_mat, dRep]
      using heps.symm
  · have heps := congrArg DualMat.eps
      (rho.mapDual_mul ⟨g0, g1⟩ ⟨s0, matZero cR⟩ ⟨s0, hg⟩ hs)
    simpa only [rho.mapDual_const s0 hs, dualMatMul, hg.1, mul_zero_mat, zero_add_mat, dRep]
      using heps.symm

private theorem normalize_val (g0 g1 s0 : Mat n R) (hg : IsMatInv cR g0 s0) :
    matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).val = matOne cR := by
  have hs : ∃ A, IsMatInv cR s0 A := ⟨g0, hg.2, hg.1⟩
  rw [rho.mapDual_val _ ⟨s0, hg⟩, ← rho.map0_mul s0 g0 hs ⟨s0, hg⟩, hg.2, rho.map0_one]

private theorem one_has_inverse : ∃ A : Mat n R, IsMatInv cR (matOne cR) A :=
  ⟨matOne cR, mul_one_mat cR _, mul_one_mat cR _⟩

private theorem dRep_add (X Y : Mat n R) :
    dRep rho (matAdd cR X Y) = matAdd cR (dRep rho X) (dRep rho Y) := by
  have hval (Z : Mat n R) : (rho.mapDual ⟨matOne cR, Z⟩).val = matOne cR :=
    (rho.mapDual_val ⟨matOne cR, Z⟩ one_has_inverse).trans rho.map0_one
  have hadd {m : Nat} (A B : Mat m R) : matAdd cR A B = matAdd cR B A :=
    funext fun i => funext fun j => cR.add_comm (A i j) (B i j)
  have heps := congrArg DualMat.eps
    (rho.mapDual_mul ⟨matOne cR, X⟩ ⟨matOne cR, Y⟩ one_has_inverse one_has_inverse)
  calc
    dRep rho (matAdd cR X Y) = dRep rho (matAdd cR Y X) := congrArg (dRep rho) (hadd X Y)
    _ = matAdd cR (dRep rho Y) (dRep rho X) := by
      simpa only [dRep, dualMatMul, hval, one_mul_mat, mul_one_mat] using heps
    _ = _ := hadd _ _

private theorem dRep_scale (a : R) (X : Mat n R) :
    dRep rho (matScale cR a X) = matScale cR a (dRep rho X) :=
  congrArg DualMat.eps (rho.mapDual_scale a ⟨matOne cR, X⟩ one_has_inverse)

private theorem dRep_sum {m : Nat} (F : Fin m → Mat n R) :
    dRep rho (matFinSum cR F) = matFinSum cR (fun k => dRep rho (F k)) := by
  induction m with
  | zero =>
    exact congrArg DualMat.eps (rho.mapDual_const (matOne cR) one_has_inverse)
  | succ m ih =>
    change dRep rho (matAdd cR (matFinSum cR (fun k : Fin m => F k.castSucc))
        (F (Fin.last m))) =
      matAdd cR (matFinSum cR (fun k : Fin m => dRep rho (F k.castSucc)))
        (dRep rho (F (Fin.last m)))
    rw [dRep_add, ih]

end

section
variable {R : Type} (cR : CRing R) {n : Nat}

private theorem matVec_one (v : Fin n → R) : matVec cR (matOne cR) v = v := by
  let _ : CommRing R := ringOf cR
  funext i
  simp only [matVec, finSum_eq_sum]
  change (∑ j : Fin n, (if i = j then 1 else 0) * v j) = v i
  simp [ite_mul]

private theorem matVec_add (A : Mat n R) (u v : Fin n → R) :
    matVec cR A (vecAdd cR u v) = vecAdd cR (matVec cR A u) (matVec cR A v) := by
  let _ : CommRing R := ringOf cR
  funext i
  simp only [matVec, vecAdd, finSum_eq_sum]
  change (∑ k : Fin n, A i k * (u k + v k)) =
    (∑ k : Fin n, A i k * u k) + (∑ k : Fin n, A i k * v k)
  simp only [mul_add, Finset.sum_add_distrib]

private theorem matVec_mul (A B : Mat n R) (v : Fin n → R) :
    matVec cR (matMul cR A B) v = matVec cR A (matVec cR B v) := by
  let _ : CommRing R := ringOf cR
  funext i
  simp only [matVec, matMul, finSum_eq_sum]
  change (∑ j : Fin n, (∑ k : Fin n, A i k * B k j) * v j) =
    ∑ k : Fin n, A i k * (∑ j : Fin n, B k j * v j)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem mul_add_mat (A B C : Mat n R) :
    matMul cR A (matAdd cR B C) = matAdd cR (matMul cR A B) (matMul cR A C) := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matMul, matAdd, finSum_eq_sum]
  change (∑ k : Fin n, A i k * (B k j + C k j)) =
    (∑ k : Fin n, A i k * B k j) + (∑ k : Fin n, A i k * C k j)
  simp only [mul_add, Finset.sum_add_distrib]

private theorem add_mul_mat (A B C : Mat n R) :
    matMul cR (matAdd cR A B) C = matAdd cR (matMul cR A C) (matMul cR B C) := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matMul, matAdd, finSum_eq_sum]
  change (∑ k : Fin n, (A i k + B i k) * C k j) =
    (∑ k : Fin n, A i k * C k j) + (∑ k : Fin n, B i k * C k j)
  simp only [add_mul, Finset.sum_add_distrib]

private theorem sum_add_mat {m : Nat} (A B : Fin m → Mat n R) :
    matFinSum cR (fun k => matAdd cR (A k) (B k)) =
      matAdd cR (matFinSum cR A) (matFinSum cR B) := by
  let _ : CommRing R := ringOf cR
  funext i j
  simp only [matFinSum, matAdd, finSum_eq_sum]
  change (∑ k : Fin m, (A k i j + B k i j)) =
    (∑ k : Fin m, A k i j) + (∑ k : Fin m, B k i j)
  exact Finset.sum_add_distrib

private theorem mul_E (A : Mat n R) (i j : Fin n) :
    matMul cR A (matE cR i j) =
      matFinSum cR (fun l : Fin n => matScale cR (A l i) (matE cR l j)) := by
  let _ : CommRing R := ringOf cR
  funext p q
  simp only [matMul, matE, matFinSum, matScale, finSum_eq_sum]
  change (∑ k : Fin n, A p k * (if k = i ∧ q = j then 1 else 0)) =
    ∑ l : Fin n, A l i * (if p = l ∧ q = j then 1 else 0)
  by_cases h : q = j <;> simp [h, mul_ite]

private theorem E_mul (A : Mat n R) (i j : Fin n) :
    matMul cR (matE cR i j) A =
      matFinSum cR (fun l : Fin n => matScale cR (A j l) (matE cR i l)) := by
  let _ : CommRing R := ringOf cR
  funext p q
  simp only [matMul, matE, matFinSum, matScale, finSum_eq_sum]
  change (∑ k : Fin n, (if p = i ∧ k = j then 1 else 0) * A k q) =
    ∑ l : Fin n, A j l * (if p = i ∧ q = l then 1 else 0)
  by_cases h : p = i <;> simp [h, ite_mul, mul_ite]

end

private theorem maass_normalized {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (g0 g1 s0 : Mat n R) (hg : IsMatInv cR g0 s0) (f0 f1 : Fin d → R) :
    maassShimura rho g0 g1 s0 f0 f1 =
      vecAdd cR f1 (matVec cR (dRep rho (matMul cR s0 g1)) f0) := by
  rw [maassShimura, matVec_add, ← matVec_mul, ← matVec_mul,
    normalize_val rho g0 g1 s0 hg, (normalize_eps rho g0 g1 s0 hg).1, matVec_one]

private theorem dRep_mul_E {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (A : Mat n R) (i j : Fin n) :
    dRep rho (matMul cR A (matE cR i j)) =
      matFinSum cR (fun l : Fin n => matScale cR (A l i) (dRep rho (matE cR l j))) := by
  rw [mul_E, dRep_sum]
  simp only [dRep_scale]

private theorem dRep_E_mul {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (A : Mat n R) (i j : Fin n) :
    dRep rho (matMul cR (matE cR i j) A) =
      matFinSum cR (fun l : Fin n => matScale cR (A j l) (dRep rho (matE cR i l))) := by
  rw [E_mul, dRep_sum]
  simp only [dRep_scale]

section
variable {R : Type} (cR : CRing R) {d1 d2 : Nat}

private theorem kronMul_add
    (A B C : (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R) :
    kronMul cR A (kronAdd cR B C) = kronAdd cR (kronMul cR A B) (kronMul cR A C) := by
  let _ : CommRing R := ringOf cR
  funext p q
  simp only [kronMul, kronAdd, finSum_eq_sum]
  change (∑ a : Fin d1, ∑ b : Fin d2, A p (a, b) * (B (a, b) q + C (a, b) q)) =
      (∑ a : Fin d1, ∑ b : Fin d2, A p (a, b) * B (a, b) q) +
      (∑ a : Fin d1, ∑ b : Fin d2, A p (a, b) * C (a, b) q)
  simp only [mul_add, Finset.sum_add_distrib]

private theorem kronMul_kronMat (A B : Mat d1 R) (C D : Mat d2 R) :
    kronMul cR (kronMat cR A C) (kronMat cR B D) =
      kronMat cR (matMul cR A B) (matMul cR C D) := by
  let _ : CommRing R := ringOf cR
  funext p q
  simp only [kronMul, kronMat, matMul, finSum_eq_sum]
  change (∑ a : Fin d1, ∑ b : Fin d2,
      (A p.1 a * C p.2 b) * (B a q.1 * D b q.2)) =
    (∑ a : Fin d1, A p.1 a * B a q.1) * (∑ b : Fin d2, C p.2 b * D b q.2)
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  exact mul_mul_mul_comm _ _ _ _

end

private theorem weight_pow_one (k : Nat) : natPow intRing 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change natPow intRing 1 k * 1 = 1
    rw [ih, Int.mul_one]

private theorem weight_dRep (k : Nat) (X : Mat 1 Int) :
    dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0 := by
  cases k with
  | zero =>
    change 0 = 0 * X 0 0
    exact (Int.zero_mul _).symm
  | succ k =>
    change Int.ofNat (k + 1) * natPow intRing 1 k * X 0 0 = Int.ofNat (k + 1) * X 0 0
    simp only [weight_pow_one, Int.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_387194.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R cR n d rho
    refine ⟨dRep_add rho, dRep_scale rho, ?_⟩
    intro g0 g1 s0 hg
    have heps := normalize_eps rho g0 g1 s0 hg
    exact ⟨heps.1, heps.2, maass_normalized rho g0 g1 s0 hg⟩
  · intro R cR n d rho g0 s0 hg
    have hsingle (i j : Fin n) :
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i j⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l j))) :=
      (normalize_eps rho g0 (matE cR i j) s0 hg).1.trans (dRep_mul_E rho s0 i j)
    refine ⟨hsingle, fun i => hsingle i i, ?_, ?_⟩
    · intro i j
      rw [(normalize_eps rho g0 (matAdd cR (matE cR i j) (matE cR j i)) s0 hg).1,
        mul_add_mat, dRep_add, dRep_mul_E, dRep_mul_E, sum_add_mat]
    · intro hs i j
      rw [(normalize_eps rho g0 (matAdd cR (matE cR i j) (matE cR j i)) s0 hg).2,
        add_mul_mat, dRep_add, dRep_E_mul, dRep_E_mul, sum_add_mat]
      have hj (l : Fin n) : s0 j l = s0 l j := hs j l
      have hi (l : Fin n) : s0 i l = s0 l i := hs i l
      simp only [hj, hi]
  · intro R cR m n d1 d2 rho1 rho2 g1 g1' s1 g2 g2' s2 h1 h2
    rw [kronDualEps, kronMul_add, kronMul_kronMat, kronMul_kronMat,
      (normalize_eps rho1 g1 g1' s1 h1).1, (normalize_eps rho2 g2 g2' s2 h2).1,
      normalize_val rho1 g1 g1' s1 h1, normalize_val rho2 g2 g2' s2 h2]
  · refine ⟨weight_dRep, ?_, ?_, ?_⟩
    · intro k g0 s0 f0 f1 hg
      rw [maass_normalized (weightKRep k) g0 (matOne intRing) s0 hg, mul_one_mat]
      change f1 0 + (0 + dRep (weightKRep k) s0 0 0 * f0 0) = _
      rw [weight_dRep, Int.zero_add]
    · constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> decide
    · intro h
      have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
      change (1 : Int) = 0 at h00
      exact (by decide : (1 : Int) ≠ 0) h00
