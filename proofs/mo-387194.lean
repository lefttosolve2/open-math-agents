import OMAStatements.S_mo_387194
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open OMA.S_mo_387194

namespace OMA.P_mo_387194

open BigOperators Matrix Kronecker

abbrev ringOf {R : Type} (c : CRing R) : CommRing R :=
  letI : Zero R := ⟨c.zero⟩
  letI : One R := ⟨c.one⟩
  letI : Add R := ⟨c.add⟩
  letI : Mul R := ⟨c.mul⟩
  letI : Neg R := ⟨c.neg⟩
  CommRing.ofMinimalAxioms c.add_assoc c.zero_add
    (fun a => (c.add_comm _ _).trans (c.add_neg a))
    c.mul_assoc c.mul_comm c.one_mul c.left_distrib

variable {R : Type} [CommRing R] {n d : Nat}

abbrev ops (R : Type) [CommRing R] : CRing R :=
  ⟨0, 1, (· + ·), (· * ·), Neg.neg, add_assoc, add_comm, zero_add, add_neg_cancel,
    mul_assoc, mul_comm, one_mul, mul_add⟩

lemma sumBridge {m : Nat} (f : Fin m → R) : finSum (ops R) f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [Fin.sum_univ_castSucc]; exact congrArg (· + f (Fin.last m)) (ih _)

@[simp] lemma mulBridge (A B : Mat n R) : matMul (ops R) A B =
      @HMul.hMul (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)
        _ A B := by
  funext i j
  exact sumBridge _

@[simp] lemma vecBridge (A : Mat n R) (v : Fin n → R) : matVec (ops R) A v = A *ᵥ v := by
  funext i
  exact sumBridge _

@[simp] lemma kronBridge {m : Nat} (A B : (Fin n × Fin m) → (Fin n × Fin m) → R) :
    kronMul (ops R) A B = @HMul.hMul (Matrix (Fin n × Fin m) (Fin n × Fin m) R)
      (Matrix (Fin n × Fin m) (Fin n × Fin m) R) (Matrix (Fin n × Fin m) (Fin n × Fin m) R) _ A B := by
  funext i j
  simp only [kronMul, sumBridge]
  exact (Fintype.sum_prod_type (fun p : Fin n × Fin m => A i p * B p j)).symm

lemma unitL (A : Mat n R) : matMul (ops R) (matOne (ops R)) A = A :=
  (mulBridge _ A).trans (@one_mul (Matrix (Fin n) (Fin n) R) _ A)

lemma unitR (A : Mat n R) : matMul (ops R) A (matOne (ops R)) = A :=
  (mulBridge A _).trans (@mul_one (Matrix (Fin n) (Fin n) R) _ A)

lemma zeroL (A : Mat n R) : matMul (ops R) (matZero (ops R)) A = matZero (ops R) :=
  (mulBridge _ A).trans (@zero_mul (Matrix (Fin n) (Fin n) R) _ A)

lemma zeroR (A : Mat n R) : matMul (ops R) A (matZero (ops R)) = matZero (ops R) :=
  (mulBridge A _).trans (@mul_zero (Matrix (Fin n) (Fin n) R) _ A)

lemma addZeroR (A : Mat n R) : matAdd (ops R) A (matZero (ops R)) = A :=
  funext fun i => funext fun j => add_zero (A i j)

lemma addZeroL (A : Mat n R) : matAdd (ops R) (matZero (ops R)) A = A :=
  funext fun i => funext fun j => zero_add (A i j)

lemma invOne : IsMatInv (ops R) (matOne (n := n) (ops R)) (matOne (ops R)) :=
  ⟨unitL _, unitL _⟩

lemma epsAdd (rho : GLRep (ops R) n d) (X Y : Mat n R) :
    dRep rho (matAdd (ops R) X Y) = matAdd (ops R) (dRep rho X) (dRep rho Y) := by
  have h := rho.mapDual_mul ⟨matOne (ops R), Y⟩ ⟨matOne (ops R), X⟩ ⟨_, invOne⟩ ⟨_, invOne⟩
  have vx := (rho.mapDual_val ⟨matOne (ops R), X⟩ ⟨_, invOne⟩).trans rho.map0_one
  have vy := (rho.mapDual_val ⟨matOne (ops R), Y⟩ ⟨_, invOne⟩).trans rho.map0_one
  have he := congrArg (fun D : DualMat d R => D.eps) h
  simpa only [dualMatMul, unitL, unitR, vx, vy, dRep] using he

lemma epsScale (rho : GLRep (ops R) n d) (c : R) (X : Mat n R) :
    dRep rho (matScale (ops R) c X) = matScale (ops R) c (dRep rho X) :=
  congrArg DualMat.eps (rho.mapDual_scale c ⟨matOne (ops R), X⟩ ⟨_, invOne⟩)

lemma transport (rho : GLRep (ops R) n d) (g x s : Mat n R) (h : IsMatInv (ops R) g s) :
    matMul (ops R) (rho.map0 s) (rho.mapDual ⟨g, x⟩).eps = dRep rho (matMul (ops R) s x) ∧
    matMul (ops R) (rho.mapDual ⟨g, x⟩).eps (rho.map0 s) = dRep rho (matMul (ops R) x s) := by
  have hs : ∃ b, IsMatInv (ops R) s b := ⟨g, h.2, h.1⟩
  have hg : IsDualMatInv (ops R) ⟨g, x⟩ := ⟨s, h⟩
  have hsc : IsDualMatInv (ops R) ⟨s, matZero (ops R)⟩ := hs
  have hl := congrArg (fun D : DualMat d R => D.eps) (rho.mapDual_mul _ _ hsc hg)
  have hr := congrArg (fun D : DualMat d R => D.eps) (rho.mapDual_mul _ _ hg hsc)
  constructor
  · simpa only [dualMatMul, rho.mapDual_const s hs, h.2, zeroL, addZeroR, dRep] using hl.symm
  · simpa only [dualMatMul, rho.mapDual_const s hs, h.1, zeroR, addZeroL, dRep] using hr.symm

lemma valInv (rho : GLRep (ops R) n d) (g x s : Mat n R) (h : IsMatInv (ops R) g s) :
    @HMul.hMul (Matrix (Fin d) (Fin d) R) (Matrix (Fin d) (Fin d) R)
      (Matrix (Fin d) (Fin d) R) _ (rho.map0 s) (rho.mapDual ⟨g, x⟩).val = 1 := by
  erw [rho.mapDual_val _ ⟨s, h⟩, ← mulBridge, ← rho.map0_mul s g ⟨g, h.2, h.1⟩ ⟨s, h⟩,
    h.2, rho.map0_one] <;> rfl

lemma maass (rho : GLRep (ops R) n d) (g x s : Mat n R) (h : IsMatInv (ops R) g s)
    (f0 f1 : Fin d → R) :
    maassShimura rho g x s f0 f1 =
      vecAdd (ops R) f1 (matVec (ops R) (dRep rho (matMul (ops R) s x)) f0) := by
  simp only [maassShimura, vecBridge]
  change rho.map0 s *ᵥ ((rho.mapDual ⟨g, x⟩).val *ᵥ f1 + (rho.mapDual ⟨g, x⟩).eps *ᵥ f0) =
    f1 + dRep rho (matMul (ops R) s x) *ᵥ f0
  erw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    valInv rho g x s h, Matrix.one_mulVec, ← mulBridge, (transport rho g x s h).1]

lemma basisLeft (S : Mat n R) (i j : Fin n) :
    matMul (ops R) S (matE (ops R) i j) =
      matFinSum (ops R) (fun l => matScale (ops R) (S l i) (matE (ops R) l j)) := by
  funext a b
  change finSum (ops R) (fun k => S a k * (if k = i ∧ b = j then 1 else 0)) =
    finSum (ops R) (fun l => S l i * (if a = l ∧ b = j then 1 else 0))
  by_cases h : b = j <;>
    simp [sumBridge, h, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma basisRight (S : Mat n R) (i j : Fin n) :
    matMul (ops R) (matE (ops R) i j) S =
      matFinSum (ops R) (fun l => matScale (ops R) (S j l) (matE (ops R) i l)) := by
  funext a b
  change finSum (ops R) (fun k => (if a = i ∧ k = j then 1 else 0) * S k b) =
    finSum (ops R) (fun l => S j l * (if a = i ∧ b = l then 1 else 0))
  by_cases h : a = i <;>
    simp [sumBridge, h, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma epsSum (rho : GLRep (ops R) n d) {m : Nat} (F : Fin m → Mat n R) :
    dRep rho (matFinSum (ops R) F) = matFinSum (ops R) (fun l => dRep rho (F l)) := by
  induction m with
  | zero =>
    exact congrArg DualMat.eps (rho.mapDual_const (matOne (ops R)) ⟨_, invOne⟩)
  | succ m ih =>
    change dRep rho (matAdd (ops R) (matFinSum (ops R) (fun l => F l.castSucc)) (F (Fin.last m))) =
      matAdd (ops R) (matFinSum (ops R) (fun l => dRep rho (F l.castSucc))) (dRep rho (F (Fin.last m)))
    rw [epsAdd, ih]

lemma sumAdd {m : Nat} (F G : Fin m → Mat n R) :
    matAdd (ops R) (matFinSum (ops R) F) (matFinSum (ops R) G) =
      matFinSum (ops R) (fun l => matAdd (ops R) (F l) (G l)) := by
  funext i j
  change finSum (ops R) (fun l => F l i j) + finSum (ops R) (fun l => G l i j) =
    finSum (ops R) (fun l => F l i j + G l i j)
  simp only [sumBridge, Finset.sum_add_distrib]

lemma mulAdd (S A B : Mat n R) :
    matMul (ops R) S (matAdd (ops R) A B) =
      matAdd (ops R) (matMul (ops R) S A) (matMul (ops R) S B) := by
  exact (mulBridge S (matAdd (ops R) A B)).trans
    ((Matrix.mul_add S A B).trans
      (congrArg₂ (matAdd (ops R)) (mulBridge S A).symm (mulBridge S B).symm))

lemma addMul (A B S : Mat n R) :
    matMul (ops R) (matAdd (ops R) A B) S =
      matAdd (ops R) (matMul (ops R) A S) (matMul (ops R) B S) := by
  exact (mulBridge (matAdd (ops R) A B) S).trans
    ((Matrix.add_mul A B S).trans
      (congrArg₂ (matAdd (ops R)) (mulBridge A S).symm (mulBridge B S).symm))

lemma leftEntry (rho : GLRep (ops R) n d) (s : Mat n R) (i j : Fin n) :
    dRep rho (matMul (ops R) s (matE (ops R) i j)) =
      matFinSum (ops R) (fun l => matScale (ops R) (s l i) (dRep rho (matE (ops R) l j))) := by
  simp only [basisLeft, epsSum, epsScale]

lemma rightEntry (rho : GLRep (ops R) n d) (s : Mat n R) (hs : ∀ a b, s a b = s b a)
    (i j : Fin n) :
    dRep rho (matMul (ops R) (matE (ops R) i j) s) =
      matFinSum (ops R) (fun l => matScale (ops R) (s l j) (dRep rho (matE (ops R) i l))) := by
  simp only [basisRight, epsSum, epsScale, hs j]

lemma tensor {m e : Nat} (r : GLRep (ops R) m e) (t : GLRep (ops R) n d)
    (g x s : Mat m R) (g' x' s' : Mat n R)
    (h : IsMatInv (ops R) g s) (h' : IsMatInv (ops R) g' s') :
    kronMul (ops R) (kronMat (ops R) (r.map0 s) (t.map0 s'))
      (kronDualEps (ops R) (r.mapDual ⟨g, x⟩) (t.mapDual ⟨g', x'⟩)) =
    kronAdd (ops R)
      (kronMat (ops R) (dRep r (matMul (ops R) s x)) (matOne (ops R)))
      (kronMat (ops R) (matOne (ops R)) (dRep t (matMul (ops R) s' x'))) := by
  refine (kronBridge _ _).trans ?_
  let A := r.mapDual ⟨g, x⟩
  let B := t.mapDual ⟨g', x'⟩
  change (r.map0 s ⊗ₖ t.map0 s') * (A.eps ⊗ₖ B.val + A.val ⊗ₖ B.eps) =
    dRep r (matMul (ops R) s x) ⊗ₖ (1 : Matrix _ _ R) + (1 : Matrix _ _ R) ⊗ₖ dRep t (matMul (ops R) s' x')
  have hL := (transport r g x s h).1
  have hR := (transport t g' x' s' h').1
  rw [mulBridge] at hL hR
  erw [Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    show A = r.mapDual ⟨g, x⟩ from rfl, show B = t.mapDual ⟨g', x'⟩ from rfl,
    hL, hR, valInv r g x s h, valInv t g' x' s' h']

lemma weight (k : Nat) (X : Mat 1 Int) :
    dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0 := by
  have hp (j : Nat) : natPow intRing 1 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change natPow intRing 1 j * 1 = 1
      rw [ih]
      rfl
  cases k with
  | zero => change 0 = 0 * X 0 0; simp
  | succ k =>
    change Int.ofNat (k + 1) * natPow intRing 1 k * X 0 0 = _
    rw [hp, Int.mul_one]

end OMA.P_mo_387194

open OMA.P_mo_387194

theorem OMA.solution : type_of% @OMA.S_mo_387194.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R c n d rho
    letI := ringOf c
    exact ⟨epsAdd rho, epsScale rho, fun g x s h => ⟨(transport rho g x s h).1,
      (transport rho g x s h).2, maass rho g x s h⟩⟩
  · intro R c n d rho g s h
    letI := ringOf c
    have gen (i j : Fin n) := (transport rho g (matE _ i j) s h).1.trans (leftEntry rho s i j)
    refine ⟨gen, fun i => gen i i, ?_, ?_⟩
    · intro i j
      let A := matE (ops R) i j
      let B := matE (ops R) j i
      exact (transport rho g (matAdd (ops R) A B) s h).1.trans
        ((congrArg (dRep rho) (mulAdd s A B)).trans (by
          dsimp only [A, B]
          rw [epsAdd, leftEntry, leftEntry, sumAdd] <;> rfl))
    · intro hs i j
      let A := matE (ops R) i j
      let B := matE (ops R) j i
      exact (transport rho g (matAdd (ops R) A B) s h).2.trans
        ((congrArg (dRep rho) (addMul A B s)).trans (by
          dsimp only [A, B]
          rw [epsAdd, rightEntry rho s hs, rightEntry rho s hs, sumAdd] <;> rfl))
  · intro R c m n e d r t g x s g' x' s' h h'
    letI := ringOf c
    exact tensor r t g x s g' x' s' h h'
  · refine ⟨weight, ?_, ?_, ?_⟩
    · intro k g s f0 f1 h
      have hm := congrFun (@maass Int Int.instCommRing 1 1 (weightKRep k) g (matOne intRing) s h f0 f1) 0
      change _ = f1 0 + (0 + dRep (weightKRep k) (matMul intRing s (matOne intRing)) 0 0 * f0 0) at hm
      refine hm.trans ?_
      rw [Int.zero_add, weight]
      change f1 0 + Int.ofNat k * (0 + s 0 0 * 1) * f0 0 = _
      rw [Int.zero_add, Int.mul_one]
    · constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> decide
    · intro h
      have he := congrFun (congrFun h 0) 0
      exact (by decide : (1 : Int) ≠ 0) he
