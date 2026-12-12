import OMAStatements.S_mo_387194
import Mathlib

-- Problem: mo-387194
-- Upstream: https://mathoverflow.net/questions/387194
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_387194
namespace OMA.Aux_mo_387194
variable {R : Type} {n d m : Nat}

abbrev ringOf (c : CRing R) : CommRing R :=
  letI : Add R := ⟨c.add⟩
  letI : Mul R := ⟨c.mul⟩
  letI : Neg R := ⟨c.neg⟩
  letI : Zero R := ⟨c.zero⟩
  letI : One R := ⟨c.one⟩
  CommRing.ofMinimalAxioms c.add_assoc c.zero_add
    (fun a => (c.add_comm _ _).trans (c.add_neg a)) c.mul_assoc c.mul_comm c.one_mul c.left_distrib

variable (c : CRing R)
lemma fs (f : Fin n → R) :
    letI := ringOf c
    finSum c f = ∑ i, f i := by
  let inst := ringOf c
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

lemma ops :
    letI := ringOf c
    c.add = (· + ·) ∧ c.mul = (· * ·) ∧ c.zero = 0 ∧ c.one = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma basic (A : Mat n R) :
    matMul c (matOne c) A = A ∧ matMul c A (matOne c) = A ∧
    matMul c (matZero c) A = matZero c ∧ matMul c A (matZero c) = matZero c ∧
    matAdd c (matZero c) A = A ∧ matAdd c A (matZero c) = A := by
  let inst := ringOf c
  obtain ⟨a,b,z,u⟩ := ops c
  repeat' constructor
  all_goals
    funext i j
    simp [matMul, matOne, matZero, matAdd, fs, a,b,z,u, ite_mul, mul_ite]

lemma distrib (A B C : Mat n R) :
    matMul c A (matAdd c B C) = matAdd c (matMul c A B) (matMul c A C) ∧
    matMul c (matAdd c B C) A = matAdd c (matMul c B A) (matMul c C A) := by
  let inst := ringOf c
  obtain ⟨a,b,_,_⟩ := ops c
  constructor <;> funext i j <;>
    simp [matMul, matAdd, fs, a,b, mul_add, add_mul, Finset.sum_add_distrib]

lemma vec (A B C : Mat n R) (v w : Fin n → R) :
    matVec c A (vecAdd c (matVec c B v) (matVec c C w)) =
      vecAdd c (matVec c (matMul c A B) v) (matVec c (matMul c A C) w) := by
  let inst := ringOf c
  obtain ⟨a,b,_,_⟩ := ops c
  funext i
  simp only [matVec, vecAdd, matMul, fs, a,b, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

lemma unitVec (v : Fin n → R) : matVec c (matOne c) v = v := by
  let inst := ringOf c
  obtain ⟨_,b,z,u⟩ := ops c
  funext i
  simp [matVec, matOne, fs,b,z,u,ite_mul]

lemma basis (A : Mat n R) (i j : Fin n) :
    matMul c A (matE c i j) =
      matFinSum c (fun l => matScale c (A l i) (matE c l j)) ∧
    matMul c (matE c i j) A =
      matFinSum c (fun l => matScale c (A j l) (matE c i l)) := by
  let inst := ringOf c
  obtain ⟨_,b,z,u⟩ := ops c
  constructor <;> funext p q
  · by_cases h : q = j <;>
      simp [matMul, matE, matFinSum, matScale, fs,b,z,u,h,mul_ite]
  · by_cases h : p = i <;>
      simp [matMul, matE, matFinSum, matScale, fs,b,z,u,h,ite_mul,mul_ite]

lemma sumAdd (F G : Fin m → Mat n R) :
    matFinSum c (fun l => matAdd c (F l) (G l)) =
      matAdd c (matFinSum c F) (matFinSum c G) := by
  let inst := ringOf c
  obtain ⟨a,_,_,_⟩ := ops c
  funext i j
  simp [matFinSum, matAdd, fs,a,Finset.sum_add_distrib]

lemma tensor (A B C : Mat n R) (D E F : Mat m R) :
    kronMul c (kronMat c A D) (kronAdd c (kronMat c B E) (kronMat c C F)) =
    kronAdd c (kronMat c (matMul c A B) (matMul c D E))
      (kronMat c (matMul c A C) (matMul c D F)) := by
  let inst := ringOf c
  obtain ⟨a,b,_,_⟩ := ops c
  funext p q
  simp only [kronMul,kronMat,kronAdd,matMul,fs,a,b,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

variable {c} (r : GLRep c n d)
lemma invId (X : Mat n R) : IsDualMatInv c ⟨matOne c, X⟩ :=
  ⟨matOne c, (basic c _).1, (basic c _).1⟩

lemma addD (X Y : Mat n R) :
    dRep r (matAdd c X Y) = matAdd c (dRep r X) (dRep r Y) := by
  have h := congrArg DualMat.eps (r.mapDual_mul _ _ (invId Y) (invId X))
  simp only [dualMatMul, r.mapDual_val _ (invId X), r.mapDual_val _ (invId Y),
    r.map0_one, basic] at h
  exact h

lemma scaleD (a : R) (X : Mat n R) :
    dRep r (matScale c a X) = matScale c a (dRep r X) :=
  congrArg DualMat.eps (r.mapDual_scale a _ (invId X))

lemma sumD (F : Fin m → Mat n R) :
    dRep r (matFinSum c F) = matFinSum c (fun i => dRep r (F i)) := by
  induction m with
  | zero =>
    change dRep r (matZero c) = matZero c
    unfold dRep
    rw [r.mapDual_const _ (invId (matZero c : Mat n R))]
  | succ m ih =>
    change dRep r (matAdd c (matFinSum c (fun i : Fin m => F i.castSucc)) (F (Fin.last m))) = _
    rw [addD, ih]
    rfl

variable {g s : Mat n R} (X : Mat n R) (h : IsMatInv c g s)
include h
lemma leftD :
    matMul c (r.map0 s) (r.mapDual ⟨g,X⟩).eps = dRep r (matMul c s X) := by
  have hs : ∃ t, IsMatInv c s t := ⟨g,h.2,h.1⟩
  have e := congrArg DualMat.eps (r.mapDual_mul ⟨s,matZero c⟩ ⟨g,X⟩ hs ⟨s,h⟩)
  simp only [dualMatMul, r.mapDual_const s hs, h.2, basic] at e
  exact e.symm

lemma rightD :
    matMul c (r.mapDual ⟨g,X⟩).eps (r.map0 s) = dRep r (matMul c X s) := by
  have hs : ∃ t, IsMatInv c s t := ⟨g,h.2,h.1⟩
  have e := congrArg DualMat.eps (r.mapDual_mul ⟨g,X⟩ ⟨s,matZero c⟩ ⟨s,h⟩ hs)
  simp only [dualMatMul, r.mapDual_const s hs, h.1, basic] at e
  exact e.symm

lemma valD :
    matMul c (r.map0 s) (r.mapDual ⟨g,X⟩).val = matOne c := by
  rw [r.mapDual_val _ ⟨s,h⟩]
  change matMul c (r.map0 s) (r.map0 g) = _
  rw [← r.map0_mul _ _ ⟨g,h.2,h.1⟩ ⟨s,h⟩, h.2, r.map0_one]

lemma ruleD (v w : Fin d → R) :
    maassShimura r g X s v w = vecAdd c w (matVec c (dRep r (matMul c s X)) v) := by
  unfold maassShimura
  dsimp only
  rw [vec, valD r X h, unitVec, leftD r X h]

omit h in
lemma weight (k : Nat) (A : Mat 1 Int) :
    dRep (weightKRep k) A 0 0 = Int.ofNat k * A 0 0 := by
  cases k with
  | zero => exact (Int.zero_mul _).symm
  | succ k =>
    have e : natPow intRing 1 k = 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change natPow intRing 1 k * 1 = 1
        rw [ih]; rfl
    change Int.ofNat (k+1) * natPow intRing 1 k * A 0 0 = _
    rw [e, Int.mul_one]
end OMA.Aux_mo_387194
open OMA.Aux_mo_387194

theorem OMA.solution : type_of% @OMA.S_mo_387194.main := by
  refine ⟨?_, ?_, ?_, weight, ?_, ?_, ?_⟩
  · intro R c n d r
    refine ⟨addD r, scaleD r, ?_⟩
    intro g X s h
    exact ⟨leftD r X h, rightD r X h, ruleD r X h⟩
  · intro R c n d r g s h
    have L (i j : Fin n) : dRep r (matMul c s (matE c i j)) =
        matFinSum c (fun l => matScale c (s l i) (dRep r (matE c l j))) := by
      rw [(basis c s i j).1, sumD]
      simp only [scaleD]
    refine ⟨fun i j => (leftD r _ h).trans (L i j),
      fun i => (leftD r _ h).trans (L i i), ?_, ?_⟩
    · intro i j
      rw [leftD r _ h, (distrib c _ _ _).1, addD, L, L, sumAdd]
    · intro sym i j
      have T (a b : Fin n) : dRep r (matMul c (matE c a b) s) =
          matFinSum c (fun l => matScale c (s l b) (dRep r (matE c a l))) := by
        rw [(basis c s a b).2, sumD]
        exact congrArg (matFinSum c) (funext fun l => by rw [scaleD, sym b l])
      rw [rightD r _ h, (distrib c _ _ _).2, addD, T, T, sumAdd]
  · intro R c m n d e r t g X s a Y b h k
    unfold kronDualEps
    rw [tensor, leftD r X h, valD t Y k, valD r X h, leftD t Y k]
  · intro k g s v w h
    rw [ruleD _ _ h, (basic intRing s).2.1]
    change w 0 + (0 + dRep (weightKRep k) s 0 0 * v 0) = _
    rw [weight, Int.zero_add]
  · constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl
  · intro e
    have bad : (1 : Int) = 0 := congrFun (congrFun e 0) 0
    contradiction
