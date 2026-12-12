import OMAStatements.S_mo_89075
import Mathlib

-- Problem: mo-89075
-- Upstream: https://mathoverflow.net/questions/89075
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_89075
namespace OMA.Aux_mo_89075
variable {R : Type} [CommRing R]

def D : CommRingData R :=
  ⟨0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, add_comm, zero_add, neg_add_cancel,
    mul_assoc, mul_comm, one_mul, left_distrib⟩

lemma cancel2 {u : R} (h : (1+1 : R)*u = 1) {x : R} (e : x+x = 0) : x = 0 := by
  calc
    x = ((1+1)*u)*x := by rw [h, one_mul]
    _ = u*(x+x) := by ring
    _ = 0 := by rw [e, mul_zero]

lemma sp (c : Fin 10 → R) : InSp4 D (sp4OfCoords D c) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, mat4Neg, mat4Trans, sum4, J4, sp4OfCoords, D]

lemma spr (X : Mat4 R) (h : InSp4 D X) :
    X 3 3 = -X 0 0 ∧ X 2 2 = -X 1 1 ∧ X 1 3 = X 0 2 ∧
    X 2 3 = -X 0 1 ∧ X 3 1 = X 2 0 ∧ X 3 2 = -X 1 0 := by
  have e := fun i j => congrFun (congrFun h i) j
  have a := e 0 3
  have b := e 1 2
  have c := e 3 2
  have d := e 3 1
  have f := e 1 0
  have g := e 2 0
  simp [mat4Mul, mat4Neg, mat4Trans, sum4, J4, D] at a b c d f g
  grind

lemma mm (c : Fin 5 → R) : InM5 D (m5OfCoords D c) := by
  constructor
  · simp [InSl4, mat4Trace, sum4, m5OfCoords, D]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat4Mul, mat4Trans, sum4, J4, m5OfCoords, D]

lemma sl (X : Mat4 R) (h : InSp4 D X) : InSl4 D X := by
  obtain ⟨a,b,_⟩ := spr X h
  simp [InSl4, mat4Trace, sum4, D, a,b, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
    show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]

lemma spSur (X : Mat4 R) (h : InSp4 D X) : ∃ c, sp4OfCoords D c = X := by
  obtain ⟨a,b,c,d,e,f⟩ := spr X h
  refine ⟨![X 0 0,X 1 1,X 0 1,X 0 2,X 0 3,X 1 0,X 1 2,X 2 0,X 2 1,X 3 0], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm | exact e.symm | exact f.symm

lemma mSur {u : R} (hu : (1+1 : R)*u = 1) (X : Mat4 R) (h : InM5 D X) :
    ∃ c, m5OfCoords D c = X := by
  have e := fun i j => congrFun (congrFun h.2 i) j
  have a := e 3 0
  have b := e 2 1
  have c := e 3 2
  have d := e 3 1
  have f := e 1 0
  have g := e 2 0
  have k := e 0 0
  have l := e 1 1
  have m := e 2 2
  have n := e 3 3
  simp [mat4Mul, mat4Trans, sum4, J4, D] at a b c d f g k l m n
  have t : X 0 0 + X 1 1 + (X 2 2 + X 3 3) = 0 := h.1
  have z : X 0 0 + X 1 1 = 0 := cancel2 hu (by grind)
  have z₀ : X 3 0 = 0 := cancel2 hu (by grind)
  have z₁ : X 2 1 = 0 := cancel2 hu (by grind)
  have z₂ : X 1 2 = 0 := cancel2 hu (by grind)
  have z₃ : X 0 3 = 0 := cancel2 hu (by grind)
  refine ⟨![X 0 0,X 0 1,X 0 2,X 1 0,X 2 0], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [m5OfCoords,D]; grind)

lemma spInj (c d : Fin 10 → R) (h : sp4OfCoords D c = sp4OfCoords D d) : c = d := by
  have e := fun i j => congrFun (congrFun h i) j
  funext i
  fin_cases i
  · exact e 0 0
  · exact e 1 1
  · exact e 0 1
  · exact e 0 2
  · exact e 0 3
  · exact e 1 0
  · exact e 1 2
  · exact e 2 0
  · exact e 2 1
  · exact e 3 0

lemma mInj (c d : Fin 5 → R) (h : m5OfCoords D c = m5OfCoords D d) : c = d := by
  have e := fun i j => congrFun (congrFun h i) j
  funext i
  fin_cases i
  · exact e 0 0
  · exact e 0 1
  · exact e 0 2
  · exact e 1 0
  · exact e 2 0

abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R
open Matrix
lemma mul (X Y : Mat4 R) : of (mat4Mul D X Y) = of X * of Y := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, mat4Mul, sum4, D, add_assoc]

lemma tr (X : Mat4 R) : mat4Trace D X = (of X).trace := by
  simp [Matrix.trace, Fin.sum_univ_succ, mat4Trace, sum4, D, add_assoc]

lemma isp (X : Mat4 R) : InSp4 D X ↔ (of X)ᵀ * of (J4 D) = -(of (J4 D) * of X) := by
  unfold InSp4
  rw [← Matrix.of.injective.eq_iff, mul]
  change _ = -of (mat4Mul D _ _ ) ↔ _
  rw [mul]
  rfl

lemma im (X : Mat4 R) : InM5 D X ↔ (of X).trace = 0 ∧ (of X)ᵀ * of (J4 D) = of (J4 D) * of X := by
  unfold InM5 InSl4
  rw [tr]
  refine and_congr Iff.rfl ?_
  rw [← Matrix.of.injective.eq_iff, mul, mul]
  rfl

lemma br (A B : Mat4 R) (a : InSp4 D A) (b : InM5 D B) : InM5 D (mat4Bracket D A B) := by
  rw [isp] at a
  rw [im] at b ⊢
  have e : of (mat4Bracket D A B) = of A * of B - of B * of A := by
    rw [← mul, ← mul]
    ext i j
    exact (sub_eq_add_neg _ _).symm
  rw [e, trace_sub, trace_mul_comm, sub_self, transpose_sub, transpose_mul, transpose_mul,
    sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, a, b.2, mul_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc (of A)ᵀ, b.2, a, neg_mul, mul_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  exact ⟨rfl, by abel⟩

lemma sq (A : Mat4 R) (a : InSp4 D A) :
    mat4Mul D (mat4Trans (mat4Mul D A A)) (J4 D) = mat4Mul D (J4 D) (mat4Mul D A A) := by
  rw [isp] at a
  apply Matrix.of.injective
  rw [mul, mul]
  change (of (mat4Mul D A A))ᵀ * _ = _
  rw [mul, transpose_mul, Matrix.mul_assoc, a, mul_neg, ← Matrix.mul_assoc, a,
    neg_mul, neg_neg, Matrix.mul_assoc]

lemma jj : of (J4 (D : CommRingData R)) * of (J4 D) = -(1 : M R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, one_apply, J4, D]

lemma jt : (of (J4 (D : CommRingData R)))ᵀ = -of (J4 D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, D]

lemma uniqueA (J A B : M R) (u : R) (hu : (1+1 : R)*u = 1)
    (j : J*J = -1) (a : Aᵀ*J = -(J*A)) (b : Bᵀ*J = J*B) :
    u • ((A+B) + J*(A+B)ᵀ*J) = A := by
  rw [Matrix.mul_assoc, transpose_add, add_mul, a,b, mul_add, mul_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, j, neg_mul, neg_mul, one_mul, one_mul,
    show A+B + (- -A + -B) = (1+1 : R) • A by rw [add_smul, one_smul]; abel,
    smul_smul, mul_comm u, hu, one_smul]

lemma decomp {u : R} (hu : (1+1 : R)*u = 1) (X : Mat4 R) (x : InSl4 D X) :
    ∃ A B, InSp4 D A ∧ InM5 D B ∧ X = mat4Add D A B ∧
      ∀ A' B', InSp4 D A' → InM5 D B' → X = mat4Add D A' B' → A' = A ∧ B' = B := by
  let J : M R := of (J4 D)
  let A := u • (of X + J*(of X)ᵀ*J)
  have j : J*J = -1 := jj
  have t : Jᵀ = -J := jt
  have red (Y : M R) : J*(J*Y*J) = -(Y*J) := by
    rw [← Matrix.mul_assoc J (J*Y), ← Matrix.mul_assoc, j, neg_mul, one_mul, neg_mul]
  have a : Aᵀ*J = -(J*A) := by
    unfold A
    rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      t, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, red]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, j, mul_one, ← smul_neg]
    congr 1
    abel
  have sa : InSp4 D A := (isp _).2 a
  refine ⟨A, of X - A, sa, (im _).2 ?_, ?_, ?_⟩
  · have s : A.trace = 0 := (tr (of.symm A)).symm.trans (sl A sa)
    unfold InSl4 at x
    rw [tr] at x
    change (of X).trace = 0 at x
    change (of X - A).trace = 0 ∧ (of X - A)ᵀ*J = J*(of X - A)
    rw [trace_sub, x, show A.trace = 0 from s, sub_self, transpose_sub, sub_mul, a, mul_sub]
    unfold A
    rw [Matrix.mul_smul, mul_add, red]
    have half (Y Z : M R) : Y - -(u • (Z + -Y)) = Z - u • (Z + -Y) := by
      have e : u • (Z + -Y) + u • (Z + -Y) = Z + -Y := by
        rw [← two_smul R, ← one_add_one_eq_two, smul_smul, hu, one_smul]
      linear_combination (norm := abel) e
    exact ⟨rfl, half _ _⟩
  · exact congrArg of.symm (show of X = A + (of X - A) by abel)
  · intro C E hc he eq
    have e : of X = of C + of E := congrArg of eq
    have f : A = of C := by
      unfold A
      rw [e]
      exact uniqueA J _ _ u hu j ((isp _).1 hc) ((im _).1 he).2
    exact ⟨congrArg of.symm f.symm, congrArg of.symm (show of E = of X - A by rw [e,f]; abel)⟩

lemma ap : InSp4 (D : CommRingData R) (alphaPrime D) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Neg, mat4Trans, J4, alphaPrime, sum4,D]

lemma lp : InLeviPrime (D : CommRingData R) (alphaPrime D) :=
  ⟨ap,rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma ll : InLevi (D : CommRingData R) (alphaLevi D) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Neg, mat4Trans, J4, alphaLevi, sum4,D]

lemma line {u : R} (hu : (1+1 : R)*u = 1) (B : Mat4 R) (b : InM5 D B)
    (h : mat4Bracket D (alphaPrime D) B = mat4Zero D) :
    ∃ c : R, B = m5OfCoords D (fun i => if i.val = 0 then c else D.zero) := by
  obtain ⟨v,rfl⟩ := mSur hu B b
  have e := fun i j => congrFun (congrFun h i) j
  have a := e 0 1
  have f := e 0 2
  have g := e 1 0
  have k := e 2 0
  simp [mat4Bracket, mat4Sub, CommRingData.sub, mat4Mul, alphaPrime, m5OfCoords, mat4Zero, sum4,D] at a f g k
  refine ⟨v 0, congrArg (m5OfCoords D) ?_⟩
  funext i
  fin_cases i
  · rfl
  · exact a
  · exact f
  · exact g
  · exact k

lemma prime {u : R} (hu : (1+1 : R)*u = 1) (B : Mat4 R) (b : InM5 D B) :
    (∀ X, InLeviPrime D X → mat4Bracket D X B = mat4Zero D) ↔
    ∃ c : R, B = m5OfCoords D (fun i => if i.val = 0 then c else D.zero) := by
  refine ⟨fun h => line hu B b (h _ lp), ?_⟩
  rintro ⟨c,rfl⟩ X h
  obtain ⟨v,rfl⟩ := spSur X h.1
  have e := h.2
  simp [sp4OfCoords,D] at e
  obtain ⟨a,f,g,k,l,m⟩ := e
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Bracket, mat4Sub, CommRingData.sub, mat4Mul, sp4OfCoords, m5OfCoords,
      mat4Zero, sum4,D,a,f,g,k,l,m,mul_comm]

lemma levi {u : R} (hu : (1+1 : R)*u = 1) (B : Mat4 R) (b : InM5 D B)
    (h : ∀ X, InLevi D X → mat4Bracket D X B = mat4Zero D) : B = mat4Zero D := by
  obtain ⟨c,rfl⟩ := line hu B b (h (alphaPrime D) ⟨ap,rfl,rfl,rfl,rfl,rfl,rfl⟩)
  have e := congrFun (congrFun (h (sp4OfCoords D ![0,0,1,0,0,0,0,0,0,0])
    ⟨sp _,rfl,rfl,rfl,rfl,rfl,rfl⟩) 0) 1
  simp [mat4Bracket, mat4Sub, CommRingData.sub, mat4Mul, sp4OfCoords, m5OfCoords,
    mat4Zero, sum4,D] at e
  have z : c = 0 := cancel2 hu (by grind)
  funext i j
  fin_cases i <;> fin_cases j <;> simp [m5OfCoords,mat4Zero,D,z]

lemma flip (v w : Fin 4 → R) : sympPair D v w = -sympPair D w v := by
  simp [sympPair, sum4, J4,D]
  ring

lemma selfPair (v : Fin 4 → R) : sympPair D v v = 0 := by
  simp [sympPair, sum4, J4,D]
  ring

lemma prod (v w x y : Fin 4 → R) (h : sympPair D x w = 0) :
    of (rankOneMat D v w) * of (rankOneMat D x y) = 0 := by
  rw [← mul]
  ext i j
  let f := fun j => sum4 D (fun k => J4 D j k * y k)
  change mat4Mul D _ _ i j = 0
  calc
    _ = v i * sympPair D x w * f j := by
      unfold mat4Mul rankOneMat sympPair f sum4
      simp only [D]
      ring
    _ = 0 := by rw [h, mul_zero, zero_mul]

lemma adj (v w : Fin 4 → R) :
    (of (rankOneMat D v w))ᵀ * of (J4 D) = -(of (J4 D) * of (rankOneMat D w v)) := by
  ext i j
  have e (k : Fin 4) : J4 (D : CommRingData R) k j = -J4 D j k :=
    congrArg (fun A : M R => A j k) jt
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.neg_apply, Fin.sum_univ_succ,
    rankOneMat, sum4, e]
  simp [D]
  ring

lemma plus (u : R) (v w : Fin 4 → R) :
    of (coverProjSp4 D u v w) = u • (of (rankOneMat D v w) + of (rankOneMat D w v)) := rfl

lemma minus (u : R) (v w : Fin 4 → R) :
    of (coverProjM5 D u v w) = u • (of (rankOneMat D v w) - of (rankOneMat D w v)) := by
  ext i j
  simp [coverProjM5,mat4Smul,mat4Sub,CommRingData.sub,D,sub_eq_add_neg]

lemma swap (u : R) (v w : Fin 4 → R) : coverProjSp4 D u w v = coverProjSp4 D u v w := by
  apply Matrix.of.injective
  rw [plus, plus, add_comm]

lemma rankTr (v w : Fin 4 → R) : (of (rankOneMat D v w)).trace = sympPair D v w :=
  (tr _).symm

lemma cover {inv2 : R} (hu : (1+1 : R)*inv2 = 1) :
    ∀ v w : Fin 4 → R, sympPair D v w = D.zero →
        InSl4 D (rankOneMat D v w) ∧
        mat4Mul D (rankOneMat D v w) (rankOneMat D v w) = mat4Zero D ∧
        InSp4 D (coverProjSp4 D inv2 v w) ∧
        InM5 D (coverProjM5 D inv2 v w) ∧
        rankOneMat D v w = mat4Add D (coverProjSp4 D inv2 v w) (coverProjM5 D inv2 v w) ∧
        mat4Mul D (coverProjSp4 D inv2 v w) (coverProjSp4 D inv2 v w) = mat4Zero D ∧
        coverProjSp4 D inv2 w v = coverProjSp4 D inv2 v w ∧
        coverProjM5 D inv2 w v = mat4Neg D (coverProjM5 D inv2 v w) := by
  intro v w h
  change sympPair D v w = 0 at h
  have g : sympPair D w v = 0 := by rw [flip,h,neg_zero]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, swap _ _ _, ?_⟩
  · apply Matrix.of.injective
    rw [mul, prod _ _ _ _ h]
    rfl
  · rw [isp, plus, transpose_smul, transpose_add, Matrix.smul_mul, add_mul, adj, adj,
      Matrix.mul_smul, mul_add, ← smul_neg]
    congr 1
    abel
  · rw [im, minus, trace_smul, trace_sub, rankTr, rankTr, h,g,sub_self, smul_zero,
      transpose_smul, transpose_sub, Matrix.smul_mul, sub_mul, adj, adj, Matrix.mul_smul, mul_sub]
    refine ⟨rfl, ?_⟩
    congr 1
    abel
  · apply Matrix.of.injective
    change _ = of (coverProjSp4 D inv2 v w) + of (coverProjM5 D inv2 v w)
    rw [plus, minus, ← smul_add, show ∀ A B : M R, A+B+(A-B) = (1+1 : R) • A from
      fun A B => by rw [add_smul,one_smul]; abel, smul_smul, mul_comm inv2,hu,one_smul]
  · apply Matrix.of.injective
    rw [mul, plus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add,
      prod _ _ _ _ h, prod _ _ _ _ (selfPair w), prod _ _ _ _ (selfPair v), prod _ _ _ _ g,
      add_zero,add_zero,smul_zero,smul_zero]
    rfl
  · apply Matrix.of.injective
    change _ = -of (coverProjM5 D inv2 v w)
    rw [minus,minus,← smul_neg,neg_sub]

lemma witness {inv2 : R} (hu : (1+1 : R)*inv2 = 1) :
    (1 : R) ≠ 0 →
        ∃ v0 w0 : Fin 4 → R,
          sympPair D v0 w0 = D.zero ∧
          coverProjSp4 D inv2 v0 w0 ≠ mat4Zero D ∧
          coverProjM5 D inv2 v0 w0 ≠ mat4Zero D ∧
          rankOneMat D v0 w0 ≠ rankOneMat D w0 v0 ∧
          coverProjSp4 D inv2 w0 v0 = coverProjSp4 D inv2 v0 w0 := by
  intro h
  change (1 : R) ≠ 0 at h
  have n : inv2 ≠ 0 := fun e => h (by rw [← hu,e,mul_zero])
  refine ⟨![1,0,0,0], ![0,1,0,0], ?_, ?_, ?_, ?_, swap _ _ _⟩
  · simp [sympPair,sum4,J4,D]
  all_goals
    intro eq
    have e := congrFun (congrFun eq 0) 2
    simp [coverProjSp4,coverProjM5,mat4Smul,mat4Sub,CommRingData.sub,mat4Add,
      mat4Zero,rankOneMat,sum4,J4,D] at e
    contradiction

abbrev ringOf {S : Type} (r : CommRingData S) : CommRing S :=
  letI : Add S := ⟨r.add⟩
  letI : Mul S := ⟨r.mul⟩
  letI : Neg S := ⟨r.neg⟩
  letI : Zero S := ⟨r.zero⟩
  letI : One S := ⟨r.one⟩
  CommRing.ofMinimalAxioms r.add_assoc r.zero_add r.add_left_neg r.mul_assoc
    r.mul_comm r.one_mul r.left_distrib

omit [CommRing R] in
lemma dex {x y : DualNum R} (a : x.re = y.re) (b : x.du = y.du) : x = y := by
  cases x
  cases y
  congr

lemma dual (R : Type) [CommRing R] : ∃ dr : CommRingData (DualNum R), IsDualRing D dr := by
  refine ⟨⟨⟨0,0⟩, ⟨1,0⟩, fun a b => ⟨a.re+b.re,a.du+b.du⟩, fun a => ⟨-a.re,-a.du⟩,
    fun a b => ⟨a.re*b.re,a.re*b.du+a.du*b.re⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  all_goals
    intros
    apply dex <;> dsimp <;> ring

lemma nilSquare (e : R) :
    let X := sp4OfCoords D ![0,0,e,0,0,0,1,0,0,0]
    let Y := m5OfCoords D ![0,0,e,0,0]
    mat4Mul D X X = Y := by
  intro X Y
  funext i j
  fin_cases i <;> fin_cases j <;> simp [X,Y,sp4OfCoords,m5OfCoords,mat4Mul,sum4,D]

lemma nil (e : R) (ee : e*e = 0) (n : e ≠ 0) :
    ∃ X : Mat4 R, InSp4 D X ∧
      mat4Mul D (mat4Mul D X X) X = mat4Zero D ∧
      mat4Trace D (mat4Mul D X X) = D.zero ∧
      InM5 D (mat4Mul D X X) ∧ mat4Mul D X X ≠ mat4Zero D ∧
      mat4Mul D (mat4Mul D X X) (mat4Mul D X X) = mat4Zero D := by
  let X := sp4OfCoords D ![0,0,e,0,0,0,1,0,0,0]
  let Y := m5OfCoords D ![0,0,e,0,0]
  have s : mat4Mul D X X = Y := nilSquare e
  refine ⟨X, sp _, ?_⟩
  rw [s]
  refine ⟨?_, (mm _).1, mm _, fun h => n (congrFun (congrFun h 0) 2), ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [X,Y,sp4OfCoords,m5OfCoords,mat4Mul,mat4Zero,sum4,D,ee]
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [Y,m5OfCoords,mat4Mul,mat4Zero,sum4,D]

lemma conjugate (J G K T : M R) (t : R) (p : G*K = 1) (q : K*G = 1)
    (s : Gᵀ*J*G = J) (a : Tᵀ*J = -(J*T)) (b : T*T*T = (t*t) • T)
    (c : (T*T).trace = (1+1)*(t*t)) :
    (G*T*K)ᵀ*J = -(J*(G*T*K)) ∧ G*T*K*(G*T*K)*(G*T*K) = (t*t) • (G*T*K) ∧
    (G*T*K*(G*T*K)).trace = (1+1)*(t*t) := by
  have l : Gᵀ*J = J*K := by
    calc
      _ = Gᵀ*J*(G*K) := by rw [p,mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,s]
  have r : Kᵀ*J = J*G := by
    calc
      _ = Kᵀ*(Gᵀ*J*G) := by rw [s]
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,p,transpose_one,one_mul]
  have m (A B : M R) : G*A*K*(G*B*K) = G*(A*B)*K := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K G, q, one_mul]
  rw [m,m,b,Matrix.mul_smul,Matrix.smul_mul,trace_mul_comm,← Matrix.mul_assoc K G,q,one_mul,c]
  refine ⟨?_,rfl,rfl⟩
  rw [transpose_mul,transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc Tᵀ,l,
    ← Matrix.mul_assoc Tᵀ,a,neg_mul,mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,r]
  simp only [Matrix.mul_assoc]

lemma orbit (R : Type) [CommRing R] :
    ∀ (t : R) (g gInv : Mat4 R), IsSp4Group D g gInv →
        let Xt := mat4Mul D (mat4Mul D g (mat4Smul D t (alphaPrime D))) gInv
        InSp4 D Xt ∧
        mat4Mul D (mat4Mul D Xt Xt) Xt = mat4Smul D (D.mul t t) Xt ∧
        mat4Trace D (mat4Mul D Xt Xt) = D.mul D.two (D.mul t t) := by

  rintro t g k ⟨p,q,s⟩
  let T := mat4Smul D t (alphaPrime D)
  have idm : of (mat4Id (D : CommRingData R)) = 1 := by
    ext i j
    simp [mat4Id,D,Matrix.one_apply]
  have P := congrArg of p
  have Q := congrArg of q
  have S := congrArg of s
  rw [mul,idm] at P Q
  rw [mul,mul] at S
  have a : (of T)ᵀ * of (J4 D) = -(of (J4 D) * of T) := by
    change (t • of (alphaPrime (D : CommRingData R)))ᵀ * _ = -(_ * (t • of (alphaPrime (D : CommRingData R))))
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, (isp _).1 (ap (R := R)), smul_neg]
  have b : of T * of T * of T = (t*t) • of T := by
    rw [← mul, ← mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,mat4Mul,mat4Smul,alphaPrime,sum4,D]
  have c : (of T * of T).trace = (1+1)*(t*t) := by
    rw [← mul, ← tr]
    simp [T,mat4Trace,mat4Mul,mat4Smul,alphaPrime,sum4,D]
    ring
  have h := conjugate _ _ _ _ t P Q S a b c
  intro X
  have x : of X = of g * of T * of k := by unfold X; rw [mul,mul]
  refine ⟨(isp _).2 (by rw [x]; exact h.1), Matrix.of.injective ?_, ?_⟩
  · change of (mat4Mul D _ _) = (t*t) • of X
    rw [mul,mul,x]
    exact h.2.1
  · rw [tr,mul,x]
    exact h.2.2

lemma nonzero {inv2 : R} (hu : (1+1 : R)*inv2 = 1) :
    ∀ t : R, D.mul t t ≠ D.zero →
        let Xt := mat4Smul D t (alphaPrime D)
        mat4Sub D (mat4Smul D (D.mul D.two D.two) (mat4Mul D Xt Xt))
                  (mat4Smul D (mat4Trace D (mat4Mul D Xt Xt)) (mat4Id D)) ≠ mat4Zero D := by
  intro t h X eq
  have e := congrFun (congrFun eq 1) 1
  simp [X, mat4Sub, CommRingData.sub, mat4Smul, mat4Mul, mat4Trace, mat4Id,
    alphaPrime, mat4Zero, sum4,D] at e
  exact h (neg_eq_zero.mp (cancel2 hu e))

end OMA.Aux_mo_89075

open OMA.Aux_mo_89075

theorem OMA.solution : type_of% @OMA.S_mo_89075.main := by
  intro R r u hu
  let _ := ringOf r
  refine ⟨sl, sp, spSur, spInj, mm, mSur hu, mInj, br, sq, decomp hu,
    ⟨lp,ll⟩, prime hu, levi hu, cover hu, witness hu, orbit R, nonzero hu, dual R, ?_⟩
  intro dr hd h
  let _ := ringOf dr
  let e : DualNum R := ⟨0,1⟩
  have ee : e * e = 0 := by
    change dr.mul e e = dr.zero
    rw [hd.2.2.2.2, hd.1]
    change DualNum.mk ((0 : R)*0) (0*1+1*0 : R) = ⟨0,0⟩
    simp
  have ne : e ≠ 0 := by
    intro eq
    change e = dr.zero at eq
    rw [hd.1] at eq
    exact h (congrArg DualNum.du eq)
  exact nil e ee ne
