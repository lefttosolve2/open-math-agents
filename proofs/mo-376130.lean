import OMAStatements.S_mo_376130

namespace OMA.P_mo_376130

open OMA.S_mo_376130

/-! ## Ring, Finite Sum & Matrix Lemmas -/

section RingMat

variable {R : AssocRing}

private theorem r_add_zero (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (x : R.Carrier) : R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_add_left_cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := by rw [h]
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_eq_of_add_eq_zero {a b : R.Carrier} (h : R.add a b = R.zero) :
    R.neg a = b := by
  apply r_add_left_cancel (a := a)
  rw [r_add_right_neg, h]

private theorem r_neg_zero : R.neg R.zero = R.zero :=
  r_neg_eq_of_add_eq_zero (R.zero_add R.zero)

private theorem r_neg_neg (x : R.Carrier) : R.neg (R.neg x) = x :=
  r_neg_eq_of_add_eq_zero (R.add_left_neg x)

private theorem r_neg_add (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply r_neg_eq_of_add_eq_zero
  rw [R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y), R.add_comm y (R.neg x),
      R.add_assoc (R.neg x) y (R.neg y), r_add_right_neg, r_add_zero, r_add_right_neg]

private theorem r_add_add_add_comm (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d]

private theorem r_mul_zero (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel h

private theorem r_zero_mul (x : R.Carrier) : R.mul R.zero x = R.zero := by
  have h : R.add (R.mul R.zero x) (R.mul R.zero x) = R.add (R.mul R.zero x) R.zero := by
    rw [← R.right_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel h

private theorem r_mul_neg (x y : R.Carrier) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  symm
  apply r_neg_eq_of_add_eq_zero
  rw [← R.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (x y : R.Carrier) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  symm
  apply r_neg_eq_of_add_eq_zero
  rw [← R.right_distrib, r_add_right_neg, r_zero_mul]

private theorem r_sub_self (x : R.Carrier) : rSub x x = R.zero :=
  r_add_right_neg x

private theorem r_sub_zero (x : R.Carrier) : rSub x R.zero = x := by
  simp only [rSub, r_neg_zero, r_add_zero]

private theorem r_zero_sub (x : R.Carrier) : rSub R.zero x = R.neg x := by
  simp only [rSub, R.zero_add]

private theorem r_neg_sub (x y : R.Carrier) : R.neg (rSub x y) = rSub y x := by
  simp only [rSub, r_neg_add, r_neg_neg, R.add_comm]

private theorem r_sub_add_sub (a b c : R.Carrier) :
    R.add (rSub b a) (rSub c b) = rSub c a := by
  simp only [rSub]
  rw [R.add_comm (R.add b (R.neg a)), R.add_assoc, ← R.add_assoc (R.neg b) b,
      R.add_left_neg, R.zero_add]

private theorem r_sub_eq_zero_iff (a b : R.Carrier) : rSub a b = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : R.add (rSub a b) b = R.add R.zero b := by rw [h]
    simp only [rSub, R.add_assoc, R.add_left_neg, r_add_zero, R.zero_add] at h1
    exact h1
  · intro h; rw [h, r_sub_self]

private theorem finSum_zero (n : Nat) (g : Fin n → R.Carrier) (hg : ∀ t, g t = R.zero) :
    finSum n g = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih (fun t => g t.castSucc) (fun t => hg t.castSucc),
      hg (Fin.last k), R.zero_add]

private theorem finSum_add (n : Nat) (u v : Fin n → R.Carrier) :
    finSum n (fun t => R.add (u t) (v t)) = R.add (finSum n u) (finSum n v) := by
  induction n with
  | zero => simp only [finSum, R.zero_add]
  | succ k ih =>
    simp only [finSum, ih]
    exact r_add_add_add_comm _ _ _ _

private theorem finSum_neg (n : Nat) (u : Fin n → R.Carrier) :
    finSum n (fun t => R.neg (u t)) = R.neg (finSum n u) := by
  induction n with
  | zero => simp only [finSum, r_neg_zero]
  | succ k ih => simp only [finSum, ih, r_neg_add]

private theorem finSum_sub (n : Nat) (u v : Fin n → R.Carrier) :
    finSum n (fun t => rSub (u t) (v t)) = rSub (finSum n u) (finSum n v) := by
  simp only [rSub, finSum_add, finSum_neg]

private theorem finSum_mul_left (n : Nat) (x : R.Carrier) (u : Fin n → R.Carrier) :
    R.mul x (finSum n u) = finSum n (fun t => R.mul x (u t)) := by
  induction n with
  | zero => simp only [finSum, r_mul_zero]
  | succ k ih => simp only [finSum, R.left_distrib, ih]

private theorem finSum_mul_right (n : Nat) (x : R.Carrier) (u : Fin n → R.Carrier) :
    R.mul (finSum n u) x = finSum n (fun t => R.mul (u t) x) := by
  induction n with
  | zero => simp only [finSum, r_zero_mul]
  | succ k ih => simp only [finSum, R.right_distrib, ih]

private theorem finSum_swap (p q : Nat) (M : Fin p → Fin q → R.Carrier) :
    finSum q (fun s => finSum p (fun t => M t s)) =
    finSum p (fun t => finSum q (fun s => M t s)) := by
  induction q with
  | zero =>
    simp only [finSum]
    exact (finSum_zero p (fun _ => R.zero) (fun _ => rfl)).symm
  | succ q ihq =>
    simp only [finSum, ihq, finSum_add]

private theorem finSum_single (n : Nat) (idx : Fin n) (f : Fin n → R.Carrier)
    (hf : ∀ t : Fin n, t ≠ idx → f t = R.zero) :
    finSum n f = f idx := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    simp only [finSum]
    by_cases hlast : idx.val = k
    · have hidx : idx = Fin.last k := Fin.ext hlast
      subst hidx
      have hpre : finSum k (fun t => f t.castSucc) = R.zero := by
        apply finSum_zero
        intro t
        apply hf t.castSucc
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        have ht := t.isLt
        omega
      rw [hpre, R.zero_add]
    · have hlt : idx.val < k := by have := idx.isLt; omega
      let idx' : Fin k := ⟨idx.val, hlt⟩
      have hcast : idx'.castSucc = idx := Fin.ext rfl
      have hlast0 : f (Fin.last k) = R.zero := by
        apply hf (Fin.last k)
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_last] at hval
        exact hlast hval.symm
      rw [hlast0, r_add_zero]
      have hpre := ih idx' (fun t => f t.castSucc) (fun t ht => by
        apply hf t.castSucc
        intro h
        apply ht
        apply Fin.ext
        have hval := congrArg Fin.val h
        simp only [Fin.val_castSucc] at hval
        exact hval)
      rw [hpre, hcast]

private theorem matMul_assoc {m k l n : Nat} (A : Mat R m k) (B : Mat R k l) (C : Mat R l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : finSum l (fun s => R.mul (finSum k (fun t => R.mul (A i t) (B t s))) (C s j)) =
            finSum l (fun s => finSum k (fun t => R.mul (R.mul (A i t) (B t s)) (C s j))) := by
    congr 1; funext s; exact finSum_mul_right k (C s j) _
  have hR : finSum k (fun t => R.mul (A i t) (finSum l (fun s => R.mul (B t s) (C s j)))) =
            finSum k (fun t => finSum l (fun s => R.mul (A i t) (R.mul (B t s) (C s j)))) := by
    congr 1; funext t; exact finSum_mul_left l (A i t) _
  rw [hL, hR, finSum_swap]
  congr 1; funext t; congr 1; funext s; exact R.mul_assoc _ _ _

private theorem matMul_add_left {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd, R.right_distrib, finSum_add]

private theorem matMul_add_right {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd, R.left_distrib, finSum_add]

private theorem matMul_sub_left {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub, rSub, R.right_distrib, r_neg_mul, finSum_add, finSum_neg]

private theorem matMul_sub_right {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub, rSub, R.left_distrib, r_mul_neg, finSum_add, finSum_neg]

private theorem matMul_zero_left {m k n : Nat} (B : Mat R k n) :
    matMul (matZero R m k) B = matZero R m n := by
  funext i j
  simp only [matMul, matZero]
  exact finSum_zero k _ (fun _ => r_zero_mul _)

private theorem matMul_zero_right {m k n : Nat} (A : Mat R m k) :
    matMul A (matZero R k n) = matZero R m n := by
  funext i j
  simp only [matMul, matZero]
  exact finSum_zero k _ (fun _ => r_mul_zero _)

private theorem matMul_neg_left {m k n : Nat} (A : Mat R m k) (B : Mat R k n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, r_neg_mul, finSum_neg]

private theorem matMul_neg_right {m k n : Nat} (A : Mat R m k) (B : Mat R k n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, r_mul_neg, finSum_neg]

private theorem matSub_self {m n : Nat} (A : Mat R m n) : matSub A A = matZero R m n := by
  funext i j; exact r_sub_self (A i j)

private theorem matSub_eq_zero_iff {m n : Nat} (A B : Mat R m n) :
    matSub A B = matZero R m n ↔ A = B := by
  constructor
  · intro h
    funext i j
    have hij : rSub (A i j) (B i j) = R.zero := congrFun (congrFun h i) j
    exact (r_sub_eq_zero_iff _ _).mp hij
  · intro h; rw [h, matSub_self]

private theorem matAdd_sub_cancel {m n : Nat} (A B : Mat R m n) :
    matAdd A (matSub B A) = B := by
  funext i j
  simp only [matAdd, matSub, rSub]
  rw [R.add_comm (B i j), ← R.add_assoc, r_add_right_neg, R.zero_add]

/-! ## Part 1: Baez–Crans 2-Category of 2-Term Complexes -/

private theorem baez_crans_vertical
    (Ea Eb : TwoTermComplex R) (f g p : ChainMap Ea Eb) (h1 h2 : Mat R Eb.r2 Ea.r1) :
    IsChainHomotopy f f (matZero R Eb.r2 Ea.r1) ∧
    (IsChainHomotopy f g h1 → IsChainHomotopy g f (matNeg h1)) ∧
    (IsChainHomotopy f g h1 → IsChainHomotopy g p h2 →
      IsChainHomotopy f p (matAdd h1 h2)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rw [matSub_self, matMul_zero_left]
    · rw [matSub_self, matMul_zero_right]
  · rintro ⟨h2eq, h1eq⟩
    constructor
    · rw [matMul_neg_left, ← h2eq]
      funext i j; simp only [matNeg, matSub, r_neg_sub]
    · rw [matMul_neg_right, ← h1eq]
      funext i j; simp only [matNeg, matSub, r_neg_sub]
  · rintro ⟨h2a, h1a⟩ ⟨h2b, h1b⟩
    constructor
    · rw [matMul_add_left, ← h2a, ← h2b]
      funext i j; simp only [matAdd, matSub, r_sub_add_sub]
    · rw [matMul_add_right, ← h1a, ← h1b]
      funext i j; simp only [matAdd, matSub, r_sub_add_sub]

private theorem baez_crans_horizontal
    (Ea Eb Ec : TwoTermComplex R)
    (f g p : ChainMap Ea Eb) (f' g' p' : ChainMap Eb Ec)
    (h1 h2 : Mat R Eb.r2 Ea.r1) (k1 k2 : Mat R Ec.r2 Eb.r1)
    (hh1 : IsChainHomotopy f g h1) (hk1 : IsChainHomotopy f' g' k1) :
    hComp f' g k1 h1 = matAdd (matMul g'.f2 h1) (matMul k1 f.f1) ∧
    IsChainHomotopy (chainMapComp f' f) (chainMapComp g' g) (hComp f' g k1 h1) ∧
    (IsChainHomotopy g p h2 → IsChainHomotopy g' p' k2 →
      hComp f' p (matAdd k1 k2) (matAdd h1 h2) =
        matAdd (hComp f' g k1 h1) (hComp g' p k2 h2)) := by
  have halt : hComp f' g k1 h1 = matAdd (matMul g'.f2 h1) (matMul k1 f.f1) := by
    apply (matSub_eq_zero_iff _ _).mp
    simp only [hComp]
    have hrearr :
        matSub (matAdd (matMul f'.f2 h1) (matMul k1 g.f1))
               (matAdd (matMul g'.f2 h1) (matMul k1 f.f1)) =
        matSub (matMul k1 (matSub g.f1 f.f1)) (matMul (matSub g'.f2 f'.f2) h1) := by
      rw [matMul_sub_right, matMul_sub_left]
      funext i j
      simp only [matAdd, matSub, rSub, r_neg_add, r_neg_neg]
      rw [r_add_add_add_comm, R.add_comm (matMul f'.f2 h1 i j) (R.neg (matMul g'.f2 h1 i j)),
          R.add_comm]
    rw [hrearr, hh1.2, hk1.1, ← matMul_assoc, matSub_self]
  refine ⟨halt, ?_, ?_⟩
  · constructor
    · simp only [chainMapComp, hComp]
      rw [matMul_add_left, matMul_assoc, ← hh1.1, matMul_assoc, g.comm, ← matMul_assoc, ← hk1.1,
          matMul_sub_right, matMul_sub_left]
      funext i j
      simp only [matAdd, matSub, r_sub_add_sub]
    · simp only [chainMapComp]
      rw [halt, matMul_add_right, ← matMul_assoc, ← g'.comm, matMul_assoc, ← hh1.2,
          ← matMul_assoc, ← hk1.2, matMul_sub_right, matMul_sub_left]
      funext i j
      simp only [matAdd, matSub]
      rw [R.add_comm, r_sub_add_sub]
  · intro hh2 _
    simp only [hComp]
    rw [matMul_add_right, matMul_add_left]
    have hmid : matAdd (matMul f'.f2 h2) (matMul k1 p.f1) =
                matAdd (matMul k1 g.f1) (matMul g'.f2 h2) := by
      have hp1 : p.f1 = matAdd g.f1 (matSub p.f1 g.f1) := (matAdd_sub_cancel g.f1 p.f1).symm
      have hg'2 : g'.f2 = matAdd f'.f2 (matSub g'.f2 f'.f2) := (matAdd_sub_cancel f'.f2 g'.f2).symm
      rw [hp1, matMul_add_right, hh2.2, ← matMul_assoc, ← hk1.1]
      conv => rhs; rw [hg'2]
      rw [matMul_add_left]
      funext i j
      simp only [matAdd]
      rw [← R.add_assoc, R.add_comm (matMul f'.f2 h2 i j) (matMul k1 g.f1 i j), R.add_assoc]
    funext i j
    have hm := congrFun (congrFun hmid i) j
    simp only [matAdd] at hm ⊢
    rw [R.add_assoc, ← R.add_assoc (matMul f'.f2 h2 i j), hm,
        R.add_assoc (matMul k1 g.f1 i j), ← R.add_assoc]

/-! ## Part 2: `End•(E)` & Rank-`ρ` Block Characterizations -/

private theorem endDiff0_comp_neg1 (E : TwoTermComplex R) (h : Mat R E.r2 E.r1) :
    endDiff0 E (endDiffNeg1 E h) = matZero R E.r1 E.r2 := by
  simp only [endDiff0, endDiffNeg1, matMul_assoc, matSub_self]

private theorem endDiffNeg1_zero_iff (E : TwoTermComplex R) (h : Mat R E.r2 E.r1) :
    endDiffNeg1 E h = (matZero R E.r2 E.r2, matZero R E.r1 E.r1) ↔
      IsChainHomotopy (chainMapId E) (chainMapId E) h := by
  simp only [endDiffNeg1, IsChainHomotopy, chainMapId, matSub_self, Prod.mk.injEq]
  exact ⟨fun ⟨h2, h1⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨h2.symm, h1.symm⟩⟩

private theorem endDiff0_zero_iff (E : TwoTermComplex R)
    (A2 : Mat R E.r2 E.r2) (A1 : Mat R E.r1 E.r1) :
    endDiff0 E (A2, A1) = matZero R E.r1 E.r2 ↔ matMul A1 E.d = matMul E.d A2 :=
  matSub_eq_zero_iff (matMul A1 E.d) (matMul E.d A2)

private theorem matMul_stdD_right {m r1 r2 ρ : Nat} (hr1 : ρ ≤ r1)
    (A : Mat R m r1) (i : Fin m) (j : Fin r2) :
    matMul A (fun (a : Fin r1) (b : Fin r2) => if a.val = b.val ∧ a.val < ρ then R.one else R.zero) i j =
      if hj : j.val < ρ then A i ⟨j.val, Nat.lt_of_lt_of_le hj hr1⟩ else R.zero := by
  simp only [matMul]
  by_cases hj : j.val < ρ
  · simp only [hj, dite_true]
    let idx : Fin r1 := ⟨j.val, Nat.lt_of_lt_of_le hj hr1⟩
    rw [finSum_single r1 idx]
    · simp only [idx, hj, and_self, ite_true, R.mul_one]
    · intro t ht
      have hne : ¬ (t.val = j.val ∧ t.val < ρ) := by
        intro ⟨heq, _⟩; exact ht (Fin.ext heq)
      simp only [hne, ite_false, r_mul_zero]
  · simp only [hj, dite_false]
    apply finSum_zero
    intro t
    have hne : ¬ (t.val = j.val ∧ t.val < ρ) := by
      intro ⟨heq, hlt⟩; exact hj (heq ▸ hlt)
    simp only [hne, ite_false, r_mul_zero]

private theorem matMul_stdD_left {n r1 r2 ρ : Nat} (hr2 : ρ ≤ r2)
    (B : Mat R r2 n) (i : Fin r1) (j : Fin n) :
    matMul (fun (a : Fin r1) (b : Fin r2) => if a.val = b.val ∧ a.val < ρ then R.one else R.zero) B i j =
      if hi : i.val < ρ then B ⟨i.val, Nat.lt_of_lt_of_le hi hr2⟩ j else R.zero := by
  simp only [matMul]
  by_cases hi : i.val < ρ
  · simp only [hi, dite_true]
    let idx : Fin r2 := ⟨i.val, Nat.lt_of_lt_of_le hi hr2⟩
    rw [finSum_single r2 idx]
    · simp only [idx, and_self, ite_true, R.one_mul]
    · intro t ht
      have hne : i.val ≠ t.val := fun heq => ht (Fin.ext heq.symm)
      simp only [hne, false_and, ite_false, r_zero_mul]
  · simp only [hi, dite_false]
    apply finSum_zero
    intro t
    simp only [and_false, ite_false, r_zero_mul]

private theorem stdRankDiff_blocks (r1 r2 ρ : Nat) (hr1 : ρ ≤ r1) (hr2 : ρ ≤ r2) :
    let E := stdRankDiff R r1 r2 ρ
    (∀ h : Mat R r2 r1,
      endDiffNeg1 E h = (matZero R r2 r2, matZero R r1 r1) ↔
        ∀ (i : Fin r2) (j : Fin r1), (i.val < ρ ∨ j.val < ρ) → h i j = R.zero) ∧
    (∀ (A2 : Mat R r2 r2) (A1 : Mat R r1 r1),
      (∃ h : Mat R r2 r1, endDiffNeg1 E h = (A2, A1)) ↔
        endDiff0 E (A2, A1) = matZero R r1 r2 ∧
        (∀ (i j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → A2 i j = R.zero) ∧
        (∀ (i j : Fin r1), ρ ≤ i.val → ρ ≤ j.val → A1 i j = R.zero)) ∧
    (∀ M : Mat R r1 r2,
      (∃ A : Mat R r2 r2 × Mat R r1 r1, endDiff0 E A = M) ↔
        ∀ (i : Fin r1) (j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → M i j = R.zero) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [endDiffNeg1, stdRankDiff, Prod.mk.injEq]
    constructor
    · rintro ⟨h2, h1⟩ i j (hi | hj)
      · have := congrFun (congrFun h1 ⟨i.val, Nat.lt_of_lt_of_le hi hr1⟩) j
        rw [matMul_stdD_left hr2] at this
        simpa only [hi, dite_true, matZero] using this
      · have := congrFun (congrFun h2 i) ⟨j.val, Nat.lt_of_lt_of_le hj hr2⟩
        rw [matMul_stdD_right hr1] at this
        simpa only [hj, dite_true, matZero] using this
    · intro h0
      constructor
      · funext i j
        rw [matMul_stdD_right hr1]
        by_cases hj : j.val < ρ
        · simp only [hj, dite_true, matZero]
          exact h0 i ⟨j.val, Nat.lt_of_lt_of_le hj hr1⟩ (Or.inr hj)
        · simp only [hj, dite_false, matZero]
      · funext i j
        rw [matMul_stdD_left hr2]
        by_cases hi : i.val < ρ
        · simp only [hi, dite_true, matZero]
          exact h0 ⟨i.val, Nat.lt_of_lt_of_le hi hr2⟩ j (Or.inl hi)
        · simp only [hi, dite_false, matZero]
  · intro A2 A1
    constructor
    · rintro ⟨h, hh⟩
      have hker : endDiff0 (stdRankDiff R r1 r2 ρ) (A2, A1) = matZero R r1 r2 := by
        have h0 := endDiff0_comp_neg1 (stdRankDiff R r1 r2 ρ) h
        rw [hh] at h0
        exact h0
      simp only [endDiffNeg1, stdRankDiff, Prod.mk.injEq] at hh
      refine ⟨hker, ?_, ?_⟩
      · intro i j _ hj
        rw [← hh.1, matMul_stdD_right hr1]
        have hnot : ¬ j.val < ρ := Nat.not_lt.mpr hj
        simp only [hnot, dite_false]
      · intro i j hi _
        rw [← hh.2, matMul_stdD_left hr2]
        have hnot : ¬ i.val < ρ := Nat.not_lt.mpr hi
        simp only [hnot, dite_false]
    · rintro ⟨hker, hA2, hA1⟩
      have hcomm := (endDiff0_zero_iff (stdRankDiff R r1 r2 ρ) A2 A1).mp hker
      simp only [stdRankDiff] at hcomm
      let h : Mat R r2 r1 := fun i j =>
        if hj : j.val < ρ then A2 i ⟨j.val, Nat.lt_of_lt_of_le hj hr2⟩
        else if hi : i.val < ρ then A1 ⟨i.val, Nat.lt_of_lt_of_le hi hr1⟩ j
        else R.zero
      refine ⟨h, ?_⟩
      simp only [endDiffNeg1, stdRankDiff, Prod.mk.injEq]
      constructor
      · funext i j
        rw [matMul_stdD_right hr1]
        by_cases hj : j.val < ρ
        · simp only [hj, dite_true, h]
        · simp only [hj, dite_false]
          by_cases hi : i.val < ρ
          · have hc := congrFun (congrFun hcomm ⟨i.val, Nat.lt_of_lt_of_le hi hr1⟩) j
            rw [matMul_stdD_right hr1, matMul_stdD_left hr2] at hc
            simp only [hj, hi, dite_false, dite_true] at hc
            exact hc
          · exact (hA2 i j (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj)).symm
      · funext i j
        rw [matMul_stdD_left hr2]
        by_cases hi : i.val < ρ
        · simp only [hi, dite_true, h]
          by_cases hj : j.val < ρ
          · simp only [hj, dite_true]
            have hc := congrFun (congrFun hcomm i) ⟨j.val, Nat.lt_of_lt_of_le hj hr2⟩
            rw [matMul_stdD_right hr1, matMul_stdD_left hr2] at hc
            simp only [hi, hj, dite_true] at hc
            exact hc.symm
          · simp only [hj, dite_false]
        · simp only [hi, dite_false]
          by_cases hj : j.val < ρ
          · have hc := congrFun (congrFun hcomm i) ⟨j.val, Nat.lt_of_lt_of_le hj hr2⟩
            rw [matMul_stdD_right hr1, matMul_stdD_left hr2] at hc
            simp only [hi, hj, dite_false, dite_true] at hc
            exact hc.symm
          · exact (hA1 i j (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj)).symm
  · intro M
    constructor
    · rintro ⟨⟨A2, A1⟩, hM⟩ i j hi hj
      rw [← hM]
      simp only [endDiff0, stdRankDiff, matSub]
      rw [matMul_stdD_right hr1, matMul_stdD_left hr2]
      have hni : ¬ i.val < ρ := Nat.not_lt.mpr hi
      have hnj : ¬ j.val < ρ := Nat.not_lt.mpr hj
      simp only [hni, hnj, dite_false, r_sub_self]
    · intro hM
      let A1 : Mat R r1 r1 := fun i j =>
        if hj : j.val < ρ then M i ⟨j.val, Nat.lt_of_lt_of_le hj hr2⟩ else R.zero
      let A2 : Mat R r2 r2 := fun i j =>
        if hi : i.val < ρ then
          if j.val < ρ then R.zero else R.neg (M ⟨i.val, Nat.lt_of_lt_of_le hi hr1⟩ j)
        else R.zero
      refine ⟨(A2, A1), ?_⟩
      simp only [endDiff0, stdRankDiff]
      funext i j
      simp only [matSub]
      rw [matMul_stdD_right hr1, matMul_stdD_left hr2]
      by_cases hj : j.val < ρ
      · by_cases hi : i.val < ρ
        · simp only [hj, hi, dite_true, A1, A2, ite_true, r_sub_zero]
        · simp only [hj, hi, dite_true, dite_false, A1, r_sub_zero]
      · by_cases hi : i.val < ρ
        · simp only [hj, hi, dite_false, dite_true, A2, ite_false, r_zero_sub, r_neg_neg]
        · simp only [hj, hi, dite_false, r_sub_self]
          exact (hM i j (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj)).symm

end RingMat

/-! ## Part 3: Alternating Stacky Dimension & Strict Separation -/

private theorem stacky_dim_formula (r1 r2 ρ : Nat) (hr1 : ρ ≤ r1) (hr2 : ρ ≤ r2) :
    let hNeg1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
    let h0 : Int := ((r1 - ρ : Nat) : Int) * ((r1 - ρ : Nat) : Int) +
                    ((r2 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
    let h1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
    h1 - h0 + hNeg1 = -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) ∧
    (r1 ≠ r2 → h1 - h0 + hNeg1 < 0 ∧ h1 + h0 + hNeg1 ≥ 0 ∧ h1 - h0 + hNeg1 ≠ h1 + h0 + hNeg1) := by
  dsimp only
  let a : Int := ((r1 - ρ : Nat) : Int)
  let b : Int := ((r2 - ρ : Nat) : Int)
  change a * b - (a * a + b * b) + a * b =
      -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) ∧
    (r1 ≠ r2 →
      a * b - (a * a + b * b) + a * b < 0 ∧
      a * b + (a * a + b * b) + a * b ≥ 0 ∧
      a * b - (a * a + b * b) + a * b ≠ a * b + (a * a + b * b) + a * b)
  have hab : a - b = (r1 : Int) - (r2 : Int) := by
    have ha : a = (r1 : Int) - (ρ : Int) := Int.ofNat_sub hr1
    have hb : b = (r2 : Int) - (ρ : Int) := Int.ofNat_sub hr2
    omega
  have halt : a * b - (a * a + b * b) + a * b = -((a - b) * (a - b)) := by
    have h1 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have hcomm : b * a = a * b := Int.mul_comm b a
    rw [h1, hcomm]
    omega
  have hmain : a * b - (a * a + b * b) + a * b =
      -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) := by
    rw [halt, hab]
  refine ⟨hmain, ?_⟩
  intro hne
  have hd_ne : (r1 : Int) - (r2 : Int) ≠ 0 := by omega
  have hsq_pos : ((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int)) > 0 := by
    rcases Int.lt_trichotomy ((r1 : Int) - (r2 : Int)) 0 with hlt | heq | hgt
    · have hpos : -((r1 : Int) - (r2 : Int)) > 0 := by omega
      have hm := Int.mul_pos hpos hpos
      rw [Int.neg_mul_neg] at hm
      exact hm
    · exact False.elim (hd_ne heq)
    · exact Int.mul_pos hgt hgt
  have hplus_nonneg : a * b + (a * a + b * b) + a * b ≥ 0 := by
    have hsum : a * b + (a * a + b * b) + a * b = (a + b) * (a + b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
      omega
    rw [hsum]
    have ha0 : a ≥ 0 := Int.natCast_nonneg _
    have hb0 : b ≥ 0 := Int.natCast_nonneg _
    exact Int.mul_nonneg (by omega) (by omega)
  refine ⟨by omega, hplus_nonneg, by omega⟩

/-! ## Part 4: Kapranov–Voevodsky `Vect^k` Invertibility & Diagonal 2-Automorphisms -/

private theorem finNatSum_zero (n : Nat) (f : Fin n → Nat) (hf : ∀ t, f t = 0) :
    finNatSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finNatSum, ih (fun t => f t.castSucc) (fun t => hf t.castSucc), hf (Fin.last k)]

private theorem finNatSum_single (n : Nat) (idx : Fin n) (f : Fin n → Nat)
    (hf : ∀ t : Fin n, t ≠ idx → f t = 0) :
    finNatSum n f = f idx := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    simp only [finNatSum]
    by_cases hlast : idx.val = k
    · have hidx : idx = Fin.last k := Fin.ext hlast
      subst hidx
      have hpre : finNatSum k (fun t => f t.castSucc) = 0 := by
        apply finNatSum_zero
        intro t
        apply hf t.castSucc
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        have ht := t.isLt
        omega
      rw [hpre, Nat.zero_add]
    · have hlt : idx.val < k := by have := idx.isLt; omega
      let idx' : Fin k := ⟨idx.val, hlt⟩
      have hcast : idx'.castSucc = idx := Fin.ext rfl
      have hlast0 : f (Fin.last k) = 0 := by
        apply hf (Fin.last k)
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_last] at hval
        exact hlast hval.symm
      rw [hlast0, Nat.add_zero]
      have hpre := ih idx' (fun t => f t.castSucc) (fun t ht => by
        apply hf t.castSucc
        intro h
        apply ht
        apply Fin.ext
        have hval := congrArg Fin.val h
        simp only [Fin.val_castSucc] at hval
        exact hval)
      rw [hpre, hcast]

private theorem finNatSum_le (n : Nat) (f : Fin n → Nat) (t : Fin n) :
    f t ≤ finNatSum n f := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    simp only [finNatSum]
    by_cases hlast : t.val = k
    · have ht : t = Fin.last k := Fin.ext hlast
      subst ht
      exact Nat.le_add_left _ _
    · have hlt : t.val < k := by have := t.isLt; omega
      let t' : Fin k := ⟨t.val, hlt⟩
      have hle := ih (fun s => f s.castSucc) t'
      have hcast : t'.castSucc = t := Fin.ext rfl
      rw [hcast] at hle
      exact Nat.le_trans hle (Nat.le_add_right _ _)

private def findOneNat : (n : Nat) → (f : Fin n → Nat) → finNatSum n f = 1 →
    { j : Fin n // f j = 1 }
  | 0, _, h => by simp only [finNatSum] at h; omega
  | k + 1, f, h =>
    if hlast : f (Fin.last k) = 1 then
      ⟨Fin.last k, hlast⟩
    else
      let hpre : finNatSum k (fun t => f t.castSucc) = 1 := by
        simp only [finNatSum] at h
        omega
      let ⟨j, hj⟩ := findOneNat k (fun t => f t.castSucc) hpre
      ⟨j.castSucc, hj⟩

private theorem nat_mul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  match a, b with
  | 0, _ => rw [Nat.zero_mul] at h; omega
  | _, 0 => rw [Nat.mul_zero] at h; omega
  | 1, b => rw [Nat.one_mul] at h; exact ⟨rfl, h⟩
  | a + 2, b + 1 =>
    rw [Nat.mul_succ] at h
    omega

private theorem natMat_invertible_iff_perm (k : Nat) (M : NatMat k k) :
    (∃ N : NatMat k k, natMatMul M N = natMatId k ∧ natMatMul N M = natMatId k) ↔
      IsPermMat k M := by
  constructor
  · rintro ⟨N, hMN, hNM⟩
    have hdiagMN : ∀ i : Fin k, finNatSum k (fun t => M i t * N t i) = 1 := by
      intro i
      have h := congrFun (congrFun hMN i) i
      simpa only [natMatMul, natMatId, ite_true] using h
    have hdiagNM : ∀ j : Fin k, finNatSum k (fun t => N j t * M t j) = 1 := by
      intro j
      have h := congrFun (congrFun hNM j) j
      simpa only [natMatMul, natMatId, ite_true] using h
    let σ : Fin k → Fin k := fun i => (findOneNat k (fun t => M i t * N t i) (hdiagMN i)).val
    let τ : Fin k → Fin k := fun j => (findOneNat k (fun t => N j t * M t j) (hdiagNM j)).val
    have hσ_mul : ∀ i : Fin k, M i (σ i) * N (σ i) i = 1 :=
      fun i => (findOneNat k (fun t => M i t * N t i) (hdiagMN i)).property
    have hτ_mul : ∀ j : Fin k, N j (τ j) * M (τ j) j = 1 :=
      fun j => (findOneNat k (fun t => N j t * M t j) (hdiagNM j)).property
    have hMσ : ∀ i : Fin k, M i (σ i) = 1 := fun i => (nat_mul_eq_one (hσ_mul i)).1
    have hNσ : ∀ i : Fin k, N (σ i) i = 1 := fun i => (nat_mul_eq_one (hσ_mul i)).2
    have hNτ : ∀ j : Fin k, N j (τ j) = 1 := fun j => (nat_mul_eq_one (hτ_mul j)).1
    have hMτ : ∀ j : Fin k, M (τ j) j = 1 := fun j => (nat_mul_eq_one (hτ_mul j)).2
    have hτσ : ∀ i : Fin k, τ (σ i) = i := by
      intro i
      by_cases heq : τ (σ i) = i
      · exact heq
      · exfalso
        have hzero := congrFun (congrFun hMN (τ (σ i))) i
        have hne : (τ (σ i)).val ≠ i.val := fun h => heq (Fin.ext h)
        simp only [natMatMul, natMatId, hne, ite_false] at hzero
        have hle := finNatSum_le k (fun t => M (τ (σ i)) t * N t i) (σ i)
        rw [hMτ (σ i), hNσ i, hzero] at hle
        omega
    have hστ : ∀ j : Fin k, σ (τ j) = j := by
      intro j
      by_cases heq : σ (τ j) = j
      · exact heq
      · exfalso
        have hzero := congrFun (congrFun hNM j) (σ (τ j))
        have hne : j.val ≠ (σ (τ j)).val := fun h => heq (Fin.ext h.symm)
        simp only [natMatMul, natMatId, hne, ite_false] at hzero
        have hle := finNatSum_le k (fun t => N j t * M t (σ (τ j))) (τ j)
        rw [hNτ j, hMσ (τ j), hzero] at hle
        omega
    refine ⟨σ, τ, hτσ, hστ, ?_⟩
    funext i j
    simp only [permMat]
    by_cases hij : j = σ i
    · subst hij; simp only [ite_true, hMσ]
    · simp only [hij, ite_false]
      have hne : i.val ≠ (τ j).val := by
        intro h
        have hi : i = τ j := Fin.ext h
        apply hij
        rw [hi, hστ]
      have hzero := congrFun (congrFun hMN i) (τ j)
      simp only [natMatMul, natMatId, hne, ite_false] at hzero
      have hle := finNatSum_le k (fun t => M i t * N t (τ j)) j
      rw [hNτ j, Nat.mul_one, hzero] at hle
      omega
  · rintro ⟨σ, τ, hτσ, hστ, rfl⟩
    refine ⟨permMat τ, ?_, ?_⟩
    · funext i j
      simp only [natMatMul, permMat, natMatId]
      rw [finNatSum_single k (σ i)]
      · by_cases hij : i.val = j.val
        · have heq : i = j := Fin.ext hij
          subst heq
          simp only [hτσ, ite_true, Nat.mul_one]
        · have hne : j ≠ τ (σ i) := by rw [hτσ]; intro h; exact hij (congrArg Fin.val h).symm
          simp only [hij, hne, ite_false, Nat.mul_zero]
      · intro t ht
        simp only [ht, ite_false, Nat.zero_mul]
    · funext i j
      simp only [natMatMul, permMat, natMatId]
      rw [finNatSum_single k (τ i)]
      · by_cases hij : i.val = j.val
        · have heq : i = j := Fin.ext hij
          subst heq
          simp only [hστ, ite_true, Nat.mul_one]
        · have hne : j ≠ σ (τ i) := by rw [hστ]; intro h; exact hij (congrArg Fin.val h).symm
          simp only [hij, hne, ite_false, Nat.mul_zero]
      · intro t ht
        simp only [ht, ite_false, Nat.zero_mul]

private theorem diagMat_mul_and_units (R : AssocRing) (k : Nat) (a b : Fin k → R.Carrier) :
    matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) ∧
    ((∀ i : Fin k, R.mul (a i) (b i) = R.one ∧ R.mul (b i) (a i) = R.one) ↔
      matMul (diagMat a) (diagMat b) = matId R k ∧
      matMul (diagMat b) (diagMat a) = matId R k) := by
  have hmul : ∀ u v : Fin k → R.Carrier,
      matMul (diagMat u) (diagMat v) = diagMat (fun i => R.mul (u i) (v i)) := by
    intro u v
    funext i j
    simp only [matMul, diagMat]
    rw [finSum_single k i]
    · by_cases hij : i.val = j.val
      · simp only [hij, ite_true]
      · simp only [hij, ite_false, r_mul_zero]
    · intro t ht
      have hne : i.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp only [hne, ite_false, r_zero_mul]
  refine ⟨hmul a b, ?_⟩
  rw [hmul a b, hmul b a]
  constructor
  · intro h
    constructor <;> (funext i j; simp only [diagMat, matId]; split)
    · exact (h i).1
    · rfl
    · exact (h i).2
    · rfl
  · rintro ⟨hab, hba⟩ i
    have h1 := congrFun (congrFun hab i) i
    have h2 := congrFun (congrFun hba i) i
    simp only [diagMat, matId, ite_true] at h1 h2
    exact ⟨h1, h2⟩

end OMA.P_mo_376130

theorem OMA.solution : type_of% @OMA.S_mo_376130.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    exact ⟨OMA.P_mo_376130.baez_crans_vertical, OMA.P_mo_376130.baez_crans_horizontal⟩
  · intro R
    refine ⟨fun E h => ⟨OMA.P_mo_376130.endDiff0_comp_neg1 E h,
                        OMA.P_mo_376130.endDiffNeg1_zero_iff E h⟩,
            OMA.P_mo_376130.endDiff0_zero_iff,
            OMA.P_mo_376130.stdRankDiff_blocks⟩
  · exact OMA.P_mo_376130.stacky_dim_formula
  · exact ⟨OMA.P_mo_376130.natMat_invertible_iff_perm,
           OMA.P_mo_376130.diagMat_mul_and_units⟩
