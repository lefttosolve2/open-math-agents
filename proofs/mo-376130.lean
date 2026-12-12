import OMAStatements.S_mo_376130
import Mathlib

-- Problem: mo-376130
-- Upstream: https://mathoverflow.net/questions/376130
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_376130
namespace OMA.Aux_mo_376130

variable {R : AssocRing} {m n k l : ℕ}

local instance ringInst (R : AssocRing) : Ring R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

lemma fs (f : Fin n → R.Carrier) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma mm (A : Mat R m k) (B : Mat R k n) (i : Fin m) (j : Fin n) :
    matMul A B i j = ∑ t, A i t * B t j := fs _

lemma assoc (A : Mat R m k) (B : Mat R k l) (C : Mat R l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [mm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma am (A B : Mat R m k) (C : Mat R k n) :
    matMul (A + B) C = matMul A C + matMul B C := by
  funext i j
  simp [mm, add_mul, Finset.sum_add_distrib]

lemma ma (A : Mat R m k) (B C : Mat R k n) :
    matMul A (B + C) = matMul A B + matMul A C := by
  funext i j
  simp [mm, mul_add, Finset.sum_add_distrib]

lemma zm (A : Mat R k n) : matMul (0 : Mat R m k) A = 0 := by
  funext i j
  simp [mm]

lemma mz (A : Mat R m k) : matMul A (0 : Mat R k n) = 0 := by
  funext i j
  simp [mm]

lemma nm (A : Mat R m k) (B : Mat R k n) : matMul (-A) B = -matMul A B := by
  funext i j
  simp [mm, Finset.sum_neg_distrib]

lemma mn (A : Mat R m k) (B : Mat R k n) : matMul A (-B) = -matMul A B := by
  funext i j
  simp [mm, Finset.sum_neg_distrib]

lemma sub (A B : Mat R m n) : matSub A B = A - B := rfl
lemma plus (A B : Mat R m n) : matAdd A B = A + B := rfl
lemma minus (A : Mat R m n) : matNeg A = -A := rfl
lemma z (R : AssocRing) (m n : ℕ) : matZero R m n = 0 := rfl

lemma chains :
    ∀ (R : AssocRing),
      (∀ (Ea Eb : TwoTermComplex R) (f g p : ChainMap Ea Eb) (h1 h2 : Mat R Eb.r2 Ea.r1),
        IsChainHomotopy f f (matZero R Eb.r2 Ea.r1) ∧
        (IsChainHomotopy f g h1 → IsChainHomotopy g f (matNeg h1)) ∧
        (IsChainHomotopy f g h1 → IsChainHomotopy g p h2 →
          IsChainHomotopy f p (matAdd h1 h2))) ∧
      (∀ (Ea Eb Ec : TwoTermComplex R)
         (f g p : ChainMap Ea Eb) (f' g' p' : ChainMap Eb Ec)
         (h1 h2 : Mat R Eb.r2 Ea.r1) (k1 k2 : Mat R Ec.r2 Eb.r1),
        IsChainHomotopy f g h1 → IsChainHomotopy f' g' k1 →
        hComp f' g k1 h1 = matAdd (matMul g'.f2 h1) (matMul k1 f.f1) ∧
        IsChainHomotopy (chainMapComp f' f) (chainMapComp g' g) (hComp f' g k1 h1) ∧
        (IsChainHomotopy g p h2 → IsChainHomotopy g' p' k2 →
          hComp f' p (matAdd k1 k2) (matAdd h1 h2) =
            matAdd (hComp f' g k1 h1) (hComp g' p k2 h2))) := by
  intro R
  constructor
  · intro a b f g p h k
    simp only [IsChainHomotopy, sub, plus, minus, z, zm, mz, nm, mn, am, ma]
    refine ⟨⟨sub_self _, sub_self _⟩, ?_, ?_⟩
    · rintro ⟨u,v⟩
      rw [← u, ← v, neg_sub, neg_sub]
      exact ⟨rfl,rfl⟩
    · rintro ⟨u,v⟩ ⟨w,x⟩
      rw [← u, ← v, ← w, ← x]
      constructor <;> abel
  · intro a b c f g p F G P h t k s H K
    simp only [IsChainHomotopy, sub, hComp, plus, chainMapComp] at H K ⊢
    obtain ⟨u,v⟩ := H
    obtain ⟨w,x⟩ := K
    replace u := sub_eq_iff_eq_add.mp u
    replace v := sub_eq_iff_eq_add.mp v
    replace w := sub_eq_iff_eq_add.mp w
    replace x := sub_eq_iff_eq_add.mp x
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [v, w, ma, am, assoc]
      abel
    · rw [w, am, assoc, ← g.comm, am, assoc, assoc, u, ma]
      abel
    · rw [x, am, assoc, ma c.d, v, ma F.f1, ← assoc F.f1 b.d, F.comm, assoc]
      abel
    · intro T _
      rw [sub_eq_iff_eq_add.mp T.2, w]
      simp only [ma, am, assoc]
      abel

abbrev D (R : AssocRing) (m n r : ℕ) : Mat R m n := (stdRankDiff R m n r).d

lemma rightD (A : Mat R m n) (r : ℕ) (hr : r ≤ n) (i : Fin m) (j : Fin k) :
    matMul A (D R n k r) i j =
      if h : j.val < r then A i ⟨j.val, h.trans_le hr⟩ else 0 := by
  rw [mm]
  change (∑ t : Fin n, A i t * (if t.val = j.val ∧ t.val < r then 1 else 0)) = _
  split
  next h =>
    rw [Finset.sum_eq_single (⟨j.val, h.trans_le hr⟩ : Fin n)]
    · simp [h]
    · intro t _ ht
      simp [show t.val ≠ j.val from fun e => ht (Fin.ext e)]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg (by omega), mul_zero]

lemma leftD (A : Mat R n m) (r : ℕ) (hr : r ≤ n) (i : Fin k) (j : Fin m) :
    matMul (D R k n r) A i j =
      if h : i.val < r then A ⟨i.val, h.trans_le hr⟩ j else 0 := by
  rw [mm]
  change (∑ t : Fin n, (if i.val = t.val ∧ i.val < r then 1 else 0) * A t j) = _
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val, h.trans_le hr⟩ : Fin n)]
    · simp [h]
    · intro t _ ht
      simp [show i.val ≠ t.val from fun e => ht (Fin.ext e.symm)]
    · simp
  next h => simp [h]

lemma diff :
    ∀ (R : AssocRing),
      (∀ (E : TwoTermComplex R) (h : Mat R E.r2 E.r1),
        endDiff0 E (endDiffNeg1 E h) = matZero R E.r1 E.r2 ∧
        (endDiffNeg1 E h = (matZero R E.r2 E.r2, matZero R E.r1 E.r1) ↔
          IsChainHomotopy (chainMapId E) (chainMapId E) h)) ∧
      (∀ (E : TwoTermComplex R) (A2 : Mat R E.r2 E.r2) (A1 : Mat R E.r1 E.r1),
        endDiff0 E (A2, A1) = matZero R E.r1 E.r2 ↔ matMul A1 E.d = matMul E.d A2) ∧
      (∀ (r1 r2 ρ : Nat), ρ ≤ r1 → ρ ≤ r2 →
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
            ∀ (i : Fin r1) (j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → M i j = R.zero)) := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · intro E h
    simp only [endDiff0, endDiffNeg1, sub, z, assoc, sub_self, Prod.mk.injEq,
      IsChainHomotopy]
    exact ⟨trivial, and_congr eq_comm eq_comm⟩
  · intro E A B
    simp only [endDiff0, sub, z, sub_eq_zero]
  intro a b r ha hb
  let d := D R a b r
  refine ⟨?_, ?_, ?_⟩
  · intro h
    change (matMul h d, matMul d h) = (0, 0) ↔
      ∀ i j, (i.val < r ∨ j.val < r) → h i j = 0
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨u,v⟩ i j (hi|hj)
      · have e := congrFun (congrFun v ⟨i.val, hi.trans_le ha⟩) j
        rw [leftD h r hb, dif_pos hi] at e
        exact e
      · have e := congrFun (congrFun u i) ⟨j.val, hj.trans_le hb⟩
        rw [rightD h r ha, dif_pos hj] at e
        exact e
    · intro H
      constructor
      · funext i j
        rw [rightD h r ha]
        split
        next hj => exact H _ _ (.inr hj)
        next => rfl
      · funext i j
        rw [leftD h r hb]
        split
        next hi => exact H _ _ (.inl hi)
        next => rfl
  · intro A B
    change (∃ h : Mat R b a, (matMul h d, matMul d h) = (A,B)) ↔
      matMul B d - matMul d A = 0 ∧
      (∀ i j, r ≤ i.val → r ≤ j.val → A i j = 0) ∧
      (∀ i j, r ≤ i.val → r ≤ j.val → B i j = 0)
    rw [sub_eq_zero]
    constructor
    · rintro ⟨h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨assoc _ _ _, ?_, ?_⟩
      · intro i j _ hj
        rw [rightD h r ha, dif_neg (not_lt.mpr hj)]
      · intro i j hi _
        rw [leftD h r hb, dif_neg (not_lt.mpr hi)]
    · rintro ⟨e,u,v⟩
      have E (i : Fin a) (j : Fin b) := congrFun (congrFun e i) j
      simp only [d, rightD B r ha, leftD A r hb] at E
      let h : Mat R b a := fun i j =>
        if hj : j.val < r then A i ⟨j.val, hj.trans_le hb⟩
        else if hi : i.val < r then B ⟨i.val, hi.trans_le ha⟩ j else 0
      refine ⟨h, Prod.ext ?_ ?_⟩
      · change matMul h d = A
        funext i j
        rw [rightD h r ha]
        split
        next hj => simp [h, hj]
        next hj =>
          by_cases hi : i.val < r
          · simpa [hi,hj] using E ⟨i.val, hi.trans_le ha⟩ j
          · exact (u i j (by omega) (by omega)).symm
      · change matMul d h = B
        funext i j
        rw [leftD h r hb]
        by_cases hj : j.val < r
        · simpa [h,hj] using (E i ⟨j.val, hj.trans_le hb⟩).symm
        · by_cases hi : i.val < r
          · simp [h,hi,hj]
          · rw [dif_neg hi, v i j (by omega) (by omega)]
  · intro M
    change (∃ P : Mat R b b × Mat R a a, matMul P.2 d - matMul d P.1 = M) ↔
      ∀ i j, r ≤ i.val → r ≤ j.val → M i j = 0
    constructor
    · rintro ⟨⟨A,B⟩,rfl⟩ i j hi hj
      change matMul B d i j - matMul d A i j = 0
      rw [rightD B r ha, leftD A r hb, dif_neg (not_lt.mpr hi), dif_neg (not_lt.mpr hj), sub_self]
    · intro H
      let A : Mat R b b := fun i j => if hi : i.val < r then
        if j.val < r then 0 else -M ⟨i.val, hi.trans_le ha⟩ j else 0
      let B : Mat R a a := fun i j => if hj : j.val < r then M i ⟨j.val, hj.trans_le hb⟩ else 0
      refine ⟨(A,B), ?_⟩
      funext i j
      change matMul B d i j - matMul d A i j = M i j
      rw [rightD B r ha, leftD A r hb]
      by_cases hi : i.val < r <;> by_cases hj : j.val < r <;> simp [A,B,hi,hj]
      exact (H i j (by omega) (by omega)).symm

lemma dims :
    ∀ (r1 r2 ρ : Nat), ρ ≤ r1 → ρ ≤ r2 →
      let hNeg1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      let h0 : Int := ((r1 - ρ : Nat) : Int) * ((r1 - ρ : Nat) : Int) +
                      ((r2 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      let h1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      h1 - h0 + hNeg1 = -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) ∧
      (r1 ≠ r2 → h1 - h0 + hNeg1 < 0 ∧ h1 + h0 + hNeg1 ≥ 0 ∧ h1 - h0 + hNeg1 ≠ h1 + h0 + hNeg1) := by
  intro a b r ha hb
  dsimp only
  have E : ((↑(a-r) : ℤ) * ↑(b-r)) - (↑(a-r) * (↑(a-r) : ℤ) + ↑(b-r) * (↑(b-r) : ℤ)) +
      ↑(a-r) * (↑(b-r) : ℤ) = -(((a : ℤ) - b) * (a - b : ℤ)) := by
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    ring
  refine ⟨E, ?_⟩
  intro h
  rw [E]
  have hp := mul_self_pos.mpr (show (a : ℤ) - b ≠ 0 by omega)
  have hn := neg_neg_of_pos hp
  refine ⟨hn, ?_, ne_of_lt (hn.trans_le ?_)⟩ <;> positivity

lemma ns (f : Fin k → ℕ) : finNatSum k f = ∑ i, f i := by
  induction k with
  | zero => simp [finNatSum]
  | succ k ih => rw [finNatSum, ih, Fin.sum_univ_castSucc]

lemma pm (s t : Fin k → Fin k) (h : ∀ i, t (s i) = i) :
    natMatMul (permMat s) (permMat t) = natMatId k := by
  funext i j
  unfold natMatMul
  rw [ns, Finset.sum_eq_single (s i)]
  · simp [permMat, natMatId, h, ← Fin.ext_iff, eq_comm]
  · intro j' _ hj
    simp [permMat,hj]
  · simp


lemma perms :
    ∀ (k : Nat) (M : NatMat k k),
        (∃ N : NatMat k k, natMatMul M N = natMatId k ∧ natMatMul N M = natMatId k) ↔
          IsPermMat k M := by
  intro k M
  constructor
  · rintro ⟨N, H, K⟩
    have row (i : Fin k) : ∑ j, M i j * N j i = 1 := by
      simpa [natMatMul, ns, natMatId] using congrFun (congrFun H i) i
    have ex (i : Fin k) : ∃ j, M i j = 1 ∧ N j i = 1 := by
      obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((row i).trans_ne one_ne_zero)
      have le := Finset.single_le_sum (f := fun t => M i t * N t i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [row] at le
      have e : M i j * N j i = 1 := by omega
      exact ⟨j, Nat.eq_one_of_mul_eq_one_right e, Nat.eq_one_of_mul_eq_one_left e⟩
    choose s hs ht using ex
    have off (i j : Fin k) (h : j ≠ s i) : M i j = 0 := by
      have e : ∑ t, N (s i) t * M t j = 0 := by
        simpa [natMatMul, ns, natMatId, show (s i).val ≠ j.val from
          fun a => h (Fin.ext a.symm)] using congrFun (congrFun K (s i)) j
      have le := Finset.single_le_sum (f := fun t => N (s i) t * M t j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [e, ht, one_mul] at le
      exact Nat.eq_zero_of_le_zero le
    have inj : Function.Injective s := by
      intro i j e
      by_contra h
      have zero : ∑ t, M i t * N t j = 0 := by
        simpa [natMatMul, ns, natMatId, show i.val ≠ j.val from
          fun a => h (Fin.ext a)] using congrFun (congrFun H i) j
      have le := Finset.single_le_sum (f := fun t => M i t * N t j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (s i))
      rw [zero, hs, e, ht] at le
      omega
    let p := Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj)
    refine ⟨s, p.symm, p.symm_apply_apply, p.apply_symm_apply, ?_⟩
    funext i j
    by_cases h : j = s i
    · simp [permMat,h,hs]
    · simp [permMat,h,off i j h]
  · rintro ⟨s,t,u,v,rfl⟩
    exact ⟨permMat t, pm s t u, pm t s v⟩

lemma dm (a b : Fin k → R.Carrier) :
    matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) := by
  funext i j
  rw [mm, Finset.sum_eq_single i]
  · by_cases h : i.val = j.val
    · simp [diagMat,h]; rfl
    · simp only [diagMat, if_neg h]
      exact mul_zero (a i)
  · intro t _ ht
    have e : i.val ≠ t.val := fun w => ht (Fin.ext w.symm)
    simp only [diagMat, if_neg e]
    exact zero_mul _
  · simp

lemma di (a : Fin k → R.Carrier) : diagMat a = matId R k ↔ ∀ i, a i = R.one := by
  constructor
  · intro h i
    simpa [diagMat,matId] using congrFun (congrFun h i) i
  · intro h
    funext i j
    simp [diagMat,matId,h]

lemma diags :
    ∀ (R : AssocRing) (k : Nat) (a b : Fin k → R.Carrier),
        matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) ∧
        ((∀ i : Fin k, R.mul (a i) (b i) = R.one ∧ R.mul (b i) (a i) = R.one) ↔
          matMul (diagMat a) (diagMat b) = matId R k ∧
          matMul (diagMat b) (diagMat a) = matId R k) := by
  intro R k a b
  rw [dm, dm, di, di, forall_and]
  exact ⟨rfl, Iff.rfl⟩

end OMA.Aux_mo_376130

open OMA.Aux_mo_376130

theorem OMA.solution : type_of% @OMA.S_mo_376130.main := by
  exact ⟨chains, diff, dims, perms, diags⟩
