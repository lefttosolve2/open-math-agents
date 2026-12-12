import OMAStatements.S_mo_376130
import Mathlib

open OMA.S_mo_376130

namespace OMA.P_mo_376130

open scoped BigOperators

local instance (R : AssocRing) : Ring R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

variable {R : AssocRing}

abbrev asMatrix (R : AssocRing) {a b : Nat} (A : Mat R a b) :
    Matrix (Fin a) (Fin b) R.Carrier := A

lemma sumRing (n : Nat) (f : Fin n → R.Carrier) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

@[local simp] lemma mulMatrix {m n p : Nat} (A : Mat R m n) (B : Mat R n p) :
    matMul A B = asMatrix R A * asMatrix R B := by
  funext i j
  exact sumRing n _

@[local simp] lemma subMatrix {m n : Nat} (A B : Mat R m n) :
    matSub A B = (A : Matrix (Fin m) (Fin n) R.Carrier) - B := by
  funext i j
  exact (sub_eq_add_neg (A i j) (B i j)).symm

@[local simp] lemma addMatrix {m n : Nat} (A B : Mat R m n) :
    matAdd A B = (A : Matrix (Fin m) (Fin n) R.Carrier) + B := rfl

@[local simp] lemma negMatrix {m n : Nat} (A : Mat R m n) :
    matNeg A = -(A : Matrix (Fin m) (Fin n) R.Carrier) := rfl

@[local simp] lemma zeroMatrix (m n : Nat) :
    matZero R m n = (0 : Matrix (Fin m) (Fin n) R.Carrier) := rfl

lemma productSub {m n p : Nat} (A A' : Matrix (Fin m) (Fin n) R.Carrier)
    (B B' : Matrix (Fin n) (Fin p) R.Carrier) :
    A' * B' - A * B = A * (B' - B) + (A' - A) * B' := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma swapHorizontal {a b c d : Nat}
    (F G : Matrix (Fin a) (Fin b) R.Carrier) (f g : Matrix (Fin c) (Fin d) R.Carrier)
    (D : Matrix (Fin c) (Fin b) R.Carrier) (k : Matrix (Fin a) (Fin c) R.Carrier)
    (h : Matrix (Fin b) (Fin d) R.Carrier)
    (hk : G - F = k * D) (hh : g - f = D * h) :
    F * h + k * g = G * h + k * f := by
  rw [sub_eq_iff_eq_add] at hk hh
  rw [hk, hh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma zeroDiff (E : TwoTermComplex R) (h : Mat R E.r2 E.r1) :
    endDiff0 E (endDiffNeg1 E h) = matZero R E.r1 E.r2 := by
  unfold endDiff0 endDiffNeg1
  erw [subMatrix (R := R), zeroMatrix, mulMatrix (R := R) (matMul E.d h) E.d,
    mulMatrix (R := R) E.d (matMul h E.d), mulMatrix (R := R) E.d h, mulMatrix (R := R) h E.d]
  exact sub_eq_zero.mpr (Matrix.mul_assoc (asMatrix R E.d) (asMatrix R h) (asMatrix R E.d))

lemma rankRight {a b c ρ : Nat} (hb : ρ ≤ b) (A : Mat R a b) (i : Fin a) (j : Fin c) :
    matMul A (stdRankDiff R b c ρ).d i j =
      if h : j.val < ρ then A i ⟨j.val, h.trans_le hb⟩ else R.zero := by
  classical
  change finSum b (fun t => R.mul (A i t) (if t.val = j.val ∧ t.val < ρ then R.one else R.zero)) = _
  rw [sumRing (R := R)]
  change (∑ t : Fin b, A i t * (if t.val = j.val ∧ t.val < ρ then R.one else R.zero)) = _
  split_ifs with hj
  · let t : Fin b := ⟨j.val, hj.trans_le hb⟩
    rw [Finset.sum_eq_single t]
    · change A i t * (if t.val = j.val ∧ t.val < ρ then R.one else R.zero) = A i t
      simp [t, hj, show R.one = (1 : R.Carrier) from rfl]
    · intro x _ hx
      have hn : x.val ≠ j.val := fun e => hx (Fin.ext e)
      simp [hn, show R.zero = (0 : R.Carrier) from rfl]
    · simp
  · change _ = (0 : R.Carrier)
    apply Finset.sum_eq_zero
    intro x _
    have hn : ¬ (x.val = j.val ∧ x.val < ρ) := fun ⟨e, h⟩ => hj (e ▸ h)
    simp [hn, show R.zero = (0 : R.Carrier) from rfl]

lemma rankLeft {a b c ρ : Nat} (hb : ρ ≤ b) (A : Mat R b c) (i : Fin a) (j : Fin c) :
    matMul (stdRankDiff R a b ρ).d A i j =
      if h : i.val < ρ then A ⟨i.val, h.trans_le hb⟩ j else R.zero := by
  classical
  change finSum b (fun t => R.mul (if i.val = t.val ∧ i.val < ρ then R.one else R.zero) (A t j)) = _
  rw [sumRing (R := R)]
  change (∑ t : Fin b, (if i.val = t.val ∧ i.val < ρ then R.one else R.zero) * A t j) = _
  split_ifs with hi
  · let t : Fin b := ⟨i.val, hi.trans_le hb⟩
    rw [Finset.sum_eq_single t]
    · change (if i.val = t.val ∧ i.val < ρ then R.one else R.zero) * A t j = A t j
      simp [t, hi, show R.one = (1 : R.Carrier) from rfl]
    · intro x _ hx
      have hn : i.val ≠ x.val := fun e => hx (Fin.ext e.symm)
      simp [hn, show R.zero = (0 : R.Carrier) from rfl]
    · simp
  · change _ = (0 : R.Carrier)
    apply Finset.sum_eq_zero
    intro x _
    simp [hi, show R.zero = (0 : R.Carrier) from rfl]

lemma rankImage {a b ρ : Nat} (ha : ρ ≤ a) (hb : ρ ≤ b)
    (A : Mat R b b) (B : Mat R a a) :
    let E := stdRankDiff R a b ρ
    (∃ h : Mat R b a, endDiffNeg1 E h = (A, B)) ↔
      endDiff0 E (A, B) = matZero R a b ∧
      (∀ i j, ρ ≤ i.val → ρ ≤ j.val → A i j = R.zero) ∧
      (∀ i j, ρ ≤ i.val → ρ ≤ j.val → B i j = R.zero) := by
  dsimp only
  constructor
  · rintro ⟨h, hh⟩
    have hA : matMul h (stdRankDiff R a b ρ).d = A := congrArg Prod.fst hh
    have hB : matMul (stdRankDiff R a b ρ).d h = B := congrArg Prod.snd hh
    subst A
    subst B
    refine ⟨zeroDiff _ _, ?_, ?_⟩
    · intro i j _ hj
      exact (rankRight (R := R) ha h i j).trans (dif_neg (Nat.not_lt.mpr hj))
    · intro i j hi _
      exact (rankLeft (R := R) hb h i j).trans (dif_neg (Nat.not_lt.mpr hi))
  · rintro ⟨hc, hA, hB⟩
    have hc' : matMul B (stdRankDiff R a b ρ).d = matMul (stdRankDiff R a b ρ).d A := by
      unfold endDiff0 at hc
      erw [subMatrix (R := R), zeroMatrix] at hc
      exact sub_eq_zero.mp hc
    have atEntry (i : Fin a) (j : Fin b) := congrFun (congrFun hc' i) j
    simp only [rankRight (R := R) ha, rankLeft (R := R) hb] at atEntry
    let h : Mat R b a := fun i j =>
      if hj : j.val < ρ then A i ⟨j.val, hj.trans_le hb⟩
      else if hi : i.val < ρ then B ⟨i.val, hi.trans_le ha⟩ j else R.zero
    refine ⟨h, Prod.ext (funext fun (i : Fin b) => funext fun (j : Fin b) => ?_)
      (funext fun (i : Fin a) => funext fun (j : Fin a) => ?_)⟩
    · change matMul h (stdRankDiff R a b ρ).d i j = A i j
      erw [rankRight (R := R) ha h i j]
      by_cases hj : j.val < ρ
      · simp [h, hj]
      · by_cases hi : i.val < ρ
        · simpa [hj, hi] using atEntry ⟨i.val, hi.trans_le ha⟩ j
        · simp [hj, hA i j (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)]
    · change matMul (stdRankDiff R a b ρ).d h i j = B i j
      erw [rankLeft (R := R) hb h i j]
      by_cases hi : i.val < ρ
      · by_cases hj : j.val < ρ
        · simpa [h, hi, hj] using (atEntry i ⟨j.val, hj.trans_le hb⟩).symm
        · simp [h, hi, hj]
      · by_cases hj : j.val < ρ
        · simpa [hi, hj] using (atEntry i ⟨j.val, hj.trans_le hb⟩).symm
        · simp [hi, hB i j (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)]

lemma sumNat (n : Nat) (f : Fin n → Nat) : finNatSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih => rw [finNatSum, Fin.sum_univ_castSucc, ih]

lemma natInverse {k : Nat} (M : NatMat k k) :
    (∃ N, natMatMul M N = natMatId k ∧ natMatMul N M = natMatId k) ↔ IsPermMat k M := by
  classical
  have entries (A B : NatMat k k) (h : natMatMul A B = natMatId k) (i j : Fin k) :
      (∑ t, A i t * B t j) = if i = j then 1 else 0 := by
    simpa [natMatMul, natMatId, sumNat, Fin.ext_iff] using congrFun (congrFun h i) j
  have bound (A B : NatMat k k) (h : natMatMul A B = natMatId k) (i t j : Fin k) :
      A i t * B t j ≤ if i = j then 1 else 0 := by
    rw [← entries A B h]
    exact Finset.single_le_sum (fun x _ => Nat.zero_le (A i x * B x j)) (Finset.mem_univ t)
  have witness (A B : NatMat k k) (h : natMatMul A B = natMatId k) (i : Fin k) :
      ∃ t, A i t = 1 ∧ B t i = 1 := by
    have hp : 0 < ∑ t, A i t * B t i := by simp [entries A B h]
    obtain ⟨t, _, ht⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => Nat.zero_le (A i x * B x i))).mp hp
    have ht' := bound A B h i t i
    simp only [ite_true] at ht'
    have he : A i t * B t i = 1 := by omega
    exact ⟨t, Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_left he⟩
  have inverse (A B : NatMat k k) (h : natMatMul A B = natMatId k)
      (σ τ : Fin k → Fin k) (hσ : ∀ i, A i (σ i) = 1)
      (hτ : ∀ j, B j (τ j) = 1) (i : Fin k) : τ (σ i) = i := by
    have hi := bound A B h i (σ i) (τ (σ i))
    by_contra hn
    simpa [hσ, hτ, Ne.symm hn] using hi
  constructor
  · rintro ⟨N, hm, hn⟩
    choose σ hσ hσ' using witness M N hm
    choose τ hτ hτ' using witness N M hn
    refine ⟨σ, τ, inverse M N hm σ τ hσ hτ, inverse N M hn τ σ hτ hσ, ?_⟩
    funext i j
    by_cases hj : j = σ i
    · simp [permMat, hj, hσ]
    · have hij : i ≠ τ j := by
        intro e
        exact hj ((congrArg σ e).trans (inverse N M hn τ σ hτ hσ j)).symm
      simpa [permMat, hj, hij, hτ] using bound M N hm i j (τ j)
  · rintro ⟨σ, τ, hσ, hτ, rfl⟩
    have prod (f g : Fin k → Fin k) (hf : ∀ i, g (f i) = i) :
        natMatMul (permMat f) (permMat g) = natMatId k := by
      funext i j
      simp only [natMatMul, sumNat, natMatId]
      rw [Finset.sum_eq_single (f i)]
      · simp [permMat, hf, Fin.ext_iff, eq_comm]
      · intro t _ ht
        simp [permMat, ht]
      · simp
    exact ⟨permMat τ, prod σ τ hσ, prod τ σ hτ⟩

lemma diagMatrix {k : Nat} (a : Fin k → R.Carrier) :
    diagMat a = Matrix.diagonal a := by
  funext i j
  simp [diagMat, Matrix.diagonal, Fin.ext_iff, show R.zero = (0 : R.Carrier) from rfl]

lemma matrixId (k : Nat) : matId R k = (1 : Matrix (Fin k) (Fin k) R.Carrier) := by
  funext i j
  simp [matId, Matrix.one_apply, Fin.ext_iff, show R.one = (1 : R.Carrier) from rfl,
    show R.zero = (0 : R.Carrier) from rfl]

lemma diagUnits {k : Nat} (a b : Fin k → R.Carrier) :
    matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) ∧
    ((∀ i, R.mul (a i) (b i) = R.one ∧ R.mul (b i) (a i) = R.one) ↔
      matMul (diagMat a) (diagMat b) = matId R k ∧ matMul (diagMat b) (diagMat a) = matId R k) := by
  erw [mulMatrix (R := R) (diagMat a) (diagMat b), mulMatrix (R := R) (diagMat b) (diagMat a)]
  simp only [diagMatrix (R := R), matrixId, Matrix.diagonal_mul_diagonal]
  refine ⟨rfl, ?_⟩
  constructor
  · intro h
    constructor <;> apply Matrix.ext <;> intro i j <;> by_cases e : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using
        (show a i * b i = (1 : R.Carrier) from (h i).1)
    · simp [Matrix.diagonal_apply, Matrix.one_apply, e]
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using
        (show b i * a i = (1 : R.Carrier) from (h i).2)
    · simp [Matrix.diagonal_apply, Matrix.one_apply, e]
  · rintro ⟨h₁, h₂⟩ i
    change a i * b i = (1 : R.Carrier) ∧ b i * a i = 1
    exact ⟨by simpa using congrFun (congrFun h₁ i) i, by simpa using congrFun (congrFun h₂ i) i⟩

lemma homotopyMatrix {Ea Eb : TwoTermComplex R} (f g : ChainMap Ea Eb)
    (h : Mat R Eb.r2 Ea.r1) :
    IsChainHomotopy f g h ↔
      asMatrix R g.f2 - asMatrix R f.f2 = asMatrix R h * asMatrix R Ea.d ∧
      asMatrix R g.f1 - asMatrix R f.f1 = asMatrix R Eb.d * asMatrix R h := by
  unfold IsChainHomotopy
  erw [subMatrix (R := R) g.f2 f.f2, subMatrix (R := R) g.f1 f.f1,
    mulMatrix (R := R) h Ea.d, mulMatrix (R := R) Eb.d h] <;> rfl

lemma chainMatrix {Ea Eb : TwoTermComplex R} (f : ChainMap Ea Eb) :
    asMatrix R f.f1 * asMatrix R Ea.d = asMatrix R Eb.d * asMatrix R f.f2 :=
  (mulMatrix (R := R) f.f1 Ea.d).symm.trans (f.comm.trans (mulMatrix (R := R) Eb.d f.f2))

lemma horizontalMatrix {Ea Eb Ec : TwoTermComplex R}
    (F : ChainMap Eb Ec) (g : ChainMap Ea Eb)
    (k : Mat R Ec.r2 Eb.r1) (h : Mat R Eb.r2 Ea.r1) :
    hComp F g k h = asMatrix R F.f2 * asMatrix R h + asMatrix R k * asMatrix R g.f1 := by
  unfold hComp
  erw [addMatrix (R := R), mulMatrix (R := R) F.f2 h, mulMatrix (R := R) k g.f1] <;> rfl

lemma compTwo {Ea Eb Ec : TwoTermComplex R} (F : ChainMap Eb Ec) (f : ChainMap Ea Eb) :
    asMatrix R (chainMapComp F f).f2 = asMatrix R F.f2 * asMatrix R f.f2 :=
  mulMatrix (R := R) F.f2 f.f2

lemma compOne {Ea Eb Ec : TwoTermComplex R} (F : ChainMap Eb Ec) (f : ChainMap Ea Eb) :
    asMatrix R (chainMapComp F f).f1 = asMatrix R F.f1 * asMatrix R f.f1 :=
  mulMatrix (R := R) F.f1 f.f1

set_option maxHeartbeats 2000000 in
theorem result : type_of% @OMA.S_mo_376130.main := by
  refine ⟨?_, ?_, ?_, ⟨fun _ M => natInverse M, fun _ _ => diagUnits⟩⟩
  · intro R
    constructor
    · intro Ea Eb f g p h k
      simp only [homotopyMatrix (R := R)]
      erw [zeroMatrix, negMatrix (R := R) h, addMatrix (R := R) h k]
      refine ⟨by simp, ?_, ?_⟩
      · rintro ⟨h₂, h₁⟩
        change asMatrix R f.f2 - asMatrix R g.f2 = (-asMatrix R h) * asMatrix R Ea.d ∧
          asMatrix R f.f1 - asMatrix R g.f1 = asMatrix R Eb.d * (-asMatrix R h)
        rw [Matrix.neg_mul, Matrix.mul_neg, ← h₂, ← h₁]
        constructor <;> abel
      · rintro ⟨h₂, h₁⟩ ⟨k₂, k₁⟩
        change asMatrix R p.f2 - asMatrix R f.f2 = (asMatrix R h + asMatrix R k) * asMatrix R Ea.d ∧
          asMatrix R p.f1 - asMatrix R f.f1 = asMatrix R Eb.d * (asMatrix R h + asMatrix R k)
        rw [Matrix.add_mul, Matrix.mul_add, ← h₂, ← h₁, ← k₂, ← k₁]
        constructor <;> abel
    · intro Ea Eb Ec f g p F G P h j k l hh hk
      have hg := chainMatrix g
      have hF := chainMatrix F
      rw [homotopyMatrix] at hh hk
      have alt := swapHorizontal F.f2 G.f2 f.f1 g.f1 Eb.d k h hk.1 hh.2
      refine ⟨?_, ?_, ?_⟩
      · erw [horizontalMatrix F g k h, addMatrix (R := R), mulMatrix (R := R) G.f2 h,
          mulMatrix (R := R) k f.f1]
        exact alt
      · rw [homotopyMatrix, horizontalMatrix F g k h]
        rw [compTwo G g, compTwo F f, compOne G g, compOne F f]
        constructor
        · rw [productSub, hh.1, hk.1, Matrix.add_mul, Matrix.mul_assoc (asMatrix R F.f2),
            Matrix.mul_assoc (asMatrix R k), Matrix.mul_assoc (asMatrix R k), hg]
        · rw [productSub, hh.2, hk.2, Matrix.mul_add, ← Matrix.mul_assoc (asMatrix R F.f1), hF,
            Matrix.mul_assoc, Matrix.mul_assoc]
      · intro hj hl
        rw [homotopyMatrix] at hj
        have alt' := swapHorizontal F.f2 G.f2 g.f1 p.f1 Eb.d k j hk.1 hj.2
        erw [addMatrix (R := R) k l, addMatrix (R := R) h j, horizontalMatrix,
          addMatrix (R := R), horizontalMatrix F g k h, horizontalMatrix G p l j,
          Matrix.mul_add, Matrix.add_mul]
        calc
          _ = (asMatrix R F.f2 * asMatrix R h + (asMatrix R F.f2 * asMatrix R j +
            asMatrix R k * asMatrix R p.f1)) + asMatrix R l * asMatrix R p.f1 := by abel
          _ = _ := by rw [alt']; abel
  · intro R
    refine ⟨?_, ?_, ?_⟩
    · intro E h
      refine ⟨zeroDiff E h, ?_⟩
      rw [homotopyMatrix]
      unfold endDiffNeg1
      erw [mulMatrix (R := R) h E.d, mulMatrix (R := R) E.d h, zeroMatrix, zeroMatrix]
      simp only [sub_self]
      constructor
      · intro he
        exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
      · rintro ⟨h₁, h₂⟩
        exact Prod.ext h₁.symm h₂.symm
    · intro E A B
      unfold endDiff0
      erw [subMatrix (R := R), zeroMatrix]
      exact sub_eq_zero
    · intro a b ρ ha hb
      dsimp only
      refine ⟨?_, rankImage ha hb, ?_⟩
      · intro h
        unfold endDiffNeg1
        erw [Prod.mk.injEq]
        constructor
        · rintro ⟨h₁, h₂⟩ i j (hi | hj)
          · have e := congrFun (congrFun h₂ ⟨i.val, hi.trans_le ha⟩) j
            have eq := rankLeft (R := R) hb h (⟨i.val, hi.trans_le ha⟩ : Fin a) j
            rw [dif_pos hi] at eq
            exact eq.symm.trans e
          · have e := congrFun (congrFun h₁ i) ⟨j.val, hj.trans_le hb⟩
            have eq := rankRight (R := R) ha h i (⟨j.val, hj.trans_le hb⟩ : Fin b)
            rw [dif_pos hj] at eq
            exact eq.symm.trans e
        · intro hz
          constructor <;> funext i j
          · erw [rankRight (R := R) ha h i j]
            split_ifs with hj
            · exact hz _ _ (Or.inr hj)
            · rfl
          · erw [rankLeft (R := R) hb h i j]
            split_ifs with hi
            · exact hz _ _ (Or.inl hi)
            · rfl
      · intro M
        constructor
        · rintro ⟨⟨A, B⟩, rfl⟩ i j hi hj
          change matMul B (stdRankDiff R a b ρ).d i j -
            matMul (stdRankDiff R a b ρ).d A i j = (0 : R.Carrier)
          rw [rankRight (R := R) ha, rankLeft (R := R) hb, dif_neg (Nat.not_lt.mpr hj),
            dif_neg (Nat.not_lt.mpr hi), sub_self]
        · intro hM
          let B : Mat R a a := fun i j =>
            if hj : j.val < ρ then M i ⟨j.val, hj.trans_le hb⟩ else R.zero
          let A : Mat R b b := fun i j =>
            if hi : i.val < ρ ∧ ρ ≤ j.val then R.neg (M ⟨i.val, hi.1.trans_le ha⟩ j) else R.zero
          refine ⟨(A, B), funext fun (i : Fin a) => funext fun (j : Fin b) => ?_⟩
          change matMul B (stdRankDiff R a b ρ).d i j -
            matMul (stdRankDiff R a b ρ).d A i j = M i j
          erw [rankRight (R := R) ha B i j, rankLeft (R := R) hb A i j]
          by_cases hj : j.val < ρ
          · rw [dif_pos hj]
            by_cases hi : i.val < ρ
            · rw [dif_pos hi]
              change (if h : j.val < ρ then M i ⟨j.val, h.trans_le hb⟩ else R.zero) -
                (if h : i.val < ρ ∧ ρ ≤ j.val then R.neg (M ⟨i.val, h.1.trans_le ha⟩ j) else R.zero) = _
              rw [dif_pos hj, dif_neg (fun h => Nat.not_le_of_gt hj h.2)]
              exact sub_zero _
            · rw [dif_neg hi]
              change B i ⟨j.val, hj.trans_le ha⟩ - 0 = _
              rw [sub_zero]
              exact dif_pos hj
          · rw [dif_neg hj]
            by_cases hi : i.val < ρ
            · rw [dif_pos hi]
              have hh : i.val < ρ ∧ ρ ≤ j.val := ⟨hi, Nat.le_of_not_gt hj⟩
              change (0 : R.Carrier) -
                (if h : i.val < ρ ∧ ρ ≤ j.val then R.neg (M ⟨i.val, h.1.trans_le ha⟩ j) else R.zero) = _
              rw [dif_pos hh, zero_sub]
              exact neg_neg _
            · rw [dif_neg hi, sub_self]
              exact (hM i j (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)).symm
  · intro a b ρ ha hb
    dsimp only
    have e : ((a - ρ : Nat) : Int) - ((b - ρ : Nat) : Int) = (a : Int) - b := by omega
    have hd : (↑(a - ρ) : Int) * ↑(b - ρ) -
        (↑(a - ρ) * ↑(a - ρ) + ↑(b - ρ) * ↑(b - ρ)) + ↑(a - ρ) * ↑(b - ρ) =
        -(((a : Int) - b) * ((a : Int) - b)) := by rw [← e]; ring
    refine ⟨hd, fun h => ?_⟩
    rw [hd]
    have hn : (a : Int) - b ≠ 0 := by omega
    have hp := mul_self_pos.mpr hn
    have hs : (0 : Int) ≤ (↑(a - ρ) : Int) * ↑(b - ρ) +
        (↑(a - ρ) * ↑(a - ρ) + ↑(b - ρ) * ↑(b - ρ)) + ↑(a - ρ) * ↑(b - ρ) := by positivity
    exact ⟨by omega, hs, by omega⟩

end OMA.P_mo_376130

theorem OMA.solution : type_of% @OMA.S_mo_376130.main := OMA.P_mo_376130.result
