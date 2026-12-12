import OMAStatements.S_mo_258493

/-!
# Proof of MathOverflow 258493: Mod p Reduction of Weyl Groups and Their Polynomial Invariants

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of all five
parts of `OMA.S_mo_258493.main`:
1. General rank-2 Cartan–Weyl group identities and Cartan–Tits quadratic form invariance.
2. Affine type `Ã₁` (`m = 2`) exact power formula, infiniteness over `ℤ`, mod-2 collapse,
   and exact order `p` for every odd `p ≥ 3`.
3. Formal polynomial ring arithmetic on `Poly = Nat → Int`, binomial theorem, Freshman's
   Dream, and formal mod-`p` invariance + non-triviality + non-`ℤ`-invariance of `affineInv p`.
4. Indefinite type (`m = 3`) infiniteness over `ℤ` and exact mod-`p` orders at `p = 3, 5, 7, 11`.
5. Indefinite type (`m = 3`) mod-3 invariant splitting and mod-5 Cartan–Tits form collapse.
-/

namespace OMA.P_mo_258493

open OMA.S_mo_258493

private theorem int_le_or_gt (x y : Int) : x ≤ y ∨ y < x := by omega

/-! ### Part 1: General Rank-2 Cartan–Weyl Group -/

private theorem part1_general (m : Int) :
    mMul (s1 m) (s1 m) = mId ∧
    mMul (s2 m) (s2 m) = mId ∧
    mDet (s1 m) = -1 ∧ mDet (s2 m) = -1 ∧ mDet (cox m) = 1 ∧
    mMul (mMul (s1 m) (cox m)) (s1 m) = mMul (s2 m) (s1 m) ∧
    mMul (cox m) (mMul (s2 m) (s1 m)) = mId ∧
    (∀ v : Int × Int, cartanForm m (actVec (s1 m) v) = cartanForm m v) ∧
    (∀ v : Int × Int, cartanForm m (actVec (s2 m) v) = cartanForm m v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mMul, s1, mId]
    refine Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  · simp only [mMul, s2, mId]
    refine Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  · simp only [mDet, s1]; omega
  · simp only [mDet, s2]; omega
  · simp only [mDet, cox, mMul, s1, s2]
    have h1 : (-1 * 1 + m * m) * (0 * 0 + 1 * -1) = -(m * m) + 1 := by
      have : (-1 * 1 + m * m) * (-1) = -(m * m) + 1 := by
        rw [Int.mul_neg, Int.mul_one]; omega
      simpa using this
    have h2 : (-1 * 0 + m * -1) * (0 * 1 + 1 * m) = -(m * m) := by
      have : (-m) * m = -(m * m) := Int.neg_mul m m
      simpa using this
    omega
  · simp only [mMul, cox, s1, s2]
    have hm0 : 0 * 1 + 1 * m = m := by omega
    rw [hm0]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only
      have : -1 * (-1 * 1 + m * m) + m * m = 1 := by omega
      rw [this]; omega
    · dsimp only
      have h1 : -1 * (-1 * 1 + m * m) + m * m = 1 := by omega
      have h2 : -1 * (-1 * 0 + m * -1) + m * (0 * 0 + 1 * -1) = 0 := by omega
      rw [h1, h2]
    · dsimp only; omega
    · dsimp only
      have h1 : 0 * (-1 * 1 + m * m) + 1 * m = m := by omega
      rw [h1]; omega
  · simp only [mMul, cox, s1, s2, mId]
    have h1 : (-1 * 1 + m * m) = m * m - 1 := by omega
    have h2 : (-1 * 0 + m * -1) = -m := by omega
    have h3 : (0 * 1 + 1 * m) = m := by omega
    have h4 : (0 * 0 + 1 * -1) = -1 := by omega
    have h5 : (1 * -1 + 0 * 0) = -1 := by omega
    have h6 : (1 * m + 0 * 1) = m := by omega
    have h7 : (m * -1 + -1 * 0) = -m := by omega
    have h8 : (m * m + -1 * 1) = m * m - 1 := by omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only
      have a1 : (m * m - 1) * -1 = -(m * m) + 1 := by rw [Int.mul_neg, Int.mul_one]; omega
      have a2 : (-m) * (-m) = m * m := by rw [Int.neg_mul_neg]
      omega
    · dsimp only
      have a1 : (m * m - 1) * m = m * m * m - m := by
        rw [Int.sub_mul, Int.one_mul]
      have a2 : (-m) * (m * m - 1) = -(m * (m * m)) + m := by
        rw [Int.neg_mul, Int.mul_sub, Int.mul_one]; omega
      have a3 : m * m * m = m * (m * m) := Int.mul_assoc m m m
      omega
    · dsimp only
      have a1 : m * -1 = -m := by rw [Int.mul_neg, Int.mul_one]
      have a2 : -1 * (-m) = m := by rw [Int.neg_mul_neg, Int.one_mul]
      omega
    · dsimp only
      have a1 : -1 * (m * m - 1) = -(m * m) + 1 := by rw [Int.neg_mul, Int.one_mul]; omega
      omega
  · intro ⟨x, y⟩
    simp only [cartanForm, actVec, s1]
    have h1 : -1 * x + m * y = m * y - x := by omega
    have h2 : 0 * x + 1 * y = y := by omega
    rw [h1, h2]
    have e1 : (m * y - x) * (m * y - x) =
        (m * y) * (m * y) - (m * y) * x - x * (m * y) + x * x := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : m * (m * y - x) * y = (m * (m * y)) * y - (m * x) * y := by
      rw [Int.mul_sub, Int.sub_mul]
    have e3 : (m * y) * (m * y) = (m * (m * y)) * y := by
      rw [Int.mul_assoc m y (m * y), Int.mul_comm y (m * y), ← Int.mul_assoc m (m * y) y]
    have e4 : (m * y) * x = m * x * y := by
      rw [Int.mul_assoc m y x, Int.mul_comm y x, ← Int.mul_assoc m x y]
    have e5 : x * (m * y) = m * x * y := by
      rw [← Int.mul_assoc x m y, Int.mul_comm x m]
    omega
  · intro ⟨x, y⟩
    simp only [cartanForm, actVec, s2]
    have h1 : 1 * x + 0 * y = x := by omega
    have h2 : m * x + -1 * y = m * x - y := by omega
    rw [h1, h2]
    have e1 : (m * x - y) * (m * x - y) =
        (m * x) * (m * x) - (m * x) * y - y * (m * x) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : m * x * (m * x - y) = (m * x) * (m * x) - (m * x) * y := by
      rw [Int.mul_sub]
    have e3 : y * (m * x) = m * x * y := by
      rw [Int.mul_comm y (m * x)]
    omega

/-! ### Part 2: Affine Type `Ã₁` (`m = 2`) Group Structure -/

private theorem cox2_pow (k : Nat) :
    mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int)) := by
  induction k with
  | zero =>
    simp only [mPow, mId]
    refine Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  | succ k ih =>
    rw [mPow, ih]
    simp only [cox, mMul, s1, s2]
    refine Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))

private theorem part2_affine_group :
    (∀ k : Nat, mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int))) ∧
    (∀ k : Nat, 1 ≤ k → mPow (cox 2) k ≠ mId) ∧
    (matModEq 2 (s1 2) mId ∧ matModEq 2 (s2 2) mId) ∧
    (∀ p : Nat, 3 ≤ p → p % 2 = 1 →
      ∀ k : Nat, matModEq (p : Int) (mPow (cox 2) k) mId ↔ p ∣ k) := by
  refine ⟨cox2_pow, ?_, ?_, ?_⟩
  · intro k hk hEq
    rw [cox2_pow] at hEq
    have h1 := congrArg Prod.fst hEq
    dsimp only [mId] at h1
    omega
  · refine ⟨⟨⟨-1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
            ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨-1, by decide⟩⟩⟩
  · intro p hp hodd k
    rw [cox2_pow]
    constructor
    · intro hmod
      rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩
      dsimp only [mId] at hq
      have h2k : 2 * (k : Int) = (p : Int) * q := by omega
      let m : Int := (p / 2 : Nat)
      have hpm : (p : Int) = 2 * m + 1 := by dsimp only [m]; omega
      have hpk : (k : Int) = (p : Int) * ((k : Int) - m * q) := by
        have hmul : (p : Int) * ((k : Int) - m * q) = (p : Int) * (k : Int) - (p : Int) * (m * q) :=
          Int.mul_sub _ _ _
        have h1 : (p : Int) * (m * q) = m * ((p : Int) * q) := by
          rw [← Int.mul_assoc, Int.mul_comm (p : Int) m, Int.mul_assoc]
        have h2 : (p : Int) * (k : Int) = 2 * m * (k : Int) + (k : Int) := by
          rw [hpm, Int.add_mul, Int.one_mul]
        have h3 : m * (2 * (k : Int)) = 2 * m * (k : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm m 2]
        rw [hmul, h1, ← h2k, h2, h3]; omega
      have hq_nonneg : 0 ≤ (k : Int) - m * q := by
        cases int_le_or_gt 0 ((k : Int) - m * q) with
        | inl h => exact h
        | inr h =>
          have hneg : (p : Int) * ((k : Int) - m * q) < 0 := by
            have h1 : 0 < (p : Int) * -((k : Int) - m * q) :=
              Int.mul_pos (by omega) (by omega)
            rw [Int.mul_neg] at h1
            omega
          omega
      refine ⟨((k : Int) - m * q).toNat, ?_⟩
      have hcast : (((k : Int) - m * q).toNat : Int) = (k : Int) - m * q := by omega
      have h2 : (k : Int) = ((p * ((k : Int) - m * q).toNat : Nat) : Int) := by
        rw [Int.natCast_mul, hcast]; exact hpk
      omega
    · rintro ⟨q, rfl⟩
      simp only [matModEq, mId]
      refine ⟨⟨2 * (q : Int), ?_⟩, ⟨-(2 * (q : Int)), ?_⟩, ⟨2 * (q : Int), ?_⟩, ⟨-(2 * (q : Int)), ?_⟩⟩
      · have : 2 * ((p * q : Nat) : Int) = (p : Int) * (2 * (q : Int)) := by
          rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm 2 (p : Int), Int.mul_assoc]
        omega
      · have : 2 * ((p * q : Nat) : Int) = (p : Int) * (2 * (q : Int)) := by
          rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm 2 (p : Int), Int.mul_assoc]
        rw [Int.mul_neg]; omega
      · have : 2 * ((p * q : Nat) : Int) = (p : Int) * (2 * (q : Int)) := by
          rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm 2 (p : Int), Int.mul_assoc]
        omega
      · have : 2 * ((p * q : Nat) : Int) = (p : Int) * (2 * (q : Int)) := by
          rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm 2 (p : Int), Int.mul_assoc]
        rw [Int.mul_neg]; omega

/-! ### Part 3: Formal Polynomial Ring, Binomial Theorem, Freshman's Dream & `affineInv p` -/

private theorem natSum_add (n : Nat) (f g : Nat → Int) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

private theorem natSum_sub (n : Nat) (f g : Nat → Int) :
    natSum n (fun i => f i - g i) = natSum n f - natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

private theorem natSum_neg (n : Nat) (f : Nat → Int) :
    natSum n (fun i => -f i) = -natSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

private theorem natSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp only [natSum, Int.mul_zero]
  | succ n ih => simp only [natSum, ih, Int.mul_add]

private theorem natSum_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    natSum n (fun i => f i * c) = natSum n f * c := by
  induction n with
  | zero => simp only [natSum, Int.zero_mul]
  | succ n ih => simp only [natSum, ih, Int.add_mul]

private theorem natSum_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem natSum_zero_fn (n : Nat) : natSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

private theorem natSum_dvd (p : Int) (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → p ∣ f i) :
    p ∣ natSum n f := by
  induction n with
  | zero => exact ⟨0, by simp only [natSum, Int.mul_zero]⟩
  | succ n ih =>
    simp only [natSum]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem natSum_shift (n : Nat) (f : Nat → Int) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [natSum]; omega
  | succ n ih =>
    simp only [natSum] at ih ⊢
    omega

private theorem natSum_rev (n : Nat) (f : Nat → Int) :
    natSum n (fun i => f (n - 1 - i)) = natSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hrest : natSum n (fun i => f (n + 1 - 1 - (i + 1))) = natSum n (fun i => f (n - 1 - i)) :=
      natSum_congr n _ _ (fun i hi => by congr 1; omega)
    rw [hrest, ih, natSum]
    omega

private theorem natSum_swap (n : Nat) (F : Nat → Nat → Int) :
    natSum n (fun i => natSum (i + 1) (fun j => F j (i - j))) =
      natSum n (fun j => natSum (n - j) (fun k => F j k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum, ih]
    have hlast : natSum (n + 1) (fun j => natSum (n + 1 - j) (fun k => F j k)) =
        natSum n (fun j => natSum (n + 1 - j) (fun k => F j k)) + F n 0 := by
      rw [natSum]
      have : n + 1 - n = 1 := by omega
      rw [this]; simp only [natSum]; omega
    rw [hlast]
    have hsplit : natSum n (fun j => natSum (n + 1 - j) (fun k => F j k)) =
        natSum n (fun j => natSum (n - j) (fun k => F j k)) +
        natSum n (fun j => F j (n - j)) := by
      rw [← natSum_add]
      refine natSum_congr n _ _ (fun j hj => ?_)
      have h1 : n + 1 - j = (n - j) + 1 := by omega
      rw [h1, natSum]
    rw [hsplit]
    have hlast2 : natSum (n + 1) (fun j => F j (n - j)) =
        natSum n (fun j => F j (n - j)) + F n 0 := by
      rw [natSum]
      have : n - n = 0 := by omega
      rw [this]
    rw [hlast2]
    omega

private def pNeg (f : Poly) : Poly := fun k => -f k

private theorem pSub_eq_add_neg (f g : Poly) : pSub f g = pAdd f (pNeg g) := by
  funext k; simp only [pSub, pAdd, pNeg]; omega

private theorem pNeg_neg (f : Poly) : pNeg (pNeg f) = f := by
  funext k; simp only [pNeg]; omega

private theorem pMul_comm (f g : Poly) : pMul f g = pMul g f := by
  funext n
  simp only [pMul]
  rw [← natSum_rev (n + 1)]
  refine natSum_congr (n + 1) _ _ (fun i hi => ?_)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

private theorem pMul_assoc (f g h : Poly) : pMul (pMul f g) h = pMul f (pMul g h) := by
  funext n
  simp only [pMul]
  have hL : natSum (n + 1) (fun i => natSum (i + 1) (fun j => f j * g (i - j)) * h (n - i)) =
      natSum (n + 1) (fun i => natSum (i + 1) (fun j => f j * (g (i - j) * h (n - i)))) := by
    refine natSum_congr (n + 1) _ _ (fun i _ => ?_)
    rw [← natSum_mul_right]
    refine natSum_congr (i + 1) _ _ (fun j _ => Int.mul_assoc _ _ _)
  rw [hL]
  have hswap := natSum_swap (n + 1) (fun j k => f j * (g k * h (n - (j + k))))
  have hL2 : natSum (n + 1) (fun i => natSum (i + 1) (fun j => f j * (g (i - j) * h (n - i)))) =
      natSum (n + 1) (fun i => natSum (i + 1) (fun j => f j * (g (i - j) * h (n - (j + (i - j)))))) := by
    refine natSum_congr (n + 1) _ _ (fun i _ => natSum_congr (i + 1) _ _ (fun j hj => ?_))
    have : j + (i - j) = i := by omega
    rw [this]
  rw [hL2, hswap]
  refine natSum_congr (n + 1) _ _ (fun j hj => ?_)
  rw [natSum_mul_left]
  congr 1
  have hlen : n + 1 - j = n - j + 1 := by omega
  rw [hlen]
  refine natSum_congr (n - j + 1) _ _ (fun k _ => ?_)
  have hsub : n - (j + k) = n - j - k := by omega
  rw [hsub]

private theorem pMul_const (c : Int) (f : Poly) : pMul (pConst c) f = fun n => c * f n := by
  funext n
  simp only [pMul]
  rw [natSum_shift]
  have h0 : pConst c 0 * f (n - 0) = c * f n := by simp only [pConst, Nat.sub_zero]; rfl
  have hrest : natSum n (fun i => pConst c (i + 1) * f (n - (i + 1))) = 0 := by
    rw [← natSum_zero_fn n]
    refine natSum_congr n _ _ (fun i _ => ?_)
    simp only [pConst]
    exact Int.zero_mul _
  rw [h0, hrest]; omega

private theorem pMul_one_left (f : Poly) : pMul (pConst 1) f = f := by
  rw [pMul_const]
  funext n; exact Int.one_mul _

private theorem pMul_one_right (f : Poly) : pMul f (pConst 1) = f := by
  rw [pMul_comm, pMul_one_left]

private theorem pMul_add (f g h : Poly) : pMul f (pAdd g h) = pAdd (pMul f g) (pMul f h) := by
  funext n
  simp only [pMul, pAdd]
  rw [← natSum_add]
  refine natSum_congr (n + 1) _ _ (fun i _ => Int.mul_add _ _ _)

private theorem pAdd_mul (f g h : Poly) : pMul (pAdd f g) h = pAdd (pMul f h) (pMul g h) := by
  rw [pMul_comm, pMul_add, pMul_comm h f, pMul_comm h g]

private theorem pMul_neg_left (f g : Poly) : pMul (pNeg f) g = pNeg (pMul f g) := by
  funext n
  simp only [pMul, pNeg]
  rw [← natSum_neg]
  refine natSum_congr (n + 1) _ _ (fun i _ => Int.neg_mul _ _)

private theorem pMul_neg_right (f g : Poly) : pMul f (pNeg g) = pNeg (pMul f g) := by
  rw [pMul_comm, pMul_neg_left, pMul_comm]

private theorem pPow_mul (f g : Poly) (n : Nat) : pPow (pMul f g) n = pMul (pPow f n) (pPow g n) := by
  induction n with
  | zero => simp only [pPow, pMul_one_left]
  | succ n ih =>
    simp only [pPow, ih]
    rw [pMul_assoc, ← pMul_assoc (pPow g n) f g, pMul_comm (pPow g n) f, pMul_assoc f (pPow g n) g,
      ← pMul_assoc]

private theorem pPow_neg_even (f : Poly) (m : Nat) : pPow (pNeg f) (2 * m) = pPow f (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, pPow, pPow, ih, pMul_neg_right, pMul_neg_right, pMul_neg_left, pNeg_neg]
    rfl

private theorem pPow_neg_odd (f : Poly) (m : Nat) :
    pPow (pNeg f) (2 * m + 1) = pNeg (pPow f (2 * m + 1)) := by
  rw [pPow, pPow_neg_even, pMul_neg_right, pPow]

private theorem pModEq_refl (p : Int) (f : Poly) : pModEq p f f :=
  fun k => ⟨0, by omega⟩

private theorem pModEq_trans {p : Int} {f g h : Poly}
    (h1 : pModEq p f g) (h2 : pModEq p g h) : pModEq p f h := by
  intro k
  rcases h1 k with ⟨q1, hq1⟩
  rcases h2 k with ⟨q2, hq2⟩
  exact ⟨q1 + q2, by rw [Int.mul_add]; omega⟩

private theorem pModEq_add {p : Int} {f1 f2 g1 g2 : Poly}
    (h1 : pModEq p f1 g1) (h2 : pModEq p f2 g2) : pModEq p (pAdd f1 f2) (pAdd g1 g2) := by
  intro k
  rcases h1 k with ⟨q1, hq1⟩
  rcases h2 k with ⟨q2, hq2⟩
  simp only [pAdd]
  exact ⟨q1 + q2, by rw [Int.mul_add]; omega⟩

private theorem pModEq_sub {p : Int} {f1 f2 g1 g2 : Poly}
    (h1 : pModEq p f1 g1) (h2 : pModEq p f2 g2) : pModEq p (pSub f1 f2) (pSub g1 g2) := by
  intro k
  rcases h1 k with ⟨q1, hq1⟩
  rcases h2 k with ⟨q2, hq2⟩
  simp only [pSub]
  exact ⟨q1 - q2, by rw [Int.mul_sub]; omega⟩

private theorem pModEq_neg {p : Int} {f g : Poly} (h : pModEq p f g) :
    pModEq p (pNeg f) (pNeg g) := by
  intro k
  rcases h k with ⟨q, hq⟩
  simp only [pNeg]
  exact ⟨-q, by rw [Int.mul_neg]; omega⟩

private theorem pModEq_mul_right {p : Int} {f g : Poly} (h : pModEq p f g) (r : Poly) :
    pModEq p (pMul f r) (pMul g r) := by
  intro n
  simp only [pMul]
  rw [← natSum_sub]
  refine natSum_dvd p (n + 1) _ (fun i _ => ?_)
  rcases h i with ⟨q, hq⟩
  refine ⟨q * r (n - i), ?_⟩
  rw [← Int.sub_mul, hq, Int.mul_assoc]

/-! #### Elementary Number Theory: Bézout, Euclid's Lemma, and `p ∣ choose p k` -/

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => simp only [choose, ih k (by omega), ih (k + 1) (by omega)]
    simp only [choose, choose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem choose_mul_fact : ∀ n k : Nat, k ≤ n →
    choose n k * (fact k * fact (n - k)) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [choose, fact, Nat.sub_zero, Nat.one_mul]
    | succ k =>
      cases Nat.lt_or_ge k n with
      | inl hlt =>
        have ih1 := ih k (by omega)
        have ih2 := ih (k + 1) (by omega)
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2, choose, Nat.add_mul]
        have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          rw [fact]
          calc
            choose n k * ((k + 1) * fact k * fact (n - k))
              = (k + 1) * (choose n k * (fact k * fact (n - k))) := by
                rw [Nat.mul_assoc (k + 1), ← Nat.mul_assoc (choose n k),
                  Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc]
            _ = (k + 1) * fact n := by rw [ih1]
        have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          rw [hsub1, fact]
          calc
            choose n (k + 1) * (fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1))))
              = (n - (k + 1) + 1) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                rw [← Nat.mul_assoc (fact (k + 1)), Nat.mul_comm (fact (k + 1)) (n - (k + 1) + 1),
                  Nat.mul_assoc (n - (k + 1) + 1), ← Nat.mul_assoc (choose n (k + 1)),
                  Nat.mul_comm (choose n (k + 1)) (n - (k + 1) + 1), Nat.mul_assoc]
            _ = (n - (k + 1) + 1) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega, fact]
      | inr hge =>
        have hkn : k = n := by omega
        subst hkn
        rw [choose_self (k + 1), Nat.sub_self, fact, Nat.mul_one, Nat.one_mul]

private theorem bezout_aux : ∀ b a : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * a + y * b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    cases b with
    | zero =>
      refine ⟨1, 0, ?_⟩
      simp [Nat.gcd_zero_right]
    | succ b' =>
      rcases ih (a % (b' + 1)) (Nat.mod_lt a (Nat.succ_pos b')) (b' + 1) with ⟨x, y, hxy⟩
      refine ⟨y, x - y * (a / (b' + 1) : Nat), ?_⟩
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) +
          ((a % (b' + 1) : Nat) : Int) = (a : Int) := by
        have hnat : (b' + 1) * (a / (b' + 1)) + a % (b' + 1) = a := Nat.div_add_mod a (b' + 1)
        rw [← Int.natCast_mul, ← Int.natCast_add, hnat]
      rw [hgcd, hxy]
      have h1 : (x - y * ((a / (b' + 1) : Nat) : Int)) * ((b' + 1 : Nat) : Int) =
          x * ((b' + 1 : Nat) : Int) - y * (((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int)) := by
        rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm ((a / (b' + 1) : Nat) : Int)]
      have h2 : y * (a : Int) =
          y * (((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int)) + y * ((a % (b' + 1) : Nat) : Int) := by
        rw [← hdiv, Int.mul_add]
      omega

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hg with hg1 | hgp
  · right
    rcases bezout_aux p a with ⟨x, y, hxy⟩
    rw [hg1] at hxy
    rcases hdvd with ⟨q, hq⟩
    have h1 : (b : Int) = (p : Int) * (x * (q : Int) + y * (b : Int)) := by
      have hmul : (1 : Int) * (b : Int) = (x * (a : Int) + y * (p : Int)) * (b : Int) := by
        rw [← hxy]; rfl
      have hab : (a : Int) * (b : Int) = (p : Int) * (q : Int) := by
        have : ((a * b : Nat) : Int) = ((p * q : Nat) : Int) := by rw [hq]
        simpa [Int.natCast_mul] using this
      rw [Int.one_mul, Int.add_mul, Int.mul_assoc x, hab,
        ← Int.mul_assoc x, Int.mul_comm x (p : Int), Int.mul_assoc (p : Int),
        Int.mul_comm y (p : Int), Int.mul_assoc (p : Int), ← Int.mul_add] at hmul
      exact hmul
    have hnonneg : 0 ≤ x * (q : Int) + y * (b : Int) := by
      cases int_le_or_gt 0 (x * (q : Int) + y * (b : Int)) with
      | inl h => exact h
      | inr h =>
        have hneg : (p : Int) * (x * (q : Int) + y * (b : Int)) < 0 := by
          have hp0 : 0 < (p : Int) := by have := hp.1; omega
          have hpos := Int.mul_pos hp0 (show 0 < -(x * (q : Int) + y * (b : Int)) by omega)
          rw [Int.mul_neg] at hpos
          omega
        omega
    refine ⟨(x * (q : Int) + y * (b : Int)).toNat, ?_⟩
    have hcast : ((x * (q : Int) + y * (b : Int)).toNat : Int) = x * (q : Int) + y * (b : Int) := by omega
    have h2 : (b : Int) = ((p * (x * (q : Int) + y * (b : Int)).toNat : Nat) : Int) := by
      rw [Int.natCast_mul, hcast]; exact h1
    omega
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_left a p

private theorem prime_not_dvd_fact {p : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, k < p → ¬ (p ∣ fact k)
  | 0, _, h => by
    rcases h with ⟨q, hq⟩
    simp only [fact] at hq
    have := hp.1
    cases q with
    | zero => omega
    | succ q => simp only [Nat.mul_succ] at hq; omega
  | k + 1, hk, h => by
    rw [fact] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · rcases h1 with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q => simp only [Nat.mul_succ] at hq; omega
    · exact prime_not_dvd_fact hp k (by omega) h2

private theorem prime_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  have heq := choose_mul_fact p k (by omega)
  have hdvd_fact : p ∣ fact p := by
    cases p with
    | zero => have := hp.1; omega
    | succ p' => exact ⟨fact p', rfl⟩
  rw [← heq] at hdvd_fact
  rcases prime_dvd_mul hp hdvd_fact with h | h
  · exact h
  · exfalso
    rcases prime_dvd_mul hp h with h1 | h2
    · exact prime_not_dvd_fact hp k hkp h1
    · exact prime_not_dvd_fact hp (p - k) (by omega) h2

/-! #### Polynomial Binomial Theorem & Freshman's Dream -/

private def pSum (n : Nat) (F : Nat → Poly) : Poly :=
  fun d => natSum n (fun i => F i d)

private theorem pSum_succ (n : Nat) (F : Nat → Poly) :
    pSum (n + 1) F = pAdd (pSum n F) (F n) := by
  funext d; rfl

private theorem pSum_shift (n : Nat) (F : Nat → Poly) :
    pSum (n + 1) F = pAdd (F 0) (pSum n (fun i => F (i + 1))) := by
  funext d; exact natSum_shift n (fun i => F i d)

private theorem pSum_add (n : Nat) (F G : Nat → Poly) :
    pSum n (fun i => pAdd (F i) (G i)) = pAdd (pSum n F) (pSum n G) := by
  funext d; exact natSum_add n (fun i => F i d) (fun i => G i d)

private theorem pSum_mul_right (n : Nat) (F : Nat → Poly) (g : Poly) :
    pMul (pSum n F) g = pSum n (fun i => pMul (F i) g) := by
  induction n with
  | zero =>
    funext d
    change natSum (d + 1) (fun i => 0 * g (d - i)) = 0
    exact Eq.trans (natSum_congr (d + 1) _ _ (fun i _ => Int.zero_mul _)) (natSum_zero_fn (d + 1))
  | succ n ih =>
    rw [pSum_succ, pAdd_mul, ih, pSum_succ]

private theorem poly_binomial (f g : Poly) : ∀ n : Nat,
    pPow (pAdd f g) n =
      pSum (n + 1) (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n - k)))) := by
  intro n
  induction n with
  | zero =>
    funext d
    simp [pPow, pSum, natSum, choose, pMul_one_left]
  | succ n ih =>
    rw [pPow, ih, pMul_add, pSum_mul_right, pSum_mul_right]
    have h1 : pSum (n + 1) (fun k => pMul (pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n - k)))) f) =
        pSum (n + 1) (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f (k + 1)) (pPow g (n - k)))) := by
      funext d
      refine natSum_congr (n + 1) _ _ (fun k _ => ?_)
      have hterm : pMul (pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n - k)))) f =
          pMul (pConst (choose n k : Int)) (pMul (pPow f (k + 1)) (pPow g (n - k))) := by
        rw [pPow, pMul_assoc, pMul_assoc (pPow f k), pMul_comm (pPow g (n - k)) f, ← pMul_assoc (pPow f k)]
      dsimp only; rw [hterm]
    have h2 : pSum (n + 1) (fun k => pMul (pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n - k)))) g) =
        pSum (n + 1) (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n + 1 - k)))) := by
      funext d
      refine natSum_congr (n + 1) _ _ (fun k hk => ?_)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      have hterm : pMul (pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n - k)))) g =
          pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n + 1 - k))) := by
        rw [hsub, pPow, pMul_assoc, pMul_assoc]
      dsimp only; rw [hterm]
    rw [h1, h2]
    rw [pSum_succ n (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f (k + 1)) (pPow g (n - k))))]
    rw [pSum_shift n (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f k) (pPow g (n + 1 - k))))]
    rw [pSum_shift (n + 1), pSum_succ n]
    have hmid : pAdd
        (pSum n (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f (k + 1)) (pPow g (n - k)))))
        (pSum n (fun i => pMul (pConst (choose n (i + 1) : Int)) (pMul (pPow f (i + 1)) (pPow g (n + 1 - (i + 1)))))) =
        pSum n (fun i => pMul (pConst (choose (n + 1) (i + 1) : Int)) (pMul (pPow f (i + 1)) (pPow g (n + 1 - (i + 1))))) := by
      rw [← pSum_add]
      funext d
      refine natSum_congr n _ _ (fun i _ => ?_)
      have hsub : n + 1 - (i + 1) = n - i := by omega
      dsimp only; rw [hsub, choose]
      simp only [pAdd, pMul_const]
      rw [Int.natCast_add, Int.add_mul]
    have h0 : pMul (pConst (choose n 0 : Int)) (pMul (pPow f 0) (pPow g (n + 1 - 0))) =
        pMul (pConst (choose (n + 1) 0 : Int)) (pMul (pPow f 0) (pPow g (n + 1 - 0))) := by
      simp only [choose]
    have hn : pMul (pConst (choose n n : Int)) (pMul (pPow f (n + 1)) (pPow g (n - n))) =
        pMul (pConst (choose (n + 1) (n + 1) : Int)) (pMul (pPow f (n + 1)) (pPow g (n + 1 - (n + 1)))) := by
      rw [choose_self n, choose_self (n + 1), Nat.sub_self, Nat.sub_self]
    rw [← h0, ← hn]
    calc
      pAdd (pAdd (pSum n (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f (k + 1)) (pPow g (n - k)))))
          (pMul (pConst (choose n n : Int)) (pMul (pPow f (n + 1)) (pPow g (n - n)))))
        (pAdd (pMul (pConst (choose n 0 : Int)) (pMul (pPow f 0) (pPow g (n + 1 - 0))))
          (pSum n (fun i => pMul (pConst (choose n (i + 1) : Int)) (pMul (pPow f (i + 1)) (pPow g (n + 1 - (i + 1)))))))
        = pAdd (pMul (pConst (choose n 0 : Int)) (pMul (pPow f 0) (pPow g (n + 1 - 0))))
            (pAdd
              (pAdd (pSum n (fun k => pMul (pConst (choose n k : Int)) (pMul (pPow f (k + 1)) (pPow g (n - k)))))
                (pSum n (fun i => pMul (pConst (choose n (i + 1) : Int)) (pMul (pPow f (i + 1)) (pPow g (n + 1 - (i + 1)))))))
              (pMul (pConst (choose n n : Int)) (pMul (pPow f (n + 1)) (pPow g (n - n))))) := by
          funext d; simp only [pAdd]; omega
      _ = _ := by rw [hmid]

private theorem poly_freshman {p : Nat} (hp : IsPrimeNat p) (f g : Poly) :
    pModEq (p : Int) (pPow (pAdd f g) p) (pAdd (pPow f p) (pPow g p)) := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    rw [poly_binomial f g (p' + 1), pSum_shift (p' + 1), pSum_succ p']
    have h0 : pMul (pConst (choose (p' + 1) 0 : Int)) (pMul (pPow f 0) (pPow g (p' + 1 - 0))) =
        pPow g (p' + 1) := by
      simp [choose, pPow, pMul_one_left]
    have hl : pMul (pConst (choose (p' + 1) (p' + 1) : Int))
        (pMul (pPow f (p' + 1)) (pPow g (p' + 1 - (p' + 1)))) = pPow f (p' + 1) := by
      rw [choose_self (p' + 1), Nat.sub_self]
      simp [pPow, pMul_one_left, pMul_one_right]
    rw [h0, hl]
    intro d
    simp only [pAdd]
    have hmid_dvd : ((p' + 1 : Nat) : Int) ∣
        pSum p' (fun i => pMul (pConst (choose (p' + 1) (i + 1) : Int))
          (pMul (pPow f (i + 1)) (pPow g (p' + 1 - (i + 1))))) d := by
      refine natSum_dvd ((p' + 1 : Nat) : Int) p' _ (fun i hi => ?_)
      dsimp only
      rw [pMul_const]
      rcases prime_dvd_choose (k := i + 1) hp (by omega) (by omega) with ⟨q, hq⟩
      refine ⟨(q : Int) * pMul (pPow f (i + 1)) (pPow g (p' + 1 - (i + 1))) d, ?_⟩
      have hq' : (choose (p' + 1) (i + 1) : Int) = ((p' + 1 : Nat) : Int) * (q : Int) := by
        have : ((choose (p' + 1) (i + 1) : Nat) : Int) = (((p' + 1) * q : Nat) : Int) := by rw [hq]
        simpa [Int.natCast_mul] using this
      dsimp only; rw [hq', Int.mul_assoc]
    rcases hmid_dvd with ⟨q, hq⟩
    exact ⟨q, by omega⟩

private theorem pPow_const (c : Int) (n : Nat) :
    pPow (pConst c) n = pConst (c ^ n) := by
  induction n with
  | zero => simp [pPow]
  | succ n ih =>
    rw [pPow, ih, pMul_const]
    funext k
    cases k with
    | zero => simp [pConst, Int.pow_succ]
    | succ k => simp [pConst]

private theorem pMul_var_succ (f : Poly) (k : Nat) : pMul pVar f (k + 1) = f k := by
  simp only [pMul]
  rw [natSum_shift]
  have h0 : pVar 0 * f (k + 1 - 0) = 0 := by simp [pVar]
  rw [h0, natSum_shift]
  have h1 : pVar 1 * f (k + 1 - 1) = f k := by simp [pVar]
  have hrest : natSum k (fun i => pVar (i + 2) * f (k + 1 - (i + 2))) = 0 := by
    rw [← natSum_zero_fn k]
    refine natSum_congr k _ _ (fun i _ => ?_)
    simp [pVar]
  rw [h1, hrest]; omega

private theorem pMul_var_zero (f : Poly) : pMul pVar f 0 = 0 := by
  simp [pMul, natSum, pVar]

private theorem pPow_var (n k : Nat) : pPow pVar n k = if k = n then 1 else 0 := by
  induction n generalizing k with
  | zero => simp only [pPow, pConst]
  | succ n ih =>
    rw [pPow, pMul_comm]
    cases k with
    | zero => rw [pMul_var_zero]; rfl
    | succ k =>
      rw [pMul_var_succ, ih k]
      cases Nat.decEq k n with
      | isTrue hkn => subst hkn; simp
      | isFalse hkn => simp [hkn]

private theorem pMul_zero_coeff (f g : Poly) : pMul f g 0 = f 0 * g 0 := by
  simp only [pMul, natSum, Nat.sub_zero]; omega

private theorem pPow_zero_coeff (f : Poly) (n : Nat) : pPow f n 0 = (f 0) ^ n := by
  induction n with
  | zero => simp [pPow, pConst]
  | succ n ih => rw [pPow, pMul_zero_coeff, ih, Int.pow_succ]

private theorem pPow_sub_one_lead (n : Nat) :
    pPow (pSub pVar (pConst 1)) n n = 1 ∧
    (∀ k : Nat, n < k → pPow (pSub pVar (pConst 1)) n k = 0) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [pPow, pConst]
    have : k ≠ 0 := by omega
    simp [this]
  | succ n ih =>
    have hstep : ∀ k : Nat, pPow (pSub pVar (pConst 1)) (n + 1) k =
        (if k = 0 then 0 else pPow (pSub pVar (pConst 1)) n (k - 1)) -
          pPow (pSub pVar (pConst 1)) n k := by
      intro k
      rw [pPow, pMul_comm, pSub_eq_add_neg, pAdd_mul, pMul_neg_left, pMul_one_left]
      simp only [pAdd, pNeg]
      cases k with
      | zero => rw [pMul_var_zero]; omega
      | succ k => rw [pMul_var_succ]; simp only [Nat.add_sub_cancel]; omega
    refine ⟨?_, ?_⟩
    · rw [hstep (n + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih.1, ih.2 (n + 1) (Nat.lt_succ_self n)]
      omega
    · intro k hk
      rw [hstep k]
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte, ih.2 (k - 1) (by omega), ih.2 k (by omega)]
      omega

private theorem pMul_sub_one (f : Poly) :
    pMul (pSub pVar (pConst 1)) f = pAdd (pMul pVar f) (pNeg f) := by
  rw [pSub_eq_add_neg, pAdd_mul, pMul_neg_left, pMul_one_left]

private theorem pPow_sub_one_sublead : ∀ n : Nat,
    pPow (pSub pVar (pConst 1)) (n + 1) n = -((n + 1 : Nat) : Int) := by
  intro n
  induction n with
  | zero =>
    simp [pPow, pMul_one_left, pSub, pVar, pConst]
  | succ n ih =>
    rw [pPow, pMul_comm, pMul_sub_one]
    simp only [pAdd, pNeg, pMul_var_succ]
    rw [ih, (pPow_sub_one_lead (n + 1)).1]
    omega

private theorem pow2_gt_two : ∀ p : Nat, 3 ≤ p → 2 < (2 : Int) ^ p := by
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    cases Nat.lt_or_ge p 3 with
    | inl hlt =>
      have hp2 : p = 2 := by omega
      subst hp2
      decide
    | inr hge =>
      have hih := ih hge
      rw [Int.pow_succ]
      omega

private theorem part3_affine_poly (p : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    pModEq (p : Int) (affineInv p (pSub (pConst 2) pVar) (pConst 1))
      (affineInv p pVar (pConst 1)) ∧
    affineInv p pVar (pSub (pAdd pVar pVar) (pConst 1)) =
      affineInv p pVar (pConst 1) ∧
    ¬ pModEq (p : Int) (affineInv p pVar (pConst 1)) pZero ∧
    affineInv p (pSub (pConst 2) pVar) (pConst 1) ≠ affineInv p pVar (pConst 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let m : Nat := p / 2
  have hpm : p = 2 * m + 1 := by dsimp only [m]; omega
  have hpm1 : p - 1 = 2 * m := by omega
  let U : Poly := pSub pVar (pConst 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Formal mod-p invariance under s1(2): (X, Y) ↦ (2 - X, 1)
    have hX1 : pSub (pConst 2) pVar = pAdd pVar (pNeg (pMul (pConst 2) U)) := by
      funext k
      simp only [pSub, pAdd, pNeg, pMul_const, U, pConst, pVar]
      cases k with
      | zero => omega
      | succ k => cases k <;> omega
    have hU1 : pSub (pSub (pConst 2) pVar) (pConst 1) = pNeg U := by
      funext k
      simp only [pSub, pNeg, U, pConst, pVar]
      cases k with
      | zero => omega
      | succ k => cases k <;> omega
    have hfermat : pModEq (p : Int) (pPow (pConst 2) p) (pConst 2) := by
      have h2eq : pConst 2 = pAdd (pConst 1) (pConst 1) := by
        funext k; simp only [pAdd, pConst]; cases k <;> omega
      have hfr := poly_freshman hp (pConst 1) (pConst 1)
      rw [← h2eq] at hfr
      have h1p : pPow (pConst 1) p = pConst 1 := by rw [pPow_const, Int.one_pow]
      rw [h1p, ← h2eq] at hfr
      exact hfr
    have hpow1 : pModEq (p : Int) (pPow (pSub (pConst 2) pVar) p)
        (pSub (pPow pVar p) (pMul (pConst 2) (pPow U p))) := by
      rw [hX1]
      have h1 := poly_freshman hp pVar (pNeg (pMul (pConst 2) U))
      have h2 : pPow (pNeg (pMul (pConst 2) U)) p = pNeg (pMul (pPow (pConst 2) p) (pPow U p)) := by
        rw [hpm, pPow_neg_odd, ← hpm, pPow_mul]
      rw [h2] at h1
      have h3 : pModEq (p : Int) (pNeg (pMul (pPow (pConst 2) p) (pPow U p)))
          (pNeg (pMul (pConst 2) (pPow U p))) :=
        pModEq_neg (pModEq_mul_right hfermat (pPow U p))
      have h4 := pModEq_trans h1 (pModEq_add (pModEq_refl (p : Int) (pPow pVar p)) h3)
      rw [← pSub_eq_add_neg] at h4
      exact h4
    have hterm2 : pMul (pSub (pConst 2) pVar) (pPow (pSub (pSub (pConst 2) pVar) (pConst 1)) (p - 1)) =
        pSub (pMul pVar (pPow U (p - 1))) (pMul (pConst 2) (pPow U p)) := by
      rw [hU1, hpm1, pPow_neg_even, ← hpm1, hX1, pAdd_mul, pMul_neg_left, pMul_assoc]
      have hUp : pMul U (pPow U (p - 1)) = pPow U p := by
        rw [pMul_comm, ← pPow]; congr 1; omega
      rw [hUp, ← pSub_eq_add_neg]
    simp only [affineInv]
    rw [hterm2]
    have hdiff := pModEq_sub hpow1
      (pModEq_refl (p : Int) (pSub (pMul pVar (pPow U (p - 1))) (pMul (pConst 2) (pPow U p))))
    have hcancel : pSub (pSub (pPow pVar p) (pMul (pConst 2) (pPow U p)))
        (pSub (pMul pVar (pPow U (p - 1))) (pMul (pConst 2) (pPow U p))) =
        pSub (pPow pVar p) (pMul pVar (pPow U (p - 1))) := by
      funext k; simp only [pSub]; omega
    rw [hcancel] at hdiff
    exact hdiff
  · -- 2. Exact invariance over ℤ under s2(2): (X, Y) ↦ (X, 2X - 1)
    have hU2 : pSub pVar (pSub (pAdd pVar pVar) (pConst 1)) = pNeg U := by
      funext k; simp only [pSub, pAdd, pNeg, U]; omega
    simp only [affineInv]
    rw [hU2, hpm1, pPow_neg_even]
  · -- 3. Non-zero in (ℤ/pℤ)[T] at coefficient p - 1
    intro hzero
    have hc := hzero (p - 1)
    simp only [affineInv, pSub, pZero] at hc
    have hv : pPow pVar p (p - 1) = 0 := by
      rw [pPow_var]
      have hne : p - 1 ≠ p := by omega
      simp only [hne, ↓reduceIte]
    have hm : pMul pVar (pPow (pSub pVar (pConst 1)) (p - 1)) (p - 1) = -((p - 1 : Nat) : Int) := by
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      rw [hp1, pMul_var_succ, pPow_sub_one_sublead]
    rw [hv, hm] at hc
    rcases hc with ⟨q, hq⟩
    have hq1 : ((p - 1 : Nat) : Int) = (p : Int) * q := by omega
    cases int_le_or_gt q 0 with
    | inl hle =>
      have hnp : (p : Int) * q ≤ 0 := by
        have h1 : 0 ≤ (p : Int) * (-q) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at h1; omega
      omega
    | inr hgt =>
      have hge : (p : Int) ≤ (p : Int) * q := by
        have h1 : 0 ≤ (p : Int) * (q - 1) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_sub, Int.mul_one] at h1; omega
      omega
  · -- 4. NOT W(2)-invariant over ℤ (constant term is 2^p - 2 ≠ 0)
    intro heq
    have h0 := congrArg (fun f => f 0) heq
    simp only [affineInv, pSub] at h0
    rw [pMul_var_zero, pPow_zero_coeff, pPow_zero_coeff, pMul_zero_coeff, pPow_zero_coeff] at h0
    have hX0 : pSub (pConst 2) pVar 0 = 2 := by simp [pSub, pConst, pVar]
    have hU0 : pSub (pSub (pConst 2) pVar) (pConst 1) 0 = 1 := by simp [pSub, pConst, pVar]
    have hV0 : pVar 0 = 0 := rfl
    rw [hX0, hU0, hV0, Int.one_pow, Int.mul_one] at h0
    have h0p : (0 : Int) ^ p = 0 := by
      have hp_eq : p = (p - 1) + 1 := by omega
      rw [hp_eq, Int.pow_succ, Int.mul_zero]
    rw [h0p] at h0
    have hgt := pow2_gt_two p hp3
    omega

/-! ### Part 4: Indefinite Type (`m = 3`) — Infiniteness over `ℤ` & Mod-`p` Regimes -/

private theorem cox3_growth : ∀ k : Nat, 1 ≤ k →
    let M := mPow (cox 3) k
    8 ≤ M.1 ∧ 0 < -M.2.1 ∧ 2 * (-M.2.1) < M.1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [mPow, cox, mMul, mId, s1, s2]
      omega
    | succ k =>
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rcases hM : mPow (cox 3) (k + 1) with ⟨a, b, c, d⟩
      rw [hM] at hprev
      dsimp only at hprev
      rw [mPow, hM]
      simp only [cox, mMul, s1, s2]
      omega

private theorem part4_indefinite_group :
    (∀ k : Nat, 1 ≤ k → mPow (cox 3) k ≠ mId) ∧
    (matModEq 3 (mMul (s1 3) (s2 3)) (mMul (s2 3) (s1 3)) ∧
     matModEq 3 (mPow (cox 3) 2) mId ∧ ¬ matModEq 3 (cox 3) mId) ∧
    (matModEq 5 (mPow (cox 3) 5) mId ∧
     ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 5 (mPow (cox 3) k) mId) ∧
    (matModEq 7 (mPow (cox 3) 4) mId ∧
     ∀ k : Nat, 1 ≤ k → k < 4 → ¬ matModEq 7 (mPow (cox 3) k) mId) ∧
    (matModEq 11 (mPow (cox 3) 5) mId ∧
     ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 11 (mPow (cox 3) k) mId) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hEq
    have hg := cox3_growth k hk
    have h1 := congrArg Prod.fst hEq
    dsimp only [mId] at h1
    omega
  · refine ⟨⟨⟨3, by decide⟩, ⟨-2, by decide⟩, ⟨2, by decide⟩, ⟨-3, by decide⟩⟩,
            ⟨⟨18, by decide⟩, ⟨-7, by decide⟩, ⟨7, by decide⟩, ⟨-3, by decide⟩⟩, ?_⟩
    intro ⟨⟨q, hq⟩, _, _, _⟩
    dsimp only [cox, mMul, s1, s2, mId] at hq
    omega
  · refine ⟨⟨⟨3542, by decide⟩, ⟨-1353, by decide⟩, ⟨1353, by decide⟩, ⟨-517, by decide⟩⟩, ?_⟩
    intro k hk1 hk5 hmod
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
  · refine ⟨⟨⟨369, by decide⟩, ⟨-141, by decide⟩, ⟨141, by decide⟩, ⟨-54, by decide⟩⟩, ?_⟩
    intro k hk1 hk4 hmod
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rcases hmod with ⟨_, ⟨q, hq⟩, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨_, ⟨q, hq⟩, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
  · refine ⟨⟨⟨1610, by decide⟩, ⟨-615, by decide⟩, ⟨615, by decide⟩, ⟨-235, by decide⟩⟩, ?_⟩
    intro k hk1 hk5 hmod
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega
    · rcases hmod with ⟨⟨q, hq⟩, _, _, _⟩; dsimp only [mPow, cox, mMul, mId, s1, s2] at hq; omega

/-! ### Part 5: Indefinite Type (`m = 3`) — Mod-3 Splitting & Mod-5 Collapse -/

private theorem part5_indefinite_poly :
    (pModEq 3 (pPow (pSub (pConst 3) pVar) 2) (pPow pVar 2) ∧
     pModEq 3 (pPow (pSub (pMul (pConst 3) pVar) (pConst 1)) 2) (pPow (pConst 1) 2) ∧
     pPow (pSub (pConst 3) pVar) 2 ≠ pPow pVar 2) ∧
    ((∀ v : Int × Int, (5 : Int) ∣ (cartanForm 3 v - (v.1 + v.2) * (v.1 + v.2))) ∧
     (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s1 3) v).1 + (actVec (s1 3) v).2 + (v.1 + v.2))) ∧
     (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s2 3) v).1 + (actVec (s2 3) v).2 + (v.1 + v.2)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro k
    have hsq : ∀ f : Poly, pPow f 2 = pMul f f := fun f => by
      rw [pPow, pPow, pPow, pMul_one_left]
    have hexp : pPow (pSub (pConst 3) pVar) 2 =
        pAdd (pPow pVar 2) (pSub (pConst 9) (pMul (pConst 6) pVar)) := by
      rw [hsq, hsq, pSub_eq_add_neg, pAdd_mul, pMul_add, pMul_add,
        pMul_neg_left, pMul_neg_right, pMul_neg_right, pMul_neg_left, pNeg_neg,
        pMul_comm pVar (pConst 3), pMul_const, pMul_const]
      funext j
      simp only [pAdd, pSub, pNeg, pMul_const, pConst]
      cases j <;> simp <;> omega
    rw [hexp]
    simp only [pAdd, pSub, pMul_const, pConst, pVar]
    cases k with
    | zero => exact ⟨3, by omega⟩
    | succ k =>
      cases k with
      | zero => exact ⟨-2, by omega⟩
      | succ k => exact ⟨0, by omega⟩
  · intro k
    have hsq : ∀ f : Poly, pPow f 2 = pMul f f := fun f => by
      rw [pPow, pPow, pPow, pMul_one_left]
    have h33 : pMul (pConst 3) (pConst 3) = pConst 9 := by
      funext j; rw [pMul_const]; cases j <;> simp [pConst]
    have h9 : pMul (pMul (pConst 3) pVar) (pMul (pConst 3) pVar) =
        pMul (pConst 9) (pMul pVar pVar) := by
      rw [pMul_assoc, ← pMul_assoc pVar (pConst 3) pVar, pMul_comm pVar (pConst 3),
        pMul_assoc (pConst 3) pVar pVar, ← pMul_assoc (pConst 3) (pConst 3), h33]
    have hexp : pPow (pSub (pMul (pConst 3) pVar) (pConst 1)) 2 =
        pAdd (pPow (pConst 1) 2) (pSub (pMul (pConst 9) (pPow pVar 2)) (pMul (pConst 6) pVar)) := by
      rw [hsq, hsq, hsq, pSub_eq_add_neg, pAdd_mul, pMul_add, pMul_add,
        pMul_neg_left, pMul_neg_right, pMul_neg_right, pMul_neg_left, pNeg_neg,
        pMul_one_left, pMul_one_right, h9]
      funext j
      simp only [pAdd, pSub, pNeg, pMul_const]
      omega
    rw [hexp]
    simp only [pAdd, pSub, pMul_const, pPow_var, pVar]
    cases k with
    | zero => exact ⟨0, by omega⟩
    | succ k =>
      cases k with
      | zero => exact ⟨-2, by omega⟩
      | succ k =>
        cases k with
        | zero => exact ⟨3, by omega⟩
        | succ k => exact ⟨0, by omega⟩
  · intro h
    have h0 := congrArg (fun f => f 0) h
    rw [pPow_zero_coeff, pPow_zero_coeff] at h0
    simp only [pSub, pConst, pVar] at h0
    exact absurd h0 (by decide)
  · intro ⟨x, y⟩
    simp only [cartanForm]
    refine ⟨-(x * y), ?_⟩
    have h1 : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : y * x = x * y := Int.mul_comm y x
    have h3 : 3 * x * y = 3 * (x * y) := Int.mul_assoc 3 x y
    rw [h1, h2, h3, Int.mul_neg]
    omega
  · intro ⟨x, y⟩
    simp only [actVec, s1]
    exact ⟨y, by omega⟩
  · intro ⟨x, y⟩
    simp only [actVec, s2]
    exact ⟨x, by omega⟩

end OMA.P_mo_258493

theorem OMA.solution : type_of% @OMA.S_mo_258493.main :=
  ⟨OMA.P_mo_258493.part1_general,
   OMA.P_mo_258493.part2_affine_group,
   OMA.P_mo_258493.part3_affine_poly,
   OMA.P_mo_258493.part4_indefinite_group,
   OMA.P_mo_258493.part5_indefinite_poly⟩
