import OMAStatements.S_mo_158726

/-!
# Proof of mo-158726: Smooth Normal Crossings Toric Compactifications of Hypersurfaces in (K^*)^n

Proves all four parts of the statement with zero extra imports beyond
`OMAStatements.S_mo_158726`:
1. Unimodularity of `simplexVertexMat n` (involution over `Z`), non-unimodularity of
   `a1RayMat` (determinant `2`), and non-2-generability of the dual monoid `InA1DualMonoid`.
2. Weighted Euler identity for Batyrev face restrictions `faceRestrict ℓ d f` and the
   exact equivalence between `TransversalToStratum I grad` and `∃ j, ¬ I j ∧ grad j ≠ 0`.
3. Smoothness vs non-SNC tangency for `tangentF` and full SNC transversality for `sncG`
   over any field `K` with `(2 : K) ≠ 0`.
4. Unimodularity of the `A_1` resolution subcones `a1Subcone1`, `a1Subcone2` and vanishing
   intersection number `pullbackExceptionalIntersection m = 0` for all Cartier divisors.
-/

namespace OMA.P_mo_158726

open OMA.S_mo_158726

-- ============================================================================
-- Section 1: Integer Matrix & Dual Monoid Lemmas
-- ============================================================================

private theorem intDot_zero_left :
    ∀ {n : Nat} (v : Fin n → Int), intDot (fun _ => 0) v = 0
  | 0, _ => rfl
  | _ + 1, v => by
      change (0 : Int) * v 0 + intDot (fun _ => 0) (fun k => v k.succ) = 0
      rw [intDot_zero_left]
      omega

private theorem intDot_zero_right :
    ∀ {n : Nat} (u : Fin n → Int), intDot u (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, u => by
      change u 0 * 0 + intDot (fun k => u k.succ) (fun _ => 0) = 0
      rw [intDot_zero_right]
      omega

private theorem intDot_single_left :
    ∀ {n : Nat} (i : Fin n) (v : Fin n → Int),
      intDot (fun k => if i = k then 1 else 0) v = v i
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, h0⟩, v => by
      have hzero :
          (fun k : Fin _ => if (⟨0, h0⟩ : Fin (_ + 1)) = k.succ then (1 : Int) else 0) =
            (fun _ => 0) := by
        funext k
        have hne : (⟨0, h0⟩ : Fin (_ + 1)) ≠ k.succ := by
          intro h
          have hval := congrArg Fin.val h
          simp [Fin.succ] at hval
        exact if_neg hne
      change (if (⟨0, h0⟩ : Fin (_ + 1)) = 0 then (1 : Int) else 0) * v 0 +
          intDot (fun k => if (⟨0, h0⟩ : Fin (_ + 1)) = k.succ then 1 else 0)
            (fun k => v k.succ) = v ⟨0, h0⟩
      rw [hzero, intDot_zero_left]
      have h0eq : (⟨0, h0⟩ : Fin (_ + 1)) = 0 := rfl
      rw [h0eq]
      simp
  | _ + 1, ⟨i + 1, hi⟩, v => by
      have hne0 : (⟨i + 1, hi⟩ : Fin (_ + 1)) ≠ 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      have hsucc :
          (fun k : Fin _ => if (⟨i + 1, hi⟩ : Fin (_ + 1)) = k.succ then (1 : Int) else 0) =
            (fun k : Fin _ => if (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin _) = k then 1 else 0) := by
        funext k
        by_cases hk : (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin _) = k
        · subst hk
          have heq : (⟨i + 1, hi⟩ : Fin (_ + 1)) = (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin _).succ := rfl
          rw [if_pos heq, if_pos rfl]
        · have hne : (⟨i + 1, hi⟩ : Fin (_ + 1)) ≠ k.succ := by
            intro h
            apply hk
            apply Fin.ext
            have hval := congrArg Fin.val h
            exact Nat.succ.inj hval
          rw [if_neg hne, if_neg hk]
      change (if (⟨i + 1, hi⟩ : Fin (_ + 1)) = 0 then (1 : Int) else 0) * v 0 +
          intDot (fun k => if (⟨i + 1, hi⟩ : Fin (_ + 1)) = k.succ then 1 else 0)
            (fun k => v k.succ) = v ⟨i + 1, hi⟩
      rw [if_neg hne0, hsucc, intDot_single_left]
      simp

private theorem intDot_single_right :
    ∀ {n : Nat} (u : Fin n → Int) (j : Fin n),
      intDot u (fun k => if k = j then 1 else 0) = u j
  | 0, _, j => Fin.elim0 j
  | _ + 1, u, ⟨0, h0⟩ => by
      have hzero :
          (fun k : Fin _ => if k.succ = (⟨0, h0⟩ : Fin (_ + 1)) then (1 : Int) else 0) =
            (fun _ => 0) := by
        funext k
        have hne : k.succ ≠ (⟨0, h0⟩ : Fin (_ + 1)) := by
          intro h
          have hval := congrArg Fin.val h
          simp [Fin.succ] at hval
        exact if_neg hne
      change u 0 * (if (0 : Fin (_ + 1)) = ⟨0, h0⟩ then 1 else 0) +
          intDot (fun k => u k.succ)
            (fun k => if k.succ = (⟨0, h0⟩ : Fin (_ + 1)) then 1 else 0) = u ⟨0, h0⟩
      rw [hzero, intDot_zero_right]
      have h0eq : (0 : Fin (_ + 1)) = ⟨0, h0⟩ := rfl
      rw [h0eq]
      simp
  | _ + 1, u, ⟨j + 1, hj⟩ => by
      have hne0 : (0 : Fin (_ + 1)) ≠ ⟨j + 1, hj⟩ := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      have hsucc :
          (fun k : Fin _ => if k.succ = (⟨j + 1, hj⟩ : Fin (_ + 1)) then (1 : Int) else 0) =
            (fun k : Fin _ => if k = (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin _) then 1 else 0) := by
        funext k
        by_cases hk : k = (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin _)
        · subst hk
          have heq : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin _).succ = (⟨j + 1, hj⟩ : Fin (_ + 1)) := rfl
          rw [if_pos heq, if_pos rfl]
        · have hne : k.succ ≠ (⟨j + 1, hj⟩ : Fin (_ + 1)) := by
            intro h
            apply hk
            apply Fin.ext
            have hval := congrArg Fin.val h
            exact Nat.succ.inj hval
          rw [if_neg hne, if_neg hk]
      change u 0 * (if (0 : Fin (_ + 1)) = ⟨j + 1, hj⟩ then 1 else 0) +
          intDot (fun k => u k.succ)
            (fun k => if k.succ = (⟨j + 1, hj⟩ : Fin (_ + 1)) then 1 else 0) = u ⟨j + 1, hj⟩
      rw [if_neg hne0, hsucc, intDot_single_right]
      simp

private theorem simplexVertexMat_mul_self (n : Nat) :
    intMatMul (simplexVertexMat n) (simplexVertexMat n) = intMatId n := by
  funext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    unfold intMatMul intMatId
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      change simplexVertexMat (m + 1) 0 0 * simplexVertexMat (m + 1) 0 j +
          intDot (fun k : Fin m => simplexVertexMat (m + 1) 0 k.succ)
            (fun k : Fin m => simplexVertexMat (m + 1) k.succ j) =
          if (0 : Fin (m + 1)) = j then 1 else 0
      have h00 : simplexVertexMat (m + 1) 0 0 = -1 := rfl
      have h0j : simplexVertexMat (m + 1) 0 j = -1 := rfl
      have hrow0 : (fun k : Fin m => simplexVertexMat (m + 1) 0 k.succ) = (fun _ => -1) := rfl
      have hcol :
          (fun k : Fin m => simplexVertexMat (m + 1) k.succ j) =
            (fun k : Fin m => if k.succ = j then 1 else 0) := by
        funext k
        unfold simplexVertexMat
        have hk0 : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
        rw [if_neg hk0]
      rw [h00, h0j, hrow0, hcol]
      cases j with
      | mk jv hj =>
        cases jv with
        | zero =>
          have h0eq : (0 : Fin (m + 1)) = ⟨0, hj⟩ := rfl
          have hzero :
              (fun k : Fin m => if k.succ = (⟨0, hj⟩ : Fin (m + 1)) then (1 : Int) else 0) =
                (fun _ => 0) := by
            funext k
            have hne : k.succ ≠ (⟨0, hj⟩ : Fin (m + 1)) := by
              intro h
              have hval := congrArg Fin.val h
              simp [Fin.succ] at hval
            exact if_neg hne
          rw [hzero, intDot_zero_right, if_pos h0eq]
          omega
        | succ j' =>
          have hne0 : (0 : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
            intro h
            have hval := congrArg Fin.val h
            simp at hval
          have htail :
              (fun k : Fin m => if k.succ = (⟨j' + 1, hj⟩ : Fin (m + 1)) then (1 : Int) else 0) =
                (fun k : Fin m => if k = (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m) then 1 else 0) := by
            funext k
            by_cases hk : k = (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m)
            · subst hk
              have heq : (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m).succ = ⟨j' + 1, hj⟩ := rfl
              rw [if_pos heq, if_pos rfl]
            · have hne : k.succ ≠ (⟨j' + 1, hj⟩ : Fin (m + 1)) := by
                intro h
                apply hk
                apply Fin.ext
                have hval := congrArg Fin.val h
                exact Nat.succ.inj hval
              rw [if_neg hne, if_neg hk]
          rw [htail, intDot_single_right, if_neg hne0]
          omega
    · have hrow :
          (fun k : Fin (m + 1) => simplexVertexMat (m + 1) i k) =
            (fun k : Fin (m + 1) => if i = k then 1 else 0) := by
        funext k
        unfold simplexVertexMat
        simp [hi0]
      rw [hrow, intDot_single_left]
      unfold simplexVertexMat
      simp [hi0]

private theorem simplexVertexMat_unimodular (n : Nat) :
    IsUnimodular (simplexVertexMat n) :=
  ⟨simplexVertexMat n, simplexVertexMat_mul_self n, simplexVertexMat_mul_self n⟩

private theorem a1RayMat_not_unimodular : ¬ IsUnimodular a1RayMat := by
  rintro ⟨B, hAB, _⟩
  have h11 := congrFun (congrFun hAB ⟨1, by omega⟩) ⟨1, by omega⟩
  change a1RayMat ⟨1, by omega⟩ ⟨0, by omega⟩ * B ⟨0, by omega⟩ ⟨1, by omega⟩ +
      (a1RayMat ⟨1, by omega⟩ ⟨1, by omega⟩ * B ⟨1, by omega⟩ ⟨1, by omega⟩ + 0) =
      intMatId 2 ⟨1, by omega⟩ ⟨1, by omega⟩ at h11
  have ha10 : a1RayMat ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
  have ha11 : a1RayMat ⟨1, by omega⟩ ⟨1, by omega⟩ = 2 := rfl
  have hid11 : intMatId 2 ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
  rw [ha10, ha11, hid11] at h11
  omega

private theorem a1Dual_not_gen_aux (g1 g2 : Int × Int)
    (hg1 : InA1DualMonoid g1) (hg2 : InA1DualMonoid g2)
    (hgen : ∀ u : Int × Int, InA1DualMonoid u →
      ∃ a b : Nat, u.1 = (a : Int) * g1.1 + (b : Int) * g2.1 ∧
                   u.2 = (a : Int) * g1.2 + (b : Int) * g2.2)
    (hg1_fst : g1.1 = 0) : False := by
  have hg1_snd : 0 ≤ g1.2 := by
    have h := hg1.2
    omega
  have h2m1 : InA1DualMonoid (2, -1) := by
    unfold InA1DualMonoid
    omega
  rcases hgen (2, -1) h2m1 with ⟨a2, b2, _, h22⟩
  have ha2g1 : 0 ≤ (a2 : Int) * g1.2 := Int.mul_nonneg (Int.natCast_nonneg a2) hg1_snd
  have hb2g2 : (b2 : Int) * g2.2 ≤ -1 := by omega
  have hg2_snd_neg : g2.2 ≤ -1 := by
    by_cases h : g2.2 ≤ -1
    · exact h
    · have hnn : 0 ≤ g2.2 := by omega
      have hmul : 0 ≤ (b2 : Int) * g2.2 := Int.mul_nonneg (Int.natCast_nonneg b2) hnn
      omega
  have hg2_fst_ge2 : 2 ≤ g2.1 := by
    have h := hg2.2
    omega
  have h10 : InA1DualMonoid (1, 0) := by
    unfold InA1DualMonoid
    omega
  rcases hgen (1, 0) h10 with ⟨a3, b3, h31, _⟩
  rw [hg1_fst] at h31
  cases b3 with
  | zero =>
    simp at h31
  | succ k =>
    have hk : (1 : Int) ≤ ((k + 1 : Nat) : Int) := by omega
    have hmul : (1 : Int) * 2 ≤ ((k + 1 : Nat) : Int) * g2.1 := by
      have h1 : (1 : Int) * 2 ≤ ((k + 1 : Nat) : Int) * 2 :=
        Int.mul_le_mul_of_nonneg_right hk (by omega)
      have h2 : ((k + 1 : Nat) : Int) * 2 ≤ ((k + 1 : Nat) : Int) * g2.1 :=
        Int.mul_le_mul_of_nonneg_left hg2_fst_ge2 (by omega)
      omega
    have h0 : (a3 : Int) * 0 = 0 := Int.mul_zero _
    omega

private theorem a1Dual_not_generated_by_two :
    ¬ ∃ g1 g2 : Int × Int, GeneratedByTwo g1 g2 := by
  rintro ⟨g1, g2, hg1, hg2, hgen⟩
  have h01 : InA1DualMonoid (0, 1) := by
    unfold InA1DualMonoid
    omega
  rcases hgen (0, 1) h01 with ⟨a1, b1, h11, h12⟩
  have hg1_fst : 0 ≤ g1.1 := hg1.1
  have hg2_fst : 0 ≤ g2.1 := hg2.1
  have ha1g1 : 0 ≤ (a1 : Int) * g1.1 := Int.mul_nonneg (Int.natCast_nonneg a1) hg1_fst
  have hb1g2 : 0 ≤ (b1 : Int) * g2.1 := Int.mul_nonneg (Int.natCast_nonneg b1) hg2_fst
  have ha1_eq0 : (a1 : Int) * g1.1 = 0 := by omega
  have hb1_eq0 : (b1 : Int) * g2.1 = 0 := by omega
  cases a1 with
  | zero =>
    cases b1 with
    | zero =>
      simp at h12
    | succ k =>
      have hg2_0 : g2.1 = 0 := by
        have hk : ((k + 1 : Nat) : Int) ≠ 0 := by omega
        exact (Int.mul_eq_zero.mp hb1_eq0).resolve_left hk
      have hgen_swap : ∀ u : Int × Int, InA1DualMonoid u →
          ∃ a b : Nat, u.1 = (a : Int) * g2.1 + (b : Int) * g1.1 ∧
                       u.2 = (a : Int) * g2.2 + (b : Int) * g1.2 := by
        intro u hu
        rcases hgen u hu with ⟨a, b, h1, h2⟩
        exact ⟨b, a, by omega, by omega⟩
      exact a1Dual_not_gen_aux g2 g1 hg2 hg1 hgen_swap hg2_0
  | succ k =>
    have hg1_0 : g1.1 = 0 := by
      have hk : ((k + 1 : Nat) : Int) ≠ 0 := by omega
      exact (Int.mul_eq_zero.mp ha1_eq0).resolve_left hk
    exact a1Dual_not_gen_aux g1 g2 hg1 hg2 hgen hg1_0

-- ============================================================================
-- Section 2: Weighted Euler Identity & SNC Transversality Equivalence
-- ============================================================================

private theorem finSum_zero {K : Type} [Field K] :
    ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | _ + 1 => by
      change (0 : K) + finSum (fun _ => (0 : K)) = 0
      rw [finSum_zero, add_zero]

private theorem finSum_add {K : Type} [Field K] :
    ∀ {n : Nat} (f g : Fin n → K),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by
      change (0 : K) = 0 + 0
      rw [add_zero]
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSum (fun i => f i.succ + g i.succ) =
        (f 0 + finSum (fun i => f i.succ)) + (g 0 + finSum (fun i => g i.succ))
      rw [finSum_add]
      rw [add_assoc, ← add_assoc (g 0), add_comm (g 0), add_assoc, ← add_assoc]

private theorem finSum_mul_right {K : Type} [Field K] :
    ∀ {n : Nat} (f : Fin n → K) (c : K),
      finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => by
      change (0 : K) = 0 * c
      rw [zero_mul]
  | _ + 1, f, c => by
      change f 0 * c + finSum (fun i => f i.succ * c) =
        (f 0 + finSum (fun i => f i.succ)) * c
      rw [finSum_mul_right, add_mul]

private theorem intCast_mul_nat {K : Type} [Field K] (b : Int) :
    ∀ (k : Nat), (((k : Int) * b : Int) : K) = ((k : Int) : K) * (b : K)
  | 0 => by
      change ((0 * b : Int) : K) = ((0 : Int) : K) * (b : K)
      rw [Int.zero_mul, Int.cast_zero, zero_mul]
  | k + 1 => by
      have h1 : (((k + 1 : Nat) : Int) * b) = ((k : Int) * b) + b := by
        have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
        rw [hk, Int.add_mul, Int.one_mul]
      have h2 : (((k + 1 : Nat) : Int) : K) = ((k : Int) : K) + (1 : K) := by
        have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
        rw [hk, Int.cast_add, Int.cast_one]
      rw [h1, Int.cast_add, intCast_mul_nat b k, h2, add_mul, one_mul]

private theorem intCast_mul {K : Type} [Field K] (a b : Int) :
    ((a * b : Int) : K) = (a : K) * (b : K) := by
  cases a with
  | ofNat k => exact intCast_mul_nat b k
  | negSucc k =>
    have ha : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    rw [ha, Int.neg_mul, Int.cast_neg, Int.cast_neg, intCast_mul_nat b (k + 1), neg_mul]

private theorem finSum_intDot {K : Type} [Field K] :
    ∀ {n : Nat} (ℓ m : Fin n → Int),
      finSum (fun i : Fin n => (ℓ i : K) * (m i : K)) = ((intDot ℓ m : Int) : K)
  | 0, _, _ => by
      change (0 : K) = ((0 : Int) : K)
      rw [Int.cast_zero]
  | _ + 1, ℓ, m => by
      change (ℓ 0 : K) * (m 0 : K) +
          finSum (fun i => (ℓ i.succ : K) * (m i.succ : K)) =
        (((ℓ 0 * m 0 + intDot (fun i => ℓ i.succ) (fun i => m i.succ)) : Int) : K)
      rw [finSum_intDot, Int.cast_add, intCast_mul]

private theorem weighted_euler_faceRestrict {K : Type} [Field K] {n : Nat}
    (ℓ : Fin n → Int) (d : Int) (z : Fin n → K) :
    ∀ f : LaurentPoly K n,
      finSum (fun i : Fin n => (ℓ i : K) * laurentEval (logDeriv i (faceRestrict ℓ d f)) z) =
        (d : K) * laurentEval (faceRestrict ℓ d f) z
  | [] => by
      have hz :
          (fun i : Fin n => (ℓ i : K) * laurentEval (logDeriv i (faceRestrict ℓ d ([] : LaurentPoly K n))) z) =
            (fun _ => (0 : K)) := by
        funext i
        change (ℓ i : K) * 0 = 0
        rw [mul_zero]
      rw [hz, finSum_zero]
      change (0 : K) = (d : K) * 0
      rw [mul_zero]
  | (c, m) :: rest => by
      have ih := weighted_euler_faceRestrict ℓ d z rest
      by_cases h : intDot ℓ m = d
      · have hfr : faceRestrict ℓ d ((c, m) :: rest) = (c, m) :: faceRestrict ℓ d rest := by
          change (if intDot ℓ m = d then (c, m) :: faceRestrict ℓ d rest else faceRestrict ℓ d rest) = _
          rw [if_pos h]
        rw [hfr]
        have hstep :
            (fun i : Fin n =>
              (ℓ i : K) * laurentEval (logDeriv i ((c, m) :: faceRestrict ℓ d rest)) z) =
            (fun i : Fin n =>
              ((ℓ i : K) * (m i : K)) * (c * monomEval m z) +
                (ℓ i : K) * laurentEval (logDeriv i (faceRestrict ℓ d rest)) z) := by
          funext i
          change (ℓ i : K) * (((m i : K) * c) * monomEval m z +
              laurentEval (logDeriv i (faceRestrict ℓ d rest)) z) = _
          rw [mul_add, mul_assoc, mul_assoc]
        rw [hstep, finSum_add, finSum_mul_right, finSum_intDot, h, ih]
        change (d : K) * (c * monomEval m z) + (d : K) * laurentEval (faceRestrict ℓ d rest) z =
          (d : K) * (c * monomEval m z + laurentEval (faceRestrict ℓ d rest) z)
        rw [mul_add]
      · have hfr : faceRestrict ℓ d ((c, m) :: rest) = faceRestrict ℓ d rest := by
          change (if intDot ℓ m = d then (c, m) :: faceRestrict ℓ d rest else faceRestrict ℓ d rest) = _
          rw [if_neg h]
        rw [hfr]
        exact ih

private theorem transversal_iff_exists_nonzero {K : Type} [Field K] {n : Nat}
    (I : Fin n → Prop) [DecidablePred I] (grad : Fin n → K) :
    TransversalToStratum I grad ↔ ∃ j : Fin n, ¬ I j ∧ grad j ≠ 0 := by
  constructor
  · intro hT
    apply Classical.byContradiction
    intro hno
    have hzero : ∀ j : Fin n, ¬ I j → grad j = 0 := by
      intro j hIj
      apply Classical.byContradiction
      intro hgj
      exact hno ⟨j, hIj, hgj⟩
    let β : Fin n → K := fun i => if I i then -grad i else 0
    have hβ_supp : ∀ i : Fin n, ¬ I i → β i = 0 := by
      intro i hIi
      dsimp [β]
      rw [if_neg hIi]
    have hlin : ∀ j : Fin n, (1 : K) * grad j + β j = 0 := by
      intro j
      dsimp [β]
      by_cases hIj : I j
      · rw [if_pos hIj, one_mul, add_neg_cancel]
      · rw [if_neg hIj, hzero j hIj, mul_zero, add_zero]
    have h10 : (1 : K) = 0 := (hT 1 β hβ_supp hlin).1
    exact one_ne_zero h10
  · rintro ⟨j, hIj, hgj⟩ α β hβ_supp hlin
    have hβj : β j = 0 := hβ_supp j hIj
    have hmul : α * grad j = 0 := by
      have hj := hlin j
      rw [hβj, add_zero] at hj
      exact hj
    have hα : α = 0 := (mul_eq_zero.mp hmul).resolve_right hgj
    refine ⟨hα, ?_⟩
    intro i
    have hi := hlin i
    rw [hα, zero_mul, zero_add] at hi
    exact hi

-- ============================================================================
-- Section 3: Tangency Counterexample vs Batyrev SNC Perturbation
-- ============================================================================

private theorem planar_examples {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ z1 z2 : K, z1 ≠ 0 → z2 ≠ 0 → tangentF z1 z2 = 0 →
      z1 * (tangentGrad z1 z2).1 ≠ 0 ∨ z2 * (tangentGrad z1 z2).2 ≠ 0) ∧
    (tangentF (1 : K) 0 = 0 ∧ (tangentGrad (1 : K) 0).1 = 0) ∧
    (∀ z1 z2 : K, z1 ≠ 0 → z2 ≠ 0 → sncG z1 z2 = 0 →
      z1 * (sncGrad z1 z2).1 ≠ 0 ∨ z2 * (sncGrad z1 z2).2 ≠ 0) ∧
    (∀ z1 : K, sncG z1 0 = 0 → (sncGrad z1 0).1 ≠ 0) ∧
    (∀ z2 : K, sncG 0 z2 = 0 → (sncGrad 0 z2).2 ≠ 0) ∧
    sncG (0 : K) 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z1 z2 _ hz2 _
    right
    change z2 * 1 ≠ 0
    rw [mul_one]
    exact hz2
  · constructor
    · change ((1 : K) - 1) * (1 - 1) + 0 = 0
      rw [sub_self, zero_mul, add_zero]
    · change (2 : K) * (1 - 1) = 0
      rw [sub_self, mul_zero]
  · intro z1 z2 _ hz2 _
    right
    change z2 * 1 ≠ 0
    rw [mul_one]
    exact hz2
  · intro z1 hg
    change (2 : K) * z1 ≠ 0
    have hz1 : z1 ≠ 0 := by
      intro h0
      change z1 * z1 - 1 + 0 = 0 at hg
      rw [h0, zero_mul, add_zero, zero_sub] at hg
      have h10 : (1 : K) = 0 := by
        have hneg := congrArg Neg.neg hg
        rw [neg_neg, neg_zero] at hneg
        exact hneg
      exact one_ne_zero h10
    exact mul_ne_zero h2 hz1
  · intro _ _
    change (1 : K) ≠ 0
    exact one_ne_zero
  · change (0 : K) * 0 - 1 + 0 ≠ 0
    intro h0
    rw [zero_mul, add_zero, zero_sub] at h0
    have h10 : (1 : K) = 0 := by
      have hneg := congrArg Neg.neg h0
      rw [neg_neg, neg_zero] at hneg
      exact hneg
    exact one_ne_zero h10

-- ============================================================================
-- Section 4: A_1 Toric Desingularization & Failure of Ampleness
-- ============================================================================

private def a1Subcone1Inv : Fin 2 → Fin 2 → Int :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 0 => 0
    | _, _ => 1

private def a1Subcone2Inv : Fin 2 → Fin 2 → Int :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => -1
    | _, _ => 1

private theorem a1Subcone1_unimodular : IsUnimodular a1Subcone1 := by
  refine ⟨a1Subcone1Inv, ?_, ?_⟩
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl

private theorem a1Subcone2_unimodular : IsUnimodular a1Subcone2 := by
  refine ⟨a1Subcone2Inv, ?_, ?_⟩
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl

private theorem pullbackExceptionalIntersection_eq_zero (m : Int × Int) :
    pullbackExceptionalIntersection m = 0 := by
  unfold pullbackExceptionalIntersection
  omega

-- ============================================================================
-- Section 5: Main Solution
-- ============================================================================

theorem solution :
    ((∀ n : Nat, IsUnimodular (simplexVertexMat n)) ∧
     ¬ IsUnimodular a1RayMat ∧
     (¬ ∃ g1 g2 : Int × Int, GeneratedByTwo g1 g2)) ∧
    (∀ (K : Type) [Field K] (n : Nat),
      (∀ (f : LaurentPoly K n) (ℓ : Fin n → Int) (d : Int) (z : Fin n → K),
        finSum (fun i : Fin n => (ℓ i : K) * laurentEval (logDeriv i (faceRestrict ℓ d f)) z) =
          (d : K) * laurentEval (faceRestrict ℓ d f) z) ∧
      (∀ (I : Fin n → Prop) [DecidablePred I] (grad : Fin n → K),
        TransversalToStratum I grad ↔ ∃ j : Fin n, ¬ I j ∧ grad j ≠ 0)) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ z1 z2 : K, z1 ≠ 0 → z2 ≠ 0 → tangentF z1 z2 = 0 →
        z1 * (tangentGrad z1 z2).1 ≠ 0 ∨ z2 * (tangentGrad z1 z2).2 ≠ 0) ∧
      (tangentF (1 : K) 0 = 0 ∧ (tangentGrad (1 : K) 0).1 = 0) ∧
      (∀ z1 z2 : K, z1 ≠ 0 → z2 ≠ 0 → sncG z1 z2 = 0 →
        z1 * (sncGrad z1 z2).1 ≠ 0 ∨ z2 * (sncGrad z1 z2).2 ≠ 0) ∧
      (∀ z1 : K, sncG z1 0 = 0 → (sncGrad z1 0).1 ≠ 0) ∧
      (∀ z2 : K, sncG 0 z2 = 0 → (sncGrad 0 z2).2 ≠ 0) ∧
      sncG (0 : K) 0 ≠ 0) ∧
    (IsUnimodular a1Subcone1 ∧
     IsUnimodular a1Subcone2 ∧
     ∀ m : Int × Int, pullbackExceptionalIntersection m = 0) :=
  ⟨⟨simplexVertexMat_unimodular, a1RayMat_not_unimodular, a1Dual_not_generated_by_two⟩,
   fun _ _ _ => ⟨fun f ℓ d z => weighted_euler_faceRestrict ℓ d z f,
                 fun I _ grad => transversal_iff_exists_nonzero I grad⟩,
   fun _ _ h2 => planar_examples h2,
   ⟨a1Subcone1_unimodular, a1Subcone2_unimodular, pullbackExceptionalIntersection_eq_zero⟩⟩

end OMA.P_mo_158726

theorem OMA.solution : type_of% @OMA.S_mo_158726.main :=
  OMA.P_mo_158726.solution
