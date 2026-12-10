import OMAStatements.S_mo_406742
import Mathlib.Algebra.Order.Field.Rat

/-!
# Proof of MathOverflow 406742: Trace Forms and the Basic Inner Product

We prove all four parts of the trace-form basic inner product theorem:
1. Exact `sl_2`-weight-square binomial identity `(1/2) * sl2WeightSqSum m = choose (m + 2) 3`
   and the sharp multiplicity criterion `sl2TraceFormVal c = 2 <-> c 1 = 2 /\ forall m >= 2, c m = 0`.
2. Concrete verification that `soTraceForm` on `so_m(Q)` (`m >= 4`) is symmetric,
   `ad`-invariant, positive definite, evaluates to `2` on `soCoroot m hm`, and is minimal
   among positive invariant scalar multiples taking values in `2Z` on `soCoroot m hm`.
3. Exact adjoint-vs-defining trace identity `soAdTraceForm X Y = (m - 2) * soTraceForm X Y`
   for all `m` and skew-symmetric `X, Y`, plus the explicit coroot counterexample `2(m - 2) != 2`
   for `m >= 4`.
4. Concrete `sl_n(Q)` (`n >= 2`) evaluation showing `slTraceForm (slCoroot n hn) (slCoroot n hn) = 1`
   while the block-diagonal doubled representation evaluates to `2`.
-/

namespace OMA.P_mo_406742

open OMA.S_mo_406742

/-! ## Section 1: Exact `sl_2` Binomial Formula and Multiplicity Criterion -/

private lemma sum_weights_zero (m : ℕ) :
    ∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ)) = 0 := by
  have hrev :
      ∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ)) =
        ∑ j : Fin (m + 1), -((m : ℚ) - 2 * (j : ℚ)) := by
    refine Fintype.sum_equiv
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
      _ _ fun j => ?_
    have hj : (j.rev : ℕ) = m - j.1 := by
      simp [Fin.val_rev]
    have hle : j.1 ≤ m := Nat.le_of_lt_succ j.2
    have hq : ((j.rev : ℕ) : ℚ) = (m : ℚ) - (j.1 : ℚ) := by
      rw [hj, Nat.cast_sub hle]
    dsimp only [Equiv.coe_fn_mk]
    rw [hq]
    ring
  rw [Finset.sum_neg_distrib] at hrev
  have h2 : (2 : ℚ) * (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) = 0 := by
    have hadd := congrArg (fun x => (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) + x) hrev
    have hr : (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) +
        -(∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) = 0 := add_neg_cancel _
    rw [hr] at hadd
    calc (2 : ℚ) * (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ)))
        = (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) +
            (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) := by ring
      _ = 0 := hadd
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sl2WeightSqSum_succ (m : ℕ) :
    sl2WeightSqSum (m + 1) = sl2WeightSqSum m + ((m : ℚ) + 1) * ((m : ℚ) + 2) := by
  unfold sl2WeightSqSum
  rw [Fin.sum_univ_castSucc]
  have hlast : (((m + 1 : ℕ) : ℚ) - 2 * ((Fin.last (m + 1) : ℕ) : ℚ)) ^ 2 =
      ((m : ℚ) + 1) ^ 2 := by
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  rw [hlast]
  have hsplit :
      (∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℚ) - 2 * ((i.castSucc : ℕ) : ℚ)) ^ 2) =
        (∑ i : Fin (m + 1), ((m : ℚ) - 2 * (i : ℚ)) ^ 2) +
          2 * (∑ i : Fin (m + 1), ((m : ℚ) - 2 * (i : ℚ))) +
          (∑ _i : Fin (m + 1), (1 : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsplit, sum_weights_zero m, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma two_mul_choose_two (m : ℕ) :
    2 * Nat.choose (m + 2) 2 = (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : Nat.choose (m + 3) 2 = Nat.choose (m + 2) 1 + Nat.choose (m + 2) 2 :=
      Nat.choose_succ_succ (m + 2) 1
    rw [hstep, Nat.choose_one_right, mul_add, ih]
    ring

private lemma six_mul_choose_three (m : ℕ) :
    6 * Nat.choose (m + 2) 3 = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : Nat.choose (m + 3) 3 = Nat.choose (m + 2) 2 + Nat.choose (m + 2) 3 :=
      Nat.choose_succ_succ (m + 2) 2
    rw [hstep, mul_add, ih]
    have h2 := two_mul_choose_two m
    have h62 : 6 * Nat.choose (m + 2) 2 = 3 * ((m + 1) * (m + 2)) := by
      calc 6 * Nat.choose (m + 2) 2 = 3 * (2 * Nat.choose (m + 2) 2) := by ring
        _ = 3 * ((m + 1) * (m + 2)) := by rw [h2]
    rw [h62]
    ring

private lemma three_mul_sl2WeightSqSum (m : ℕ) :
    3 * sl2WeightSqSum m = (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) := by
  induction m with
  | zero =>
    unfold sl2WeightSqSum
    simp
  | succ m ih =>
    rw [sl2WeightSqSum_succ, mul_add, ih]
    push_cast
    ring

private theorem sl2WeightSqSum_eq_choose (m : ℕ) :
    (1 / 2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m + 2) 3 : ℚ) := by
  have h1 := three_mul_sl2WeightSqSum m
  have h2 : (6 : ℚ) * (Nat.choose (m + 2) 3 : ℚ) = (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) := by
    have hnat := congrArg (Nat.cast (R := ℚ)) (six_mul_choose_three m)
    push_cast at hnat
    exact hnat
  have h6 : (6 : ℚ) * ((1 / 2 : ℚ) * sl2WeightSqSum m) = (6 : ℚ) * (Nat.choose (m + 2) 3 : ℚ) := by
    calc (6 : ℚ) * ((1 / 2 : ℚ) * sl2WeightSqSum m) = 3 * sl2WeightSqSum m := by ring
      _ = (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) := h1
      _ = (6 : ℚ) * (Nat.choose (m + 2) 3 : ℚ) := h2.symm
  exact mul_left_cancel₀ (by norm_num) h6

private lemma choose_three_ge_four {k : ℕ} (hk : 2 ≤ k) :
    4 ≤ Nat.choose (k + 2) 3 := by
  have h6 := six_mul_choose_three k
  have hprod : 24 ≤ k * (k + 1) * (k + 2) := by
    have h1 : 2 * 3 ≤ k * (k + 1) := Nat.mul_le_mul hk (Nat.add_le_add_right hk 1)
    have h2 : 4 ≤ k + 2 := Nat.add_le_add_right hk 2
    exact Nat.le_trans (by norm_num : 24 ≤ 2 * 3 * 4) (Nat.mul_le_mul h1 h2)
  omega

private theorem sl2TraceFormVal_eq_two_iff (N : ℕ) (hN : 2 ≤ N) (c : Fin N → ℕ) :
    sl2TraceFormVal c = 2 ↔
      c ⟨1, by omega⟩ = 2 ∧ ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
  have hval : sl2TraceFormVal c =
      ((∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3 : ℕ) : ℚ) := by
    unfold sl2TraceFormVal
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul, ← sl2WeightSqSum_eq_choose m.1]
    ring
  rw [hval]
  have hcast : (((∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3 : ℕ) : ℚ) = 2) ↔
      (∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3 = 2) := by
    constructor
    · intro h
      exact Nat.cast_injective (R := ℚ) (by simpa using h)
    · intro h
      exact_mod_cast h
  rw [hcast]
  let idx1 : Fin N := ⟨1, by omega⟩
  constructor
  · intro hsum
    have hge2 : ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
      intro m hm
      have hle : c m * Nat.choose (m.1 + 2) 3 ≤ 2 := by
        calc c m * Nat.choose (m.1 + 2) 3
            ≤ ∑ x : Fin N, c x * Nat.choose (x.1 + 2) 3 :=
              Finset.single_le_sum (f := fun x : Fin N => c x * Nat.choose (x.1 + 2) 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
          _ = 2 := hsum
      have h4 : 4 ≤ Nat.choose (m.1 + 2) 3 := choose_three_ge_four hm
      by_contra hne
      have hpos : 1 ≤ c m := Nat.pos_of_ne_zero hne
      have hmul : 4 ≤ c m * Nat.choose (m.1 + 2) 3 := by
        calc 4 = 1 * 4 := by ring
          _ ≤ c m * Nat.choose (m.1 + 2) 3 := Nat.mul_le_mul hpos h4
      omega
    have hsingle : (∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3) =
        c idx1 * Nat.choose (idx1.1 + 2) 3 := by
      refine Finset.sum_eq_single idx1 ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro m _ hne
      by_cases hm0 : m.1 = 0
      · rw [hm0]
        simp
      · have hm2 : 2 ≤ m.1 := by
          have hne1 : m.1 ≠ 1 := fun h => hne (Fin.ext h)
          omega
        rw [hge2 m hm2, zero_mul]
    rw [hsingle] at hsum
    have hc3 : Nat.choose (idx1.1 + 2) 3 = 1 := by simp [idx1]
    rw [hc3, mul_one] at hsum
    exact ⟨hsum, hge2⟩
  · rintro ⟨hc1, hge2⟩
    have hsingle : (∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3) =
        c idx1 * Nat.choose (idx1.1 + 2) 3 := by
      refine Finset.sum_eq_single idx1 ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro m _ hne
      by_cases hm0 : m.1 = 0
      · rw [hm0]
        simp
      · have hm2 : 2 ≤ m.1 := by
          have hne1 : m.1 ≠ 1 := fun h => hne (Fin.ext h)
          omega
        rw [hge2 m hm2, zero_mul]
    rw [hsingle, hc1]
    simp [idx1]

/-! ## Section 2: Concrete `so_m(Q)` Defining Trace Form -/

private lemma isSkew_entry {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (hX : isSkew X)
    (i j : Fin m) : X j i = -X i j := by
  have h := congrFun (congrFun hX i) j
  simpa [Matrix.transpose_apply] using h

private lemma isSkew_diag {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (hX : isSkew X)
    (i : Fin m) : X i i = 0 := by
  have h := isSkew_entry hX i i
  have h2 : (2 : ℚ) * X i i = 0 := by
    have hadd := congrArg (fun x => X i i + x) h
    rw [add_neg_cancel] at hadd
    calc (2 : ℚ) * X i i = X i i + X i i := by ring
      _ = 0 := hadd
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma soTraceForm_symm {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) :
    soTraceForm X Y = soTraceForm Y X := by
  unfold soTraceForm
  rw [Matrix.trace_mul_comm]

private lemma soTraceForm_ad_inv {m : ℕ} (X Y Z : Matrix (Fin m) (Fin m) ℚ) :
    soTraceForm (lieBracket Z X) Y + soTraceForm X (lieBracket Z Y) = 0 := by
  unfold soTraceForm lieBracket
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : (Z * X * Y).trace = (X * Y * Z).trace := by
    rw [mul_assoc Z X Y, Matrix.trace_mul_comm Z (X * Y)]
  have h2 : (X * (Z * Y)).trace = (X * Z * Y).trace := by rw [mul_assoc]
  have h3 : (X * (Y * Z)).trace = (X * Y * Z).trace := by rw [mul_assoc]
  rw [h1, h2, h3]
  ring

private lemma soTraceForm_self_eq_sum_sq {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (hX : isSkew X) :
    soTraceForm X X = (1 / 2 : ℚ) * ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2 := by
  unfold soTraceForm
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hneg : (∑ i : Fin m, ∑ j : Fin m, X i j * X j i) =
      -(∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [isSkew_entry hX i j]
    ring
  rw [hneg]
  ring

private lemma soTraceForm_pos {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ}
    (hX : isSkew X) (hne : X ≠ 0) : 0 < soTraceForm X X := by
  rw [soTraceForm_self_eq_sum_sq hX]
  have hex : ∃ i j : Fin m, X i j ≠ 0 := by
    by_contra hall
    apply hne
    ext i j
    by_contra h
    exact hall ⟨i, j, h⟩
  rcases hex with ⟨i₀, j₀, hij⟩
  have hsq_pos : (0 : ℚ) < (X i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij
  have hrow : (X i₀ j₀) ^ 2 ≤ ∑ j : Fin m, (X i₀ j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X i₀ j)) (Finset.mem_univ j₀)
  have htot : (∑ j : Fin m, (X i₀ j) ^ 2) ≤ ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2 :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (X i j))
      (Finset.mem_univ i₀)
  have hsum_pos : (0 : ℚ) < ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2 :=
    lt_of_lt_of_le hsq_pos (le_trans hrow htot)
  exact mul_pos (div_pos zero_lt_one zero_lt_two) hsum_pos

private lemma isSkew_skewBasis {m : ℕ} (a b : Fin m) : isSkew (skewBasis a b) := by
  unfold isSkew skewBasis
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases h1 : j = a ∧ i = b
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hab : j = i
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · by_cases h2 : i = a ∧ j = b
    · rcases h2 with ⟨rfl, rfl⟩
      have hba : j ≠ i := fun h => h1 ⟨h, h.symm⟩
      simp [hba, hba.symm]
    · have h1' : ¬(i = b ∧ j = a) := fun ⟨hib, hja⟩ => h1 ⟨hja, hib⟩
      have h2' : ¬(j = b ∧ i = a) := fun ⟨hjb, hia⟩ => h2 ⟨hia, hjb⟩
      simp [h1, h2, h1', h2']

private lemma isSkew_soCoroot (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  unfold isSkew soCoroot
  rw [Matrix.transpose_sub, isSkew_skewBasis, isSkew_skewBasis]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply]
  ring

private lemma sum_ite_eq_single_val {m : ℕ} (p : Fin m) (v : ℚ) :
    (∑ i : Fin m, if i = p then v else 0) = v := by
  simp

private lemma soTraceForm_soCoroot (m : ℕ) (hm : 4 ≤ m) :
    soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  rw [soTraceForm_self_eq_sum_sq (isSkew_soCoroot m hm)]
  let f0 : Fin m := ⟨0, by omega⟩
  let f1 : Fin m := ⟨1, by omega⟩
  let f2 : Fin m := ⟨2, by omega⟩
  let f3 : Fin m := ⟨3, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by simp [f0, f1] at h
  have h02 : f0 ≠ f2 := fun h => by simp [f0, f2] at h
  have h03 : f0 ≠ f3 := fun h => by simp [f0, f3] at h
  have h12 : f1 ≠ f2 := fun h => by simp [f1, f2] at h
  have h13 : f1 ≠ f3 := fun h => by simp [f1, f3] at h
  have h23 : f2 ≠ f3 := fun h => by simp [f2, f3] at h
  have hentry : ∀ i j : Fin m, (soCoroot m hm i j) ^ 2 =
      (if i = f0 ∧ j = f1 then (1 : ℚ) else 0) +
      (if i = f1 ∧ j = f0 then (1 : ℚ) else 0) +
      (if i = f2 ∧ j = f3 then (1 : ℚ) else 0) +
      (if i = f3 ∧ j = f2 then (1 : ℚ) else 0) := by
    intro i j
    unfold soCoroot skewBasis
    simp only [Matrix.sub_apply, Matrix.of_apply]
    change (((if i = f0 ∧ j = f1 then (1 : ℚ) else 0) -
        (if i = f1 ∧ j = f0 then (1 : ℚ) else 0)) -
      ((if i = f2 ∧ j = f3 then (1 : ℚ) else 0) -
        (if i = f3 ∧ j = f2 then (1 : ℚ) else 0))) ^ 2 = _
    by_cases c1 : i = f0 ∧ j = f1
    · rcases c1 with ⟨rfl, rfl⟩
      simp [h01, h02, h03]
    · by_cases c2 : i = f1 ∧ j = f0
      · rcases c2 with ⟨rfl, rfl⟩
        simp [h01.symm, h12, h13]
      · by_cases c3 : i = f2 ∧ j = f3
        · rcases c3 with ⟨rfl, rfl⟩
          simp [h02.symm, h12.symm, h23]
        · by_cases c4 : i = f3 ∧ j = f2
          · rcases c4 with ⟨rfl, rfl⟩
            simp [h03.symm, h13.symm, h23.symm]
          · simp [c1, c2, c3, c4]
  have hsum4 : (∑ i : Fin m, ∑ j : Fin m, (soCoroot m hm i j) ^ 2) = 4 := by
    have hpair : ∀ a b : Fin m,
        (∑ i : Fin m, ∑ j : Fin m, if i = a ∧ j = b then (1 : ℚ) else 0) = 1 := by
      intro a b
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, if i = a ∧ j = b then (1 : ℚ) else 0) =
            if i = a then 1 else 0 := by
        intro i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      simp_rw [hinner]
      exact sum_ite_eq_single_val a 1
    simp_rw [hentry, Finset.sum_add_distrib, hpair]
    norm_num
  rw [hsum4]
  norm_num

private lemma soTraceForm_minimal (m : ℕ) (hm : 4 ≤ m) (α : ℚ) (hα : 0 < α)
    (hint : ∃ k : ℤ, α * soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * (k : ℚ)) :
    1 ≤ α := by
  rw [soTraceForm_soCoroot m hm] at hint
  rcases hint with ⟨k, hk⟩
  have hαk : α = (k : ℚ) := by
    have h2 : (2 : ℚ) * α = (2 : ℚ) * (k : ℚ) := by
      rw [mul_comm, hk]
    exact mul_left_cancel₀ (by norm_num) h2
  rw [hαk] at hα ⊢
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast hα
  have hk1 : (1 : ℤ) ≤ k := hk_pos
  exact_mod_cast hk1

/-! ## Section 3: Exact Adjoint-vs-Defining Trace Identity on `so_m(Q)` -/

private lemma mul_skewBasis_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (M * skewBasis a b) i j =
      (if j = b then M i a else 0) - (if j = a then M i b else 0) := by
  rw [Matrix.mul_apply]
  unfold skewBasis
  simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin m, M i k * if k = a ∧ j = b then (1 : ℚ) else 0) =
      if j = b then M i a else 0 := by
    by_cases hjb : j = b
    · subst hjb
      simp
    · simp [hjb]
  have h2 : (∑ k : Fin m, M i k * if k = b ∧ j = a then (1 : ℚ) else 0) =
      if j = a then M i b else 0 := by
    by_cases hja : j = a
    · subst hja
      simp
    · simp [hja]
  rw [h1, h2]

private lemma skewBasis_mul_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (skewBasis a b * M) i j =
      (if i = a then M b j else 0) - (if i = b then M a j else 0) := by
  rw [Matrix.mul_apply]
  unfold skewBasis
  simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin m, (if i = a ∧ k = b then (1 : ℚ) else 0) * M k j) =
      if i = a then M b j else 0 := by
    by_cases hia : i = a
    · subst hia
      simp
    · simp [hia]
  have h2 : (∑ k : Fin m, (if i = b ∧ k = a then (1 : ℚ) else 0) * M k j) =
      if i = b then M a j else 0 := by
    by_cases hib : i = b
    · subst hib
      simp
    · simp [hib]
  rw [h1, h2]

private lemma ad_skewBasis_diag {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ}
    (hX : isSkew X) (hY : isSkew Y) {a b : Fin m} (hab : a ≠ b) :
    (lieBracket X (lieBracket Y (skewBasis a b))) a b =
      (X * Y) a a + (Y * X) b b - 2 * (X a b * Y b a) := by
  unfold lieBracket
  have hsub : (X * (Y * skewBasis a b - skewBasis a b * Y) -
      (Y * skewBasis a b - skewBasis a b * Y) * X) =
      (X * Y) * skewBasis a b - X * (skewBasis a b * Y) -
        (Y * skewBasis a b) * X + skewBasis a b * (Y * X) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hsub]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  have h1 : ((X * Y) * skewBasis a b) a b = (X * Y) a a := by
    rw [mul_skewBasis_apply, if_pos rfl, if_neg hab.symm, sub_zero]
  have h4 : (skewBasis a b * (Y * X)) a b = (Y * X) b b := by
    rw [skewBasis_mul_apply, if_pos rfl, if_neg hab, sub_zero]
  have h2 : (X * (skewBasis a b * Y)) a b = X a b * Y b a := by
    rw [Matrix.mul_apply]
    simp_rw [skewBasis_mul_apply]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hs1 : (∑ k : Fin m, X a k * if k = a then Y b b else 0) = 0 := by
      simp [isSkew_diag hX a]
    have hs2 : (∑ k : Fin m, X a k * if k = b then Y a b else 0) = X a b * Y a b := by
      simp
    rw [hs1, hs2, zero_sub, isSkew_entry hY a b]
    ring
  have h3 : ((Y * skewBasis a b) * X) a b = X a b * Y b a := by
    rw [Matrix.mul_apply]
    simp_rw [mul_skewBasis_apply]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hs1 : (∑ k : Fin m, (if k = b then Y a a else 0) * X k b) = 0 := by
      simp [isSkew_diag hY a]
    have hs2 : (∑ k : Fin m, (if k = a then Y a b else 0) * X k b) = Y a b * X a b := by
      simp
    rw [hs1, hs2, zero_sub, isSkew_entry hY a b]
    ring
  rw [h1, h2, h3, h4]
  ring

private lemma skew_mul_diag_comm {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ}
    (hX : isSkew X) (hY : isSkew Y) (a : Fin m) :
    (X * Y) a a = (Y * X) a a := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [isSkew_entry hX k a, isSkew_entry hY a k]
  ring

private theorem soAdTraceForm_eq {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ)
    (hX : isSkew X) (hY : isSkew Y) :
    soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y := by
  unfold soAdTraceForm soTraceForm
  set f : Fin m → Fin m → ℚ := fun a b => (X * Y) a a + (Y * X) b b - 2 * (X a b * Y b a)
  have hsum_lt :
      (∑ a : Fin m, ∑ b : Fin m,
        if a < b then (lieBracket X (lieBracket Y (skewBasis a b))) a b else 0) =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
      exact ad_skewBasis_diag hX hY (ne_of_lt hlt)
    · simp [hlt]
  rw [hsum_lt]
  have hfsym : ∀ a b : Fin m, f b a = f a b := by
    intro a b
    dsimp only [f]
    rw [skew_mul_diag_comm hX hY a, skew_mul_diag_comm hX hY b,
      isSkew_entry hX a b, isSkew_entry hY b a]
    ring
  have hgt_eq : (∑ a : Fin m, ∑ b : Fin m, if b < a then f a b else 0) =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hfsym b a]
  have hne_eq :
      2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) =
        (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then f a b else 0) := by
    calc 2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0)
        = (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) +
            (∑ a : Fin m, ∑ b : Fin m, if b < a then f a b else 0) := by
            rw [hgt_eq]; ring
      _ = ∑ a : Fin m, ∑ b : Fin m,
            ((if a < b then f a b else 0) + (if b < a then f a b else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_add_distrib).symm
      _ = ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then f a b else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · simp [hlt, not_lt_of_gt hlt, ne_of_lt hlt]
            · simp
            · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]
  have htot_split :
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then f a b else 0) +
        (∑ a : Fin m, f a a) =
      (∑ a : Fin m, ∑ b : Fin m, f a b) := by
    have hdiag : (∑ a : Fin m, f a a) =
        ∑ a : Fin m, ∑ b : Fin m, if a = b then f a b else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      symm
      refine Finset.sum_eq_single a (fun b _ hba => if_neg (Ne.symm hba))
        (fun h => absurd (Finset.mem_univ _) h) |>.trans (if_pos rfl)
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp [hab]
  have hsum_all : (∑ a : Fin m, ∑ b : Fin m, f a b) =
      (2 * (m : ℚ) - 2) * (X * Y).trace := by
    have h1 : (∑ a : Fin m, ∑ _b : Fin m, (X * Y) a a) = (m : ℚ) * (X * Y).trace := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
    have h2 : (∑ _a : Fin m, ∑ b : Fin m, (Y * X) b b) = (m : ℚ) * (X * Y).trace := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Matrix.trace_mul_comm X Y]
      rfl
    have h3 : (∑ a : Fin m, ∑ b : Fin m, 2 * (X a b * Y b a)) = 2 * (X * Y).trace := by
      simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hsplit : (∑ a : Fin m, ∑ b : Fin m, f a b) =
        (∑ a : Fin m, ∑ _b : Fin m, (X * Y) a a) +
        (∑ _a : Fin m, ∑ b : Fin m, (Y * X) b b) -
        (∑ a : Fin m, ∑ b : Fin m, 2 * (X a b * Y b a)) := by
      dsimp only [f]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]
    ring
  have hsum_diag : (∑ a : Fin m, f a a) = 2 * (X * Y).trace := by
    have hterm : ∀ a : Fin m, f a a = (X * Y) a a + (Y * X) a a := by
      intro a
      dsimp only [f]
      rw [isSkew_diag hX a, zero_mul, mul_zero, sub_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have ht1 : (∑ a : Fin m, (X * Y) a a) = (X * Y).trace := rfl
    have ht2 : (∑ a : Fin m, (Y * X) a a) = (X * Y).trace := by
      rw [Matrix.trace_mul_comm X Y]; rfl
    rw [ht1, ht2]
    ring
  have hsum_final :
      (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) =
        ((m : ℚ) - 2) * (X * Y).trace := by
    have h2 : 2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) =
        2 * (((m : ℚ) - 2) * (X * Y).trace) := by
      have hsub : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then f a b else 0) =
          (∑ a : Fin m, ∑ b : Fin m, f a b) - (∑ a : Fin m, f a a) :=
        eq_sub_of_add_eq htot_split
      rw [hne_eq, hsub, hsum_all, hsum_diag]
      ring
    exact mul_left_cancel₀ (by norm_num) h2
  rw [hsum_final]
  ring

private lemma soAdTraceForm_soCoroot (m : ℕ) (hm : 4 ≤ m) :
    soAdTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * ((m : ℚ) - 2) ∧
    soAdTraceForm (soCoroot m hm) (soCoroot m hm) ≠ 2 := by
  have heq : soAdTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * ((m : ℚ) - 2) := by
    rw [soAdTraceForm_eq _ _ (isSkew_soCoroot m hm) (isSkew_soCoroot m hm),
      soTraceForm_soCoroot m hm]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h2
  have hm4 : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hge4 : (4 : ℚ) ≤ 2 * ((m : ℚ) - 2) := by
    calc (4 : ℚ) = 2 * ((4 : ℚ) - 2) := by norm_num
      _ ≤ 2 * ((m : ℚ) - 2) := by
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hm4 2) (by norm_num)
  rw [h2] at hge4
  exact absurd hge4 (by decide)

/-! ## Section 4: `sl_n(Q)` Defining vs. Doubled Representation -/

private theorem sl_coroot_contrast (n : ℕ) (hn : 2 ≤ n) :
    (slCoroot n hn).trace = 0 ∧
    slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 ∧
    (1 / 2 : ℚ) *
      (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
        Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by simp [f0, f1] at h
  have htr : (slCoroot n hn).trace = 0 := by
    rw [Matrix.trace]
    unfold slCoroot
    simp only [Matrix.diag_apply, Matrix.of_apply, and_self, Finset.sum_sub_distrib]
    change (∑ x : Fin n, if x = f0 then (1 : ℚ) else 0) -
      (∑ x : Fin n, if x = f1 then (1 : ℚ) else 0) = 0
    simp
  have hsq : (slCoroot n hn * slCoroot n hn).trace = 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin n, (slCoroot n hn * slCoroot n hn) i i =
        (if i = f0 then (1 : ℚ) else 0) + (if i = f1 then (1 : ℚ) else 0) := by
      intro i
      rw [Matrix.mul_apply]
      unfold slCoroot
      simp only [Matrix.of_apply]
      change (∑ k : Fin n,
          ((if i = f0 ∧ k = f0 then (1 : ℚ) else 0) -
            (if i = f1 ∧ k = f1 then (1 : ℚ) else 0)) *
          ((if k = f0 ∧ i = f0 then (1 : ℚ) else 0) -
            (if k = f1 ∧ i = f1 then (1 : ℚ) else 0))) = _
      by_cases hi0 : i = f0
      · rw [hi0]
        have hterm : ∀ k : Fin n,
            ((if f0 = f0 ∧ k = f0 then (1 : ℚ) else 0) -
              (if f0 = f1 ∧ k = f1 then (1 : ℚ) else 0)) *
            ((if k = f0 ∧ f0 = f0 then (1 : ℚ) else 0) -
              (if k = f1 ∧ f0 = f1 then (1 : ℚ) else 0)) =
            if k = f0 then 1 else 0 := by
          intro k
          by_cases hk : k = f0
          · rw [hk]; simp [h01]
          · simp [hk, h01]
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        simp [h01]
      · by_cases hi1 : i = f1
        · rw [hi1]
          have hterm : ∀ k : Fin n,
              ((if f1 = f0 ∧ k = f0 then (1 : ℚ) else 0) -
                (if f1 = f1 ∧ k = f1 then (1 : ℚ) else 0)) *
              ((if k = f0 ∧ f1 = f0 then (1 : ℚ) else 0) -
                (if k = f1 ∧ f1 = f1 then (1 : ℚ) else 0)) =
              if k = f1 then 1 else 0 := by
            intro k
            by_cases hk : k = f1
            · rw [hk]; simp [h01.symm]
            · simp [hk, h01.symm]
          rw [Finset.sum_congr rfl fun k _ => hterm k]
          simp [h01.symm]
        · have hterm : ∀ k : Fin n,
              ((if i = f0 ∧ k = f0 then (1 : ℚ) else 0) -
                (if i = f1 ∧ k = f1 then (1 : ℚ) else 0)) *
              ((if k = f0 ∧ i = f0 then (1 : ℚ) else 0) -
                (if k = f1 ∧ i = f1 then (1 : ℚ) else 0)) = 0 := by
            intro k
            simp [hi0, hi1]
          rw [Finset.sum_congr rfl fun k _ => hterm k]
          simp [hi0, hi1]
    simp only [Matrix.diag_apply]
    simp_rw [hdiag, Finset.sum_add_distrib]
    simp
    norm_num
  have h1 : slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 := by
    unfold slTraceForm
    rw [hsq]
    norm_num
  have h2 : (1 / 2 : ℚ) *
      (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
        Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have htr_blk :
        (Matrix.fromBlocks (slCoroot n hn * slCoroot n hn) 0 0
          (slCoroot n hn * slCoroot n hn)).trace =
        (slCoroot n hn * slCoroot n hn).trace + (slCoroot n hn * slCoroot n hn).trace := by
      rw [Matrix.trace, Fintype.sum_sum_type]
      simp [Matrix.trace]
    rw [htr_blk, hsq]
    norm_num
  exact ⟨htr, h1, h2⟩

end OMA.P_mo_406742

theorem OMA.solution : type_of% @OMA.S_mo_406742.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_406742.sl2WeightSqSum_eq_choose
  · exact OMA.P_mo_406742.sl2TraceFormVal_eq_two_iff
  · intro m hm
    exact ⟨OMA.P_mo_406742.soTraceForm_symm,
      OMA.P_mo_406742.soTraceForm_ad_inv,
      fun _ hX hne => OMA.P_mo_406742.soTraceForm_pos hX hne,
      OMA.P_mo_406742.isSkew_soCoroot m hm,
      OMA.P_mo_406742.soTraceForm_soCoroot m hm,
      fun α hα hint => OMA.P_mo_406742.soTraceForm_minimal m hm α hα hint⟩
  · exact fun _ X Y hX hY => OMA.P_mo_406742.soAdTraceForm_eq X Y hX hY
  · exact OMA.P_mo_406742.soAdTraceForm_soCoroot
  · exact OMA.P_mo_406742.sl_coroot_contrast

