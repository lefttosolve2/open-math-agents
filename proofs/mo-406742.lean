import OMAStatements.S_mo_406742
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux406742
open OMA.S_mo_406742

lemma sumsq (m : ℕ) : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((m : ℚ) - 2 * (j : ℚ)) ^ 2 =
    n * (m : ℚ) ^ 2 - 2 * m * n * (n - 1) + 4 * (n * (n - 1) * (2 * n - 1) / 6) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma choose2 : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℚ) = m * (m - 1) / 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

lemma choose3 : ∀ m : ℕ, (((m + 2).choose 3 : ℕ) : ℚ) = (m : ℚ) * (m + 1) * (m + 2) / 6 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.choose_succ_succ', Nat.cast_add, ih, choose2]
    push_cast
    ring

lemma part1 (m : ℕ) : (1 / 2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m + 2) 3 : ℚ) := by
  unfold sl2WeightSqSum
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m : ℚ) - 2 * (j : ℚ)) ^ 2) (m + 1), sumsq, choose3]
  push_cast
  ring

lemma skew_diag {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X) (i j : Fin m) :
    X j i = - X i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.transpose_apply] using this

lemma mul_skewBasis {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b i l : Fin m) :
    (M * skewBasis a b) i l = (if l = b then M i a else 0) - (if l = a then M i b else 0) := by
  simp [Matrix.mul_apply, skewBasis, mul_sub, Finset.sum_sub_distrib, ite_and]

lemma skewBasis_mul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b i l : Fin m) :
    (skewBasis a b * M) i l = (if i = a then M b l else 0) - (if i = b then M a l else 0) := by
  simp [Matrix.mul_apply, skewBasis, sub_mul, Finset.sum_sub_distrib, ite_and]

lemma entry {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) (a b : Fin m) (hab : a ≠ b) :
    (lieBracket X (lieBracket Y (skewBasis a b))) a b =
      (X * Y) a a + (Y * X) b b - X a a * Y b b - Y a a * X b b + 2 * (X a b * Y a b) := by
  have e : lieBracket X (lieBracket Y (skewBasis a b)) =
      (X * Y) * skewBasis a b - (X * skewBasis a b) * Y - (Y * skewBasis a b) * X
        + skewBasis a b * (Y * X) := by
    simp only [lieBracket]; noncomm_ring
  have h2 : (X * skewBasis a b * Y) a b = X a a * Y b b - X a b * Y a b := by
    rw [Matrix.mul_apply]
    simp only [mul_skewBasis, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h3 : (Y * skewBasis a b * X) a b = Y a a * X b b - Y a b * X a b := by
    rw [Matrix.mul_apply]
    simp only [mul_skewBasis, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [h2, h3, mul_skewBasis, skewBasis_mul]
  simp only [if_true, if_neg hab, if_neg (Ne.symm hab)]
  ring

lemma part3 (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℚ) (hX : isSkew X) (hY : isSkew Y) :
    soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y := by
  have dX : ∀ i, X i i = 0 := fun i => by have := skew_diag hX i i; linarith
  have dY : ∀ i, Y i i = 0 := fun i => by have := skew_diag hY i i; linarith
  have hXY : ∀ i, (X * Y) i i = (Y * X) i i := by
    intro i
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [skew_diag hX k i, skew_diag hY i k]; ring
  set g : Fin m → Fin m → ℚ := fun a b => (X * Y) a a + (X * Y) b b + 2 * (X a b * Y a b) with hg
  have hent : ∀ a b : Fin m, a < b →
      (lieBracket X (lieBracket Y (skewBasis a b))) a b = g a b := by
    intro a b hab
    rw [entry X Y a b (ne_of_lt hab), ← hXY b]; simp [hg, dX, dY]
  have gsymm : ∀ a b, g a b = g b a := by
    intro a b; simp only [hg]; rw [skew_diag hX a b, skew_diag hY a b]; ring
  have S1 : (∑ a : Fin m, ∑ b : Fin m,
      if a < b then (lieBracket X (lieBracket Y (skewBasis a b))) a b else 0) =
      ∑ a : Fin m, ∑ b : Fin m, if a < b then g a b else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · exact hent a b h
    · rfl
  have S2 : (∑ a : Fin m, ∑ b : Fin m, if a < b then g a b else 0) =
      ∑ a : Fin m, ∑ b : Fin m, if b < a then g a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gsymm]
  have S3 : ∀ a b : Fin m, (if a < b then g a b else 0) + (if b < a then g a b else 0) =
      g a b - (if a = b then g a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · subst h; simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have tot : (∑ a : Fin m, ∑ b : Fin m, g a b) =
      2 * m * (X * Y).trace - 2 * (X * Y).trace := by
    simp only [hg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have h1 : (∑ a : Fin m, ∑ b : Fin m, X a b * Y a b) = - (X * Y).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [skew_diag hY a b]; ring
    rw [h1]
    simp only [Matrix.trace, Matrix.diag]
    ring
  have dg : (∑ a : Fin m, ∑ b : Fin m, if a = b then g a b else 0) = 2 * (X * Y).trace := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, hg, dX, zero_mul, mul_zero,
      add_zero, Finset.sum_add_distrib, Matrix.trace, Matrix.diag]
    ring
  have key : 2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then g a b else 0) =
      (2 * m - 4) * (X * Y).trace := by
    have : (∑ a : Fin m, ∑ b : Fin m, if a < b then g a b else 0) +
        (∑ a : Fin m, ∑ b : Fin m, if b < a then g a b else 0) =
        (∑ a : Fin m, ∑ b : Fin m, g a b) - (∑ a : Fin m, ∑ b : Fin m, if a = b then g a b else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => S3 a b
    rw [← S2, tot, dg] at this
    linarith
  unfold soAdTraceForm soTraceForm
  rw [S1]
  linear_combination (-(1 / 4 : ℚ)) * key

lemma trace_form_pos {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (hX : isSkew X) (h0 : X ≠ 0) :
    0 < soTraceForm X X := by
  have e : soTraceForm X X = (1 / 2 : ℚ) * ∑ i : Fin m, ∑ j : Fin m, X i j ^ 2 := by
    unfold soTraceForm
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [mul_comm (-(1/2 : ℚ)), mul_comm (1/2 : ℚ), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [skew_diag hX i j]; ring
  rw [e]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Matrix.ext hc)
  have h1 : X i j ^ 2 ≤ ∑ j : Fin m, X i j ^ 2 :=
    Finset.single_le_sum (f := fun j => X i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j : Fin m, X i j ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, X i j ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin m, X i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have : 0 < X i j ^ 2 := by positivity
  linarith

lemma skewBasis_skew {m : ℕ} (a b : Fin m) : isSkew (skewBasis a b) := by
  unfold isSkew
  ext i j
  simp only [skewBasis, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  simp only [and_comm (a := j = a), and_comm (a := j = b)]
  ring

lemma coroot_skew (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  unfold isSkew soCoroot
  rw [Matrix.transpose_sub, skewBasis_skew, skewBasis_skew]
  abel

lemma trace_sb {m : ℕ} (a b : Fin m) (M : Matrix (Fin m) (Fin m) ℚ) :
    (skewBasis a b * M).trace = M b a - M a b := by
  simp only [Matrix.trace, Matrix.diag, skewBasis_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma coroot_norm (m : ℕ) (hm : 4 ≤ m) : soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  unfold soTraceForm soCoroot
  simp only [sub_mul, mul_sub, Matrix.trace_sub, trace_sb]
  simp [skewBasis, Fin.ext_iff]
  norm_num

lemma sl_diag (n : ℕ) (hn : 2 ≤ n) : slCoroot n hn = Matrix.diagonal (fun i =>
    (if i = ⟨0, by omega⟩ then (1 : ℚ) else 0) - (if i = ⟨1, by omega⟩ then (1 : ℚ) else 0)) := by
  ext i j
  simp only [slCoroot, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (fun h => hij (h.1.trans h.2.symm)),
      if_neg (fun h => hij (h.1.trans h.2.symm))]
    ring

lemma sl_sq (n : ℕ) (hn : 2 ≤ n) : (slCoroot n hn * slCoroot n hn).trace = 2 := by
  rw [sl_diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have pw : ∀ i : Fin n, ((if i = ⟨0, by omega⟩ then (1 : ℚ) else 0) - (if i = ⟨1, by omega⟩ then (1 : ℚ) else 0)) *
      ((if i = ⟨0, by omega⟩ then (1 : ℚ) else 0) - (if i = ⟨1, by omega⟩ then (1 : ℚ) else 0)) =
      (if i = ⟨0, by omega⟩ then (1 : ℚ) else 0) + (if i = ⟨1, by omega⟩ then (1 : ℚ) else 0) := by
    intro i
    by_cases h0 : i = ⟨0, by omega⟩
    · subst h0; simp [h01]
    · by_cases h1 : i = ⟨1, by omega⟩
      · subst h1; simp [h01.symm]
      · simp [h0, h1]
  simp only [pw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

lemma sl_tr (n : ℕ) (hn : 2 ≤ n) : (slCoroot n hn).trace = 0 := by
  rw [sl_diag, Matrix.trace_diagonal]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

end OMA.Aux406742

open OMA.S_mo_406742 OMA.Aux406742 in
/-- Closed-form weight sums via induction, an explicit symmetrization computation of the adjoint trace form on skew matrices, and direct evaluation of the coroot entries. -/
theorem OMA.solution : type_of% @OMA.S_mo_406742.main := by
  refine ⟨part1, ?_, ?_, part3, ?_, ?_⟩
  · intro N hN c
    have hval : sl2TraceFormVal c = ((∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3 : ℕ) : ℚ) := by
      unfold sl2TraceFormVal
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← part1]; ring
    rw [hval]
    have hc3 : ∀ m : ℕ, 2 ≤ m → 4 ≤ Nat.choose (m + 2) 3 := by
      intro m hm
      calc 4 = Nat.choose 4 3 := by decide
        _ ≤ Nat.choose (m + 2) 3 := Nat.choose_le_choose 3 (by omega)
    have hsingle : ∀ c : Fin N → ℕ, (∀ m : Fin N, 2 ≤ m.1 → c m = 0) →
        (∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3) = c ⟨1, by omega⟩ := by
      intro c hc
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)]
      · simp
      · intro b _ hb
        by_cases h2 : 2 ≤ b.1
        · simp [hc b h2]
        · have : b.1 = 0 := by
            have : b.1 ≠ 1 := fun h => hb (Fin.ext h)
            omega
          simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · intro h
      have h' : (∑ m : Fin N, c m * Nat.choose (m.1 + 2) 3) = 2 := by exact_mod_cast h
      have hz : ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
        intro m hm
        have hle : c m * Nat.choose (m.1 + 2) 3 ≤ 2 := by
          refine le_trans ?_ h'.le
          exact Finset.single_le_sum (f := fun m : Fin N => c m * Nat.choose (m.1 + 2) 3)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
        by_contra hne
        have := Nat.le_mul_of_pos_left (Nat.choose (m.1 + 2) 3) (Nat.pos_of_ne_zero hne)
        have := hc3 m.1 hm
        omega
      refine ⟨?_, hz⟩
      rw [← hsingle c hz]; exact h'
    · rintro ⟨h1, hz⟩
      rw [hsingle c hz, h1]; norm_num
  · intro m hm
    refine ⟨fun X Y => ?_, fun X Y Z => ?_, fun X hX h0 => trace_form_pos X hX h0,
      coroot_skew m hm, coroot_norm m hm, fun α hα ⟨k, hk⟩ => ?_⟩
    · unfold soTraceForm; rw [Matrix.trace_mul_comm]
    · unfold soTraceForm lieBracket
      simp only [sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Z (X * Y)]
      simp only [Matrix.mul_assoc]
      ring
    · rw [coroot_norm] at hk
      have hk1 : (1 : ℤ) ≤ k := by
        have : (0 : ℚ) < k := by linarith
        exact_mod_cast this
      have : (1 : ℚ) ≤ k := by exact_mod_cast hk1
      linarith
  · intro m hm
    rw [part3 m _ _ (coroot_skew m hm) (coroot_skew m hm), coroot_norm]
    refine ⟨by ring, ?_⟩
    have : (4 : ℚ) ≤ m := by exact_mod_cast hm
    intro h; linarith
  · intro n hn
    refine ⟨sl_tr n hn, ?_, ?_⟩
    · unfold slTraceForm; rw [sl_sq]; norm_num
    · rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have : ∀ A D : Matrix (Fin n) (Fin n) ℚ, (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
        intro A D
        simp [Matrix.trace, Fintype.sum_sum_type]
      rw [this, sl_sq]; norm_num
