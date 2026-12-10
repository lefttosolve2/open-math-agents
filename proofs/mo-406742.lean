import OMAStatements.S_mo_406742
import Mathlib

-- Problem: mo-406742
-- Upstream: https://mathoverflow.net/questions/406742
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_406742
open OMA.S_mo_406742
open Matrix Finset
open scoped BigOperators

lemma sum_id_rat (n : ℕ) : (∑ j : Fin n, (j.val : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

lemma sum_sq_rat (n : ℕ) : (∑ j : Fin n, (j.val : ℚ)^2) =
    (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

lemma choose2_rat (n : ℕ) : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

lemma choose3_rat (n : ℕ) : (n.choose 3 : ℚ) =
    (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 2, Nat.cast_add, choose2_rat, ih, Nat.cast_succ]
    ring

lemma weight_formula (m : ℕ) : (1 / 2 : ℚ) * sl2WeightSqSum m = ((m + 2).choose 3 : ℚ) := by
  unfold sl2WeightSqSum
  change (1 / 2 : ℚ) * (∑ j : Fin (m+1), ((m : ℚ) - 2 * (j.val : ℚ)) ^ 2) = _
  have e (j : Fin (m+1)) : ((m : ℚ) - 2 * (j.val : ℚ)) ^ 2 =
      (m : ℚ)^2 - (4 * (m : ℚ)) * (j.val : ℚ) + 4 * (j.val : ℚ)^2 := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_id_rat, sum_sq_rat,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, choose3_rat, Nat.cast_add, Nat.cast_ofNat]
  ring

lemma trace_criterion (N : ℕ) (hN : 2 ≤ N) (c : Fin N → ℕ) :
    sl2TraceFormVal c = 2 ↔ c ⟨1, by omega⟩ = 2 ∧ ∀ m : Fin N, 2 ≤ m.val → c m = 0 := by
  let i : Fin N := ⟨1, by omega⟩
  let f : Fin N → ℕ := fun m => c m * (m.val + 2).choose 3
  have he : sl2TraceFormVal c = (∑ m : Fin N, f m : ℕ) := by
    unfold sl2TraceFormVal
    rw [mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro m _
    rw [show (1 / 2 : ℚ) * ((c m : ℚ) * sl2WeightSqSum m.val) =
      (c m : ℚ) * ((1 / 2 : ℚ) * sl2WeightSqSum m.val) by ring, weight_formula]
    simp [f, Nat.cast_mul]
  rw [he]
  norm_cast
  have hi : f i = c i := by simp [f, i]
  constructor
  · intro h
    have hz (m : Fin N) (hm : 2 ≤ m.val) : c m = 0 := by
      have hb : 4 ≤ (m.val + 2).choose 3 := by
        calc
          4 = Nat.choose 4 3 := by decide
          _ ≤ _ := Nat.choose_le_choose 3 (by omega)
      have ht : f m ≤ ∑ j : Fin N, f j := single_le_sum (fun j _ => Nat.zero_le (f j)) (mem_univ m)
      rw [h] at ht
      change c m * (m.val + 2).choose 3 ≤ 2 at ht
      by_contra hn
      have hp : 1 ≤ c m := by omega
      have := Nat.mul_le_mul hp hb
      simp only [one_mul] at this
      exact (by omega : False)
    have hf (m : Fin N) (hm : m ≠ i) : f m = 0 := by
      by_cases hm0 : m.val = 0
      · simp [f, hm0]
      · have hne : m.val ≠ 1 := fun h => hm (Fin.ext h)
        simp [f, hz m (by omega)]
    have hs : ∑ j : Fin N, f j = f i := sum_eq_single i (fun j _ hj => hf j hj) (by simp)
    rw [hs, hi] at h
    exact ⟨h, hz⟩
  · rintro ⟨h, hz⟩
    have hf (m : Fin N) (hm : m ≠ i) : f m = 0 := by
      by_cases hm0 : m.val = 0
      · simp [f, hm0]
      · have hne : m.val ≠ 1 := fun h => hm (Fin.ext h)
        simp [f, hz m (by omega)]
    rw [sum_eq_single i (fun j _ hj => hf j hj) (by simp), hi]
    exact h

lemma skew_entry {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X)
    (a b : Fin m) : X b a = - X a b := by
  exact congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M a b) h

lemma skew_diag {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X)
    (a : Fin m) : X a a = 0 := by
  linarith [skew_entry h a a]

lemma trace_skew {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ} (hy : isSkew Y) :
    (X * Y).trace = -(∑ a : Fin m, ∑ b : Fin m, X a b * Y a b) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [skew_entry hy a b, mul_neg]

lemma trace_sym {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) :
    soTraceForm X Y = soTraceForm Y X := by
  simp [soTraceForm, Matrix.trace_mul_comm X Y]

lemma trace_inv {m : ℕ} (X Y Z : Matrix (Fin m) (Fin m) ℚ) :
    soTraceForm (lieBracket Z X) Y + soTraceForm X (lieBracket Z Y) = 0 := by
  simp only [soTraceForm, lieBracket, sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle' X Y Z]
  ring

lemma trace_pos {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (hx : isSkew X) (hn : X ≠ 0) :
    0 < soTraceForm X X := by
  rw [soTraceForm, trace_skew hx]
  have he : ∃ a b, X a b ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    ext a b
    exact h a b
  obtain ⟨a,b,hab⟩ := he
  have hp : 0 < X a b * X a b := mul_self_pos.mpr hab
  have hr : 0 < ∑ j : Fin m, X a j * X a j :=
    sum_pos' (fun i _ => mul_self_nonneg _) ⟨b, mem_univ b, hp⟩
  have ht : 0 < ∑ i : Fin m, ∑ j : Fin m, X i j * X i j :=
    sum_pos' (fun i _ => sum_nonneg (fun j _ => mul_self_nonneg _)) ⟨a, mem_univ a, hr⟩
  linarith

lemma skewBasis_eq {m : ℕ} (a b : Fin m) :
    skewBasis a b = Matrix.single a b (1 : ℚ) - Matrix.single b a (1 : ℚ) := by
  ext i j
  simp [skewBasis, Matrix.single, eq_comm, and_comm]

lemma skewBasis_skew {m : ℕ} (a b : Fin m) : isSkew (skewBasis a b) := by
  rw [isSkew, skewBasis_eq, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
  abel

lemma coroot_skew (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  unfold soCoroot
  have h1 := skewBasis_skew (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩
  have h2 := skewBasis_skew (⟨2, by omega⟩ : Fin m) ⟨3, by omega⟩
  unfold isSkew at *
  rw [Matrix.transpose_sub, h1, h2]
  abel


lemma coroot_val (m : ℕ) (hm : 4 ≤ m) :
    soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  let d : Fin m := ⟨3, by omega⟩
  have hab : a ≠ b := by
    intro he
    have := congrArg Fin.val he
    norm_num [a, b] at this
  have hac : a ≠ c := by
    intro he
    have := congrArg Fin.val he
    norm_num [a, c] at this
  have had : a ≠ d := by
    intro he
    have := congrArg Fin.val he
    norm_num [a, d] at this
  have hbc : b ≠ c := by
    intro he
    have := congrArg Fin.val he
    norm_num [b, c] at this
  have hbd : b ≠ d := by
    intro he
    have := congrArg Fin.val he
    norm_num [b, d] at this
  have hcd : c ≠ d := by
    intro he
    have := congrArg Fin.val he
    norm_num [c, d] at this
  change soTraceForm (skewBasis a b - skewBasis c d) (skewBasis a b - skewBasis c d) = _
  simp only [soTraceForm, skewBasis_eq, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_single_mul]
  norm_num [hab, hac, had, hbc, hbd, hcd,
    Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]

lemma sl_coroot_eq (n : ℕ) (hn : 2 ≤ n) :
    slCoroot n hn = Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : ℚ) -
      Matrix.single (⟨1, by omega⟩ : Fin n) ⟨1, by omega⟩ 1 := by
  ext i j
  simp [slCoroot, Matrix.single, eq_comm]

lemma sl_vals (n : ℕ) (hn : 2 ≤ n) :
    (slCoroot n hn).trace = 0 ∧ slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 ∧
      (1 / 2 : ℚ) *
        (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
          Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2 := by
  have h : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro he
    have := congrArg Fin.val he
    simp at this
  have ht : (slCoroot n hn * slCoroot n hn).trace = 2 := by
    rw [sl_coroot_eq]
    norm_num [sub_mul, mul_sub, h, Ne.symm h]
  refine ⟨?_, ?_, ?_⟩
  · rw [sl_coroot_eq]
    simp [Matrix.trace_sub, Matrix.trace_single_eq_same]
  · norm_num [slTraceForm, ht]
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    change (1 / 2 : ℚ) *
      (∑ i : Fin n ⊕ Fin n,
        Matrix.fromBlocks (slCoroot n hn * slCoroot n hn) 0 0
          (slCoroot n hn * slCoroot n hn) i i) = 2
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
    change (1 / 2 : ℚ) * ((slCoroot n hn * slCoroot n hn).trace +
      (slCoroot n hn * slCoroot n hn).trace) = 2
    norm_num [ht]


lemma mul_single_entry {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (X * Matrix.single a b (1 : ℚ)) i j = if j = b then X i a else 0 := by
  by_cases h : j = b
  · subst j
    simp
  · rw [if_neg h, Matrix.mul_single_apply_of_ne]
    exact h

lemma single_mul_entry {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (Matrix.single a b (1 : ℚ) * X) i j = if i = a then X b j else 0 := by
  by_cases h : i = a
  · subst i
    simp
  · rw [if_neg h, Matrix.single_mul_apply_of_ne]
    exact h

lemma mul_single_mul_entry {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (X * (Matrix.single a b (1 : ℚ) * Y)) i j = X i a * Y b j := by
  rw [Matrix.mul_apply]
  simp [single_mul_entry, mul_ite]

lemma diag_mul_comm {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ} (hx : isSkew X) (hy : isSkew Y)
    (a : Fin m) : (Y * X) a a = (X * Y) a a := by
  simp only [Matrix.mul_apply]
  apply sum_congr rfl
  intro b _
  rw [skew_entry hx a b, skew_entry hy a b]
  ring

lemma ad_entry {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ} (hx : isSkew X) (hy : isSkew Y)
    (a b : Fin m) (hab : a ≠ b) :
    (lieBracket X (lieBracket Y (skewBasis a b))) a b =
      (X * Y) a a + (X * Y) b b + 2 * X a b * Y a b := by
  let S := skewBasis a b
  have h : lieBracket X (lieBracket Y S) =
      X * Y * S - (X * S) * Y - (Y * S) * X + S * (Y * X) := by
    unfold lieBracket
    noncomm_ring
  change (lieBracket X (lieBracket Y S)) a b = _
  rw [h]
  rw [show S = Matrix.single a b (1 : ℚ) - Matrix.single b a (1 : ℚ) from skewBasis_eq a b]
  simp only [mul_sub, sub_mul, Matrix.sub_apply, Matrix.add_apply]
  rw [Matrix.mul_assoc X (Matrix.single a b (1 : ℚ)) Y,
      Matrix.mul_assoc X (Matrix.single b a (1 : ℚ)) Y,
      Matrix.mul_assoc Y (Matrix.single a b (1 : ℚ)) X,
      Matrix.mul_assoc Y (Matrix.single b a (1 : ℚ)) X]
  simp only [mul_single_entry, single_mul_entry, mul_single_mul_entry, if_true,
    if_neg hab, if_neg (Ne.symm hab), sub_zero]
  rw [skew_diag hx a, skew_diag hx b, skew_diag hy a, skew_diag hy b,
    diag_mul_comm hx hy b]
  ring


lemma ad_val (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℚ) (hx : isSkew X) (hy : isSkew Y) :
    soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y := by
  let f : Fin m → Fin m → ℚ := fun a b =>
    (X * Y) a a + (X * Y) b b + 2 * (X a b * Y a b)
  have hsym (a b : Fin m) : f a b = f b a := by
    dsimp [f]
    rw [skew_entry hx a b, skew_entry hy a b]
    ring
  have hentry (a b : Fin m) :
      (if a < b then (lieBracket X (lieBracket Y (skewBasis a b))) a b else 0) =
        if a < b then f a b else 0 := by
    split_ifs with h
    · unfold f
      rw [ad_entry hx hy a b (ne_of_lt h)]
      ring
    · rfl
  have hsum : (∑ a : Fin m, ∑ b : Fin m, f a b) =
      (2 * (m : ℚ) - 2) * (X * Y).trace := by
    have htr : (∑ a : Fin m, ∑ b : Fin m, X a b * Y a b) = -(X * Y).trace := by
      rw [trace_skew hy, neg_neg]
    have he : (∑ a : Fin m, (X * Y) a a) = (X * Y).trace := rfl
    simp only [f, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum]
    rw [he, htr]
    ring
  have hdiag : (∑ a : Fin m, ∑ b : Fin m, if a = b then f a b else 0) =
      2 * (X * Y).trace := by
    simp only [sum_ite_eq, mem_univ, if_true]
    have h (a : Fin m) : f a a = 2 * (X * Y) a a := by
      dsimp [f]
      rw [skew_diag hx a, skew_diag hy a]
      ring
    simp_rw [h, ← mul_sum]
    rfl
  have hswap : (∑ a : Fin m, ∑ b : Fin m, if b < a then f a b else 0) =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [hsym b a]
  have hsplit : (∑ a : Fin m, ∑ b : Fin m, f a b) =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) +
      (∑ a : Fin m, ∑ b : Fin m, if b < a then f a b else 0) +
      (∑ a : Fin m, ∑ b : Fin m, if a = b then f a b else 0) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [hab, ne_of_lt hab, not_lt_of_ge hab.le]
    · subst b
      simp
    · simp [hab, ne_of_gt hab, not_lt_of_ge hab.le]
  rw [hsum, hswap, hdiag] at hsplit
  simp only [soAdTraceForm, soTraceForm, hentry]
  nlinarith [hsplit]

lemma min_val (m : ℕ) (hm : 4 ≤ m) (α : ℚ) (ha : 0 < α)
    (h : ∃ k : ℤ, α * soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * k) : 1 ≤ α := by
  obtain ⟨k,hk⟩ := h
  rw [coroot_val] at hk
  have hα : α = (k : ℚ) := by linarith
  have hpos : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℚ) < (k : ℚ) by linarith)
  rw [hα]
  exact_mod_cast (show (1 : ℤ) ≤ k by omega)

end OMA.Aux_mo_406742

open OMA.S_mo_406742 OMA.Aux_mo_406742 in
theorem OMA.solution : type_of% @OMA.S_mo_406742.main := by
  refine ⟨weight_formula, trace_criterion, ?_, ad_val, ?_, sl_vals⟩
  · intro m hm
    exact ⟨trace_sym, trace_inv, trace_pos, coroot_skew m hm, coroot_val m hm, min_val m hm⟩
  · intro m hm
    rw [ad_val m _ _ (coroot_skew m hm) (coroot_skew m hm), coroot_val]
    have h : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    constructor <;> nlinarith
