import OMAStatements.S_mo_314826

-- Problem: A finite rational sum-of-squares expansion for the matrix trace inequality
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_314826.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO314826

open OMA.S_mo_314826 Matrix Finset
open scoped Matrix

private theorem reachAux {n : ℕ} (P : Word n → Prop)
    (step : ∀ s, P s → P (leftWord s)) (b : Bool) (u : List Bool) :
    ∀ (k : ℕ) (s : Word n), P s →
      s.1.take n = List.replicate (k+1) b ++ u → ∃ t, P t ∧ terminal t := by
  induction u using List.reverseRecOn with
  | nil =>
    intro k s hs he
    have hlen : n = k+1 := by
      have h := congrArg List.length he
      simpa [List.length_take, s.2, Nat.min_eq_left (show n ≤ 2*n by omega)] using h
    refine ⟨leftWord s, step s hs, ?_⟩
    have hword : (leftWord s).1 = List.replicate (2*n) b := by
      change reflectLeft (s.1.take n) = _
      rw [he, List.append_nil, List.replicate_succ, reflectLeft, List.reverse_replicate]
      rw [← List.replicate_add]
      have hk : 2*n = (k+k)+1+1 := by omega
      rw [hk, List.replicate_succ, List.replicate_succ]
    cases b
    · exact Or.inl hword
    · exact Or.inr hword
  | append_singleton u a ih =>
    intro k s hs he
    have hlen : n = k+1+u.length+1 := by
      have h := congrArg List.length he
      simp [List.length_take, s.2, Nat.min_eq_left (show n ≤ 2*n by omega)] at h
      omega
    apply ih (k+1) (leftWord s) (step s hs)
    change (reflectLeft (s.1.take n)).take n = _
    let v := List.replicate k b ++ (u ++ [a])
    have hh : s.1.take n = b :: v := by simpa [v, List.replicate_succ] using he
    rw [hh, reflectLeft]
    let front := List.replicate (k+1+1) b ++ u
    have hfront : front.length = n := by simp [front, hlen]; omega
    have heq : b :: b :: (v ++ v.reverse) = front ++ ([a] ++ v.reverse) := by
      simp [front, v, List.replicate_succ, List.append_assoc]
    rw [heq, ← hfront, List.take_left]

theorem reachTerminal {n : ℕ} (hn : 0 < n) (P : Word n → Prop)
    (step : ∀ s, P s → P (leftWord s)) (s : Word n) (hs : P s) :
    ∃ t, P t ∧ terminal t := by
  cases h : s.1.take n with
  | nil =>
    have hlen := congrArg List.length h
    simp [List.length_take, s.2, Nat.min_eq_left (show n ≤ 2*n by omega)] at hlen
    omega
  | cons b u =>
    exact reachAux P step b u 0 s hs (by simpa using h)

private def deltaRow {n : ℕ} {K : Type*} [Field K] (i j : Word n) : K :=
  if i = j then 1 else 0

private theorem deltaSum {n : ℕ} {K : Type*} [Field K] (f : Word n → K)
    (i : Word n) : ∑ j, deltaRow i j * f j = f i := by
  classical
  simp [deltaRow, ite_mul]

private theorem rowFormula {n : ℕ} {K : Type*} [Field K]
    (D : Matrix (Word n) (Word n) K)
    (entries : ∀ i j, D i j = deltaRow i j - (if terminal i then 0 else
      (deltaRow (leftWord i) j + deltaRow (rightWord i) j)/2))
    (f : Word n → K) (i : Word n) :
    (D *ᵥ f) i = if terminal i then f i else
      f i - (f (leftWord i) + f (rightWord i))/2 := by
  classical
  simp only [mulVec, dotProduct, entries]
  by_cases h : terminal i
  · simp [h, deltaSum]
  · simp only [h, if_false, sub_mul, Finset.sum_sub_distrib, deltaSum]
    congr 1
    calc
      _ = ∑ j, (deltaRow (leftWord i) j * f j + deltaRow (rightWord i) j * f j) / 2 := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, deltaSum, deltaSum]

theorem dirAction {n : ℕ} (f : Word n → ℚ) (s : Word n) :
    ((dirMatrix n) *ᵥ f) s = if terminal s then f s else
      f s - (f (leftWord s) + f (rightWord s))/2 :=
  rowFormula _ (fun _ _ => rfl) f s

theorem minPrinciple {n : ℕ} (hn : 0 < n) (f : Word n → ℚ)
    (hd : ∀ s, 0 ≤ ((dirMatrix n) *ᵥ f) s) (s : Word n) : 0 ≤ f s := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f
    (Finset.univ_nonempty_iff.mpr ⟨s⟩)
  have hmin (t : Word n) : f a ≤ f t := ha t (mem_univ _)
  by_contra! hneg
  have hbad : f a < 0 := lt_of_le_of_lt (hmin s) hneg
  have hterm (t : Word n) (h : terminal t) : 0 ≤ f t := by
    simpa [dirAction, h] using hd t
  have step (t : Word n) (he : f t = f a) : f (leftWord t) = f a := by
    by_cases ht : terminal t
    · have := hterm t ht
      linarith
    · have hh := hd t
      rw [dirAction, if_neg ht] at hh
      have := hmin (rightWord t)
      have := hmin (leftWord t)
      linarith
  obtain ⟨t, he, ht⟩ := reachTerminal hn (fun t => f t = f a) step a rfl
  have := hterm t ht
  linarith

theorem dirUnit {n : ℕ} (hn : 0 < n) : IsUnit (dirMatrix n).det := by
  apply (Matrix.isUnit_iff_isUnit_det (dirMatrix n)).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have oneSide (v w : Word n → ℚ) (he : (dirMatrix n) *ᵥ v = (dirMatrix n) *ᵥ w)
      (s : Word n) : 0 ≤ (v-w) s := by
    apply minPrinciple hn
    intro t
    simp [Matrix.mulVec_sub, he]
  funext s
  have h₁ := oneSide x y h s
  have h₂ := oneSide y x h.symm s
  simp only [Pi.sub_apply] at h₁ h₂
  linarith

theorem greenNonneg {n : ℕ} (hn : 0 < n) (i j : Word n) : 0 ≤ greenMatrix n i j := by
  apply minPrinciple hn (fun i => greenMatrix n i j) _ i
  intro t
  change 0 ≤ (dirMatrix n * (dirMatrix n)⁻¹) t j
  rw [Matrix.mul_nonsing_inv _ (dirUnit hn), Matrix.one_apply]
  split <;> norm_num

theorem weightNonneg {n : ℕ} (hn : 0 < n) (s : Word n) : 0 ≤ weight n s := by
  unfold weight
  split
  · exact le_rfl
  · exact div_nonneg (greenNonneg hn _ _) (by norm_num)


private theorem countReflect (u : List Bool) :
    (reflectLeft u).count true = 2 * u.count true := by
  cases u with
  | nil => rfl
  | cons b u => cases b <;> simp [reflectLeft] <;> omega

private theorem countBalance {n : ℕ} (s : Word n) :
    (leftWord s).1.count true + (rightWord s).1.count true = 2 * s.1.count true := by
  have hs := congrArg (List.count true) (List.take_append_drop n s.1)
  simp only [List.count_append] at hs
  change (reflectLeft (s.1.take n)).count true +
    ((s.1.drop n).reverse ++ s.1.drop n).count true = _
  rw [countReflect, List.count_append, List.count_reverse]
  omega

private noncomputable def fraction {n : ℕ} (s : Word n) : ℝ :=
  (s.1.count true : ℝ) / (2*n)

private theorem fractionBalance {n : ℕ} (s : Word n) :
    fraction s = (fraction (leftWord s) + fraction (rightWord s))/2 := by
  have h : (((leftWord s).1.count true : ℝ) + ((rightWord s).1.count true : ℝ)) =
      2 * (s.1.count true : ℝ) := by exact_mod_cast countBalance s
  unfold fraction
  rw [← add_div, h]
  ring

private theorem altCount (n : ℕ) : (alternating n).1.count true = n := by
  change (List.replicate n [false, true]).flatten.count true = n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private noncomputable def realMap {n : ℕ} :
    Matrix (Word n) (Word n) ℚ →+* Matrix (Word n) (Word n) ℝ :=
  (Rat.castHom ℝ).mapMatrix

private theorem dirRealAction {n : ℕ} (f : Word n → ℝ) (s : Word n) :
    ((realMap (dirMatrix n)) *ᵥ f) s = if terminal s then f s else
      f s - (f (leftWord s) + f (rightWord s))/2 := by
  apply rowFormula
  intro i j
  change (dirichlet i j : ℝ) = _
  unfold dirichlet deltaRow
  split_ifs <;> norm_num

theorem sumFormula {n : ℕ} (hn : 0 < n) (φ Δ : Word n → ℝ) (a b : ℝ)
    (hF : ∀ s : Word n, s.1 = List.replicate (2*n) false → φ s = 2*a)
    (hT : ∀ s : Word n, s.1 = List.replicate (2*n) true → φ s = 2*b)
    (hΔ : ∀ s, Δ s = φ (leftWord s) + φ (rightWord s) - 2 * φ s) :
    a + b - φ (alternating n) = ∑ s, (weight n s : ℝ) * Δ s := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let f (s : Word n) : ℝ := (1-fraction s)*(2*a) + fraction s*(2*b) - φ s
  have boundary (s : Word n) (hs : terminal s) : f s = 0 := by
    rcases hs with h | h
    · simp [f, fraction, h, hF s h, List.count_replicate]
    · simp [f, fraction, h, hT s h, hn']
  have localEq (s : Word n) :
      (realMap (dirMatrix n) *ᵥ f) s = if terminal s then 0 else Δ s / 2 := by
    rw [dirRealAction]
    by_cases hs : terminal s
    · simpa [hs] using boundary s hs
    · simp only [hs, if_false, f, hΔ s]
      rw [fractionBalance s]
      ring
  have inv : realMap (greenMatrix n) * realMap (dirMatrix n) = 1 := by
    rw [← map_mul, greenMatrix, Matrix.nonsing_inv_mul _ (dirUnit hn), map_one]
  have recover : (realMap (greenMatrix n)) *ᵥ ((realMap (dirMatrix n)) *ᵥ f) = f := by
    rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
  have hstart : fraction (alternating n) = 1/2 := by
    rw [fraction, altCount]
    field_simp
  calc
    a + b - φ (alternating n) = f (alternating n) := by dsimp only [f]; rw [hstart]; ring
    _ = _ := by
      conv_lhs => rw [← recover]
      change ∑ t, (greenMatrix n (alternating n) t : ℝ) * ((realMap (dirMatrix n)) *ᵥ f) t = _
      apply Finset.sum_congr rfl
      intro t _
      rw [localEq, weight]
      by_cases ht : terminal t
      · simp [ht]
      · simp [ht]
        ring

end MO314826

namespace MO314826

open Matrix OMA.S_mo_314826
open scoped Matrix ComplexOrder

variable {n m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def wordTrace (A B : Rect m k) (s : Word n) : ℝ :=
  (evalWord (dilate A) (dilate B) s.1).trace.re

noncomputable def wordGap (A B : Rect m k) (s : Word n) : ℝ :=
  frobSq (evalWord (dilate A) (dilate B) (s.1.take n) -
    (evalWord (dilate A) (dilate B) (s.1.drop n))ᴴ)

private lemma dilate_adjoint (A : Rect m k) : (dilate A)ᴴ = dilate A := by
  simp [dilate, fromBlocks_conjTranspose]

private lemma eval_append (X Y : Matrix ι ι ℂ) (u v : List Bool) :
    evalWord X Y (u ++ v) = evalWord X Y u * evalWord X Y v := by
  simp [evalWord]

private lemma eval_cons (X Y : Matrix ι ι ℂ) (b : Bool) (u : List Bool) :
    evalWord X Y (b :: u) = (if b then Y else X) * evalWord X Y u := by
  simp [evalWord]

private lemma eval_reverse (X Y : Matrix ι ι ℂ) (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (u : List Bool) : evalWord X Y u.reverse = (evalWord X Y u)ᴴ := by
  induction u with
  | nil => simp [evalWord]
  | cons b u ih =>
    rw [List.reverse_cons, eval_append, ih, eval_cons X Y b u, conjTranspose_mul]
    cases b <;> simp [evalWord, hx, hy]

private lemma eval_reflect_trace (X Y : Matrix ι ι ℂ) (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (u : List Bool) :
    (evalWord X Y (reflectLeft u)).trace = (evalWord X Y u * (evalWord X Y u)ᴴ).trace := by
  cases u with
  | nil => simp [reflectLeft, evalWord]
  | cons b u =>
    let D := if b then Y else X
    let U := evalWord X Y u
    have hD : Dᴴ = D := by cases b <;> simp [D, hx, hy]
    simp only [reflectLeft, eval_cons, eval_append, eval_reverse X Y hx hy, conjTranspose_mul]
    change (D * (D * (U * Uᴴ))).trace = ((D * U) * (Uᴴ * Dᴴ)).trace
    rw [hD, ← Matrix.mul_assoc (D * U) Uᴴ D, trace_mul_comm _ D]
    simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
private lemma frob_diff (U V : Matrix ι ι ℂ) :
    frobSq (U - Vᴴ) = (U * Uᴴ).trace.re + (Vᴴ * V).trace.re - 2 * (U * V).trace.re := by
  simp only [frobSq, conjTranspose_sub, conjTranspose_conjTranspose, Matrix.mul_sub,
    Matrix.sub_mul, trace_sub, Complex.sub_re]
  rw [← conjTranspose_mul, trace_conjTranspose]
  simp only [Complex.star_def, Complex.conj_re]
  ring

lemma traceStep (s : Word n) (A B : Rect m k) :
    wordGap A B s = wordTrace A B (leftWord s) + wordTrace A B (rightWord s) -
      2 * wordTrace A B s := by
  let X := dilate A
  let Y := dilate B
  let u := s.1.take n
  let v := s.1.drop n
  have hx : Xᴴ = X := dilate_adjoint A
  have hy : Yᴴ = Y := dilate_adjoint B
  have huv : u ++ v = s.1 := List.take_append_drop ..
  change frobSq (evalWord X Y u - (evalWord X Y v)ᴴ) =
    (evalWord X Y (reflectLeft u)).trace.re + (evalWord X Y (v.reverse ++ v)).trace.re -
    2 * (evalWord X Y s.1).trace.re
  rw [frob_diff, eval_reflect_trace X Y hx hy, eval_append, eval_reverse X Y hx hy,
    ← eval_append, huv]

lemma gap_nonneg (s : Word n) (A B : Rect m k) : 0 ≤ wordGap A B s :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1

private lemma switch_rect_pow (P : Rect m k) (Q : Rect k m) (r : ℕ) :
    (P * Q)^r * P = P * (Q * P)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = (P * Q) * ((P * Q)^r * P) := by rw [pow_succ', Matrix.mul_assoc]
      _ = _ := by rw [ih, pow_succ']; simp only [Matrix.mul_assoc]

private lemma trace_rect_pow (P : Rect m k) (Q : Rect k m) (hn : 0 < n) :
    ((P * Q)^n).trace = ((Q * P)^n).trace := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ (P * Q), ← Matrix.mul_assoc, trace_mul_comm _ Q,
    switch_rect_pow, pow_succ' (Q * P), Matrix.mul_assoc]

private lemma dilate_pair (hn : 0 < n) (A B : Rect m k) :
    ((dilate A * dilate B)^n).trace.re = 2 * ((A * Bᴴ)^n).trace.re := by
  have hd : dilate A * dilate B = fromBlocks (A * Bᴴ) 0 0 (Aᴴ * B) := by
    simp [dilate, fromBlocks_multiply]
  have hr : ((Aᴴ * B)^n).trace.re = ((A * Bᴴ)^n).trace.re := by
    have h : ((Bᴴ * A)^n).trace = star (((Aᴴ * B)^n).trace) := by
      rw [← trace_conjTranspose, conjTranspose_pow, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [trace_rect_pow A Bᴴ hn, h]
    rfl
  rw [hd, fromBlocks_diagonal_pow]
  have ht (C : Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin k) (Fin k) ℂ) :
      (fromBlocks C 0 0 D).trace = C.trace + D.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [ht, Complex.add_re, hr]
  ring

private lemma eval_alternating (X Y : Matrix ι ι ℂ) (r : ℕ) :
    evalWord X Y (List.replicate r [false, true]).flatten = (X * Y)^r := by
  induction r with
  | zero => simp [evalWord]
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, eval_append, ih, pow_succ']
    simp [evalWord]

lemma traceAlternating (hn : 0 < n) (A B : Rect m k) :
    wordTrace A B (alternating n) = 2 * ((A * Bᴴ)^n).trace.re := by
  rw [wordTrace, alternating, eval_alternating, dilate_pair hn]

lemma traceConstant (hn : 0 < n) (b : Bool) (s : Word n)
    (hs : s.1 = List.replicate (2*n) b) (A B : Rect m k) :
    wordTrace A B s = 2 * (if b then ((B * Bᴴ)^n).trace.re else ((A * Aᴴ)^n).trace.re) := by
  cases b <;>
    simp only [wordTrace, hs, evalWord, List.map_replicate, List.prod_replicate, Bool.false_eq_true,
      if_false, if_true, pow_mul, pow_two] <;> apply dilate_pair hn

end MO314826

open MO314826 OMA.S_mo_314826 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_314826.main := by
  intro n hn
  refine ⟨weightNonneg hn, ?_⟩
  intro m k A B
  have h := sumFormula hn (wordTrace A B) (wordGap A B)
    ((A*Aᴴ)^n).trace.re ((B*Bᴴ)^n).trace.re
    (fun s hs => by simpa using traceConstant hn false s hs A B)
    (fun s hs => by simpa using traceConstant hn true s hs A B)
    (fun s => traceStep s A B)
  rw [traceAlternating hn A B] at h
  refine ⟨h, sub_nonneg.mp ?_⟩
  rw [h]
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (by exact_mod_cast weightNonneg hn s) (gap_nonneg s A B)
