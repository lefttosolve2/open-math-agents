import OMAStatements.S_mo_297608
import Mathlib

open Filter Finset
open scoped Topology

namespace OMA.P_mo_297608

/-- Eulerian numbers defined by their standard nonnegative recurrence. -/
private def eulerian : ℕ → ℕ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | M + 1, t =>
      if t ≤ M then
        (t + 1) * eulerian M t + if t = 0 then 0 else (M + 1 - t) * eulerian M (t - 1)
      else 0

private lemma eulerian_eq_zero_of_gt {M t : ℕ} (h : M < t) : eulerian M t = 0 := by
  cases M with
  | zero => simp [eulerian, Nat.ne_of_gt h]
  | succ M =>
    simp [eulerian, show ¬ t ≤ M by omega]

private lemma eulerian_eq_zero_of_ge {M t : ℕ} (hM : 1 ≤ M) (h : M ≤ t) : eulerian M t = 0 := by
  cases M with
  | zero => omega
  | succ M =>
    simp [eulerian, show ¬ t ≤ M by omega]

private lemma sum_eulerian : ∀ M : ℕ, ∑ t ∈ range (M + 1), eulerian M t = M.factorial
  | 0 => by simp [eulerian]
  | M + 1 => by
    have hsplit : ∑ t ∈ range (M + 2), eulerian (M + 1) t =
        (∑ t ∈ range (M + 1), (t + 1) * eulerian M t) +
        (∑ t ∈ range (M + 1), (M - t) * eulerian M t) := by
      rw [sum_range_succ, eulerian_eq_zero_of_ge (by omega) le_rfl, add_zero]
      have h1 : ∑ t ∈ range (M + 1), eulerian (M + 1) t =
          (∑ t ∈ range (M + 1), (t + 1) * eulerian M t) +
          (∑ t ∈ range (M + 1), if t = 0 then 0 else (M + 1 - t) * eulerian M (t - 1)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t ht => ?_
        have ht' : t ≤ M := Nat.lt_succ_iff.mp (mem_range.mp ht)
        simp [eulerian, ht']
      rw [h1]
      congr 1
      rw [sum_range_succ', if_pos rfl, add_zero]
      have h2 : ∑ k ∈ range M, (if k + 1 = 0 then 0 else (M + 1 - (k + 1)) * eulerian M (k + 1 - 1)) =
          ∑ k ∈ range M, (M - k) * eulerian M k := by
        refine sum_congr rfl fun k _ => ?_
        simp
      rw [h2, sum_range_succ]
      simp
    rw [hsplit, ← sum_add_distrib]
    have hcomb : ∑ t ∈ range (M + 1), ((t + 1) * eulerian M t + (M - t) * eulerian M t) =
        (M + 1) * ∑ t ∈ range (M + 1), eulerian M t := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have ht' : t ≤ M := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [← add_mul, show t + 1 + (M - t) = M + 1 by omega]
    rw [hcomb, sum_eulerian M, Nat.factorial_succ]

/-- Alternating binomial sum giving the Eulerian numbers. -/
private def altSum (M t : ℕ) : ℝ :=
  ∑ k ∈ range (t + 1), (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M

private lemma altSum_rec (M t : ℕ) :
    altSum (M + 1) t =
      ((t + 1 : ℕ) : ℝ) * altSum M t +
        if t = 0 then 0 else ((M + 1 : ℝ) - (t : ℝ)) * altSum M (t - 1) := by
  unfold altSum
  have hterm (k : ℕ) (hk : k ≤ t) :
      (-1 : ℝ) ^ k * ((M + 2).choose k : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ (M + 1) =
      ((t + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M) +
      if k = 0 then 0
      else ((M + 1 : ℝ) - (t : ℝ)) *
        ((-1 : ℝ) ^ (k - 1) * ((M + 1).choose (k - 1) : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M) := by
    cases k with
    | zero =>
      simp [pow_succ]
      ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hch : ((M + 2).choose (k + 1) : ℝ) =
          ((M + 1).choose (k + 1) : ℝ) + ((M + 1).choose k : ℝ) := by
        have h : (M + 2).choose (k + 1) = (M + 1).choose (k + 1) + (M + 1).choose k := by
          rw [Nat.choose_succ_succ, add_comm]
        exact_mod_cast h
      have habs : ((k + 1 : ℕ) : ℝ) * ((M + 2).choose (k + 1) : ℝ) =
          ((M + 2 : ℕ) : ℝ) * ((M + 1).choose k : ℝ) := by
        have h : (k + 1) * (M + 2).choose (k + 1) = (M + 2) * (M + 1).choose k := by
          rw [mul_comm, Nat.add_one_mul_choose_eq]
        exact_mod_cast h
      have hsub : ((t + 1 - (k + 1) : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hcoef : ((M + 2).choose (k + 1) : ℝ) * ((t + 1 - (k + 1) : ℕ) : ℝ) =
          ((t + 1 : ℕ) : ℝ) * ((M + 1).choose (k + 1) : ℝ) -
          ((M + 1 : ℝ) - (t : ℝ)) * ((M + 1).choose k : ℝ) := by
        rw [hsub, mul_sub]
        have h1 : ((M + 2).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((M + 2 : ℕ) : ℝ) * ((M + 1).choose k : ℝ) := by
          rw [mul_comm]; exact habs
        rw [h1, hch]
        push_cast
        ring
      rw [pow_succ (((t + 1 - (k + 1) : ℕ) : ℝ)) M, pow_succ (-1 : ℝ) k]
      calc
        (-1 : ℝ) ^ k * -1 * ((M + 2).choose (k + 1) : ℝ) *
            (((t + 1 - (k + 1) : ℕ) : ℝ) ^ M * ((t + 1 - (k + 1) : ℕ) : ℝ))
          = -((-1 : ℝ) ^ k * (((M + 2).choose (k + 1) : ℝ) * ((t + 1 - (k + 1) : ℕ) : ℝ)) *
              ((t + 1 - (k + 1) : ℕ) : ℝ) ^ M) := by ring
        _ = _ := by rw [hcoef]; ring
  calc
    ∑ k ∈ range (t + 1), (-1 : ℝ) ^ k * ((M + 2).choose k : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ (M + 1)
      = ∑ k ∈ range (t + 1),
          (((t + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M) +
            if k = 0 then 0
            else ((M + 1 : ℝ) - (t : ℝ)) *
              ((-1 : ℝ) ^ (k - 1) * ((M + 1).choose (k - 1) : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M)) :=
        sum_congr rfl fun k hk => hterm k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = ((t + 1 : ℕ) : ℝ) *
          (∑ k ∈ range (t + 1), (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M) +
          ∑ k ∈ range (t + 1), if k = 0 then 0
            else ((M + 1 : ℝ) - (t : ℝ)) *
              ((-1 : ℝ) ^ (k - 1) * ((M + 1).choose (k - 1) : ℝ) * ((t + 1 - k : ℕ) : ℝ) ^ M) := by
        rw [sum_add_distrib, ← mul_sum]
    _ = _ := by
        congr 1
        cases t with
        | zero => simp
        | succ t =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [sum_range_succ', if_pos rfl, add_zero]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [← mul_sum]
          congr 1
          refine sum_congr rfl fun k _ => ?_
          have : t + 1 + 1 - (k + 1) = t + 1 - k := by omega
          rw [this]

private lemma altSum_eq_eulerian : ∀ (M : ℕ), 1 ≤ M → ∀ t : ℕ, altSum M t = (eulerian M t : ℝ)
  | 0, h, _ => by omega
  | 1, _, t => by
    unfold altSum
    cases t with
    | zero => simp [eulerian]
    | succ t =>
      cases t with
      | zero =>
        simp [eulerian, sum_range_succ]
      | succ t =>
        have hgt : 1 ≤ t + 2 := by omega
        have hzero : eulerian 1 (t + 2) = 0 := eulerian_eq_zero_of_ge (by omega) hgt
        rw [hzero, Nat.cast_zero]
        have hsum : ∑ k ∈ range (t + 3), (-1 : ℝ) ^ k * ((2 : ℕ).choose k : ℝ) * ((t + 3 - k : ℕ) : ℝ) ^ 1 =
            ∑ k ∈ range 3, (-1 : ℝ) ^ k * ((2 : ℕ).choose k : ℝ) * ((t + 3 - k : ℕ) : ℝ) ^ 1 := by
          symm
          refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
          have hk3 : 2 < k := by
            simp only [mem_range] at hk
            omega
          simp [Nat.choose_eq_zero_of_lt hk3]
        rw [hsum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
        have h1 : ((t + 3 - 0 : ℕ) : ℝ) = (t : ℝ) + 3 := by push_cast; ring
        have h2 : ((t + 3 - 1 : ℕ) : ℝ) = (t : ℝ) + 2 := by
          rw [show t + 3 - 1 = t + 2 by omega]; push_cast; ring
        have h3 : ((t + 3 - 2 : ℕ) : ℝ) = (t : ℝ) + 1 := by
          rw [show t + 3 - 2 = t + 1 by omega]; push_cast; ring
        simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, pow_one,
          pow_zero, one_mul, h1, h2, h3]
        norm_num
        ring
  | M + 2, _, t => by
    rw [altSum_rec (M + 1) t, altSum_eq_eulerian (M + 1) (by omega) t]
    by_cases ht : t ≤ M + 1
    · cases t with
      | zero => simp [eulerian]
      | succ t =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [altSum_eq_eulerian (M + 1) (by omega) t]
        have ht' : t ≤ M := by omega
        simp only [eulerian, ht, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_mul, Nat.cast_sub (show t + 1 ≤ M + 2 by omega)]
        push_cast
        ring
    · have ht1 : M + 1 < t := by omega
      have h0 : eulerian (M + 2) t = 0 := eulerian_eq_zero_of_ge (by omega) (by omega)
      have h1 : eulerian (M + 1) t = 0 := eulerian_eq_zero_of_ge (by omega) (by omega)
      rw [h0, h1, Nat.cast_zero, mul_zero, zero_add]
      cases t with
      | zero => omega
      | succ t =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [altSum_eq_eulerian (M + 1) (by omega) t]
        by_cases hteq : t = M + 1
        · subst hteq; push_cast; simp
        · have h2 : eulerian (M + 1) t = 0 := eulerian_eq_zero_of_ge (by omega) (by omega)
          simp [h2]

/-- Binomial coefficient as a polynomial in `u`: `((u + q).choose d : ℝ)` equals a polynomial of
degree `≤ d` evaluated at `u`. -/
private lemma choose_poly (d q : ℕ) :
    ∃ c : ℕ → ℝ, ∀ u : ℕ, ((u + q).choose d : ℝ) = ∑ r ∈ range (d + 1), c r * (u : ℝ) ^ r := by
  let P : Polynomial ℝ :=
    Polynomial.C ((d.factorial : ℝ)⁻¹) *
      ∏ j ∈ range d, (Polynomial.X + Polynomial.C ((q : ℝ) - (j : ℝ)))
  refine ⟨fun r => P.coeff r, fun u => ?_⟩
  have hdeg : P.natDegree ≤ d := by
    calc
      P.natDegree ≤ (Polynomial.C ((d.factorial : ℝ)⁻¹)).natDegree +
          (∏ j ∈ range d, (Polynomial.X + Polynomial.C ((q : ℝ) - (j : ℝ)))).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ j ∈ range d, (Polynomial.X + Polynomial.C ((q : ℝ) - (j : ℝ))).natDegree := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
      _ ≤ ∑ _j ∈ range d, 1 := by
        rw [zero_add]
        refine sum_le_sum fun j _ => ?_
        exact (Polynomial.natDegree_add_le _ _).trans (by
          simp only [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
      _ = d := by simp
  have heval : P.eval (u : ℝ) = ∑ r ∈ range (d + 1), P.coeff r * (u : ℝ) ^ r := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [← heval]
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X]
  have hprod : ∏ j ∈ range d, ((u : ℝ) + ((q : ℝ) - (j : ℝ))) =
      (((u + q).descFactorial d : ℕ) : ℝ) := by
    clear heval hdeg P
    induction d with
    | zero => simp
    | succ d ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hle : d ≤ u + q
      · push_cast [Nat.cast_sub hle]
        ring
      · have hzero : (u + q).descFactorial d = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp [hfac]

/-- Vandermonde convolution identity for alternating binomial sums. -/
private lemma vandermonde_alt (M Δ l : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (l + 1), (-1 : ℝ) ^ k * ((M + 1 + Δ).choose k : ℝ) * f (l - k) =
    ∑ j ∈ range (Δ + 1), (-1 : ℝ) ^ j * (Δ.choose j : ℝ) *
      if j ≤ l then ∑ k ∈ range (l - j + 1), (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * f (l - j - k)
      else 0 := by
  have h1 : ∀ k ∈ range (l + 1),
      (-1 : ℝ) ^ k * ((M + 1 + Δ).choose k : ℝ) * f (l - k) =
      ∑ j ∈ range (Δ + 1), if j ≤ k then
        (-1 : ℝ) ^ j * (Δ.choose j : ℝ) *
          ((-1 : ℝ) ^ (k - j) * ((M + 1).choose (k - j) : ℝ) * f (l - k))
      else 0 := by
    intro k _
    have hv : ((M + 1 + Δ).choose k : ℝ) =
        ∑ j ∈ range (Δ + 1), if j ≤ k then (Δ.choose j : ℝ) * ((M + 1).choose (k - j) : ℝ) else 0 := by
      have hvNat := Nat.add_choose_eq (M + 1) Δ k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (M + 1).choose a * Δ.choose b) k] at hvNat
      have hcast : ((M + 1 + Δ).choose k : ℝ) =
          ∑ x ∈ range (k + 1), ((M + 1).choose x : ℝ) * (Δ.choose (k - x) : ℝ) := by
        exact_mod_cast hvNat
      rw [hcast]
      have hrev : ∑ x ∈ range (k + 1), ((M + 1).choose x : ℝ) * (Δ.choose (k - x) : ℝ) =
          ∑ j ∈ range (k + 1), (Δ.choose j : ℝ) * ((M + 1).choose (k - j) : ℝ) := by
        rw [← Finset.sum_range_reflect (fun x => ((M + 1).choose x : ℝ) * (Δ.choose (k - x) : ℝ)) (k + 1)]
        refine sum_congr rfl fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]
      rw [hrev]
      rw [← sum_filter]
      have hsub1 : (range (k + 1)).filter (fun j => j ≤ Δ) = (range (Δ + 1)).filter (fun j => j ≤ k) := by
        ext j; simp only [mem_filter, mem_range]; omega
      rw [← hsub1]
      symm
      refine sum_subset (filter_subset _ _) fun j hj hnot => ?_
      simp only [mem_filter, mem_range, not_and, not_le] at hj hnot
      have hgt : Δ < j := hnot hj
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hv, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hjk
    · have : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjk]
      rw [this]; ring
    · simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hjl
  · rw [mul_sum]
    have hfilt : ∑ k ∈ range (l + 1), (if j ≤ k then
        (-1 : ℝ) ^ j * (Δ.choose j : ℝ) *
          ((-1 : ℝ) ^ (k - j) * ((M + 1).choose (k - j) : ℝ) * f (l - k))
      else 0) =
      ∑ k ∈ (range (l + 1)).filter (fun k => j ≤ k),
        (-1 : ℝ) ^ j * (Δ.choose j : ℝ) *
          ((-1 : ℝ) ^ (k - j) * ((M + 1).choose (k - j) : ℝ) * f (l - k)) := by
      rw [← sum_filter]
    rw [hfilt]
    refine sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [mem_filter, mem_range] at hk1 hk2
      omega
    · intro k' hk'
      simp only [mem_range] at hk'
      refine ⟨k' + j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      omega
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      rw [show l - j - (k - j) = l - k by omega]
  · rw [mul_zero]
    refine sum_eq_zero fun k hk => ?_
    have hk' : k ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [if_neg (by omega)]

/-- Bound on each single-degree piece `r ≤ d`. -/
private lemma piece_tendsto_zero (p q r : ℕ) (hr : r ≤ p + q) :
    Tendsto
      (fun i : ℕ =>
        (∑ l ∈ range i,
          |∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ k * ((p + q + i + 2).choose k : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)|) /
        ((p + q + i + 1).factorial : ℝ))
      atTop (nhds 0) := by
  set d := p + q
  set Δ := d - r + 1
  have hbd : ∀ i : ℕ, 1 ≤ i →
      (∑ l ∈ range i,
        |∑ k ∈ range (l + 1),
          (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)|) /
      ((d + i + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ Δ * (1 / ((i + 1 : ℕ) : ℝ) +
        (2 * (p : ℝ) * ((2 * (p : ℝ)) ^ r)) * ((2 * (p : ℝ)) ^ i / (i.factorial : ℝ))) := by
    intro i hi
    set M := i + r
    have hM : 1 ≤ M := by omega
    have htop : d + i + 2 = M + 1 + Δ := by omega
    have hfac_pos : (0 : ℝ) < ((d + i + 1).factorial : ℝ) := by positivity
    -- Step 1: Vandermonde reduction
    have hvand : ∑ l ∈ range i,
        |∑ k ∈ range (l + 1),
          (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ M| ≤
        (2 : ℝ) ^ Δ * ∑ m ∈ range i,
          |∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M| := by
      have hinner : ∀ l ∈ range i,
          |∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ M| ≤
          ∑ j ∈ range (Δ + 1), (Δ.choose j : ℝ) *
            if j ≤ l then
              |∑ k ∈ range (l - j + 1),
                (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (l - j - k) : ℕ) : ℝ) ^ M|
            else 0 := by
        intro l _
        rw [htop, vandermonde_alt M Δ l (fun t => ((p + 1 + t : ℕ) : ℝ) ^ M)]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        split_ifs with hjl
        · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
        · simp
      calc
        _ ≤ ∑ l ∈ range i, ∑ j ∈ range (Δ + 1), (Δ.choose j : ℝ) *
              if j ≤ l then
                |∑ k ∈ range (l - j + 1),
                  (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (l - j - k) : ℕ) : ℝ) ^ M|
              else 0 := sum_le_sum hinner
        _ = ∑ j ∈ range (Δ + 1), (Δ.choose j : ℝ) *
              ∑ l ∈ range i, if j ≤ l then
                |∑ k ∈ range (l - j + 1),
                  (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (l - j - k) : ℕ) : ℝ) ^ M|
              else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ => by rw [mul_sum]
        _ ≤ ∑ j ∈ range (Δ + 1), (Δ.choose j : ℝ) *
              ∑ m ∈ range i,
                |∑ k ∈ range (m + 1),
                  (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M| := by
            refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [← sum_filter]
            have hbij :
                ∑ l ∈ (range i).filter (fun l => j ≤ l),
                  |∑ k ∈ range (l - j + 1),
                    (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (l - j - k) : ℕ) : ℝ) ^ M| =
                ∑ m ∈ range (i - j),
                  |∑ k ∈ range (m + 1),
                    (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M| := by
              refine sum_bij (fun l _ => l - j) ?_ ?_ ?_ ?_
              · intro l hl; simp only [mem_filter, mem_range] at hl ⊢; omega
              · intro l1 hl1 l2 hl2 heq; simp only [mem_filter, mem_range] at hl1 hl2; omega
              · intro m hm; simp only [mem_range] at hm
                exact ⟨m + j, by simp only [mem_filter, mem_range]; omega, by omega⟩
              · intro _ _; rfl
            rw [hbij]
            exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le i j))
              (fun _ _ _ => abs_nonneg _)
        _ = (2 : ℝ) ^ Δ * _ := by
            rw [← sum_mul]
            congr 1
            have := Nat.sum_range_choose Δ
            exact_mod_cast this
    -- Step 2: Split each m-term into Eulerian number + tail of length p
    have hsplit_m : ∀ m ∈ range i,
        |∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M| ≤
        (eulerian M (m + p) : ℝ) + (p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M := by
      intro m _
      have hsum_eq :
          altSum M (m + p) =
          (∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M) +
          (∑ k ∈ Ico (m + 1) (m + p + 1),
            (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((m + p + 1 - k : ℕ) : ℝ) ^ M) := by
        unfold altSum
        rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ m + p + 1 by omega)]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show m + p + 1 - k = p + 1 + (m - k) by omega]
      have hrearr :
          ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M =
          altSum M (m + p) -
          ∑ k ∈ Ico (m + 1) (m + p + 1),
            (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((m + p + 1 - k : ℕ) : ℝ) ^ M := by
        linarith
      rw [hrearr]
      refine (abs_sub _ _).trans ?_
      have h1 : |altSum M (m + p)| = (eulerian M (m + p) : ℝ) := by
        rw [altSum_eq_eulerian M hM (m + p), abs_of_nonneg (Nat.cast_nonneg _)]
      have h2 : |∑ k ∈ Ico (m + 1) (m + p + 1),
          (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((m + p + 1 - k : ℕ) : ℝ) ^ M| ≤
          (p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ k ∈ Ico (m + 1) (m + p + 1),
            |(-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((m + p + 1 - k : ℕ) : ℝ) ^ M| ≤
            (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M := by
          intro k hk
          simp only [mem_Ico] at hk
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · have hch : (M + 1).choose k ≤ 2 ^ (M + 1) := by
              by_cases hle : k ≤ M + 1
              · calc (M + 1).choose k ≤ ∑ j ∈ range (M + 2), (M + 1).choose j :=
                      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
                  _ = 2 ^ (M + 1) := Nat.sum_range_choose (M + 1)
              · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
            exact_mod_cast hch
          · gcongr
            exact_mod_cast (show m + p + 1 - k ≤ p by omega)
        calc
          _ ≤ ∑ _k ∈ Ico (m + 1) (m + p + 1), (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M :=
            sum_le_sum hterm
          _ = ((Ico (m + 1) (m + p + 1)).card : ℝ) * ((2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M) := by
            rw [sum_const, nsmul_eq_mul]
          _ = (p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M := by
            rw [Nat.card_Ico, show m + p + 1 - (m + 1) = p by omega]; ring
      linarith
    -- Step 3: Sum Eulerian numbers ≤ M!
    have heul_sum : ∑ m ∈ range i, (eulerian M (m + p) : ℝ) ≤ (M.factorial : ℝ) := by
      have hnat : ∑ m ∈ range i, eulerian M (m + p) ≤ M.factorial := by
        rw [← sum_eulerian M]
        have hfilt : ∑ m ∈ range i, eulerian M (m + p) =
            ∑ m ∈ (range i).filter (fun m => m + p ≤ M), eulerian M (m + p) := by
          symm
          refine sum_subset (filter_subset _ _) fun m hm hnot => ?_
          simp only [mem_filter, mem_range, not_and, not_le] at hm hnot
          exact eulerian_eq_zero_of_gt (hnot hm)
        rw [hfilt]
        have hbij : ∑ m ∈ (range i).filter (fun m => m + p ≤ M), eulerian M (m + p) =
            ∑ t ∈ ((range i).filter (fun m => m + p ≤ M)).image (fun m => m + p), eulerian M t := by
          rw [sum_image]
          intro a _ b _ hab; dsimp only at hab; omega
        rw [hbij]
        refine sum_le_sum_of_subset ?_
        intro t ht
        simp only [mem_image, mem_filter, mem_range] at ht ⊢
        rcases ht with ⟨m, ⟨_, hmp⟩, rfl⟩
        omega
      exact_mod_cast hnat
    -- Step 4: Combine and divide by (d + i + 1)!
    have hsum_m : ∑ m ∈ range i,
        |∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) * ((p + 1 + (m - k) : ℕ) : ℝ) ^ M| ≤
        (M.factorial : ℝ) + (i : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M) := by
      calc
        _ ≤ ∑ m ∈ range i, ((eulerian M (m + p) : ℝ) + (p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M) :=
          sum_le_sum hsplit_m
        _ = (∑ m ∈ range i, (eulerian M (m + p) : ℝ)) +
            (i : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := by linarith
    have hdiv1 : (M.factorial : ℝ) / ((d + i + 1).factorial : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hfac_pos (by positivity), one_mul]
      have hnat : M.factorial * (i + 1) ≤ (d + i + 1).factorial := by
        calc M.factorial * (i + 1)
            ≤ M.factorial * (M + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (M + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
          _ ≤ (d + i + 1).factorial := Nat.factorial_le (by omega)
      exact_mod_cast hnat
    have hdiv2 : ((i : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M)) /
        ((d + i + 1).factorial : ℝ) ≤
        (2 * (p : ℝ) * (2 * (p : ℝ)) ^ r) * ((2 * (p : ℝ)) ^ i / (i.factorial : ℝ)) := by
      have hfac_le : (i : ℝ) * (i.factorial : ℝ) ≤ ((d + i + 1).factorial : ℝ) := by
        have hnat : i * i.factorial ≤ (d + i + 1).factorial := by
          calc i * i.factorial
              ≤ (i + 1) * i.factorial := Nat.mul_le_mul_right _ (by omega)
            _ = (i + 1).factorial := (Nat.factorial_succ i).symm
            _ ≤ (d + i + 1).factorial := Nat.factorial_le (by omega)
        exact_mod_cast hnat
      have hnum : (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M =
          2 * (2 * (p : ℝ)) ^ r * (2 * (p : ℝ)) ^ i := by
        rw [show M = i + r by rfl, pow_succ, mul_pow, mul_pow, pow_add, pow_add]
        ring
      rw [mul_assoc (p : ℝ), hnum]
      have hfac_i_pos : (0 : ℝ) < (i.factorial : ℝ) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hfac_pos hfac_i_pos]
      have hnn : 0 ≤ (p : ℝ) * (2 * (2 * (p : ℝ)) ^ r * (2 * (p : ℝ)) ^ i) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hfac_le hnn
      linarith
    calc
      (∑ l ∈ range i,
          |∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ M|) / ((d + i + 1).factorial : ℝ)
        ≤ ((2 : ℝ) ^ Δ * ((M.factorial : ℝ) +
            (i : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M))) /
            ((d + i + 1).factorial : ℝ) := by
          gcongr
          exact hvand.trans (mul_le_mul_of_nonneg_left hsum_m (by positivity))
      _ = (2 : ℝ) ^ Δ * ((M.factorial : ℝ) / ((d + i + 1).factorial : ℝ) +
            ((i : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (M + 1) * (p : ℝ) ^ M)) /
            ((d + i + 1).factorial : ℝ)) := by ring
      _ ≤ _ := by
          gcongr
  -- Step 5: Squeeze to 0
  have ht1 : Tendsto (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have ht2 : Tendsto (fun i : ℕ => (2 * (p : ℝ)) ^ i / (i.factorial : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial (2 * (p : ℝ))).tendsto_atTop_zero
  have htrhs : Tendsto (fun i : ℕ => (2 : ℝ) ^ Δ * (1 / ((i + 1 : ℕ) : ℝ) +
      (2 * (p : ℝ) * ((2 * (p : ℝ)) ^ r)) * ((2 * (p : ℝ)) ^ i / (i.factorial : ℝ))))
      atTop (nhds 0) := by
    have h := (ht1.add (ht2.const_mul (2 * (p : ℝ) * (2 * (p : ℝ)) ^ r))).const_mul ((2 : ℝ) ^ Δ)
    simpa using h
  refine squeeze_zero' ?_ ?_ htrhs
  · exact Eventually.of_forall fun i =>
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  · exact eventually_atTop.mpr ⟨1, hbd⟩

end OMA.P_mo_297608

theorem OMA.solution : type_of% @OMA.S_mo_297608.main := by
  intro p q
  set d := p + q
  obtain ⟨c, hc⟩ := OMA.P_mo_297608.choose_poly d q
  have hbd : ∀ i : ℕ,
      (∑ l ∈ range i,
        |∑ k ∈ range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((d + i + 2).choose k : ℝ) *
            ((d + (l - k) + 1).choose d : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((d + i + 1).factorial : ℝ)|) ≤
      ∑ r ∈ range (d + 1), |c r| *
        ((∑ l ∈ range i,
          |∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)|) /
        ((d + i + 1).factorial : ℝ)) := by
    intro i
    have hfac_pos : (0 : ℝ) ≤ ((d + i + 1).factorial : ℝ) := Nat.cast_nonneg _
    have hinner : ∀ l ∈ range i,
        |∑ k ∈ range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((d + i + 2).choose k : ℝ) *
            ((d + (l - k) + 1).choose d : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((d + i + 1).factorial : ℝ)| ≤
        ∑ r ∈ range (d + 1), |c r| *
          (|∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)| /
          ((d + i + 1).factorial : ℝ)) := by
      intro l _
      have heq :
          ∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ (k + 1) *
              ((d + i + 2).choose k : ℝ) *
              ((d + (l - k) + 1).choose d : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
              ((d + i + 1).factorial : ℝ) =
          -(∑ r ∈ range (d + 1), c r *
            ((∑ k ∈ range (l + 1),
              (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
                ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)) /
            ((d + i + 1).factorial : ℝ))) := by
        rw [← sum_div, ← sum_neg_distrib]
        have hstep : ∀ k ∈ range (l + 1),
            (-1 : ℝ) ^ (k + 1) *
              ((d + i + 2).choose k : ℝ) *
              ((d + (l - k) + 1).choose d : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ i =
            ∑ r ∈ range (d + 1), -(c r *
              ((-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
                ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r))) := by
          intro k _
          have hch : ((d + (l - k) + 1).choose d : ℝ) =
              ∑ r ∈ range (d + 1), c r * ((p + 1 + (l - k) : ℕ) : ℝ) ^ r := by
            rw [show d + (l - k) + 1 = (p + 1 + (l - k)) + q by omega]
            exact hc (p + 1 + (l - k))
          rw [hch, mul_sum, sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [pow_succ (-1 : ℝ) k, pow_add]
          ring
        rw [sum_congr rfl hstep, sum_comm, sum_div]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_neg_distrib, ← mul_sum, neg_div, mul_div_assoc]
      rw [heq, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      rw [abs_mul, abs_div, abs_of_nonneg hfac_pos]
    calc
      _ ≤ ∑ l ∈ range i, ∑ r ∈ range (d + 1), |c r| *
            (|∑ k ∈ range (l + 1),
              (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
                ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)| /
            ((d + i + 1).factorial : ℝ)) := sum_le_sum hinner
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [← mul_sum, ← sum_div]
  have hrhs : Tendsto (fun i : ℕ =>
      ∑ r ∈ range (d + 1), |c r| *
        ((∑ l ∈ range i,
          |∑ k ∈ range (l + 1),
            (-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ (i + r)|) /
        ((d + i + 1).factorial : ℝ))) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _r ∈ range (d + 1), |c _r| * (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun r hr => ?_
    exact (OMA.P_mo_297608.piece_tendsto_zero p q r (Nat.lt_succ_iff.mp (mem_range.mp hr))).const_mul |c r|
  exact squeeze_zero (fun i => sum_nonneg fun _ _ => abs_nonneg _) hbd hrhs

