import OMAStatements.S_mo_419572
import Mathlib

/-!
# Effective finite sections for the smallest eigenvalue

Credit: @parton69
The normalized off-diagonal entries have a telescoping bound in the index
distance. Averaging the error over consecutive cuts gives a small quadratic
form perturbation. Diagonal growth bounds the block above every cut.
-/

namespace SpectralSections

private noncomputable def ratio (r : ℕ) : ℝ :=
  ((2 * r - 1).doubleFactorial : ℝ) / ((2 * r).doubleFactorial : ℝ)

private theorem ratio_pos (r : ℕ) : 0 < ratio r := by
  unfold ratio
  positivity

private theorem ratio_succ (r : ℕ) :
    ratio (r + 1) = ratio r * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num [ratio, Nat.doubleFactorial]
  · unfold ratio
    rw [show 2 * (r + 1) - 1 = (2 * r - 1) + 2 by omega,
      show 2 * (r + 1) = 2 * r + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
    push_cast
    rw [Nat.cast_sub (show 1 ≤ 2 * r by omega)]
    have hp : (0 : ℝ) < (2 * r).doubleFactorial := by positivity
    have hr' : 0 ≤ (r : ℝ) := by positivity
    field_simp [hp.ne', show (2 * (r : ℝ) + 2) ≠ 0 by positivity]
    push_cast
    ring

private theorem ratio_lower (r : ℕ) : 1 ≤ (4 * (r : ℝ) + 1) * ratio r ^ 2 := by
  induction r with
  | zero => norm_num [ratio, Nat.doubleFactorial]
  | succ r ih =>
    let b := 2 * (r : ℝ) + 1
    let c := 2 * (r : ℝ) + 2
    have hc : 0 < c := by dsimp [c]; positivity
    have h : 4 * (r : ℝ) + 1 ≤ (4 * (r : ℝ) + 5) * (b / c) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hc)]
      dsimp [b, c]
      nlinarith
    calc
      1 ≤ (4 * (r : ℝ) + 1) * ratio r ^ 2 := ih
      _ ≤ ((4 * (r : ℝ) + 5) * (b / c) ^ 2) * ratio r ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by
        rw [ratio_succ, Nat.cast_succ, mul_pow]
        dsimp [b, c]
        ring

private noncomputable def q4 (n : ℕ) : ℝ := ratio (2 * n)

private def q2 (n : ℕ) : ℝ := 8 * (n : ℝ) + 1

private noncomputable def diagonal (n : ℕ) : ℝ := q2 n * q4 n

private theorem diagonalScale_pos (n : ℕ) : 0 < q2 n := by unfold q2; positivity

private theorem diagonal_pos (n : ℕ) : 0 < diagonal n :=
  mul_pos (diagonalScale_pos n) (ratio_pos (2 * n))

private theorem diagonal_lower (n : ℕ) : Real.sqrt (q2 n) ≤ diagonal n := by
  have hr : 1 ≤ q2 n * q4 n ^ 2 := by
    convert ratio_lower (2 * n) using 1
    unfold q2 q4
    push_cast
    ring
  have h := mul_le_mul_of_nonneg_left hr (diagonalScale_pos n).le
  have hd : q2 n ≤ diagonal n ^ 2 := by
    unfold diagonal
    nlinarith only [h]
  simpa only [Real.sqrt_sq (diagonal_pos n).le] using Real.sqrt_le_sqrt hd

private theorem diagonal_ge_one (n : ℕ) : 1 ≤ diagonal n := by
  have hn : (0 : ℝ) ≤ n := by positivity
  have h : 1 ≤ q2 n := by unfold q2; linarith
  exact (by simpa using Real.sqrt_le_sqrt h : 1 ≤ Real.sqrt (q2 n)).trans (diagonal_lower n)

private theorem diagonal_ge_five {n : ℕ} (hn : 3 ≤ n) : 5 ≤ diagonal n := by
  have h' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (25 : ℝ) ≤ q2 n := by unfold q2; linarith
  have hr : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (by simpa only [hr] using Real.sqrt_le_sqrt h : 5 ≤ Real.sqrt (q2 n)).trans (diagonal_lower n)

private noncomputable def invRoot (h : ℕ) : ℝ := 1 / Real.sqrt (h : ℝ)

private noncomputable def q7 (h : ℕ) : ℝ :=
  if h = 0 then 0 else (2 / 5 : ℝ) * (invRoot h - invRoot (h + 1))

private theorem invRoot_nonneg (h : ℕ) : 0 ≤ invRoot h := by unfold invRoot; positivity

private theorem invRoot_antitone_pos {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) : invRoot j ≤ invRoot h := by
  unfold invRoot
  have h₀ : (0 : ℝ) < h := by exact_mod_cast hh
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h₀) (Real.sqrt_le_sqrt (by exact_mod_cast hj))

private theorem neighborBound_nonneg (h : ℕ) : 0 ≤ q7 h := by
  by_cases hh : h = 0
  · simp [q7, hh]
  · rw [q7, if_neg hh]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (invRoot_antitone_pos (Nat.pos_of_ne_zero hh) (Nat.le_succ h)))

private theorem inv_sqrt_gap_bound {x : ℝ} (hx : 1 ≤ x) :
    7 / (24 * x * Real.sqrt x) ≤ 1 / Real.sqrt x - 1 / Real.sqrt (x + 1) := by
  let a := Real.sqrt x
  let b := Real.sqrt (x + 1)
  have hx0 : 0 < x := by linarith
  have ha : 0 < a := Real.sqrt_pos.2 hx0
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0.le
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt (by positivity)
  have hba : b ≤ (10 / 7 : ℝ) * a := by
    apply (sq_le_sq₀ hb.le (by positivity)).mp
    rw [hb2, mul_pow, ha2]
    nlinarith
  have hden : a * b * (a + b) ≤ (24 / 7 : ℝ) * x * a := by
    calc
      _ = x * b + (x + 1) * a := by
        linear_combination b * ha2 + a * hb2
      _ ≤ x * ((10 / 7 : ℝ) * a) + (2 * x) * a :=
        add_le_add (mul_le_mul_of_nonneg_left hba hx0.le)
          (mul_le_mul_of_nonneg_right (by linarith) ha.le)
      _ = _ := by ring
  have hEq : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    linear_combination hb2 - ha2
  change 7 / (24 * x * a) ≤ 1 / a - 1 / b
  rw [hEq, show 7 / (24 * x * a) = 1 / ((24 / 7 : ℝ) * x * a) by
    field_simp [ha.ne', hx0.ne']]
  exact one_div_le_one_div_of_le (by positivity) hden

private noncomputable def coupling (i j : ℕ) : ℝ :=
  if i = j then 0 else
    (q2 i + q2 j) /
      (2 * Real.sqrt (q2 i * q2 j) * (16 * (Nat.dist i j : ℝ) ^ 2 - 1))

private theorem coupling_comm (i j : ℕ) : coupling i j = coupling j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [coupling, if_neg h, if_neg (Ne.symm h), add_comm (q2 j),
      mul_comm (q2 j), Nat.dist_comm j i]

private theorem coupling_bound (i j : ℕ) : coupling i j ≤ q7 (Nat.dist i j) := by
  wlog hij : i ≤ j with H
  · rw [coupling_comm, Nat.dist_comm]
    exact H j i (le_of_not_ge hij)
  by_cases he : i = j
  · simp [coupling, q7, he]
  let h := Nat.dist i j
  have hNat : 0 < h := by
    dsimp [h]
    rw [Nat.dist_eq_sub_of_le hij]
    exact Nat.sub_pos_of_lt (lt_of_le_of_ne hij he)
  let x := (h : ℝ)
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (show (1 : ℕ) ≤ h by omega)
  have hx0 : 0 < x := by linarith
  let A := q2 i
  let B := q2 j
  have hA : 0 < A := diagonalScale_pos i
  have hB : 0 < B := diagonalScale_pos j
  have hBA : B = A + 8 * x := by
    dsimp [A, B, x, h, q2]
    rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij]
    ring
  have hi : (0 : ℝ) ≤ i := by positivity
  have hA1 : 1 ≤ A := by dsimp [A, q2]; linarith
  have hP : 8 * x ≤ A * B := by
    have hB' : 8 * x ≤ B := by linarith
    exact hB'.trans (by simpa using mul_le_mul_of_nonneg_right hA1 hB.le)
  let t := Real.sqrt (A * B)
  have ht : 0 < t := Real.sqrt_pos.2 (mul_pos hA hB)
  have ht2 : t ^ 2 = A * B := Real.sq_sqrt (by positivity)
  have hs : (A + B) / (2 * t) ≤ (7 / 4 : ℝ) * Real.sqrt x := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hAB : (A + B) ^ 2 = 4 * (A * B) + (8 * x) ^ 2 := by rw [hBA]; ring
    have H := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 8 * x)
    rw [hAB]
    simp only [mul_pow, ht2, Real.sq_sqrt hx0.le]
    nlinarith only [H, mul_nonneg (show 0 ≤ x - 1 by linarith) (mul_pos hA hB).le]
  have hD : 15 * x ^ 2 ≤ 16 * x ^ 2 - 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ x + 1 by linarith)]
  have hD0 : 0 < 16 * x ^ 2 - 1 := (by positivity : 0 < 15 * x ^ 2).trans_le hD
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  rw [coupling, if_neg he]
  change (A + B) / (2 * t * (16 * x ^ 2 - 1)) ≤ q7 h
  calc
    _ = ((A + B) / (2 * t)) / (16 * x ^ 2 - 1) := by rw [div_div]
    _ ≤ ((7 / 4 : ℝ) * Real.sqrt x) / (15 * x ^ 2) := by
      exact (div_le_div_of_nonneg_right hs hD0.le).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hD)
    _ = 7 / (60 * x * Real.sqrt x) := by
      field_simp [hx0.ne', hs0.ne']
      rw [Real.sq_sqrt hx0.le]
      ring
    _ ≤ q7 h := by
      rw [q7, if_neg hNat.ne']
      have H := mul_le_mul_of_nonneg_left (inv_sqrt_gap_bound hx) (by norm_num : (0 : ℝ) ≤ 2 / 5)
      have hR : 7 / (60 * x * Real.sqrt x) = (2 / 5 : ℝ) * (7 / (24 * x * Real.sqrt x)) := by
        field_simp [hx0.ne', hs0.ne']
        ring
      rw [hR]
      simpa only [invRoot, Nat.cast_add, Nat.cast_one] using H

open Finset
open scoped BigOperators

private theorem invRoot_step (r : ℕ) :
    invRoot (r + 1) ≤ 2 * (Real.sqrt ((r + 1 : ℕ) : ℝ) - Real.sqrt (r : ℝ)) := by
  let a := Real.sqrt (r : ℝ)
  let b := Real.sqrt ((r + 1 : ℕ) : ℝ)
  have ha2 : a ^ 2 = r := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (r : ℝ) + 1 := by
    dsimp [b]
    push_cast
    exact Real.sq_sqrt (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  change 1 / b ≤ 2 * (b - a)
  apply (div_le_iff₀ hb).mpr
  nlinarith only [ha2, hb2, sq_nonneg (b - a)]

private theorem sum_invRoot_le (n : ℕ) :
    (∑ r ∈ range n, invRoot (r + 1)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih, invRoot_step n]

private theorem sum_neighborBound (n : ℕ) :
    (∑ r ∈ range (n + 1), q7 r) = (2 / 5 : ℝ) * (1 - invRoot (n + 1)) := by
  induction n with
  | zero => simp [q7, invRoot]
  | succ n ih =>
    rw [sum_range_succ, ih, q7, if_neg (Nat.succ_ne_zero n)]
    ring

private theorem telescope_weighted (n M : ℕ) :
    (∑ r ∈ range n, ((min (r + 1) M : ℕ) : ℝ) * (invRoot (r + 1) - invRoot (r + 2))) =
      (∑ r ∈ range (min n M), invRoot (r + 1)) - ((min n M : ℕ) : ℝ) * invRoot (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < M
    · simp only [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
      rw [sum_range_succ]
      push_cast
      ring
    · have h' : M ≤ n := le_of_not_gt h
      have h'' : M ≤ n + 1 := h'.trans (Nat.le_succ n)
      simp only [min_eq_right h', min_eq_right h'']
      ring

private noncomputable def q5 (M h : ℕ) : ℝ :=
  ((min h M : ℕ) : ℝ) / (M : ℝ) * q7 h

private theorem weightedNeighbor_nonneg (M h : ℕ) : 0 ≤ q5 M h :=
  mul_nonneg (by positivity) (neighborBound_nonneg h)

private theorem sum_weightedNeighbor {K : ℕ} (hK : 0 < K) (n : ℕ) :
    (∑ r ∈ range (n + 1), q5 (K ^ 2) r) ≤ (4 : ℝ) / (5 * K) := by
  let M := K ^ 2
  let f (r : ℕ) := ((min (r + 1) M : ℕ) : ℝ) * (invRoot (r + 1) - invRoot (r + 2))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  change (∑ r ∈ range (n + 1), q5 M r) ≤ _
  have h0 : q5 M 0 = 0 := by simp [q5, q7]
  rw [sum_range_succ' (f := q5 M)]
  simp only [h0, add_zero]
  have he (r : ℕ) : q5 M (r + 1) = ((2 : ℝ) / (5 * M)) * f r := by
    rw [q5, q7, if_neg (Nat.succ_ne_zero r)]
    unfold f
    field_simp [hM.ne']
  have hsum : (∑ r ∈ range n, q5 M (r + 1)) =
      ((2 : ℝ) / (5 * M)) * ∑ r ∈ range n, f r := by simp_rw [he, ← mul_sum]
  rw [hsum]
  have hpart : (∑ r ∈ range n, f r) ≤ 2 * (K : ℝ) := by
    dsimp only [f]
    rw [telescope_weighted]
    have h₁ := sum_invRoot_le (min n M)
    have h₂ : Real.sqrt ((min n M : ℕ) : ℝ) ≤ (K : ℝ) := by
      have hx : ((min n M : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
        exact_mod_cast (min_le_right n M)
      simpa only [Real.sqrt_sq hK0.le] using Real.sqrt_le_sqrt hx
    have h₃ : 0 ≤ ((min n M : ℕ) : ℝ) * invRoot (n + 1) :=
      mul_nonneg (by positivity) (invRoot_nonneg _)
    linarith only [h₁, h₂, h₃]
  calc
    _ ≤ ((2 : ℝ) / (5 * M)) * (2 * K) := mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = _ := by
      dsimp [M]
      push_cast
      field_simp [hK0.ne']
      ring

private theorem sum_by_distance {s : Finset ℕ} (i N : ℕ) (b : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h)
    (hN : ∀ j ∈ s, Nat.dist i j ≤ N) :
    (∑ j ∈ s, b (Nat.dist i j)) ≤ 2 * ∑ h ∈ range (N + 1), b h := by
  have hmaps : ∀ j ∈ s, Nat.dist i j ∈ range (N + 1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hN j hj))
  rw [← sum_fiberwise_of_maps_to' hmaps b, mul_sum]
  apply sum_le_sum
  intro h _
  have hsub : s.filter (fun j => Nat.dist i j = h) ⊆ {i - h, i + h} := by
    intro j hj
    have he := (mem_filter.mp hj).2
    by_cases hij : i ≤ j
    · rw [Nat.dist_eq_sub_of_le hij] at he
      exact mem_insert_of_mem (mem_singleton.mpr (by omega))
    · rw [Nat.dist_eq_sub_of_le_right (le_of_not_ge hij)] at he
      rw [show j = i - h by omega]
      exact mem_insert_self _ _
  have hcard : (s.filter (fun j => Nat.dist i j = h)).card ≤ 2 :=
    (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hb h)

private theorem natDistance_le_of_range {i j N : ℕ} (hi : i ∈ range (N + 1)) (hj : j ∈ range (N + 1)) :
    Nat.dist i j ≤ N := by
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  by_cases h : i ≤ j
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right (le_of_not_ge h)]
    omega

private theorem coupling_nonneg (i j : ℕ) : 0 ≤ coupling i j := by
  by_cases he : i = j
  · simp [coupling, he]
  · rw [coupling, if_neg he]
    have hd : (1 : ℝ) ≤ Nat.dist i j := by
      have hN : 1 ≤ Nat.dist i j := by
        unfold Nat.dist
        omega
      exact_mod_cast hN
    have hden : 0 ≤ 16 * (Nat.dist i j : ℝ) ^ 2 - 1 := by
      nlinarith only [hd, sq_nonneg ((Nat.dist i j : ℝ) - 1)]
    exact div_nonneg (add_nonneg (diagonalScale_pos i).le (diagonalScale_pos j).le)
      (mul_nonneg (by positivity) hden)

private theorem coupling_row {S : Finset ℕ} {N i : ℕ} (hS : S ⊆ range (N + 1))
    (hi : i ∈ range (N + 1)) : (∑ j ∈ S, coupling i j) ≤ 4 / 5 := by
  calc
    _ ≤ ∑ j ∈ S, q7 (Nat.dist i j) := sum_le_sum (fun j _ => coupling_bound i j)
    _ ≤ 2 * ∑ h ∈ range (N + 1), q7 h :=
      sum_by_distance i N q7 neighborBound_nonneg
        (fun j hj => natDistance_le_of_range hi (hS hj))
    _ ≤ _ := by
      rw [sum_neighborBound]
      linarith only [invRoot_nonneg (N + 1)]

private theorem kernel_form_upper (C : ℕ → ℕ → ℝ) (r : ℝ) (S : Finset ℕ) (v : ℕ → ℝ)
    (hn : ∀ i j, 0 ≤ C i j) (hs : ∀ i j, C i j = C j i)
    (hr : ∀ i ∈ S, (∑ j ∈ S, C i j) ≤ r) :
    (∑ i ∈ S, ∑ j ∈ S, C i j * v i * v j) ≤ r * ∑ i ∈ S, v i ^ 2 := by
  have hP (i j : ℕ) : C i j * v i * v j ≤ (C i j * v i ^ 2 + C i j * v j ^ 2) / 2 := by
    have h : v i * v j ≤ (v i ^ 2 + v j ^ 2) / 2 := by nlinarith only [sq_nonneg (v i - v j)]
    calc
      _ ≤ C i j * ((v i ^ 2 + v j ^ 2) / 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h (hn i j)
      _ = _ := by ring
  have hSwap : (∑ i ∈ S, ∑ j ∈ S, C i j * v j ^ 2) = ∑ i ∈ S, ∑ j ∈ S, C i j * v i ^ 2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (C i j * v i ^ 2 + C i j * v j ^ 2) / 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hP i j
    _ = ∑ i ∈ S, ∑ j ∈ S, C i j * v i ^ 2 := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [hSwap]
      ring
    _ ≤ _ := by
      simp_rw [← sum_mul, mul_sum]
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

open Finset Filter
open scoped BigOperators Topology

private def normSq (S : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ S, x i ^ 2

private noncomputable def q0 (x : ℕ → ℝ) (i : ℕ) : ℝ := Real.sqrt (diagonal i) * x i

private theorem coordinate_sq (x : ℕ → ℝ) (i : ℕ) : q0 x i ^ 2 = diagonal i * x i ^ 2 := by
  rw [q0, mul_pow, Real.sq_sqrt (diagonal_pos i).le]

private noncomputable def q1 (S : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ i ∈ S, q0 x i ^ 2) - ∑ i ∈ S, ∑ j ∈ S, coupling i j * q0 x i * q0 x j

private theorem form_lower_normalized {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range (N + 1)) (x : ℕ → ℝ) :
    (1 / 5 : ℝ) * (∑ i ∈ S, q0 x i ^ 2) ≤ q1 S x := by
  have h := kernel_form_upper coupling (4 / 5) S (q0 x) coupling_nonneg coupling_comm
    (fun i hi => coupling_row hS (hS hi))
  dsimp only [q1]
  linarith only [h]

private theorem form_lower_scaled {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range (N + 1))
    {x : ℕ → ℝ} {a : ℝ} (ha : ∀ i ∈ S, x i = 0 ∨ a ≤ diagonal i) :
    (a / 5) * normSq S x ≤ q1 S x := by
  have h : a * normSq S x ≤ ∑ i ∈ S, q0 x i ^ 2 := by
    rw [normSq, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [coordinate_sq]
    rcases ha i hi with he | hh
    · rw [he]
      simp
    · exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have H := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / 5 by norm_num)
  exact (by linarith only [H] : (a / 5) * normSq S x ≤ (1 / 5 : ℝ) * ∑ i ∈ S, q0 x i ^ 2).trans
    (form_lower_normalized hS x)

private theorem restrict_forms {S T : Finset ℕ} (hST : S ⊆ T) (x y : ℕ → ℝ)
    (hxy : ∀ i ∈ S, y i = x i) (hzero : ∀ i ∈ T, i ∉ S → y i = 0) :
    normSq T y = normSq S x ∧ q1 T y = q1 S x := by
  have hC (i : ℕ) (hi : i ∈ S) : q0 y i = q0 x i := by
    simp only [q0, hxy i hi]
  have hC0 (i : ℕ) (hi : i ∈ T) (hnot : i ∉ S) : q0 y i = 0 := by
    simp [q0, hzero i hi hnot]
  have hD : (∑ i ∈ T, q0 y i ^ 2) = ∑ i ∈ S, q0 x i ^ 2 := by
    calc
      _ = ∑ i ∈ S, q0 y i ^ 2 := (sum_subset hST (fun i hi hun => by simp [hC0 i hi hun])).symm
      _ = _ := sum_congr rfl fun i hi => by rw [hC i hi]
  have hQ : (∑ i ∈ T, ∑ j ∈ T, coupling i j * q0 y i * q0 y j) =
      ∑ i ∈ S, ∑ j ∈ S, coupling i j * q0 x i * q0 x j := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ T, coupling i j * q0 y i * q0 y j :=
        (sum_subset hST (fun i hi hun => by simp [hC0 i hi hun])).symm
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        calc
          _ = ∑ j ∈ S, coupling i j * q0 y i * q0 y j :=
            (sum_subset hST (fun j hj hun => by simp [hC0 j hj hun])).symm
          _ = _ := sum_congr rfl fun j hj => by rw [hC i hi, hC j hj]
  refine ⟨?_, by dsimp only [q1]; rw [hD, hQ]⟩
  unfold normSq
  calc
    _ = ∑ i ∈ S, y i ^ 2 := (sum_subset hST (fun i hi hun => by simp [hzero i hi hun])).symm
    _ = _ := sum_congr rfl fun i hi => by rw [hxy i hi]

private theorem norm_scaling (S : Finset ℕ) (c : ℝ) (x : ℕ → ℝ) :
    normSq S (fun i => c * x i) = c ^ 2 * normSq S x := by
  simp_rw [normSq, mul_pow, ← mul_sum]

private theorem form_scaling (S : Finset ℕ) (c : ℝ) (x : ℕ → ℝ) :
    q1 S (fun i => c * x i) = c ^ 2 * q1 S x := by
  have hc (i : ℕ) : q0 (fun i => c * x i) i = c * q0 x i := by
    unfold q0
    ring
  have he (i j : ℕ) : coupling i j * (c * q0 x i) * (c * q0 x j) =
      c ^ 2 * (coupling i j * q0 x i * q0 x j) := by ring
  simp_rw [q1, hc, he, mul_pow, ← mul_sum, ← mul_sub]

private def trialValues (N : ℕ) : Set ℝ :=
  {y | ∃ x : ℕ → ℝ, normSq (range (N + 1)) x = 1 ∧ q1 (range (N + 1)) x = y}

private noncomputable def q3 (N : ℕ) : ℝ := sInf (trialValues N)

private theorem trial_one (N : ℕ) : 1 ∈ trialValues N := by
  let e (i : ℕ) : ℝ := if i = 0 then 1 else 0
  have hS : ({0} : Finset ℕ) ⊆ range (N + 1) := by simp
  have H := restrict_forms hS e e (fun _ _ => rfl) (fun i _ h => by simpa [e] using h)
  refine ⟨e, H.1.trans ?_, H.2.trans ?_⟩
  · simp [e, normSq]
  · norm_num [q1, e, q0, coupling, diagonal, q2,
      q4, ratio, Nat.doubleFactorial]

private theorem trial_ge (N : ℕ) {y : ℝ} (hy : y ∈ trialValues N) : 1 / 5 ≤ y := by
  obtain ⟨x, hn, rfl⟩ := hy
  have h := form_lower_scaled (N := N) (S := range (N + 1)) (x := x)
    (a := 1) (Subset.rfl) (fun i _ => Or.inr (diagonal_ge_one i))
  simpa only [hn, mul_one] using h

private theorem trial_bddBelow (N : ℕ) : BddBelow (trialValues N) :=
  ⟨1 / 5, fun _ hy => trial_ge N hy⟩

private theorem finiteMinimum_le_one (N : ℕ) : q3 N ≤ 1 :=
  csInf_le (trial_bddBelow N) (trial_one N)

private theorem finiteMinimum_ge (N : ℕ) : 1 / 5 ≤ q3 N := by
  exact le_csInf ⟨1, trial_one N⟩ (fun _ hy => trial_ge N hy)

private theorem finiteMinimum_rayleigh (N : ℕ) (x : ℕ → ℝ) :
    q3 N * normSq (range (N + 1)) x ≤ q1 (range (N + 1)) x := by
  let S := range (N + 1)
  by_cases h : normSq S x = 0
  · change q3 N * normSq S x ≤ q1 S x
    rw [h, mul_zero]
    have H := form_lower_scaled (N := N) (S := S) (x := x)
      (a := 1) (Subset.rfl) (fun i _ => Or.inr (diagonal_ge_one i))
    simpa only [h, mul_zero] using H
  · let Q := normSq S x
    have hQ : 0 < Q := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
    let c := (Real.sqrt Q)⁻¹
    have hC : c ^ 2 * Q = 1 := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hQ.le, inv_mul_cancel₀ hQ.ne']
    have hv : c ^ 2 * q1 S x ∈ trialValues N :=
      ⟨fun i => c * x i, (norm_scaling S c x).trans hC, form_scaling S c x⟩
    have hv' := csInf_le (trial_bddBelow N) hv
    change q3 N * Q ≤ q1 S x
    calc
      _ ≤ (c ^ 2 * q1 S x) * Q := mul_le_mul_of_nonneg_right hv' hQ.le
      _ = (c ^ 2 * Q) * q1 S x := by ring
      _ = _ := by rw [hC, one_mul]

private theorem finiteMinimum_antitone : Antitone q3 := by
  intro M N hMN
  apply le_csInf ⟨1, trial_one M⟩
  rintro y ⟨x, hn, rfl⟩
  let z (i : ℕ) := if i ∈ range (M + 1) then x i else 0
  have he := restrict_forms (range_mono (Nat.succ_le_succ hMN)) x z
    (fun i hi => if_pos hi) (fun i _ hi => if_neg hi)
  have h := finiteMinimum_rayleigh N z
  rwa [he.1, he.2, hn, mul_one] at h

private noncomputable def q8 : ℝ := ⨅ N, q3 N

private theorem minimum_bddBelow : BddBelow (Set.range q3) :=
  ⟨1 / 5, fun _ ⟨N, hN⟩ => hN ▸ finiteMinimum_ge N⟩

private theorem infimumMinimum_le (N : ℕ) : q8 ≤ q3 N :=
  ciInf_le minimum_bddBelow N

private theorem minimum_limit : Tendsto q3 atTop (𝓝 q8) :=
  tendsto_atTop_ciInf finiteMinimum_antitone minimum_bddBelow

open Finset
open scoped BigOperators

private abbrev crosses (r i j : ℕ) : Prop := (i < r ∧ r ≤ j) ∨ (j < r ∧ r ≤ i)

private def cutSet (M : ℕ) : Finset ℕ := Ico 3 (3 + M)

private theorem card_cutSet (M : ℕ) : (cutSet M).card = M := by simp [cutSet, Nat.card_Ico]

private def countCuts (M i j : ℕ) : ℕ := ((cutSet M).filter (fun r => crosses r i j)).card

private theorem countCuts_comm (M i j : ℕ) : countCuts M i j = countCuts M j i := by
  unfold countCuts
  congr 1
  ext r
  simp only [mem_filter, crosses]
  rw [or_comm]

private theorem countCuts_le (M i j : ℕ) : countCuts M i j ≤ min (Nat.dist i j) M := by
  apply le_min
  · wlog hij : i ≤ j with H
    · have h := H M j i (le_of_not_ge hij)
      rwa [countCuts_comm M j i, Nat.dist_comm j i] at h
    have hsub : (cutSet M).filter (fun r => crosses r i j) ⊆ Ioc i j := by
      intro r hr
      rcases (mem_filter.mp hr).2 with h | h
      · exact mem_Ioc.mpr h
      · omega
    simpa [countCuts, Nat.card_Ioc, Nat.dist_eq_sub_of_le hij] using card_le_card hsub
  · unfold countCuts
    exact (card_le_card (filter_subset _ _)).trans (le_of_eq (card_cutSet M))

private noncomputable def q9 (M i j : ℕ) : ℝ :=
  (countCuts M i j : ℝ) / (M : ℝ) * coupling i j

private theorem averageCross_nonneg (M i j : ℕ) : 0 ≤ q9 M i j :=
  mul_nonneg (by positivity) (coupling_nonneg i j)

private theorem averageCross_comm (M i j : ℕ) : q9 M i j = q9 M j i := by
  simp only [q9, countCuts_comm M i j, coupling_comm i j]

private theorem averageCross_bound (M i j : ℕ) :
    q9 M i j ≤ q5 M (Nat.dist i j) := by
  unfold q9 q5
  have h : (countCuts M i j : ℝ) ≤ ((min (Nat.dist i j) M : ℕ) : ℝ) := by
    exact_mod_cast countCuts_le M i j
  exact mul_le_mul (div_le_div_of_nonneg_right h (by positivity)) (coupling_bound i j)
    (coupling_nonneg i j) (by positivity)

private theorem averageCross_row {K N : ℕ} (hK : 0 < K) {i : ℕ} (hi : i ∈ range (N + 1)) :
    (∑ j ∈ range (N + 1), q9 (K ^ 2) i j) ≤ (8 : ℝ) / (5 * K) := by
  calc
    _ ≤ ∑ j ∈ range (N + 1), q5 (K ^ 2) (Nat.dist i j) :=
      sum_le_sum fun j _ => averageCross_bound _ _ _
    _ ≤ 2 * ∑ h ∈ range (N + 1), q5 (K ^ 2) h :=
      sum_by_distance i N (q5 (K ^ 2)) (weightedNeighbor_nonneg _)
        (fun _ hj => natDistance_le_of_range hi hj)
    _ ≤ 2 * ((4 : ℝ) / (5 * K)) := mul_le_mul_of_nonneg_left (sum_weightedNeighbor hK N) (by norm_num)
    _ = _ := by ring

private def loPart (r : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ := if i < r then x i else 0

private def hiPart (r : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ := if i < r then 0 else x i

private theorem parts_norm (S : Finset ℕ) (r : ℕ) (x : ℕ → ℝ) :
    normSq S (loPart r x) + normSq S (hiPart r x) = normSq S x := by
  unfold normSq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i < r <;> simp [loPart, hiPart, h]

private noncomputable def qb (r : ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if crosses r i j then coupling i j * q0 x i * q0 x j else 0

private theorem parts_form (S : Finset ℕ) (r : ℕ) (x : ℕ → ℝ) :
    q1 S (loPart r x) + q1 S (hiPart r x) =
      q1 S x + ∑ i ∈ S, ∑ j ∈ S, qb r x i j := by
  let l := loPart r x
  let h := hiPart r x
  have hd : (∑ i ∈ S, q0 l i ^ 2) + (∑ i ∈ S, q0 h i ^ 2) =
      ∑ i ∈ S, q0 x i ^ 2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i < r <;> simp [l, h, q0, loPart, hiPart, hi]
  have he (i j : ℕ) :
      coupling i j * q0 l i * q0 l j + coupling i j * q0 h i * q0 h j =
        coupling i j * q0 x i * q0 x j - qb r x i j := by
    have hri : r ≤ i ↔ ¬ i < r := by omega
    have hrj : r ≤ j ↔ ¬ j < r := by omega
    by_cases hi : i < r <;> by_cases hj : j < r <;>
      simp [l, h, q0, loPart, hiPart, qb, crosses, hri, hrj, hi, hj]
  have hs : (∑ i ∈ S, ∑ j ∈ S, coupling i j * q0 l i * q0 l j) +
      (∑ i ∈ S, ∑ j ∈ S, coupling i j * q0 h i * q0 h j) =
      (∑ i ∈ S, ∑ j ∈ S, coupling i j * q0 x i * q0 x j) -
        ∑ i ∈ S, ∑ j ∈ S, qb r x i j := by
    simp_rw [← sum_add_distrib, he, sum_sub_distrib]
  change q1 S l + q1 S h = _
  unfold q1
  linarith only [hd, hs]

private theorem crossedTerm_sum {M : ℕ} (hM : 0 < M) (x : ℕ → ℝ) (i j : ℕ) :
    (∑ r ∈ cutSet M, qb r x i j) = (M : ℝ) * (q9 M i j * q0 x i * q0 x j) := by
  unfold qb
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← countCuts, q9]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hM0]

private theorem cut_average {M : ℕ} (hM : 0 < M) (S : Finset ℕ) (x : ℕ → ℝ) :
    (∑ r ∈ cutSet M, (q1 S (loPart r x) + q1 S (hiPart r x))) =
      (M : ℝ) * (q1 S x +
        ∑ i ∈ S, ∑ j ∈ S, q9 M i j * q0 x i * q0 x j) := by
  have hsum : (∑ r ∈ cutSet M, (q1 S (loPart r x) + q1 S (hiPart r x))) =
      ∑ r ∈ cutSet M, (q1 S x + ∑ i ∈ S, ∑ j ∈ S, qb r x i j) :=
    sum_congr rfl (fun r _ => parts_form S r x)
  rw [hsum, sum_add_distrib, sum_const, nsmul_eq_mul, card_cutSet, mul_add]
  congr 1
  calc
    (∑ r ∈ cutSet M, ∑ i ∈ S, ∑ j ∈ S, qb r x i j) =
        ∑ i ∈ S, ∑ r ∈ cutSet M, ∑ j ∈ S, qb r x i j := sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ cutSet M, qb r x i j :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by simp_rw [crossedTerm_sum hM, ← mul_sum]

private theorem cut_form_lower {N M r : ℕ} (hNM : 3 + M ≤ N) (hr : r ∈ cutSet M) (x : ℕ → ℝ) :
    q3 (3 + M) * normSq (range (N + 1)) x ≤
      q1 (range (N + 1)) (loPart r x) + q1 (range (N + 1)) (hiPart r x) := by
  let S := range (N + 1)
  let P := 3 + M
  have hr' : 3 ≤ r ∧ r < P := mem_Ico.mp hr
  have hLo := restrict_forms (range_mono (Nat.succ_le_succ hNM)) (loPart r x) (loPart r x)
    (fun _ _ => rfl) (fun i _ h => by
      have h' : ¬ i < r := by
        intro hi
        exact h (mem_range.mpr (hi.trans (hr'.2.trans (Nat.lt_succ_self P))))
      exact if_neg h')
  have hlow := finiteMinimum_rayleigh P (loPart r x)
  rw [← hLo.1, ← hLo.2] at hlow
  have hhigh := form_lower_scaled (N := N) (S := S) (x := hiPart r x) (a := 5) Subset.rfl (fun i _ => by
    by_cases hi : i < r
    · exact Or.inl (if_pos hi)
    · exact Or.inr (diagonal_ge_five (hr'.1.trans (le_of_not_gt hi))))
  have hn : 0 ≤ normSq S (hiPart r x) := sum_nonneg fun _ _ => sq_nonneg _
  have hh : q3 P * normSq S (hiPart r x) ≤ q1 S (hiPart r x) := by
    calc
      _ ≤ 1 * normSq S (hiPart r x) := mul_le_mul_of_nonneg_right (finiteMinimum_le_one P) hn
      _ ≤ _ := by simpa using hhigh
  rw [← parts_norm S r x, mul_add]
  exact add_le_add hlow hh

private theorem localization {K N : ℕ} (hK : 0 < K) (hN : 3 + K ^ 2 ≤ N) (x : ℕ → ℝ) :
    q3 (3 + K ^ 2) * normSq (range (N + 1)) x ≤
      (1 + 8 / (K : ℝ)) * q1 (range (N + 1)) x := by
  let M := K ^ 2
  let S := range (N + 1)
  let lam := q3 (3 + M)
  let B := ∑ i ∈ S, ∑ j ∈ S, q9 M i j * q0 x i * q0 x j
  let D := ∑ i ∈ S, q0 x i ^ 2
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hM : 0 < M := pow_pos hK _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hl : lam * normSq S x ≤ q1 S x + B := by
    have h : (∑ _r ∈ cutSet M, lam * normSq S x) ≤
        ∑ r ∈ cutSet M, (q1 S (loPart r x) + q1 S (hiPart r x)) :=
      sum_le_sum fun _ hr => cut_form_lower hN hr x
    rw [sum_const, nsmul_eq_mul, card_cutSet, cut_average hM] at h
    exact le_of_mul_le_mul_left h hM0
  have hB : B ≤ (8 : ℝ) / (5 * K) * D :=
    kernel_form_upper (q9 M) (8 / (5 * K)) S (q0 x)
      (averageCross_nonneg M) (averageCross_comm M)
      (fun _ hi => averageCross_row hK hi)
  have hQ : (1 / 5 : ℝ) * D ≤ q1 S x :=
    form_lower_normalized (N := N) Subset.rfl x
  have hErr : B ≤ (8 / (K : ℝ)) * q1 S x := by
    calc
      _ ≤ (8 : ℝ) / (5 * K) * D := hB
      _ = (8 / (K : ℝ)) * ((1 / 5 : ℝ) * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  change lam * normSq S x ≤ (1 + 8 / (K : ℝ)) * q1 S x
  calc
    _ ≤ q1 S x + B := hl
    _ ≤ q1 S x + (8 / (K : ℝ)) * q1 S x := add_le_add (le_refl _) hErr
    _ = _ := by ring

private theorem approximation_bound {K : ℕ} (hK : 0 < K) :
    q3 (3 + K ^ 2) ≤ q8 + 8 / (K : ℝ) := by
  let P := 3 + K ^ 2
  let c := 1 + 8 / (K : ℝ)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK0.le]
  have hAll (N : ℕ) : q3 P / c ≤ q3 N := by
    by_cases h : P ≤ N
    · apply le_csInf ⟨1, trial_one N⟩
      rintro y ⟨x, hn, rfl⟩
      apply (div_le_iff₀ hc).mpr
      have he := localization hK h x
      rw [hn, mul_one] at he
      simpa only [P, c, mul_comm (q1 _ x)] using he
    · have hPN := finiteMinimum_antitone (Nat.le_of_lt (lt_of_not_ge h))
      apply (div_le_iff₀ hc).mpr
      have hN0 : 0 ≤ q3 N := (by norm_num : (0 : ℝ) ≤ 1 / 5).trans (finiteMinimum_ge N)
      exact hPN.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc1 hN0)
  have hI : q3 P / c ≤ q8 := le_ciInf hAll
  have h₁ : q8 ≤ 1 := (infimumMinimum_le 0).trans (finiteMinimum_le_one 0)
  calc
    q3 P ≤ q8 * c := (div_le_iff₀ hc).mp hI
    _ = q8 + (8 / (K : ℝ)) * q8 := by dsimp [c]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8 / (K : ℝ))
      rw [mul_one] at h
      exact add_le_add le_rfl h

end SpectralSections

namespace SpectralSections

open Finset Filter
open scoped BigOperators Topology

private theorem formalWeight (i : ℕ) : OMA.S_mo_419572.weight i = q4 i := by
  unfold OMA.S_mo_419572.weight q4 ratio
  rw [show 2 * (2 * i) = 4 * i by omega]

private theorem squaredDistance (i j : ℕ) :
    (4 * (i : ℝ) - 4 * (j : ℝ)) ^ 2 = 16 * (Nat.dist i j : ℝ) ^ 2 := by
  by_cases hij : i ≤ j
  · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij]
    ring
  · have hji : j ≤ i := le_of_not_ge hij
    rw [Nat.dist_eq_sub_of_le_right hji, Nat.cast_sub hji]
    ring

private theorem coordinate_product (x : ℕ → ℝ) (i j : ℕ) :
    q0 x i * q0 x j =
      (Real.sqrt (q2 i * q2 j) *
        Real.sqrt (q4 i * q4 j)) * (x i * x j) := by
  have h : Real.sqrt (diagonal i) * Real.sqrt (diagonal j) =
      Real.sqrt (q2 i * q2 j) * Real.sqrt (q4 i * q4 j) := by
    rw [← Real.sqrt_mul (diagonal_pos i).le]
    simp only [diagonal]
    rw [show q2 i * q4 i * (q2 j * q4 j) =
      (q2 i * q2 j) * (q4 i * q4 j) by ring,
      Real.sqrt_mul (mul_pos (diagonalScale_pos i) (diagonalScale_pos j)).le]
  unfold q0
  rw [← h]
  ring

private theorem entry_contribution (x : ℕ → ℝ) (i j : ℕ) :
    OMA.S_mo_419572.entry i j * x i * x j =
      (if i = j then q0 x i ^ 2 else 0) - coupling i j * q0 x i * q0 x j := by
  by_cases hij : i = j
  · subst j
    have hw : 0 ≤ q4 i := (ratio_pos (2 * i)).le
    have he : Real.sqrt (q4 i * q4 i) = q4 i := by
      rw [← sq, Real.sqrt_sq hw]
    simp [OMA.S_mo_419572.entry, formalWeight, he, coupling, coordinate_sq, diagonal, q2]
    ring
  · have hd1 : (1 : ℝ) ≤ Nat.dist i j := by
      have h : (1 : ℕ) ≤ Nat.dist i j := by unfold Nat.dist; omega
      exact_mod_cast h
    have hd : 0 < 16 * (Nat.dist i j : ℝ) ^ 2 - 1 := by
      nlinarith only [hd1, sq_nonneg ((Nat.dist i j : ℝ) - 1)]
    have hS : 0 < Real.sqrt (q2 i * q2 j) :=
      Real.sqrt_pos.mpr (mul_pos (diagonalScale_pos i) (diagonalScale_pos j))
    have hk : coupling i j * q0 x i * q0 x j =
        (q2 i + q2 j) /
          (2 * Real.sqrt (q2 i * q2 j) * (16 * (Nat.dist i j : ℝ) ^ 2 - 1)) *
          ((Real.sqrt (q2 i * q2 j) *
            Real.sqrt (q4 i * q4 j)) * (x i * x j)) := by
      rw [mul_assoc, coordinate_product, coupling, if_neg hij]
    rw [if_neg hij, hk, OMA.S_mo_419572.entry, squaredDistance, formalWeight, formalWeight]
    rw [show 1 - 16 * (Nat.dist i j : ℝ) ^ 2 = -(16 * (Nat.dist i j : ℝ) ^ 2 - 1) by ring]
    field_simp [hd.ne', hS.ne']
    unfold q2
    ring

private theorem formalForm (N : ℕ) (x : ℕ → ℝ) :
    OMA.S_mo_419572.sectionForm N x = q1 (range (N + 1)) x := by
  unfold OMA.S_mo_419572.sectionForm q1
  simp_rw [entry_contribution x, sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => (h hi).elim

private theorem formalMinimum (N : ℕ) : OMA.S_mo_419572.sectionMin N = q3 N := by
  unfold OMA.S_mo_419572.sectionMin q3 trialValues normSq
  simp only [formalForm]

private theorem formalLowest : OMA.S_mo_419572.lowestValue = q8 := by
  unfold OMA.S_mo_419572.lowestValue q8
  simp only [formalMinimum]

end SpectralSections

open SpectralSections in
theorem OMA.solution : type_of% @OMA.S_mo_419572.main := by
  have hm : OMA.S_mo_419572.sectionMin = q3 := funext formalMinimum
  constructor
  · rw [hm, formalLowest]
    exact minimum_limit
  · intro K hK
    rw [formalMinimum, formalLowest]
    exact ⟨infimumMinimum_le _, approximation_bound hK⟩
