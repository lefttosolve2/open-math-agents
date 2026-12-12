import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H2.R1
-- Credit: @neurofoo
-- Source: https://oeis.org/A115257
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305

open Polynomial OeisA115257

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R1

/-!
# A quantitative annulus for the scaled reciprocal polynomial

Write b_k = binom(2k,k)^2 / 16^k and S_n(z) = ∑ b_k z^(n-k).
If S_n(z) = 0 and ‖z‖ ≤ 1−δ, then n δ² ≤ 56. This holds for
complex roots, even when a factor has no real roots.

Set U_k = b_k − (1−z) S_k(z). Its recurrence gives ‖U_k‖ ≤ 2
and also (k+1)² δ² ‖U_k‖ ≤ 14. To see the second estimate,
use the first for (k+1)δ ≤ 5/2. Above that threshold the decrease
from multiplication by z absorbs the change in the weight and the
coefficient difference. At a root, U_n = b_n ≥ 1/(4n+1).

H1 asks for one root separated from the outer circle in terms of the
factor degree. The intended argument uses the product of the roots of
the monic integral reciprocal factor. Its constant coefficient has
absolute value strictly below 16^d, hence at most 16^d−1.
H2 restricts n to a finite interval for each d.
-/

lemma coefficient_rec (b : ℕ → ℝ)
    (hb : ∀ i, b i = (Nat.centralBinom i : ℝ)^2 / 16^i) (k : ℕ) :
    4 * ((k:ℝ)+1)^2 * b (k+1) = (2*(k:ℝ)+1)^2 * b k := by
  have h : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
      2 * (2 * (k:ℝ)+1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hs : (((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ))^2 =
      (2 * (2 * (k:ℝ)+1) * (Nat.centralBinom k : ℝ))^2 := congrArg (fun y : ℝ => y^2) h
  rw [hb (k+1), hb k, pow_succ (16:ℝ) k]
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (4 * (16:ℝ)^k) * hs

set_option maxHeartbeats 500000 in
lemma coefficient_bounds (b : ℕ → ℝ)
    (hb : ∀ i, b i = (Nat.centralBinom i : ℝ)^2 / 16^i) (k : ℕ) :
    1 ≤ (4*(k:ℝ)+1) * b k ∧ ((k:ℝ)+1) * b k ≤ 1 := by
  induction k with
  | zero => norm_num [hb, Nat.centralBinom]
  | succ k ih =>
    have hp : 0 ≤ b k := by rw [hb]; positivity
    have hrec := coefficient_rec b hb k
    have hpos : 0 < 4 * ((k:ℝ)+1)^2 := by positivity
    rw [Nat.cast_succ]
    constructor
    · apply le_of_mul_le_mul_left _ hpos
      have h₁ := mul_le_mul_of_nonneg_left ih.1 hpos.le
      have h₂ := congrArg (fun y : ℝ => (4*((k:ℝ)+1)+1) * y) hrec
      linarith only [h₁, h₂, hp]
    · apply le_of_mul_le_mul_left _ hpos
      have h₁ := mul_le_mul_of_nonneg_left ih.2 hpos.le
      have h₂ := congrArg (fun y : ℝ => ((k:ℝ)+1+1) * y) hrec
      have h₃ := mul_nonneg (show 0 ≤ 3*(k:ℝ)+2 by positivity) hp
      linarith only [h₁, h₂, h₃]

lemma coefficient_drop (k : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i, b i = (Nat.centralBinom i : ℝ)^2 / 16^i) :
    0 ≤ b k - b (k+1) ∧ ((k:ℝ)+1)^2 * (b k - b (k+1)) ≤ 1 := by
  have hp : 0 ≤ b k := by rw [hb]; positivity
  have hrec := coefficient_rec b hb k
  have he : 4 * ((k:ℝ)+1)^2 * (b k - b (k+1)) = (4*(k:ℝ)+3) * b k := by
    linarith only [hrec]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 4 * ((k:ℝ)+1)^2 by positivity)
    rw [mul_zero, he]
    exact mul_nonneg (by positivity) hp
  · linarith only [he, hp, (coefficient_bounds b hb k).2]

set_option maxHeartbeats 500000 in
/-- The weight grows slowly enough for the contraction to dominate. -/
lemma weight_step {u v r δ c x : ℝ} (hv : v ≤ 2)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hgap : r + δ ≤ 1) (hx : 0 < x)
    (hc : x^2 * c ≤ 1) (hrec : v ≤ r * (u+c))
    (hprev : x^2 * δ^2 * u ≤ 14) :
    (x+1)^2 * δ^2 * v ≤ 14 := by
  by_cases h : (x+1)*δ ≤ 5/2
  · have hs : ((x+1)*δ)^2 ≤ (5/2 : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ (x+1)^2 * δ^2 by positivity)
    linarith only [hs, hh]
  have hδ : δ^2 ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith only [hr, hgap]) hd]
  have hrδ : r * (14 + δ^2) ≤ 14 - 13*δ := by
    have hh := mul_le_mul_of_nonneg_right (show r ≤ 1 by linarith only [hd, hgap])
      (sq_nonneg δ)
    linarith only [hgap, hh, hδ]
  have hsize : (x+1)^2 * (14 - 13*δ) ≤ x^2 * 14 := by
    have hh := mul_le_mul_of_nonneg_right (show 5/2 ≤ (x+1)*δ by linarith only [h]) (show 0 ≤ x+1 by positivity)
    linarith only [hh, hx]
  have hcomb : x^2 * δ^2 * (u+c) ≤ 14 + δ^2 := by
    linarith only [hprev, mul_le_mul_of_nonneg_left hc (sq_nonneg δ)]
  apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
  calc
    _ ≤ x^2 * ((x+1)^2 * δ^2 * (r * (u+c))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrec (by positivity)) (by positivity)
    _ = (x+1)^2 * (r * (x^2 * δ^2 * (u+c))) := by ring
    _ ≤ (x+1)^2 * (14 - 13*δ) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hcomb hr).trans hrδ) (sq_nonneg _)
    _ ≤ _ := hsize

lemma error_bounds (E b : ℕ → ℝ)
    (hb : ∀ i, b i = (Nat.centralBinom i : ℝ)^2 / 16^i)
    {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ δ) (hgap : r + δ ≤ 1)
    (h0 : E 0 ≤ 1)
    (hrec : ∀ k, E (k+1) ≤ r * (E k + (b k - b (k+1)))) (n : ℕ) :
    E n + b n ≤ 2 ∧ ((n:ℝ)+1)^2 * δ^2 * E n ≤ 14 := by
  have hr1 : r ≤ 1 := by linarith only [hd, hgap]
  induction n with
  | zero =>
    have hb0 : b 0 = 1 := by norm_num [hb, Nat.centralBinom]
    have hd1 : δ^2 ≤ (1:ℝ)^2 :=
      pow_le_pow_left₀ hd (by linarith only [hr, hgap]) 2
    have he := mul_le_mul_of_nonneg_left h0 (sq_nonneg δ)
    constructor
    · linarith only [hb0, h0]
    · push_cast
      linarith only [hd1, he]
  | succ k ih =>
    have hp : 0 ≤ b (k+1) := by rw [hb]; positivity
    have ha : E (k+1) + b (k+1) ≤ 2 := by
      have h₁ : E k + (b k - b (k+1)) ≤ 2 - b (k+1) := by linarith only [ih.1]
      have h₂ : b (k+1) ≤ 1 := by
        linarith only [(coefficient_bounds b hb (k+1)).2,
          mul_nonneg (show 0 ≤ ((k+1 : ℕ):ℝ) by positivity) hp]
      have h₃ := mul_le_mul_of_nonneg_left h₁ hr
      have h₄ := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ 2 - b (k+1) by linarith only [h₂])
      linarith only [hrec k, h₃, h₄]
    refine ⟨ha, ?_⟩
    rw [Nat.cast_succ]
    exact weight_step (by linarith only [ha, hp]) hr hd hgap (by positivity)
      (coefficient_drop k b hb).2 (hrec k) ih.2

lemma sum_step (z : ℂ) (b : ℕ → ℝ) (j : ℕ) :
    (∑ k ∈ Finset.range (j+1+1), (b k : ℂ) * z^(j+1-k)) =
      (∑ k ∈ Finset.range (j+1), (b k : ℂ) * z^(j-k)) * z + (b (j+1) : ℂ) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Finset.mem_range.mp hi
  rw [show j+1-i = j-i+1 by omega, pow_succ, mul_assoc]

set_option maxHeartbeats 600000 in
lemma index_gap (n : ℕ) (z : ℂ) (δ : ℝ) (hd : 0 ≤ δ) (hz : ‖z‖ + δ ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ i, b i = (Nat.centralBinom i : ℝ)^2 / 16^i)
    (he : (∑ k ∈ Finset.range (n+1), (b k : ℂ) * z^(n-k)) = 0) :
    (n:ℝ) * δ^2 ≤ 56 := by
  let S (j : ℕ) := ∑ k ∈ Finset.range (j+1), (b k : ℂ) * z^(j-k)
  let U (j : ℕ) := (b j : ℂ) - (1-z) * S j
  have hS (j : ℕ) : S (j+1) = S j * z + (b (j+1) : ℂ) := sum_step z b j
  have hU (j : ℕ) : U (j+1) = z * (U j - (↑(b j - b (j+1)) : ℂ)) := by
    dsimp only [U]
    rw [hS j, Complex.ofReal_sub]
    ring
  have h0 : ‖U 0‖ ≤ 1 := by
    have hb0 : b 0 = 1 := by norm_num [hb, Nat.centralBinom]
    have hu : U 0 = z := by simp [U, S, hb0] <;> ring
    rw [hu]
    linarith only [hz, hd]
  have hrec (j : ℕ) : ‖U (j+1)‖ ≤ ‖z‖ * (‖U j‖ + (b j - b (j+1))) := by
    rw [hU j, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    have hh := norm_sub_le (U j) (↑(b j - b (j+1)) : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coefficient_drop j b hb).1] at hh
  have h : ((n:ℝ)+1)^2 * δ^2 * ‖U n‖ ≤ 14 :=
    (error_bounds (fun j => ‖U j‖) b hb (norm_nonneg z) hd hz h0 hrec n).2
  have hp : 0 ≤ b n := by rw [hb]; positivity
  have hu : ‖U n‖ = b n := by
    have hs : S n = 0 := he
    dsimp only [U]
    rw [hs, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  rw [hu] at h
  have hlow : (n:ℝ) ≤ 4 * ((n:ℝ)+1)^2 * b n := by
    have h₁ := mul_le_mul_of_nonneg_left (coefficient_bounds b hb n).1
      (show 0 ≤ (n:ℝ) by positivity)
    have h₂ := mul_nonneg (show 0 ≤ 7*(n:ℝ)+4 by positivity) hp
    linarith only [h₁, h₂]
  linarith only [h, mul_le_mul_of_nonneg_right hlow (sq_nonneg δ)]

/-- Choose a common ratio strictly below one on the finite interval. -/
lemma finite_ratio (b : ℕ → ℝ) (hp : ∀ i, 0 < b i) (hs : ∀ i, b (i+1) < b i) (n : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k < n, b (k+1) ≤ r * b k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by norm_num, fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨r, hr, hr', h⟩ := ih
    let s := b (n+1) / b n
    have hlt : s < 1 := (div_lt_iff₀ (hp n)).mpr (by simpa using hs n)
    refine ⟨max r s, hr.trans (le_max_left _ _), max_lt_iff.mpr ⟨hr', hlt⟩, ?_⟩
    intro k hk
    by_cases he : k = n
    · subst k
      exact (div_le_iff₀ (hp n)).mp (le_max_right r s)
    · exact (h k (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp k).le)

set_option maxHeartbeats 600000 in
/-- The scaled reciprocal has all its roots strictly inside the unit disc. -/
lemma strict_circle (n : ℕ) (z : ℂ) (b : ℕ → ℝ)
    (hb : ∀ i, b i = (Nat.centralBinom i : ℝ)^2 / 16^i)
    (he : (∑ k ∈ Finset.range (n+1), (b k : ℂ) * z^(n-k)) = 0) :
    ‖z‖ < 1 := by
  by_contra! hz
  have hp (k : ℕ) : 0 < b k := by
    have h := (coefficient_bounds b hb k).1
    by_contra! hle
    have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(k:ℝ)+1 by positivity) hle
    linarith only [h, hm]
  have hs (k : ℕ) : b (k+1) < b k := by
    by_contra! hbad
    have hmul := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 4*((k:ℝ)+1)^2 by positivity)
    have ht := mul_pos (show 0 < 4*(k:ℝ)+3 by positivity) (hp k)
    linarith only [ht, hmul, coefficient_rec b hb k]
  obtain ⟨r, hr, hr', hratio⟩ := finite_ratio b hp hs n
  let S (j : ℕ) := ∑ k ∈ Finset.range (j+1), (b k : ℂ) * z^(j-k)
  let A (j : ℕ) := z^(j+1) - (z - (r:ℂ)) * S j - (↑(r * b j) : ℂ)
  have hA (j : ℕ) : A (j+1) = z * (A j + (↑(r * b j - b (j+1)) : ℂ)) := by
    have hS : S (j+1) = S j * z + (b (j+1) : ℂ) := sum_step z b j
    dsimp only [A]
    rw [hS, pow_succ z (j+1)]
    push_cast
    ring
  have hbnd (j : ℕ) (hj : j ≤ n) : ‖A j‖ + r * b j ≤ r * ‖z‖^j := by
    induction j with
    | zero =>
      have hb0 : b 0 = 1 := by norm_num [hb, Nat.centralBinom]
      have hzero : A 0 = 0 := by simp [A, S, hb0] <;> ring
      simp [hzero, hb0]
    | succ k ih =>
      have hsub := sub_nonneg.mpr (hratio k (by omega))
      have ha : ‖A (k+1)‖ ≤ ‖z‖ * (‖A k‖ + (r * b k - b (k+1))) := by
        rw [hA, norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
        have hh := norm_add_le (A k) (↑(r * b k - b (k+1)) : ℂ)
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub] at hh
      have h₁ := mul_le_mul_of_nonneg_left (ih (by omega)) (norm_nonneg z)
      have h₂ := mul_le_mul_of_nonneg_right (hr'.le.trans hz) (hp (k+1)).le
      rw [pow_succ ‖z‖ k]
      linarith only [ha, h₁, h₂]
  have heq : z^(n+1) = A n + (↑(r * b n) : ℂ) := by
    have hSn : S n = 0 := he
    simp [A, hSn]
  have hn : ‖z‖^(n+1) ≤ r * ‖z‖^n := by
    rw [← norm_pow, heq]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (hp n).le)]
    exact hbnd n le_rfl
  rw [pow_succ' ‖z‖ n] at hn
  exact (not_lt_of_ge hn)
    (mul_lt_mul_of_pos_right (hr'.trans_le hz) (pow_pos (by linarith only [hz]) n))

/-- If every factor lies in a thin open annulus then the product does too. -/
lemma annulus_product (s : Multiset ℂ) (δ : ℝ) (hd : 0 ≤ δ)
    (hs : ∀ w ∈ s, ‖w‖ < 16 ∧ 16 * (1-δ) < ‖w‖) :
    ‖s.prod‖ ≤ (16:ℝ)^s.card ∧
    (1 - (s.card:ℝ)*δ) * 16^s.card ≤ ‖s.prod‖ ∧
    (1 ≤ s.card → ‖s.prod‖ < (16:ℝ)^s.card ∧
      (1 - (s.card:ℝ)*δ) * 16^s.card < ‖s.prod‖) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := ih (fun w hw => hs w (Multiset.mem_cons.mpr (Or.inr hw)))
    have hupper : ‖a‖ * ‖s.prod‖ < 16 * (16:ℝ)^s.card :=
      (mul_le_mul_of_nonneg_left ht.1 (norm_nonneg a)).trans_lt
        (mul_lt_mul_of_pos_right ha.1 (by positivity))
    have hlower : (1 - ((s.card:ℝ)+1)*δ) * (16 * 16^s.card) < ‖a‖ * ‖s.prod‖ := by
      have h₁ := mul_lt_mul_of_pos_right ha.2 (show 0 < (16:ℝ)^s.card by positivity)
      have h₂ := mul_le_mul_of_nonneg_right ha.1.le
        (show 0 ≤ (s.card:ℝ)*δ*16^s.card by positivity)
      have h₃ := mul_le_mul_of_nonneg_left ht.2.1 (norm_nonneg a)
      linarith only [h₁, h₂, h₃]
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.cast_succ, pow_succ']
    exact ⟨hupper.le, hlower.le, fun _ => ⟨hupper, hlower⟩⟩

lemma integral_gap (s : Multiset ℂ) (hs : 1 ≤ s.card)
    (hm : ∃ m : ℕ, ‖s.prod‖ = (m:ℝ)) (hr : ∀ w ∈ s, ‖w / 16‖ < 1) :
    ∃ w ∈ s, ‖w / 16‖ + 1 / ((s.card:ℝ)*16^s.card) ≤ 1 := by
  let δ : ℝ := 1 / ((s.card:ℝ)*16^s.card)
  have hp : 0 < (s.card:ℝ)*16^s.card := by
    have hcard : 0 < s.card := hs
    positivity
  have he : δ * ((s.card:ℝ)*16^s.card) = 1 := by
    exact div_mul_cancel₀ _ hp.ne'
  by_contra! h
  have hann (w : ℂ) (hw : w ∈ s) : ‖w‖ < 16 ∧ 16 * (1-δ) < ‖w‖ := by
    have hu := hr w hw
    have hl : 1 < ‖w / 16‖ + δ := h w hw
    have h16 : ‖(16:ℂ)‖ = 16 := by
      rw [show (16:ℂ) = (↑(16:ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [norm_div, h16] at hu hl
    constructor <;> linarith only [hu, hl]
  obtain ⟨hu, hl⟩ := (annulus_product s δ (by dsimp [δ]; positivity) hann).2.2 hs
  obtain ⟨m, hm⟩ := hm
  rw [hm] at hu hl
  have hlt : m < 16^s.card := by exact_mod_cast hu
  have hle : (m:ℝ)+1 ≤ 16^s.card := by
    exact_mod_cast (show m+1 ≤ 16^s.card from hlt)
  linarith only [he, hl, hle]

lemma finite_index (n : ℕ) (s : Multiset ℂ) (hs : 1 ≤ s.card)
    (hm : ∃ m : ℕ, ‖s.prod‖ = (m:ℝ))
    (hr : ∀ w ∈ s, (∑ k ∈ Finset.range (n+1),
        (↑((Nat.centralBinom k : ℝ)^2 / 16^k) : ℂ) * (w / 16)^(n-k)) = 0) :
    n ≤ 56 * (s.card * 16^s.card)^2 := by
  let b (k : ℕ) := (Nat.centralBinom k : ℝ)^2 / 16^k
  have hh (w : ℂ) (hw : w ∈ s) : ‖w / 16‖ < 1 :=
    strict_circle n (w / 16) b (fun _ => rfl) (hr w hw)
  obtain ⟨w, hw, hgap⟩ := integral_gap s hs hm hh
  have hp : 0 < s.card := hs
  have ha := index_gap n (w / 16) (1 / ((s.card:ℝ)*16^s.card)) (by positivity) hgap b (fun _ => rfl) (hr w hw)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at ha
  have hfinal := (div_le_iff₀ (by positivity : 0 < ((s.card:ℝ)*16^s.card)^2)).mp ha
  exact_mod_cast hfinal

/-- Algebraic task only. Take all the roots of the monic integral
reciprocal factor with multiplicities. Their product has integral norm. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ g : ℚ[X], g.Monic → g ∣ polyP n →
    ∃ s : Multiset ℂ, s.card = g.natDegree ∧ (∃ m : ℕ, ‖s.prod‖ = (m:ℝ)) ∧
      ∀ w ∈ s, (∑ k ∈ Finset.range (n+1),
        (↑((Nat.centralBinom k : ℝ)^2 / 16^k) : ℂ) * (w / 16)^(n-k)) = 0

/-- For each fixed even degree, check the remaining finite set of indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 4 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Even g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n ≤ 56 * (g.natDegree * 16^g.natDegree)^2 → ¬ g ∣ polyP n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 n hn hpow g hg hd hsize he hgap hdiv
  obtain ⟨s, hc, hm, hr⟩ := h1 n g hg hdiv
  have hbound := finite_index n s (by omega) hm hr
  rw [hc] at hbound
  exact h2 n hn hpow g hg hd hsize he hgap hbound hdiv

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R1
