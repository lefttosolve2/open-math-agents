import OMAStatements.S_oeis_a216938
import Mathlib

/-!
Proof of the generating function and recurrence stated for OEIS A216938.
Fixing the centre value x3 = t splits a valid array into a lower triple (x0, x1, x2) in [0, t]
with x0 <= x1, x2 and an upper triple (x4, x5, x6) in [t, n] with x4, x5 <= x6; all other
conditions follow. Each triple is counted by 1^2 + ... + (m + 1)^2 with m = t or n - t, so
a(n) is a convolution of these sums, a polynomial of degree 7 in n; its eighth differences vanish,
which gives the recurrence and the generating function.
-/

namespace OMA.P_oeis_a216938
open OMA.S_oeis_a216938 Finset

/-- Lower triples `(x0, x1, x2)` below the centre value `t`. -/
def Low (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (t + 1)) ×ˢ (range (t + 1)) ×ˢ (range (t + 1))).filter
    (fun p => p.1 ≤ p.2.1 ∧ p.1 ≤ p.2.2)

/-- Upper triples `(x4, x5, x6)` between the centre value `t` and `n`. -/
def Up (t n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc t n) ×ˢ (Icc t n) ×ˢ (Icc t n)).filter (fun p => p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2)

theorem card_low (t : ℕ) : (Low t).card = ∑ s ∈ range (t + 1), (t + 1 - s) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ × ℕ => p.1) (t := range (t + 1))]
  · refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp hs
    rw [sq, ← Nat.card_Icc, ← card_product]
    symm
    apply card_nbij' (fun q => (s, q)) (fun p => p.2)
    · intro q hq
      simp [Low, Prod.le_def] at hq ⊢
      omega
    · intro p hp
      simp [Low, Prod.le_def] at hp ⊢
      omega
    · intro q _; rfl
    · intro p hp
      simp [Low] at hp
      ext <;> simp [hp.2]
  · intro p hp
    simp [Low, Prod.le_def] at hp ⊢
    omega

theorem card_up (t n : ℕ) : (Up t n).card = ∑ u ∈ Icc t n, (u + 1 - t) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ × ℕ => p.2.2) (t := Icc t n)]
  · refine sum_congr rfl fun u hu => ?_
    have hu' := mem_Icc.mp hu
    rw [sq, ← Nat.card_Icc, ← card_product]
    symm
    apply card_nbij' (fun q => (q.1, q.2, u)) (fun p => (p.1, p.2.1))
    · intro q hq
      simp [Up, Prod.le_def] at hq ⊢
      omega
    · intro p hp
      simp [Up, Prod.le_def] at hp ⊢
      omega
    · intro q _; rfl
    · intro p hp
      simp [Up] at hp
      ext <;> simp [hp.2]
  · intro p hp
    simp [Up, Prod.le_def] at hp ⊢
    omega

theorem fiber (n t : ℕ) (ht : t ≤ n) :
    ((univ.filter fun x : Fin 7 → Fin (n + 1) => good (fun i => (x i : ℕ))).filter
      (fun x => (x 3 : ℕ) = t)).card = (Low t ×ˢ Up t n).card := by
  apply card_bij (fun x _ => (((x 0 : ℕ), (x 1 : ℕ), (x 2 : ℕ)), ((x 4 : ℕ), (x 5 : ℕ), (x 6 : ℕ))))
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨hg, h3⟩ := hx
    simp only [good] at hg
    simp only [Low, Up, mem_product, mem_filter, mem_range, mem_Icc]
    have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt; have := (x 4).isLt
    have := (x 5).isLt; have := (x 6).isLt
    omega
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    funext i
    apply Fin.ext
    fin_cases i
    · exact hxy.1.1
    · exact hxy.1.2.1
    · exact hxy.1.2.2
    · exact hx.2.trans hy.2.symm
    · exact hxy.2.1
    · exact hxy.2.2.1
    · exact hxy.2.2.2
  · rintro ⟨⟨a0, a1, a2⟩, ⟨a4, a5, a6⟩⟩ hp
    simp only [Low, Up, mem_product, mem_filter, mem_range, mem_Icc] at hp
    refine ⟨![⟨a0, by omega⟩, ⟨a1, by omega⟩, ⟨a2, by omega⟩, ⟨t, by omega⟩, ⟨a4, by omega⟩,
      ⟨a5, by omega⟩, ⟨a6, by omega⟩], ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, good]
      simp
      omega
    · rfl

theorem a_sum (n : ℕ) : a n = ∑ t ∈ range (n + 1), (Low t).card * (Up t n).card := by
  unfold a
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin 7 → Fin (n + 1) => (x 3 : ℕ))
    (t := range (n + 1))]
  · refine sum_congr rfl fun t ht => ?_
    rw [fiber n t (by have := mem_range.mp ht; omega), card_product]
  · intro x _
    exact mem_range.mpr (x 3).isLt

/-- `Lq x = (x + 1)(x + 2)(2x + 3)/6 = 1^2 + ... + (x + 1)^2`. -/
def Lq (x : ℚ) : ℚ := (x + 1) * (x + 2) * (2 * x + 3) / 6

theorem sq_sum (t : ℕ) : ((∑ s ∈ range (t + 1), (s + 1) ^ 2 : ℕ) : ℚ) = Lq t := by
  induction t with
  | zero => simp [Lq]; norm_num
  | succ t ih =>
    rw [sum_range_succ, Nat.cast_add, ih]
    unfold Lq; push_cast; ring

theorem low_q (t : ℕ) : ((Low t).card : ℚ) = Lq t := by
  rw [card_low, ← sq_sum]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun s hs => ?_
  have := mem_range.mp hs
  congr 1; omega

theorem up_q (t n : ℕ) (ht : t ≤ n) : ((Up t n).card : ℚ) = Lq ((n : ℚ) - t) := by
  rw [card_up]
  have e : ∑ u ∈ Icc t n, (u + 1 - t) ^ 2 = ∑ s ∈ range (n - t + 1), (s + 1) ^ 2 := by
    rw [show Icc t n = Ico t (n + 1) from rfl, sum_Ico_eq_sum_range,
      show n + 1 - t = n - t + 1 by omega]
    refine sum_congr rfl fun s _ => ?_
    congr 1; omega
  rw [e, sq_sum]
  push_cast [ht]
  rfl

/-- The closed form of `∑_{t < k} Lq t * Lq (m - t)`. -/
def R (k m : ℚ) : ℚ := (289/420 : ℚ) * k ^ 1 + (167/180 : ℚ) * k ^ 1 * m ^ 1 + (2/5 : ℚ) * k ^ 1 * m ^ 2 + (1/18 : ℚ) * k ^ 1 * m ^ 3 + (61/72 : ℚ) * k ^ 2 + (37/24 : ℚ) * k ^ 2 * m ^ 1 + (5/6 : ℚ) * k ^ 2 * m ^ 2 + (5/36 : ℚ) * k ^ 2 * m ^ 3 + (-5/18 : ℚ) * k ^ 3 + (2/9 : ℚ) * k ^ 3 * m ^ 1 + (5/12 : ℚ) * k ^ 3 * m ^ 2 + (1/9 : ℚ) * k ^ 3 * m ^ 3 + (-29/72 : ℚ) * k ^ 4 + (-37/72 : ℚ) * k ^ 4 * m ^ 1 + (-1/12 : ℚ) * k ^ 4 * m ^ 2 + (1/36 : ℚ) * k ^ 4 * m ^ 3 + (19/180 : ℚ) * k ^ 5 + (-1/15 : ℚ) * k ^ 5 * m ^ 1 + (-1/15 : ℚ) * k ^ 5 * m ^ 2 + (1/18 : ℚ) * k ^ 6 + (1/18 : ℚ) * k ^ 6 * m ^ 1 + (-1/63 : ℚ) * k ^ 7

theorem R_sum (m : ℚ) (k : ℕ) : ∑ t ∈ range k, Lq t * Lq (m - t) = R k m := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [sum_range_succ, ih]
    unfold R Lq; push_cast; ring

theorem a_q (n : ℕ) : (a n : ℚ) = R ((n : ℚ) + 1) n := by
  rw [a_sum]
  push_cast
  rw [show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; ring, ← R_sum]
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.mp ht
  rw [low_q, up_q t n (by omega)]

theorem rec8 (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5)
        - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  have h : (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
      56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
      show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
      show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega, a_q]
    unfold R; push_cast; ring
  exact_mod_cast h

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
      X * (5 - 6 * X + 4 * X ^ 2 - X ^ 3) * (2 - 3 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4) := by
  set f := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) with hf
  have hl : f * (1 - X) ^ 8 = f - C 8 * (X ^ 1 * f) + C 28 * (X ^ 2 * f) - C 56 * (X ^ 3 * f)
      + C 70 * (X ^ 4 * f) - C 56 * (X ^ 5 * f) + C 28 * (X ^ 6 * f) - C 8 * (X ^ 7 * f)
      + X ^ 8 * f := by
    simp only [map_ofNat]; ring
  have hr : (X * (5 - 6 * X + 4 * X ^ 2 - X ^ 3) * (2 - 3 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4) :
      PowerSeries ℤ) = C 10 * X ^ 1 - C 27 * X ^ 2 + C 56 * X ^ 3 - C 70 * X ^ 4 + C 56 * X ^ 5
      - C 28 * X ^ 6 + C 8 * X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hl, hr]
  ext k
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, hf, coeff_mk]
  have v : ∀ j, j < 9 → (a j : ℤ) = [1, 10, 53, 200, 606, 1572, 3630, 7656, 15015].getD j 0 := by
    intro j hj
    have h := a_q j
    interval_cases j <;> (unfold R at h; norm_num at h ⊢; exact_mod_cast h)
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k <;> simp [v]
  · have := rec8 k (by omega)
    simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 4 ≤ k by omega, show 5 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega,
      show 8 ≤ k by omega, if_true, show ¬ k = 0 by omega, show ¬ k - 1 = 0 by omega,
      show ¬ k - 2 = 0 by omega, show ¬ k - 3 = 0 by omega, show ¬ k - 4 = 0 by omega,
      show ¬ k - 5 = 0 by omega, show ¬ k - 6 = 0 by omega, show ¬ k - 7 = 0 by omega,
      show ¬ k - 8 = 0 by omega, show ¬ k = 1 by omega, show ¬ k = 2 by omega,
      show ¬ k = 3 by omega, show ¬ k = 4 by omega, show ¬ k = 5 by omega,
      show ¬ k = 6 by omega, show ¬ k = 7 by omega, show ¬ k = 8 by omega, if_false]
    rw [this]; ring

end OMA.P_oeis_a216938

theorem OMA.solution : type_of% @OMA.S_oeis_a216938.main :=
  ⟨OMA.P_oeis_a216938.gf, OMA.P_oeis_a216938.rec8⟩
