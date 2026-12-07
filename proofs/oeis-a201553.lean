import OMAStatements.S_oeis_a201553
import Mathlib

namespace A201553P

open Finset

noncomputable def c (k : ℕ) (I : Finset ℤ) (s : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => I).filter fun x => ∑ i, x i = s).card

lemma c_succ (k : ℕ) (I : Finset ℤ) (s : ℤ) : c (k + 1) I s = ∑ v ∈ I, c k I (s - v) := by
  unfold c
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin (k + 1) → ℤ => x 0) (t := I)
    fun x hx => Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hx)).1 0]
  refine sum_congr rfl fun v hv => card_nbij' Fin.tail (Fin.cons (α := fun _ => ℤ) v)
    (fun x hx => by
      simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun i => hx.1.1 _, ?_⟩; rw [Fin.sum_univ_succ] at hx; simp only [Fin.tail]; linarith)
    (fun y hy => by
      simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hy ⊢
      exact ⟨⟨Fin.cases hv fun j => hy.1 j, by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; linarith⟩, by simp⟩)
    (fun x hx => by simp only [mem_coe, mem_filter] at hx; rw [← hx.2]; exact Fin.cons_self_tail x)
    (fun y _ => Fin.tail_cons (α := fun _ => ℤ) v y)

def E (L : ℤ) (g : ℤ → ℤ) (m : ℤ) : ℤ := g m - g (m - L)
def T (L : ℕ) (g : ℤ → ℤ) (m : ℤ) : ℤ := ∑ x ∈ range L, g (m - x)
def Q (k : ℕ) (m : ℤ) : ℤ := if 0 ≤ m then ((m.toNat + k).choose k : ℤ) else 0

lemma comm_iter {α : Type*} {f g : α → α} (h : ∀ x, f (g x) = g (f x)) (k : ℕ) (x : α) : f (g^[k] x) = g^[k] (f x) := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

lemma T_D (L : ℕ) (g : ℤ → ℤ) : T L (E 1 g) = E L g := funext fun m => by
  simp only [T, E]; induction L with | zero => simp | succ L ih => rw [sum_range_succ, ih]; push_cast; rw [sub_sub]; ring

lemma Q_pascal (k : ℕ) : Q k = E 1 (Q (k + 1)) := funext fun m => by
  simp only [E, Q]; rcases lt_trichotomy m 0 with h | rfl | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  · simp
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show ((t : ℤ) + 1).toNat = t + 1 by omega, show ((t : ℤ) + 1 - 1).toNat = t by omega,
      show t + 1 + k = t + k + 1 by omega, show t + 1 + (k + 1) = t + k + 1 + 1 by omega, show t + (k + 1) = t + k + 1 by omega, Nat.choose_succ_succ]
    push_cast; ring

lemma T_iter (L k : ℕ) : (T L)^[k] (E 1 (Q 0)) = (E L)^[k] (E 1 (Q k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hTE (M : ℤ) (g : ℤ → ℤ) : T L (E M g) = E M (T L g) := funext fun m => by
      simp only [T, E, sum_sub_distrib]; congr 1; exact sum_congr rfl fun _ _ => by rw [sub_right_comm]
    have hEE (a b : ℤ) (g : ℤ → ℤ) : E a (E b g) = E b (E a g) := funext fun m => by
      simp only [E, show m - a - b = m - b - a by ring]; ring
    rw [Function.iterate_succ_apply', ih, comm_iter (hTE L), Function.iterate_succ_apply', Q_pascal k, T_D, comm_iter (hEE L L), ← Q_pascal k]

lemma c_eq (n k : ℕ) (s : ℤ) : (c k (Icc (-(n : ℤ)) n) s : ℤ) = (T (2 * n + 1))^[k] (E 1 (Q 0)) (s + k * n) := by
  induction k generalizing s with
  | zero =>
    have hc0 : c 0 (Icc (-(n : ℤ)) n) s = if s = 0 then 1 else 0 := by
      unfold c; simp only [Fintype.piFinset_of_isEmpty, eq_comm]; split_ifs with h <;> simp [h]
    rw [hc0]; simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero, E, Q, Nat.choose_zero_right, Nat.cast_one]
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [if_neg h.ne, if_neg (by omega), if_neg (by omega)]; simp
    · simp
    · rw [if_neg h.ne', if_pos (by omega), if_pos (by omega)]; simp
  | succ k ih =>
    rw [c_succ, Function.iterate_succ_apply']; push_cast
    have hI : Icc (-(n : ℤ)) n = (range (2 * n + 1)).image fun y : ℕ => (y : ℤ) - n := by
      ext v; simp only [mem_Icc, mem_image, mem_range]; exact ⟨fun h => ⟨(v + n).toNat, by omega, by omega⟩, fun ⟨_, _, e⟩ => by omega⟩
    rw [hI, sum_image fun _ _ _ _ h => by simpa using h]
    exact sum_congr rfl fun y _ => by rw [← hI, ih]; congr 1; push_cast; ring

open OMA.S_oeis_a201553 in
lemma a_poly (n : ℕ) : (120 : ℤ) * a n = (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1)
    - 6 * ((4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n))
    + 15 * ((2 * n + 3) * (2 * n + 2) * (2 * n + 1) * (2 * n) * (2 * n - 1)) := by
  have c5 (m : ℕ) : (120 : ℤ) * m.choose 5 = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) := by
    rcases Nat.lt_or_ge m 5 with h | h
    · interval_cases m <;> decide
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := Nat.descFactorial_eq_factorial_mul_choose (t + 5) 5
      simp only [Nat.descFactorial] at this
      rw [show (120 : ℤ) = (Nat.factorial 5 : ℕ) by decide, ← Nat.cast_mul, ← this]; push_cast; ring
  have qv (m : ℤ) (r : ℕ) (h : m + 5 = r) : Q 5 m = r.choose 5 := by
    unfold Q; split_ifs with h0
    · rw [show m.toNat + 5 = r by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl
  have qn (m : ℤ) (h : m < 0) : Q 5 m = 0 := by unfold Q; rw [if_neg (by omega)]
  have ha : (a n : ℤ) = ((6 * n + 5).choose 5 : ℤ) - 6 * (4 * n + 4).choose 5 + 15 * (2 * n + 3).choose 5 := by
    change (c 6 (Icc (-(n : ℤ)) n) 0 : ℤ) = _; rw [c_eq, T_iter, ← Q_pascal]
    set L : ℤ := 2 * n + 1
    have hE6 (g : ℤ → ℤ) (m : ℤ) : (E L)^[6] g m = g m - 6 * g (m - L) + 15 * g (m - 2 * L) - 20 * g (m - 3 * L)
        + 15 * g (m - 4 * L) - 6 * g (m - 5 * L) + g (m - 6 * L) := by
      have h (j x : ℤ) : x - j * L - L = x - (j + 1) * L := by ring
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, E]
      rw [show m - L = m - 1 * L by ring]; simp only [h]; norm_num; ring
    rw [show (0 : ℤ) + (6 : ℕ) * n = 6 * n by simp, show ((2 * n + 1 : ℕ) : ℤ) = L by push_cast; rfl,
      hE6, qv (6 * n) (6 * n + 5) (by push_cast; ring), qv (6 * n - L) (4 * n + 4) (by dsimp [L]; push_cast; ring),
      qv (6 * n - 2 * L) (2 * n + 3) (by dsimp [L]; push_cast; ring), qn (6 * n - 3 * L) (by dsimp [L]; omega),
      qn (6 * n - 4 * L) (by dsimp [L]; omega), qn (6 * n - 5 * L) (by dsimp [L]; omega), qn (6 * n - 6 * L) (by dsimp [L]; omega)]; ring
  rw [ha]; have h1 := c5 (6 * n + 5); have h2 := c5 (4 * n + 4); have h3 := c5 (2 * n + 3)
  push_cast at h1 h2 h3; linear_combination h1 - 6 * h2 + 15 * h3

open OMA.S_oeis_a201553 in
lemma rec (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n - 6, by omega⟩
  have h0 := a_poly t; have h1 := a_poly (t + 1); have h2 := a_poly (t + 2); have h3 := a_poly (t + 3)
  have h4 := a_poly (t + 4); have h5 := a_poly (t + 5); have h6 := a_poly (t + 6)
  push_cast at h0 h1 h2 h3 h4 h5 h6
  simp only [show t + 6 - 1 = t + 5 by omega, show t + 6 - 2 = t + 4 by omega, show t + 6 - 3 = t + 3 by omega,
    show t + 6 - 4 = t + 2 by omega, show t + 6 - 5 = t + 1 by omega, Nat.add_sub_cancel]
  have : (120 : ℤ) * a (t + 6) = 120 * (6 * a (t + 5) - 15 * a (t + 4) + 20 * a (t + 3) - 15 * a (t + 2) + 6 * a (t + 1) - a t) := by
    linear_combination h6 - 6 * h5 + 15 * h4 - 20 * h3 + 15 * h2 - 6 * h1 + h0
  linarith

open OMA.S_oeis_a201553 PowerSeries in
lemma gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 6 =
    X * (141 + 905 * X + 940 * X ^ 2 + 120 * X ^ 3 + 7 * X ^ 4 - X ^ 5) := by
  have hc (p : PowerSeries ℤ) (z : ℤ) (k n : ℕ) : coeff n (p * (C z * X ^ k)) = if k ≤ n then z * coeff (n - k) p else 0 := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp
  have hd (z : ℤ) (k n : ℕ) : coeff n (C z * X ^ k) = if n = k then z else 0 := by
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
  have h1 : a 1 = 141 := by have := a_poly 1; ring_nf at this; omega
  have h2 : a 2 = 1751 := by have := a_poly 2; ring_nf at this; omega
  have h3 : a 3 = 9331 := by have := a_poly 3; ring_nf at this; omega
  have h4 : a 4 = 32661 := by have := a_poly 4; ring_nf at this; omega
  have h5 : a 5 = 88913 := by have := a_poly 5; ring_nf at this; omega
  have h6 : a 6 = 204763 := by have := a_poly 6; ring_nf at this; omega
  rw [show (1 - X : PowerSeries ℤ) ^ 6 = C 1 * X ^ 0 + C (-6) * X ^ 1 + C 15 * X ^ 2 + C (-20) * X ^ 3 + C 15 * X ^ 4 + C (-6) * X ^ 5 + C 1 * X ^ 6 by simp; ring,
    show (X * (141 + 905 * X + 940 * X ^ 2 + 120 * X ^ 3 + 7 * X ^ 4 - X ^ 5) : PowerSeries ℤ) =
      C 141 * X ^ 1 + C 905 * X ^ 2 + C 940 * X ^ 3 + C 120 * X ^ 4 + C 7 * X ^ 5 + C (-1) * X ^ 6 by simp; ring]
  ext n; simp only [mul_add, map_add, hc, hd, coeff_mk]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6]
  · have hr := rec n (by omega); simp only [Nat.sub_zero]
    simp (disch := omega) only [if_pos, if_neg]; linarith

end A201553P

theorem OMA.solution : type_of% @OMA.S_oeis_a201553.main := ⟨A201553P.gf, A201553P.rec⟩
