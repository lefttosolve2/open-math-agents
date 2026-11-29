import OMAStatements.S_oeis_a241965
import Mathlib

namespace OMA.P_oeis_a241965

private lemma sum_pow_1 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_2 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 2) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_3 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 3) =
      (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_4 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 4) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) *
        (3 * (m : ℚ) ^ 2 - 3 * (m : ℚ) - 1) / 30 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_poly4 (m : ℕ) (c0 c1 c2 c3 c4 : ℚ) :
    (∑ k ∈ Finset.range m,
      (c0 + c1 * (k : ℚ) + c2 * (k : ℚ) ^ 2 + c3 * (k : ℚ) ^ 3 + c4 * (k : ℚ) ^ 4)) =
      c0 * (m : ℚ) +
      c1 * ((m : ℚ) * ((m : ℚ) - 1) / 2) +
      c2 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6) +
      c3 * ((m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4) +
      c4 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) *
        (3 * (m : ℚ) ^ 2 - 3 * (m : ℚ) - 1) / 30) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_pow_1, sum_pow_2, sum_pow_3, sum_pow_4]
  ring

private lemma sum_range_split {α : Type*} [AddCommMonoid α] {m a b : ℕ}
    (h : m = a + b) (f : ℕ → α) :
    (∑ i ∈ Finset.range m, f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ r ∈ Finset.range b, f (a + r) := by
  rw [h, Finset.sum_range_add]

private def R3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)

private def f2 (n t : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 + p.2 = t).card

private lemma f2_eq (n t : ℕ) :
    f2 n t = if t ≤ n then t + 1 else if t ≤ 2 * n then 2 * n + 1 - t else 0 := by
  unfold f2
  have hbij :
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 + p.2 = t).card =
      (Finset.Icc (t - n) (min t n)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      omega
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter] at hp1 hp2
      ext
      · exact heq
      · omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨(a, t - a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  rw [hbij, Nat.card_Icc]
  split_ifs <;> omega

private def f3 (n S : ℕ) : ℕ :=
  ((R3 n).filter fun q => q.1 + q.2.1 + q.2.2 = S).card

private lemma f3_eq_sum (n S : ℕ) :
    f3 n S = ∑ u ∈ Finset.range (S + 1), if S - u ≤ n then f2 n u else 0 := by
  unfold f3
  have hmap : ∀ q ∈ (R3 n).filter (fun q => q.1 + q.2.1 + q.2.2 = S),
      q.1 + q.2.1 ∈ Finset.range (S + 1) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_range] at hu
  split_ifs with hle
  · unfold f2
    refine Finset.card_bij (fun q _ => (q.1, q.2.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, R3, Finset.mem_product, Finset.mem_range] at hq ⊢
      omega
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_filter, Prod.mk.injEq] at hq1 hq2 heq
      exact Prod.ext heq.1 (Prod.ext heq.2 (by omega))
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(a, b, S - u), ?_, rfl⟩
      simp only [Finset.mem_filter, R3, Finset.mem_product, Finset.mem_range]
      omega
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq => ?_)
    simp only [Finset.mem_filter, R3, Finset.mem_product, Finset.mem_range] at hq ⊢
    intro huq
    omega

private lemma f3_piece1 {n S : ℕ} (hS : S ≤ n) :
    (f3 n S : ℚ) = ((S : ℚ) + 1) * ((S : ℚ) + 2) / 2 := by
  rw [f3_eq_sum]
  push_cast
  have hterm : ∀ u ∈ Finset.range (S + 1),
      (if S - u ≤ n then (f2 n u : ℚ) else 0) =
        (1 : ℚ) + (1 : ℚ) * (u : ℚ) + 0 * (u : ℚ) ^ 2 + 0 * (u : ℚ) ^ 3 + 0 * (u : ℚ) ^ 4 := by
    intro u hu
    simp only [Finset.mem_range] at hu
    rw [if_pos (by omega), f2_eq, if_pos (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, sum_poly4]
  push_cast
  ring

private lemma f3_piece2 {n t : ℕ} (ht : t ≤ n) :
    (f3 n (n + t) : ℚ) =
      (((n : ℚ) + (t : ℚ) + 1) * ((n : ℚ) + (t : ℚ) + 2) - 3 * (t : ℚ) * ((t : ℚ) + 1)) / 2 := by
  rw [f3_eq_sum]
  rw [sum_range_split (show n + t + 1 = t + (n - t + 1 + t) by omega)]
  have hZ : (∑ u ∈ Finset.range t, if n + t - u ≤ n then f2 n u else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    simp only [Finset.mem_range] at hu
    rw [if_neg (by omega)]
  rw [hZ, zero_add, sum_range_split (show n - t + 1 + t = (n - t + 1) + t by rfl)]
  push_cast
  have hA : (∑ r ∈ Finset.range (n - t + 1),
      (if n + t - (t + r) ≤ n then (f2 n (t + r) : ℚ) else 0)) =
      ∑ r ∈ Finset.range (n - t + 1),
        (((t : ℚ) + 1) + (1 : ℚ) * (r : ℚ) + 0 * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3 + 0 * (r : ℚ) ^ 4) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    rw [if_pos (by omega), f2_eq, if_pos (by omega)]
    push_cast
    ring
  have hB : (∑ r ∈ Finset.range t,
      (if n + t - (t + (n - t + 1 + r)) ≤ n then (f2 n (t + (n - t + 1 + r)) : ℚ) else 0)) =
      ∑ r ∈ Finset.range t,
        ((n : ℚ) + (-1 : ℚ) * (r : ℚ) + 0 * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3 + 0 * (r : ℚ) ^ 4) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have heq : t + (n - t + 1 + r) = n + 1 + r := by omega
    rw [heq, if_pos (by omega), f2_eq, if_neg (by omega), if_pos (by omega)]
    have hval : 2 * n + 1 - (n + 1 + r) = n - r := by omega
    rw [hval, Nat.cast_sub (by omega)]
    ring
  rw [hA, hB, sum_poly4, sum_poly4, Nat.cast_add, Nat.cast_sub ht]
  push_cast
  ring

private lemma good_iff {n : ℕ} (x : Fin 5 → Fin (n + 1)) :
    OMA.S_oeis_a241965.good x = true ↔
      (x 0).1 + ((x 1).1 + (x 2).1 + (x 3).1) ≤ 2 * n ∧
      (x 4).1 + ((x 1).1 + (x 2).1 + (x 3).1) ≤ 2 * n := by
  unfold OMA.S_oeis_a241965.good
  rw [decide_eq_true_eq]
  have hsum : ∀ (i : ℕ) (hi : i < 2),
      (∑ t ∈ Finset.range 4, OMA.S_oeis_a241965.get x (i + t)) =
      (x ⟨i, by omega⟩).1 + (x ⟨i + 1, by omega⟩).1 +
      (x ⟨i + 2, by omega⟩).1 + (x ⟨i + 3, by omega⟩).1 := by
    intro i hi
    have h4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    simp only [OMA.S_oeis_a241965.get, show i + 0 < 5 by omega, show i + 1 < 5 by omega,
      show i + 2 < 5 by omega, show i + 3 < 5 by omega, ↓reduceDIte]
    simp only [Nat.add_zero, add_assoc]
  constructor
  · intro h
    have h0 := h 0 (by omega); rw [hsum 0 (by omega)] at h0
    have h1 := h 1 (by omega); rw [hsum 1 (by omega)] at h1
    change (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 ≤ 2 * n at h0
    change (x 1).1 + (x 2).1 + (x 3).1 + (x 4).1 ≤ 2 * n at h1
    exact ⟨by omega, by omega⟩
  · rintro ⟨h0, h1⟩ i hi
    rw [hsum i hi]
    interval_cases i
    · change (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 ≤ 2 * n; omega
    · change (x 1).1 + (x 2).1 + (x 3).1 + (x 4).1 ≤ 2 * n; omega

private lemma a_eq_sum (n : ℕ) :
    OMA.S_oeis_a241965.a n =
      ∑ S ∈ Finset.range (2 * n + 1), (f3 n S : ℤ) * ((min (n + 1) (2 * n + 1 - S) : ℕ) : ℤ) ^ 2 := by
  unfold OMA.S_oeis_a241965.a
  norm_cast
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin 5 → Fin (n + 1))).filter (fun x => OMA.S_oeis_a241965.good x),
      (x 1).1 + (x 2).1 + (x 3).1 ∈ Finset.range (2 * n + 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff] at hx
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_range] at hS
  unfold f3
  have hsq : min (n + 1) (2 * n + 1 - S) ^ 2 =
      (Finset.range (min (n + 1) (2 * n + 1 - S)) ×ˢ Finset.range (min (n + 1) (2 * n + 1 - S))).card := by
    rw [Finset.card_product, Finset.card_range, sq]
  rw [hsq, ← Finset.card_product]
  refine Finset.card_bij (fun x _ => (((x 1).1, (x 2).1, (x 3).1), ((x 0).1, (x 4).1))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff] at hx
    simp only [Finset.mem_product, Finset.mem_filter, R3, Finset.mem_range]
    have hx0 := (x 0).2; have hx1 := (x 1).2; have hx2 := (x 2).2
    have hx3 := (x 3).2; have hx4 := (x 4).2
    exact ⟨⟨⟨hx1, hx2, hx3⟩, hx.2⟩, by omega, by omega⟩
  · intro x1 _ x2 _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨e1, e2, e3⟩, ⟨e0, e4⟩⟩
    funext i
    fin_cases i <;> exact Fin.ext (by assumption)
  · rintro ⟨⟨x1, x2, x3⟩, ⟨x0, x4⟩⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, R3, Finset.mem_range] at hp
    rcases hp with ⟨⟨⟨h1, h2, h3⟩, hsum⟩, h0, h4⟩
    let x : Fin 5 → Fin (n + 1) := fun i =>
      match i.1 with
      | 0 => ⟨x0, by omega⟩
      | 1 => ⟨x1, h1⟩
      | 2 => ⟨x2, h2⟩
      | 3 => ⟨x3, h3⟩
      | _ => ⟨x4, by omega⟩
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff]
    have e0 : (x 0).1 = x0 := rfl; have e1 : (x 1).1 = x1 := rfl
    have e2 : (x 2).1 = x2 := rfl; have e3 : (x 3).1 = x3 := rfl
    have e4 : (x 4).1 = x4 := rfl
    rw [e0, e1, e2, e3, e4]
    exact ⟨⟨by omega, by omega⟩, hsum⟩

private lemma a_poly (n : ℕ) :
    (OMA.S_oeis_a241965.a n : ℚ) =
      (23 * (n : ℚ) ^ 5 + 135 * (n : ℚ) ^ 4 + 315 * (n : ℚ) ^ 3 +
       375 * (n : ℚ) ^ 2 + 232 * (n : ℚ) + 60) / 60 := by
  rw [a_eq_sum]
  rw [sum_range_split (show 2 * n + 1 = n + (n + 1) by omega)]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hP1 : (∑ S ∈ Finset.range n, (f3 n S : ℚ) * ((min (n + 1) (2 * n + 1 - S) : ℕ) : ℚ) ^ 2) =
      ∑ S ∈ Finset.range n,
        (((n : ℚ) + 1) ^ 2 +
         (3 / 2 : ℚ) * ((n : ℚ) + 1) ^ 2 * (S : ℚ) +
         (1 / 2 : ℚ) * ((n : ℚ) + 1) ^ 2 * (S : ℚ) ^ 2 +
         0 * (S : ℚ) ^ 3 + 0 * (S : ℚ) ^ 4) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_range] at hS
    rw [f3_piece1 (by omega), min_eq_left (by omega)]
    push_cast
    ring
  have hP2 : (∑ t ∈ Finset.range (n + 1),
      (f3 n (n + t) : ℚ) * ((min (n + 1) (2 * n + 1 - (n + t)) : ℕ) : ℚ) ^ 2) =
      ∑ t ∈ Finset.range (n + 1),
        ((((n : ℚ) ^ 2 + 3 * (n : ℚ) + 2) * ((n : ℚ) + 1) ^ 2 / 2) +
         (-2 * ((n : ℚ) + 1) ^ 2) * (t : ℚ) +
         ((-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ)) / 2) * (t : ℚ) ^ 2 +
         (3 * (n : ℚ) + 2) * (t : ℚ) ^ 3 +
         (-1 : ℚ) * (t : ℚ) ^ 4) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_range] at ht
    rw [f3_piece2 (by omega), min_eq_right (by omega)]
    have heq : 2 * n + 1 - (n + t) = n + 1 - t := by omega
    rw [heq, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hP1, hP2, sum_poly4, sum_poly4]
  push_cast
  ring

private lemma a_recurrence (n : ℕ) (hn : 7 ≤ n) :
    (OMA.S_oeis_a241965.a n : ℚ) =
      6 * (OMA.S_oeis_a241965.a (n - 1) : ℚ) - 15 * (OMA.S_oeis_a241965.a (n - 2) : ℚ) +
      20 * (OMA.S_oeis_a241965.a (n - 3) : ℚ) - 15 * (OMA.S_oeis_a241965.a (n - 4) : ℚ) +
      6 * (OMA.S_oeis_a241965.a (n - 5) : ℚ) - (OMA.S_oeis_a241965.a (n - 6) : ℚ) := by
  rw [a_poly n, a_poly (n - 1), a_poly (n - 2), a_poly (n - 3),
      a_poly (n - 4), a_poly (n - 5), a_poly (n - 6)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n)]
  push_cast
  ring

open PowerSeries in
private lemma gf_proved :
    PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a241965.a n : ℚ)) *
      ((1 - X) ^ 6 : PowerSeries ℚ) =
      X * (19 + 10 * X + 27 * X ^ 2 - 15 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a241965.a n : ℚ))
  have hlhs : F * ((1 - X) ^ 6 : PowerSeries ℚ) =
      F - C 6 * (X ^ 1 * F) + C 15 * (X ^ 2 * F) - C 20 * (X ^ 3 * F) +
      C 15 * (X ^ 4 * F) - C 6 * (X ^ 5 * F) + X ^ 6 * F := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs : (X * (19 + 10 * X + 27 * X ^ 2 - 15 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : PowerSeries ℚ) =
      C 19 * X ^ 1 + C 10 * X ^ 2 + C 27 * X ^ 3 - C 15 * X ^ 4 + C 6 * X ^ 5 - X ^ 6 := by
    simp only [map_ofNat, pow_one]
    ring
  rw [hlhs, hrhs]
  have h1 := a_poly 1; have h2 := a_poly 2; have h3 := a_poly 3
  have h4 := a_poly 4; have h5 := a_poly 5; have h6 := a_poly 6
  norm_num at h1 h2 h3 h4 h5 h6
  ext n
  have hF : ∀ m : ℕ, PowerSeries.coeff m F = if m < 1 then 0 else (OMA.S_oeis_a241965.a m : ℚ) :=
    fun m => PowerSeries.coeff_mk m _
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, hF]
  by_cases hn7 : 7 ≤ n
  · have hrec := a_recurrence n hn7
    have c1 : 1 ≤ n := by omega
    have c2 : 2 ≤ n := by omega
    have c3 : 3 ≤ n := by omega
    have c4 : 4 ≤ n := by omega
    have c5 : 5 ≤ n := by omega
    have c6 : 6 ≤ n := by omega
    have n0 : ¬ n < 1 := by omega
    have n1 : ¬ n - 1 < 1 := by omega
    have n2 : ¬ n - 2 < 1 := by omega
    have n3 : ¬ n - 3 < 1 := by omega
    have n4 : ¬ n - 4 < 1 := by omega
    have n5 : ¬ n - 5 < 1 := by omega
    have n6 : ¬ n - 6 < 1 := by omega
    have e1 : n ≠ 1 := by omega
    have e2 : n ≠ 2 := by omega
    have e3 : n ≠ 3 := by omega
    have e4 : n ≠ 4 := by omega
    have e5 : n ≠ 5 := by omega
    have e6 : n ≠ 6 := by omega
    simp only [c1, c2, c3, c4, c5, c6, n0, n1, n2, n3, n4, n5, n6,
      e1, e2, e3, e4, e5, e6, ↓reduceIte, mul_zero, add_zero, sub_zero]
    linarith
  · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6] <;> norm_num

private lemma main_proved :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a241965.a n : ℚ)) *
        ((1 - PowerSeries.X) ^ 6 : PowerSeries ℚ) =
      PowerSeries.X * (19 + 10 * PowerSeries.X + 27 * PowerSeries.X ^ 2 -
        15 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5)) ∧
    (∀ n : ℕ, 7 ≤ n → (OMA.S_oeis_a241965.a n : ℚ) =
      6 * OMA.S_oeis_a241965.a (n - 1) - 15 * OMA.S_oeis_a241965.a (n - 2) +
      20 * OMA.S_oeis_a241965.a (n - 3) - 15 * OMA.S_oeis_a241965.a (n - 4) +
      6 * OMA.S_oeis_a241965.a (n - 5) - OMA.S_oeis_a241965.a (n - 6)) :=
  ⟨gf_proved, a_recurrence⟩

end OMA.P_oeis_a241965

theorem OMA.solution : type_of% @OMA.S_oeis_a241965.main :=
  OMA.P_oeis_a241965.main_proved
