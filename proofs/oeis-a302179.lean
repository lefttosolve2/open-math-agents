import OMAStatements.S_oeis_a302179

namespace OMA.S_oeis_a302179
open Finset Nat

def B : ℕ → ℤ → ℤ
  | 0, u => if u = 0 then 1 else 0
  | k + 1, u => B k (u + 1) + B k (u - 1)

lemma B_neg : ∀ k u, B k (-u) = B k u
  | 0, _ => by grind [B]
  | k + 1, u => by have := B_neg k (u - 1); have := B_neg k (u + 1); grind [B]

lemma B_gt : ∀ (k : ℕ) (u : ℤ), (k : ℤ) < u → B k u = 0
  | 0, _, _ => by grind [B]
  | k + 1, u, _ => by have := B_gt k (u + 1); have := B_gt k (u - 1); grind [B]

lemma B_ch : ∀ k p : ℕ, B k (k - 2 * p) = k.choose p
  | 0, 0 => by simp [B]
  | 0, p + 1 => by grind [B]
  | k + 1, 0 => by have := B_gt k (k + 2); have := B_ch k 0; grind [B]
  | k + 1, p + 1 => by have := B_ch k p; have := B_ch k (p + 1); grind [B, choose_succ_succ']

lemma B_odd : ∀ k (j : ℤ), B k (k - 2 * j - 1) = 0
  | 0, _ => by grind [B]
  | k + 1, j => by have := B_odd k (j - 1); have := B_odd k j; grind [B]

def P (k : ℕ) (h y : ℤ) : ℤ := B k (h + y) * B k (h - y)

lemma P_succ (k : ℕ) (h y : ℤ) :
    P (k + 1) h y = P k (h + 1) y + P k (h - 1) y + P k h (y + 1) + P k h (y - 1) := by grind [P, B]

def Q (k : ℕ) (h y : ℤ) : ℤ := P k h y - P k (h + 2) y - P k h (y + 2) + P k (h + 2) (y + 2)

lemma Q_succ (k : ℕ) (h y : ℤ) :
    Q (k + 1) h y = Q k (h + 1) y + Q k (h - 1) y + Q k h (y + 1) + Q k h (y - 1) := by
  simp only [Q, P_succ]; grind

lemma Q_nx (k : ℕ) (y : ℤ) : Q k (-1) y = 0 := by
  have := B_neg k (1 + y); have := B_neg k (1 - y); have := B_neg k (3 + y); have := B_neg k (-1 - y); grind [Q, P]

lemma Q_ny (k : ℕ) (h : ℤ) : Q k h (-1) = 0 := by grind [Q, P]

def C : ℕ → ℤ → ℤ
  | 0, t => if 0 ≤ t then 1 else 0
  | m + 1, t => C m (t + 1) + C m (t - 1)

lemma C_diff : ∀ m t, C m t - C m (t - 1) = B m t
  | 0, _ => by grind [C, B]
  | m + 1, t => by have := C_diff m (t + 1); have := C_diff m (t - 1); grind [C, B]

def M (m : ℕ) (z : ℤ) : ℤ := C m z - C m (-2 - z)

lemma M_succ (m : ℕ) (z : ℤ) : M (m + 1) z = M m (z + 1) + M m (z - 1) := by grind [M, C]

lemma M_zero (m : ℕ) : M m 0 = B m 0 + B m (-1) := by have := C_diff m 0; have := C_diff m (-1); grind [M]

def T (N : ℕ) (f : ℕ → ℤ) (z : ℤ) : ℤ := ∑ k ∈ range (N + 1), (N.choose k : ℤ) * f k * M (N - k) z

lemma T_succ (N : ℕ) (f : ℕ → ℤ) (z : ℤ) :
    T (N + 1) f z = T N (fun k => f (k + 1)) z + T N f (z + 1) + T N f (z - 1) := by
  rw [T, sum_range_succ', add_assoc, T, T, T]
  conv_rhs =>
    arg 2
    rw [← sum_add_distrib,
      sum_congr rfl (g := fun k => (N.choose k : ℤ) * f k * M (N + 1 - k) z) fun k hk => by
        rw [mem_range] at hk; rw [show N + 1 - k = N - k + 1 by omega, M_succ]; ring,
      sum_range_succ']
  simp only [choose_succ_succ', choose_zero_right, Nat.sub_zero, Nat.add_sub_add_right,
    Nat.cast_add, Nat.cast_one, one_mul, add_mul, sum_add_distrib]
  rw [sum_range_succ (f := fun k => (N.choose (k + 1) : ℤ) * f (k + 1) * M (N - k) z)]; simp; ring

abbrev ok {N} (p : ℤ × ℤ × ℤ) (w : Fin N → Fin 6) : Prop :=
  (∀ t ≤ N, 0 ≤ (p + pt w t).1 ∧ 0 ≤ (p + pt w t).2.1 ∧ 0 ≤ (p + pt w t).2.2) ∧
    (p + pt w N).1 = 0 ∧ (p + pt w N).2.1 = 0

def cnt (N : ℕ) (p : ℤ × ℤ × ℤ) : ℕ := (univ.filter fun w : Fin N → Fin 6 => ok p w).card

lemma cnt_neg (N : ℕ) {p : ℤ × ℤ × ℤ} (h : p.1 < 0 ∨ p.2.1 < 0 ∨ p.2.2 < 0) : cnt N p = 0 := by
  rw [cnt, Finset.card_eq_zero, filter_eq_empty_iff]
  intro w _ hw; have := hw.1 0 (Nat.zero_le _); simp [pt] at this; omega

lemma cnt_succ (N : ℕ) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (cnt (N + 1) (h, y, z) : ℤ) = cnt N (h + 1, y, z) + cnt N (h - 1, y, z) + cnt N (h, y + 1, z) +
      cnt N (h, y - 1, z) + cnt N (h, y, z + 1) + cnt N (h, y, z - 1) := by
  have hsum : cnt (N + 1) (h, y, z) = ∑ c : Fin 6, cnt N ((h, y, z) + step c) := by
    rw [cnt, card_filter, ← (Fin.consEquiv (fun _ => Fin 6)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_; rw [cnt, card_filter]
    refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    change ok (h, y, z) (Fin.cons c w) ↔ _
    have hpt : ∀ t, pt (Fin.cons c w : Fin (N + 1) → Fin 6) (t + 1) = step c + pt w t := fun t => by
      simp [pt, Fin.sum_univ_succ]
    simp only [ok, hpt, ← add_assoc]
    refine and_congr ⟨fun H t ht => by simpa [hpt, add_assoc] using H (t + 1) (by omega), fun H t ht => ?_⟩ Iff.rfl
    rcases t with _ | t
    · simpa [pt] using ⟨hh, hy, hz⟩
    · simpa [hpt, add_assoc] using H t (by omega)
  rw [hsum, Fin.sum_univ_six]; push_cast; simp [step, sub_eq_add_neg]

lemma cnt_eq (N : ℕ) : ∀ h y z : ℤ, -1 ≤ h → -1 ≤ y → -1 ≤ z → (cnt N (h, y, z) : ℤ) = T N (fun k => Q k h y) z := by
  induction N with
  | zero =>
    intro h y z hh hy hz
    have hQ0 : Q 0 h y = if h = 0 ∧ y = 0 then 1 else 0 := by grind [Q, P, B]
    have hM0 : M 0 z = if 0 ≤ z then 1 else 0 := by grind [M, C]
    simp [cnt, ok, pt, T, hQ0, hM0]; grind
  | succ N ih =>
    intro h y z hh hy hz
    rcases eq_or_lt_of_le hh with rfl | hh'
    · rw [cnt_neg _ (Or.inl (by simp))]; simp [T, Q_nx]
    rcases eq_or_lt_of_le hy with rfl | hy'
    · rw [cnt_neg _ (Or.inr (Or.inl (by simp)))]; simp [T, Q_ny]
    rcases eq_or_lt_of_le hz with rfl | hz'
    · rw [cnt_neg _ (Or.inr (Or.inr (by simp)))]; simp [T, M, show (-2 : ℤ) - -1 = -1 by omega]
    rw [cnt_succ N h y z (by omega) (by omega) (by omega), ih (h + 1) y z (by omega) hy hz,
      ih (h - 1) y z (by omega) hy hz, ih h (y + 1) z hh (by omega) hz, ih h (y - 1) z hh (by omega) hz,
      ih h y (z + 1) hh hy (by omega), ih h y (z - 1) hh hy (by omega), T_succ]
    congr 2; simp only [T, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [Q_succ]; ring

lemma cf (b m : ℕ) : ((b + m).choose b : ℚ) = ((b + m).factorial : ℚ) / (b.factorial * m.factorial) := by
  rw [eq_div_iff (by positivity), ← mul_assoc]
  have := choose_mul_factorial_mul_factorial (Nat.le_add_right b m)
  rw [Nat.add_sub_cancel_left] at this; exact_mod_cast this

lemma ch_n (n k : ℕ) : (n.choose k : ℚ) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) / (n + 1) := by
  by_cases h : k ≤ n + 1
  · rw [eq_div_iff (by positivity)]
    have hc : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by rw [Nat.cast_sub h]; push_cast; rfl
    rw [← hc]; exact_mod_cast choose_mul_succ_eq n k
  · rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]; simp

lemma ch_k (n k : ℕ) : (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - k) / (k + 1) := by
  by_cases h : k ≤ n
  · rw [eq_div_iff (by positivity), ← Nat.cast_sub h]; exact_mod_cast choose_succ_right_eq n k
  · rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]; simp

lemma cb_k (k : ℕ) : ((2 * (k + 1)).choose (k + 1) : ℚ) = 2 * (2 * k + 1) * ((2 * k).choose k : ℚ) / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := succ_mul_centralBinom_succ k
  simp only [centralBinom_eq_two_mul_choose] at h
  exact_mod_cast (by linarith : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k)

def g (k : ℕ) : ℚ := ((2 * (k + 1)).choose (k + 1) : ℚ) / (((k : ℚ) + 1) * (k + 2))
def f (n k : ℕ) : ℚ := (n.choose k : ℚ) ^ 2 * g k
def fo (n k : ℕ) : ℚ := (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * g k
def U (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), f n k
def UO (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), fo n k

lemma Q_odd (i : ℕ) : Q (2 * i + 1) 0 0 = 0 := by
  have := B_odd (2 * i + 1) i; have := B_odd (2 * i + 1) (i - 1); grind [Q, P]

lemma Q_even (k : ℕ) : (Q (2 * k) 0 0 : ℚ) = ((2 * k).choose k : ℚ) * g k := by
  have hQ : Q (2 * k) 0 0 = ((2 * k).choose k : ℤ) ^ 2 - 2 * ((2 * k).choose (k + 1) : ℤ) ^ 2 +
      ((2 * k).choose k : ℤ) * ((2 * k).choose (k + 2) : ℤ) := by
    have := B_ch (2 * k) k; have := B_ch (2 * k) (k + 1); have := B_ch (2 * k) (k + 2)
    have := B_neg (2 * k) 2; have := B_neg (2 * k) 4; grind [Q, P]
  rw [hQ]; push_cast
  rw [g, show k + 2 = (k + 1) + 1 from rfl, ch_k (2 * k) (k + 1), ch_k (2 * k) k, cb_k k]
  push_cast; field_simp; ring

lemma sum_even (h : ℕ → ℤ) (ho : ∀ i, h (2 * i + 1) = 0) :
    ∀ N, ∑ k ∈ range (2 * N + 1), h k = ∑ i ∈ range (N + 1), h (2 * i)
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_even h ho N, ho, add_zero, show 2 * N + 1 + 1 = 2 * (N + 1) by omega, ← sum_range_succ]

lemma a_T (n : ℕ) : (a n : ℤ) = T n (fun k => Q k 0 0) 0 := by
  have : a n = cnt n (0, 0, 0) := by simp [a, cnt, ok]
  rw [this, cnt_eq _ 0 0 0 (by omega) (by omega) (by omega)]

lemma a_even (N : ℕ) : (a (2 * N) : ℚ) = ((2 * N).choose N : ℚ) * U N := by
  have h := a_T (2 * N)
  rw [T, sum_even _ fun i => by simp [Q_odd]] at h
  rw [← Int.cast_natCast, h, Int.cast_sum, U, mul_sum]
  refine sum_congr rfl fun k hk => ?_; rw [mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by omega⟩
  have hM : M (2 * (k + m) - 2 * k) 0 = (2 * m).choose m := by
    have := B_ch (2 * m) m; have := B_odd (2 * m) m
    rw [show 2 * (k + m) - 2 * k = 2 * m by omega]; grind [M_zero]
  have h1 := cf (2 * k) (2 * m); have h2 := cf k k; have h3 := cf m m; have h4 := cf (k + m) (k + m); have h5 := cf k m
  simp only [← two_mul, ← mul_add] at h1 h2 h3 h4
  push_cast; rw [Q_even, hM, f]; push_cast; rw [h1, h2, h3, h4, h5]; field_simp

lemma a_odd (N : ℕ) : (a (2 * N + 1) : ℚ) = ((2 * N + 1).choose N : ℚ) * UO N := by
  have h := a_T (2 * N + 1)
  rw [T, sum_range_succ, Q_odd, mul_zero, zero_mul, add_zero, sum_even _ fun i => by simp [Q_odd]] at h
  rw [← Int.cast_natCast, h, Int.cast_sum, UO, mul_sum]
  refine sum_congr rfl fun k hk => ?_; rw [mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by omega⟩
  have hM : M (2 * (k + m) + 1 - 2 * k) 0 = (2 * m + 1).choose (m + 1) := by
    have := B_odd (2 * m + 1) m; have := B_ch (2 * m + 1) (m + 1)
    rw [show 2 * (k + m) + 1 - 2 * k = 2 * m + 1 by omega]; grind [M_zero]
  have h1 := cf (2 * k) (2 * m + 1); have h2 := cf k k; have h3 := cf (m + 1) m
  have h4 := cf (k + m) (k + m + 1); have h5 := cf k m; have h6 := cf k (m + 1)
  rw [show 2 * k + (2 * m + 1) = 2 * (k + m) + 1 by omega] at h1; rw [← two_mul] at h2
  rw [show m + 1 + m = 2 * m + 1 by omega] at h3
  rw [show k + m + (k + m + 1) = 2 * (k + m) + 1 by omega] at h4; rw [← add_assoc] at h6
  push_cast; rw [Q_even, hM, fo]; push_cast; rw [h1, h2, h3, h4, h5, h6]; field_simp

lemma U_ext (n L : ℕ) (hL : n + 1 ≤ L) : U n = ∑ k ∈ range L, f n k :=
  sum_subset (range_subset_range.2 hL) fun k _ hk => by rw [mem_range, not_lt] at hk; rw [f, choose_eq_zero_of_lt (by omega)]; simp

lemma UO_ext (n L : ℕ) (hL : n + 1 ≤ L) : UO n = ∑ k ∈ range L, fo n k :=
  sum_subset (range_subset_range.2 hL) fun k _ hk => by rw [mem_range, not_lt] at hk; rw [fo, choose_eq_zero_of_lt (by omega)]; simp

def G1 (n k : ℕ) : ℚ := (k : ℚ) * (n + 1).choose k * (n + 2).choose k * (2 * (k + 1)).choose (k + 1)
def G2 (n k : ℕ) : ℚ := (k : ℚ) * (3 * k - 4 * n - 9) * ((n + 2).choose k : ℚ) ^ 2 * (2 * (k + 1)).choose (k + 1)

lemma UO_eq : ∀ n, UO n = 3 * ((n : ℚ) + 1) / (n + 3) * U n
  | 0 => by norm_num [U, UO, f, fo, g]
  | n + 1 => by
    have hs : ∑ k ∈ range (n + 3), (((n : ℚ) + 1) * (n + 2) * (((n : ℚ) + 3) * fo n k - 3 * (n + 1) * f n k) -
        ((n : ℚ) + 2) * (n + 3) * (((n : ℚ) + 4) * fo (n + 1) k - 3 * (n + 2) * f (n + 1) k)) =
        G1 n (n + 3) - G1 n 0 := by
      rw [← sum_range_sub]; refine sum_congr rfl fun k _ => ?_
      simp only [f, fo, g, G1]; rw [ch_k (n + 1) k, ch_k (n + 2) k, ch_n n k, ch_n (n + 1) k, cb_k (k + 1)]
      push_cast; field_simp; ring
    rw [G1, G1, choose_eq_zero_of_lt (show n + 1 < n + 3 by omega)] at hs
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, sum_sub_distrib, ← mul_sum] at hs
    rw [← U_ext n (n + 3) (by omega), ← UO_ext n (n + 3) (by omega),
      ← U_ext (n + 1) (n + 3) (by omega), ← UO_ext (n + 1) (n + 3) (by omega), UO_eq n] at hs
    push_cast; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (show ((n : ℚ) + 2) * (n + 3) ≠ 0 by positivity)
    field_simp at hs; linear_combination -hs

lemma a_odd_eq (N : ℕ) : (a (2 * N + 1) : ℚ) = 3 * (2 * N + 1) / (N + 3) * a (2 * N) := by
  rw [a_odd, a_even, UO_eq, ch_n (2 * N) N]; push_cast; field_simp; ring

lemma a_even_rec (n : ℕ) :
    (a (2 * (n + 2)) : ℚ) = (4 * ((n : ℚ) + 3) * (2 * n + 3) * (5 * n ^ 2 + 30 * n + 43) * a (2 * (n + 1)) -
      36 * ((n : ℚ) + 1) * (n + 4) * (2 * n + 1) * (2 * n + 3) * a (2 * n)) / (((n : ℚ) + 3) ^ 2 * (n + 4) ^ 2) := by
  have hs : ∑ k ∈ range (n + 3), (9 * ((n : ℚ) + 1) ^ 2 * (n + 2) ^ 2 * f n k -
      10 * ((n : ℚ) + 2) ^ 3 * (n + 3) * f (n + 1) k - 2 * ((n : ℚ) + 2) * (n + 3) * fo (n + 1) k +
      ((n : ℚ) + 2) * (n + 3) ^ 2 * (n + 4) * f (n + 2) k) = G2 n (n + 3) - G2 n 0 := by
    rw [← sum_range_sub]; refine sum_congr rfl fun k _ => ?_
    simp only [f, fo, g, G2]; rw [ch_k (n + 2) k, ch_n n k, ch_n (n + 1) k, cb_k (k + 1)]
    push_cast; field_simp; ring
  rw [G2, G2, choose_eq_zero_of_lt (show n + 2 < n + 3 by omega)] at hs
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_pow two_ne_zero, sub_zero, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  rw [← U_ext n (n + 3) (by omega), ← U_ext (n + 1) (n + 3) (by omega),
    ← UO_ext (n + 1) (n + 3) (by omega), ← U_ext (n + 2) (n + 3) le_rfl, UO_eq (n + 1)] at hs
  rw [a_even, a_even, a_even, cb_k (n + 1), cb_k n, eq_div_iff (by positivity)]
  push_cast at hs ⊢; field_simp at hs ⊢
  apply mul_left_cancel₀ (show ((n : ℚ) + 2) ≠ 0 by positivity)
  linear_combination 4 * (2 * (n : ℚ) + 3) * ((2 * n).choose n : ℚ) * hs

end OMA.S_oeis_a302179

theorem OMA.solution : type_of% @OMA.S_oeis_a302179.main := by
  open OMA.S_oeis_a302179 in
  intro n hn
  apply Int.cast_injective (α := ℚ); push_cast
  have h (N r k : ℕ) (hk : k ≤ r := by decide) : 2 * N + r - k = 2 * (N + (r - k) / 2) + (r - k) % 2 := by omega
  rcases (⟨(n - 7) / 2, by omega⟩ : ∃ N, n = 2 * N + 7 ∨ n = 2 * N + 8) with ⟨N, rfl | rfl⟩
  · rw [h N 7 1, h N 7 2, h N 7 3, h N 7 4, h N 7 5, h N 7 6, h N 7 7, show 2 * N + 7 = 2 * (N + 3) + 1 by omega]
    norm_num; simp only [a_odd_eq]
    rw [show N + 3 = (N + 1) + 2 from rfl, a_even_rec (N + 1), a_even_rec N]; push_cast; field_simp; ring
  · rw [h N 8 1, h N 8 2, h N 8 3, h N 8 4, h N 8 5, h N 8 6, h N 8 7, show 2 * N + 8 = 2 * (N + 4) by omega]
    norm_num; simp only [a_odd_eq]
    rw [show N + 4 = (N + 2) + 2 from rfl, a_even_rec (N + 2), show N + 3 = (N + 1) + 2 from rfl,
      a_even_rec (N + 1), a_even_rec N]; push_cast; field_simp; ring
