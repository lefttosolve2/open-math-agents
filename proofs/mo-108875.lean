import OMAStatements.S_mo_108875

open OMA.S_mo_108875 Finset

namespace MO108875

def P (m s : ℕ) : ℚ := ∑ z ∈ range s, (Nat.choose m z : ℚ) / 2 ^ m

def w (x y : ℕ) : ℚ := (Nat.choose x y : ℚ) / 2 ^ x

def d (k m y : ℕ) : ℚ := P m (k + 1 - y) - P m (k - y)

def F (k x : ℕ) : ℚ := ∑ y ∈ range (x + 1), w x y * (P (2 * k + 1 - x) (k + 1 - y)) ^ 2

def Q (k x : ℕ) : ℚ := ∑ y ∈ range (x + 1), w x y * (d k (2 * k - x) y) ^ 2

lemma w_nonneg (x y : ℕ) : 0 ≤ w x y := by
  unfold w; positivity

lemma P_succ (m s : ℕ) : P (m + 1) (s + 1) = (P m (s + 1) + P m s) / 2 := by
  induction s with
  | zero =>
    norm_num [P, pow_succ]
    field_simp
  | succ s ih =>
    have e1 : P (m + 1) (s + 1 + 1) = P (m + 1) (s + 1) + (Nat.choose (m + 1) (s + 1) : ℚ) / 2 ^ (m + 1) := by
      unfold P; rw [sum_range_succ _ (s + 1)]
    have e2 : P m (s + 1 + 1) = P m (s + 1) + (Nat.choose m (s + 1) : ℚ) / 2 ^ m := by
      unfold P; rw [sum_range_succ _ (s + 1)]
    have e3 : P m (s + 1) = P m s + (Nat.choose m s : ℚ) / 2 ^ m := by
      unfold P; rw [sum_range_succ _ s]
    rw [e1, e2, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    rw [e3]
    field_simp
    ring

lemma P_k (k m y : ℕ) : P (m + 1) (k + 1 - y) = (P m (k + 1 - y) + P m (k - y)) / 2 := by
  by_cases h : y ≤ k
  · have : k + 1 - y = (k - y) + 1 := by omega
    rw [this]; exact P_succ m (k - y)
  · have h1 : k + 1 - y = 0 := by omega
    have h2 : k - y = 0 := by omega
    simp [P, h1, h2]

lemma d_succ (k m y : ℕ) : d k (m + 1) y = (d k m y + d k m (y + 1)) / 2 := by
  have h1 := P_k k m y
  have h2 := P_k k m (y + 1)
  simp only [Nat.add_sub_add_right] at h2
  unfold d
  simp only [Nat.add_sub_add_right]
  linarith

lemma w_succ_succ (x y : ℕ) : w (x + 1) (y + 1) = (w x y + w x (y + 1)) / 2 := by
  unfold w
  rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
  field_simp

lemma w_succ_zero (x : ℕ) : w (x + 1) 0 = w x 0 / 2 := by
  unfold w
  rw [pow_succ]
  simp
  field_simp

lemma w_big (x : ℕ) : w x (x + 1) = 0 := by
  simp [w]

lemma shift (x : ℕ) (h : ℕ → ℚ) :
    ∑ y ∈ range (x + 2), w (x + 1) y * h y
      = ∑ y ∈ range (x + 1), w x y * ((h y + h (y + 1)) / 2) := by
  have e1 : ∑ y ∈ range (x + 1), w x y * h y
      = ∑ y ∈ range (x + 1), w x (y + 1) * h (y + 1) + w x 0 * h 0 := by
    rw [sum_range_succ' (fun y => w x y * h y), sum_range_succ (fun y => w x (y + 1) * h (y + 1)) x,
      w_big]
    simp
  rw [sum_range_succ' (fun y => w (x + 1) y * h y)]
  simp only [w_succ_succ, w_succ_zero]
  have L : ∑ y ∈ range (x + 1), (w x y + w x (y + 1)) / 2 * h (y + 1)
      = (∑ y ∈ range (x + 1), w x y * h (y + 1)) / 2
        + (∑ y ∈ range (x + 1), w x (y + 1) * h (y + 1)) / 2 := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have R : ∑ y ∈ range (x + 1), w x y * ((h y + h (y + 1)) / 2)
      = (∑ y ∈ range (x + 1), w x y * h y) / 2
        + (∑ y ∈ range (x + 1), w x y * h (y + 1)) / 2 := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [L, R, e1]
  ring

lemma F_succ (k x : ℕ) (hx : x ≤ 2 * k) : F k (x + 1) - F k x = Q k x / 4 := by
  have h1 : 2 * k + 1 - x = (2 * k - x) + 1 := by omega
  have h2 : 2 * k + 1 - (x + 1) = 2 * k - x := by omega
  unfold F Q
  rw [h2, h1]
  have := shift x (fun y => (P (2 * k - x) (k + 1 - y)) ^ 2)
  rw [this, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [P_k]
  simp only [d, Nat.add_sub_add_right]
  ring

lemma Q_succ (k x : ℕ) (hx : x + 1 ≤ 2 * k) : Q k x ≤ Q k (x + 1) := by
  have h1 : 2 * k - x = (2 * k - (x + 1)) + 1 := by omega
  unfold Q
  rw [h1]
  have := shift x (fun y => (d k (2 * k - (x + 1)) y) ^ 2)
  rw [this, ← sub_nonneg, ← sum_sub_distrib]
  refine sum_nonneg fun y _ => ?_
  rw [d_succ]
  have hw := w_nonneg x y
  have : w x y * ((d k (2 * k - (x + 1)) y ^ 2 + d k (2 * k - (x + 1)) (y + 1) ^ 2) / 2)
      - w x y * ((d k (2 * k - (x + 1)) y + d k (2 * k - (x + 1)) (y + 1)) / 2) ^ 2
      = w x y * ((d k (2 * k - (x + 1)) y - d k (2 * k - (x + 1)) (y + 1)) ^ 2 / 4) := by ring
  rw [this]
  positivity

lemma P_half (k : ℕ) : P (2 * k + 1) (k + 1) = 1 / 2 := by
  unfold P
  rw [← sum_div]
  have h := Nat.sum_range_choose_halfway k
  have h' : ∑ i ∈ range (k + 1), ((2 * k + 1).choose i : ℚ) = 4 ^ k := by exact_mod_cast h
  rw [h']
  have : (4 : ℚ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [this, pow_succ]
  field_simp

lemma P_zero (s : ℕ) : P 0 s = if s = 0 then 0 else 1 := by
  cases s with
  | zero => simp [P]
  | succ t =>
    unfold P
    rw [sum_range_succ' _ t]
    simp

lemma F_zero (k : ℕ) : F k 0 = 1 / 4 := by
  unfold F w
  simp only [zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, pow_zero,
    div_one, Nat.sub_zero, Nat.sub_zero, one_mul]
  rw [P_half]
  norm_num

lemma F_top (k : ℕ) : F k (2 * k + 1) = 1 / 2 := by
  unfold F
  rw [Nat.sub_self]
  have e : ∀ y ∈ range (2 * k + 1 + 1),
      w (2 * k + 1) y * (P 0 (k + 1 - y)) ^ 2 = if y ≤ k then w (2 * k + 1) y else 0 := by
    intro y _
    rw [P_zero]
    by_cases h : y ≤ k
    · have : ¬ (k + 1 - y = 0) := by omega
      simp [this, h]
    · have : k + 1 - y = 0 := by omega
      simp [this, h]
  rw [sum_congr rfl e, ← sum_filter]
  have : (range (2 * k + 1 + 1)).filter (fun y => y ≤ k) = range (k + 1) := by
    ext y; simp only [mem_filter, mem_range]; omega
  rw [this, ← P_half k]
  rfl

lemma F_eq (k x : ℕ) (hx : x ≤ 2 * k + 1) : F k x = 1 / 4 + (∑ i ∈ range x, Q k i) / 4 := by
  induction x with
  | zero => simp [F_zero]
  | succ x ih =>
    have := F_succ k x (by omega)
    rw [sum_range_succ]
    have ih' := ih (by omega)
    linarith

lemma Q_mono (k i j : ℕ) (hij : i ≤ j) (hj : j < 2 * k + 1) : Q k i ≤ Q k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih =>
    exact (ih (by omega)).trans (Q_succ k j (by omega))

lemma cheb (q : ℕ → ℚ) (n x : ℕ) (hn : 0 < n) (hmono : ∀ i j, i ≤ j → j < n → q i ≤ q j)
    (hsum : ∑ i ∈ range n, q i = 1) (hx : x ≤ n) : ∑ i ∈ range x, q i ≤ x / n := by
  have hnpos : (0 : ℚ) < n := by exact_mod_cast hn
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [hsum, div_self hnpos.ne']
  · have h1 : ∑ i ∈ range x, q i ≤ x * q x := by
      calc ∑ i ∈ range x, q i ≤ ∑ i ∈ range x, q x :=
            sum_le_sum fun i hi => hmono i x (le_of_lt (mem_range.1 hi)) h
        _ = x * q x := by simp
    have h2 : ((n - x : ℕ) : ℚ) * q x ≤ ∑ i ∈ Ico x n, q i := by
      calc ((n - x : ℕ) : ℚ) * q x = ∑ i ∈ Ico x n, q x := by simp
        _ ≤ ∑ i ∈ Ico x n, q i :=
            sum_le_sum fun i hi => hmono x i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2
    have h3 := sum_range_add_sum_Ico q h.le
    rw [hsum] at h3
    rw [Nat.cast_sub h.le] at h2
    have hxn : (0 : ℚ) ≤ (n : ℚ) - x := by
      have : (x : ℚ) ≤ n := by exact_mod_cast h.le
      linarith
    have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    rw [le_div_iff₀ hnpos]
    nlinarith [mul_le_mul_of_nonneg_left h1 hxn, mul_le_mul_of_nonneg_left h2 hx0]

end MO108875

open MO108875 in
theorem OMA.solution : type_of% @OMA.S_mo_108875.main := by
  intro k x hx
  change F k x ≤ _
  have hF := F_eq k x (by omega)
  have htot := F_eq k (2 * k + 1) le_rfl
  rw [F_top] at htot
  have hsum : ∑ i ∈ range (2 * k + 1), Q k i = 1 := by linarith
  have hc := cheb (Q k) (2 * k + 1) x (by omega) (fun i j hij hj => Q_mono k i j hij hj) hsum
    (by omega)
  have hcast : ((2 * k + 1 : ℕ) : ℚ) = 2 * k + 1 := by push_cast; ring
  rw [hcast] at hc
  rw [hF]
  have : (1 : ℚ) / 4 * (1 + (x : ℚ) / (2 * k + 1)) = 1 / 4 + ((x : ℚ) / (2 * k + 1)) / 4 := by ring
  rw [this]
  linarith
