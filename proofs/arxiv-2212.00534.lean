import OMAStatements.S_arxiv_2212_00534

-- Problem: On the geometry of uniform meandric systems
-- Upstream: formal-conjectures statements/arxiv-2212.00534.lean:0 (declaration OMA.S_arxiv_2212_00534.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

-- Proof idea: let h(m, x, c) be the number of step sequences of length m that end at x with at least
-- c crossings of 1/2. Appending one step gives a recursion for h, and h(m, x, c) = W m (φ x c),
-- where W m y counts walks of length m ending at y. So the conditional probability is
-- C(2n, n+k) / C(2n, n). Both bounds then follow from a convolution of W with binomial
-- coefficients and from W m y being nonincreasing in |y|.

namespace WGBridge

open OMA.S_arxiv_2212_00534 Finset

/-- Number of `±1` walks of length `m` from `0` that end at `y`. -/
def W : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | m + 1, y => W m (y - 1) + W m (y + 1)

theorem W_succ (m : ℕ) (y : ℤ) : W (m + 1) y = W m (y - 1) + W m (y + 1) := rfl

theorem W_zero_of_lt : ∀ (m : ℕ) (y : ℤ), y < -(m : ℤ) → W m y = 0
  | 0, y, h => by simp only [W]; split_ifs <;> omega
  | m + 1, y, h => by
    rw [W_succ, W_zero_of_lt m (y - 1) (by push_cast at h; omega),
      W_zero_of_lt m (y + 1) (by push_cast at h; omega)]

theorem W_neg : ∀ (m : ℕ) (y : ℤ), W m (-y) = W m y
  | 0, y => by simp only [W]; split_ifs <;> omega
  | m + 1, y => by
    rw [W_succ, W_succ, show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring,
      W_neg m, W_neg m, add_comm]

theorem W_zero_of_gt (m : ℕ) (y : ℤ) (h : (m : ℤ) < y) : W m y = 0 := by
  rw [← W_neg]; exact W_zero_of_lt m (-y) (by omega)

theorem W_choose : ∀ (m j : ℕ), W m (2 * (j : ℤ) - m) = m.choose j
  | 0, j => by
    cases j with
    | zero => simp [W]
    | succ j => simp only [W, Nat.choose_zero_succ]; split_ifs <;> omega
  | m + 1, 0 => by
    have h1 : W m (-(m : ℤ) - 2) = 0 := W_zero_of_lt m _ (by omega)
    have h2 : W m (-(m : ℤ)) = 1 := by
      have := W_choose m 0
      simpa using this
    rw [W_succ]
    have e1 : 2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = -(m : ℤ) - 2 := by push_cast; ring
    have e2 : 2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    rw [e1, e2, h1, h2]
    simp
  | m + 1, j + 1 => by
    rw [W_succ, Nat.choose_succ_succ, ← W_choose m j, ← W_choose m (j + 1)]
    congr 2 <;> push_cast <;> ring

theorem W_mono : ∀ (N : ℕ) (y : ℤ), 0 ≤ y → W N (y + 2) ≤ W N y
  | 0, y, hy => by simp only [W]; split_ifs <;> omega
  | N + 1, y, hy => by
    rw [W_succ, W_succ]
    have key : W N (y + 2 + 1) ≤ W N (y - 1) := by
      obtain rfl | h := eq_or_lt_of_le hy
      · have := W_mono N 1 (by norm_num)
        norm_num at this ⊢
        rw [W_neg]
        exact this
      · have h1 := W_mono N (y + 1) (by omega)
        have h2 := W_mono N (y - 1) (by omega)
        rw [show y + 2 + 1 = y + 1 + 2 by ring]
        rw [show y - 1 + 2 = y + 1 by ring] at h2
        omega
    have : y + 2 - 1 = y + 1 := by ring
    rw [this]
    omega

theorem W_mono' (N : ℕ) (y : ℤ) (hy : 0 ≤ y) : ∀ j : ℕ, W N (y + 2 * j) ≤ W N y
  | 0 => by simp
  | j + 1 => by
    have h1 := W_mono N (y + 2 * j) (by omega)
    have h2 := W_mono' N y hy j
    rw [show y + 2 * ((j + 1 : ℕ) : ℤ) = y + 2 * j + 2 by push_cast; ring]
    omega

theorem sum_choose_succ (t : ℕ) (f : ℕ → ℕ) :
    ∑ z ∈ range (t + 1 + 1), (t + 1).choose z * f z =
      ∑ z ∈ range (t + 1), t.choose z * f z + ∑ z ∈ range (t + 1), t.choose z * f (z + 1) := by
  rw [sum_range_succ' (fun z => (t + 1).choose z * f z) (t + 1),
    sum_range_succ' (fun z => t.choose z * f z) t]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib]
  rw [sum_range_succ (fun z => t.choose (z + 1) * f (z + 1)) t]
  simp only [Nat.choose_succ_self, Nat.choose_zero_right, zero_mul, add_zero, one_mul]
  ring

theorem W_conv (N : ℕ) : ∀ (t : ℕ) (y : ℤ),
    W (N + t) y = ∑ z ∈ range (t + 1), t.choose z * W N (y - t + 2 * z)
  | 0, y => by simp
  | t + 1, y => by
    rw [show N + (t + 1) = (N + t) + 1 from rfl, W_succ, W_conv N t, W_conv N t]
    have hs := sum_choose_succ t (fun z => W N (y - ((t + 1 : ℕ) : ℤ) + 2 * z))
    rw [hs]
    congr 1
    · apply sum_congr rfl; intro z _; congr 2; push_cast; ring
    · apply sum_congr rfl; intro z _; congr 2; push_cast; ring

theorem upper (n k : ℕ) (hk : k ≤ n) :
    W (2 * n) (2 * (k : ℤ)) ≤ 2 ^ k * W (2 * n - k) (k : ℤ) := by
  have hconv := W_conv (2 * n - k) k (2 * (k : ℤ))
  rw [show 2 * n - k + k = 2 * n by omega] at hconv
  rw [hconv]
  calc _ ≤ ∑ z ∈ range (k + 1), k.choose z * W (2 * n - k) (k : ℤ) := by
        apply sum_le_sum; intro z _
        apply Nat.mul_le_mul_left
        rw [show (2 * (k : ℤ) - k + 2 * z) = k + 2 * z by ring]
        exact W_mono' _ _ (by omega) z
    _ = 2 ^ k * W (2 * n - k) k := by rw [← sum_mul, Nat.sum_range_choose, mul_comm]

theorem lower (n j : ℕ) (hj : j + 1 ≤ n) :
    2 ^ (2 * j + 1) * W (2 * n - 2 * (j + 1)) (2 * ((j + 1 : ℕ) : ℤ)) ≤
      W (2 * n) (2 * ((j + 1 : ℕ) : ℤ)) := by
  set M := 2 * n - 2 * (j + 1) with hM
  have hconv := W_conv (M + 1) (2 * j + 1) (2 * ((j + 1 : ℕ) : ℤ))
  rw [show M + 1 + (2 * j + 1) = 2 * n by omega] at hconv
  rw [hconv]
  have hW1 : 2 * W M (2 * ((j + 1 : ℕ) : ℤ)) ≤ W (M + 1) (2 * (j : ℤ) + 1) := by
    rw [W_succ]
    have := W_mono M (2 * (j : ℤ)) (by omega)
    have e1 : (2 * (j : ℤ) + 1 - 1) = 2 * j := by ring
    have e2 : (2 * (j : ℤ) + 1 + 1) = 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    rw [show 2 * (j : ℤ) + 2 = 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this
    omega
  calc 2 ^ (2 * j + 1) * W M (2 * ((j + 1 : ℕ) : ℤ))
      = 4 ^ j * (2 * W M (2 * ((j + 1 : ℕ) : ℤ))) := by
        rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring
    _ ≤ 4 ^ j * W (M + 1) (2 * (j : ℤ) + 1) := Nat.mul_le_mul_left _ hW1
    _ = ∑ z ∈ range (j + 1), (2 * j + 1).choose z * W (M + 1) (2 * (j : ℤ) + 1) := by
        rw [← sum_mul, Nat.sum_range_choose_halfway]
    _ ≤ ∑ z ∈ range (j + 1), (2 * j + 1).choose z *
          W (M + 1) (2 * ((j + 1 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ) + 2 * z) := by
        apply sum_le_sum; intro z hz
        apply Nat.mul_le_mul_left
        rw [mem_range] at hz
        have := W_mono' (M + 1) (1 + 2 * (z : ℤ)) (by omega) (j - z)
        rw [show 1 + 2 * (z : ℤ) + 2 * ((j - z : ℕ) : ℤ) = 2 * j + 1 by
          push_cast [Nat.cast_sub (by omega : z ≤ j)]; ring] at this
        rw [show 2 * ((j + 1 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ) + 2 * z = 1 + 2 * z by
          push_cast; ring]
        exact this
    _ ≤ ∑ z ∈ range (2 * j + 1 + 1), (2 * j + 1).choose z *
          W (M + 1) (2 * ((j + 1 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ) + 2 * z) := by
        apply sum_le_sum_of_subset
        intro z; simp only [mem_range]; omega


theorem walkPos_snoc_le {m : ℕ} (s : Fin m → Bool) (b : Bool) (t : ℕ) (ht : t ≤ m) :
    walkPos (Fin.snoc s b : Fin (m + 1) → Bool) t = walkPos s t := by
  unfold walkPos
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
  have : ¬ m < t := by omega
  simp [this]

theorem walkPos_snoc_last {m : ℕ} (s : Fin m → Bool) (b : Bool) :
    walkPos (Fin.snoc s b : Fin (m + 1) → Bool) (m + 1) = walkPos s m + (if b then 1 else -1) := by
  unfold walkPos
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    have h1 : (i : ℕ) < m + 1 := by omega
    simp [h1, i.isLt]
  · simp

theorem crossings_snoc {m : ℕ} (s : Fin m → Bool) (b : Bool) :
    crossings (Fin.snoc s b : Fin (m + 1) → Bool) = crossings s +
      (if (walkPos s m = 0 ∧ b = true) ∨ (walkPos s m = 1 ∧ b = false) then 1 else 0) := by
  unfold crossings
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [walkPos_snoc_le s b t (by omega), walkPos_snoc_le s b (t + 1) (by omega)]
  · rw [walkPos_snoc_le s b m le_rfl, walkPos_snoc_last]
    cases b <;> simp <;> split_ifs <;> omega

theorem card_step (m : ℕ) (x : ℤ) (c : ℕ) :
    (univ.filter fun s : Fin (m + 1) → Bool => walkPos s (m + 1) = x ∧ c ≤ crossings s).card =
      (univ.filter fun s : Fin m → Bool =>
        walkPos s m = x - 1 ∧ (if x = 1 then c - 1 else c) ≤ crossings s).card +
      (univ.filter fun s : Fin m → Bool =>
        walkPos s m = x + 1 ∧ (if x = 0 then c - 1 else c) ≤ crossings s).card := by
  simp only [card_filter]
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => Bool))
    (fun p => if walkPos (Fin.snoc p.2 p.1 : Fin (m + 1) → Bool) (m + 1) = x ∧
      c ≤ crossings (Fin.snoc p.2 p.1 : Fin (m + 1) → Bool) then 1 else 0)
    (fun s => if walkPos s (m + 1) = x ∧ c ≤ crossings s then 1 else 0) (fun p => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · apply sum_congr rfl; intro s _
    have key : (walkPos (Fin.snoc s true : Fin (m + 1) → Bool) (m + 1) = x ∧
        c ≤ crossings (Fin.snoc s true : Fin (m + 1) → Bool)) ↔
        (walkPos s m = x - 1 ∧ (if x = 1 then c - 1 else c) ≤ crossings s) := by
      rw [walkPos_snoc_last, crossings_snoc]
      simp only [if_true, and_true, and_false, or_false, Bool.true_eq_false]
      split_ifs <;> omega
    simp only [key]
  · apply sum_congr rfl; intro s _
    have key : (walkPos (Fin.snoc s false : Fin (m + 1) → Bool) (m + 1) = x ∧
        c ≤ crossings (Fin.snoc s false : Fin (m + 1) → Bool)) ↔
        (walkPos s m = x + 1 ∧ (if x = 0 then c - 1 else c) ≤ crossings s) := by
      rw [walkPos_snoc_last, crossings_snoc]
      simp only [if_false, and_true, and_false, false_or, Bool.false_eq_true]
      split_ifs <;> omega
    simp only [key]

/-- The closed-form index: walks with `X_m = x` and at least `c` crossings number `W m (φ x c)`. -/
def φ (x : ℤ) (c : ℕ) : ℤ :=
  if x ≤ 0 then (if c % 2 = 0 then (c : ℤ) else c + 1) - x
  else (if c % 2 = 1 then (c : ℤ) else c + 1) + x - 1

theorem φ_step (x : ℤ) (c : ℕ) :
    (φ (x - 1) (if x = 1 then c - 1 else c) = φ x c - 1 ∧
        φ (x + 1) (if x = 0 then c - 1 else c) = φ x c + 1) ∨
      (φ (x - 1) (if x = 1 then c - 1 else c) = φ x c + 1 ∧
        φ (x + 1) (if x = 0 then c - 1 else c) = φ x c - 1) ∨
      (x = 0 ∧ c = 0) := by
  unfold φ
  split_ifs <;> omega

theorem h_eq : ∀ (m : ℕ) (x : ℤ) (c : ℕ),
    (univ.filter fun s : Fin m → Bool => walkPos s m = x ∧ c ≤ crossings s).card = W m (φ x c)
  | 0, x, c => by
    have hw : ∀ s : Fin 0 → Bool, walkPos s 0 = 0 := by intro s; simp [walkPos]
    have hc : ∀ s : Fin 0 → Bool, crossings s = 0 := by intro s; simp [crossings]
    simp only [hw, hc, Finset.filter_const]
    unfold W
    by_cases h : x = 0 ∧ c = 0
    · have hφ : φ x c = 0 := by unfold φ; split_ifs <;> omega
      have hp : (0 = x ∧ c ≤ 0) := by omega
      simp [hφ, hp]
    · have hφ : φ x c ≠ 0 := by unfold φ; split_ifs <;> omega
      simp [hφ]
      omega
  | m + 1, x, c => by
    rw [card_step, h_eq m, h_eq m, W_succ]
    rcases φ_step x c with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
    · have e1 : φ (0 - 1) (if (0 : ℤ) = 1 then 0 - 1 else 0) = 1 := by norm_num [φ]
      have e2 : φ (0 + 1) (if (0 : ℤ) = 0 then 0 - 1 else 0) = 1 := by norm_num [φ]
      have e3 : φ 0 0 = 0 := by norm_num [φ]
      rw [e1, e2, e3]
      norm_num
      rw [W_neg]

end WGBridge

open OMA.S_arxiv_2212_00534 WGBridge Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534.main := by
  intro n k hn hk
  have hnum : (univ.filter fun s : Fin (2 * n) → Bool =>
      walkPos s (2 * n) = 0 ∧ 2 * k ≤ crossings s).card = W (2 * n) (2 * (k : ℤ)) := by
    rw [h_eq]; congr 1; unfold φ; split_ifs <;> omega
  have hden : (univ.filter fun s : Fin (2 * n) → Bool => walkPos s (2 * n) = 0).card =
      (2 * n).choose n := by
    have := h_eq (2 * n) 0 0
    simp only [zero_le, and_true] at this
    rw [this]
    have h0 : φ 0 0 = 2 * (n : ℤ) - ((2 * n : ℕ) : ℤ) := by
      norm_num [φ]
    rw [h0, W_choose]
  unfold condProb
  rw [hnum, hden]
  have hpos : (0 : ℚ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  constructor
  · gcongr
    by_cases hkn : k ≤ n
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hl := lower n j hkn
      have hc : (2 * n - 2 * (j + 1)).choose n =
          W (2 * n - 2 * (j + 1)) (2 * ((j + 1 : ℕ) : ℤ)) := by
        rw [← W_choose]; congr 1; push_cast; omega
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      rw [hc]
      exact_mod_cast hl
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n - 2 * k < n)]
      simp
  · gcongr
    by_cases hkn : k ≤ n
    · have hu := upper n k hkn
      have hc : (2 * n - k).choose n = W (2 * n - k) (k : ℤ) := by
        rw [← W_choose]; congr 1; push_cast; omega
      rw [hc]
      exact_mod_cast hu
    · rw [W_zero_of_gt _ _ (by push_cast; omega)]
      simp
