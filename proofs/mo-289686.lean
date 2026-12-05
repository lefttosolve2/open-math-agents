import OMAStatements.S_mo_289686
import Mathlib

-- Problem: Number of permutations in a set in an algorithm
-- Upstream: formal-conjectures statements/mo-289686.lean:0 (declaration OMA.S_mo_289686.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

noncomputable section
namespace OMA.S_mo_289686
open Filter
open scoped Topology

/-- Mahonian numbers, indexed by an integer inversion count. -/
def M : ℕ → ℤ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | m+1, j => ∑ r ∈ Finset.range (m+1), M m (j - r)

/-- Rank of the second letter `b` among the letters different from the first letter `a`. -/
def L2 (a b : ℕ) : ℕ := if a < b then b - 1 else b

/-- The pending set while level `k` is being processed and `P` (a lexicographic prefix of the
level) has already been processed. -/
def State (n k : ℕ) (P : Set Word) : Set Word := (level n k \ P) ∪ {v | ∃ u ∈ P, Up u v}

/-- `P` is a lexicographic initial segment of level `k`. -/
def IsInit (n k : ℕ) (P : Set Word) : Prop :=
  P ⊆ level n k ∧ ∀ u ∈ P, ∀ v ∈ level n k, v ≤ u → v ∈ P
-- BLOCK A1

theorem A1_M_neg (m : ℕ) (j : ℤ) (h : j < 0) : M m j = 0 := by
  induction m generalizing j with
  | zero =>
    simp only [M]
    rw [if_neg (by omega)]
  | succ m ih =>
    simp only [M]
    apply Finset.sum_eq_zero
    intro r _
    apply ih
    omega

theorem M_pos (m : ℕ) (j : ℤ) (h0 : 0 ≤ j) (h1 : 2 * j ≤ (m : ℤ) * ((m : ℤ) - 1)) :
    0 < M m j := by
  induction m generalizing j with
  | zero =>
    have hj : j = 0 := by push_cast at h1; omega
    subst hj
    simp [M]
  | succ m ih =>
    rw [M]
    by_cases hj : j ≤ m
    · apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨j.toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · have e : j - ((j.toNat : ℕ) : ℤ) = 0 := by omega
        rw [e]
        apply ih 0 le_rfl
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          simp
        · have : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
          have : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := mul_nonneg (by positivity) this
          linarith
    · apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨m, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · apply ih
        · omega
        · push_cast at h1
          nlinarith

theorem A1_cb (f g : ℤ → ℤ) (T : Finset ℤ)
    (hf : ∀ i1 i2 r1 r2 : ℤ, i1 ≤ i2 → r1 ≤ r2 →
      f (i1 - r2) * f (i2 - r1) ≤ f (i1 - r1) * f (i2 - r2))
    (hg : ∀ r1 r2 k1 k2 : ℤ, r1 ≤ r2 → k1 ≤ k2 →
      g (r1 - k2) * g (r2 - k1) ≤ g (r1 - k1) * g (r2 - k2))
    (i1 i2 k1 k2 : ℤ) (hi : i1 ≤ i2) (hk : k1 ≤ k2) :
    (∑ r ∈ T, f (i1 - r) * g (r - k2)) * (∑ r ∈ T, f (i2 - r) * g (r - k1)) ≤
      (∑ r ∈ T, f (i1 - r) * g (r - k1)) * (∑ r ∈ T, f (i2 - r) * g (r - k2)) := by
  set D : ℤ := ∑ a ∈ T, ∑ b ∈ T,
    (f (i1 - a) * f (i2 - b)) * (g (a - k1) * g (b - k2) - g (a - k2) * g (b - k1)) with hD
  have h1 : (∑ r ∈ T, f (i1 - r) * g (r - k1)) * (∑ r ∈ T, f (i2 - r) * g (r - k2)) -
      (∑ r ∈ T, f (i1 - r) * g (r - k2)) * (∑ r ∈ T, f (i2 - r) * g (r - k1)) = D := by
    rw [hD, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h2 : D = ∑ a ∈ T, ∑ b ∈ T,
      (f (i1 - b) * f (i2 - a)) * (g (b - k1) * g (a - k2) - g (b - k2) * g (a - k1)) := by
    rw [hD, Finset.sum_comm]
  have h3 : D + D = ∑ a ∈ T, ∑ b ∈ T,
      (f (i1 - a) * f (i2 - b) - f (i1 - b) * f (i2 - a)) *
        (g (a - k1) * g (b - k2) - g (a - k2) * g (b - k1)) := by
    conv_lhs => arg 2; rw [h2]
    rw [hD, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h4 : 0 ≤ D + D := by
    rw [h3]
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    rcases le_total a b with hab | hab
    · apply mul_nonneg
      · have := hf i1 i2 a b hi hab
        linarith
      · have := hg a b k1 k2 hab hk
        linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · have := hf i1 i2 b a hi hab
        linarith
      · have := hg b a k1 k2 hab hk
        linarith
  linarith

theorem A1_box_tp2 (m : ℕ) (r1 r2 k1 k2 : ℤ) (hr : r1 ≤ r2) (hk : k1 ≤ k2) :
    (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) (r1 - k2) *
      (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) (r2 - k1) ≤
    (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) (r1 - k1) *
      (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) (r2 - k2) := by
  simp only
  split_ifs <;> (try norm_num) <;> omega

theorem A1_reindex (f : ℤ → ℤ) (m : ℕ) (lo hi k i : ℤ) (hlo : lo ≤ k) (hhi : k + m ≤ hi) :
    ∑ n ∈ Finset.range (m + 1), f (i - k - n) =
      ∑ r ∈ Finset.Icc lo hi, f (i - r) *
        (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) (r - k) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun n : ℕ => k + (n : ℤ)) (fun r : ℤ => (r - k).toNat)
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    simp only [Finset.mem_range]
    omega
  · intro n _
    simp
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    omega
  · intro n _
    congr 1
    ring

theorem A1_tp2 (m : ℕ) : ∀ i1 i2 r1 r2 : ℤ, i1 ≤ i2 → r1 ≤ r2 →
    (M m (i1 - r2) : ℤ) * (M m (i2 - r1) : ℤ) ≤ (M m (i1 - r1) : ℤ) * (M m (i2 - r2) : ℤ) := by
  induction m with
  | zero =>
    intro i1 i2 r1 r2 hi hr
    simp only [M]
    split_ifs <;> (try norm_num) <;> omega
  | succ m ih =>
    intro i1 i2 k1 k2 hi hk
    have e : ∀ i k : ℤ, k1 ≤ k → k ≤ k2 →
        (M (m + 1) (i - k) : ℤ) = ∑ r ∈ Finset.Icc k1 (k2 + m), (M m (i - r) : ℤ) *
          (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) (r - k) := by
      intro i k hk1 hk2
      rw [← A1_reindex (fun x => (M m x : ℤ)) m k1 (k2 + m) k i hk1 (by omega)]
      simp only [M]
      push_cast
      rfl
    rw [e i1 k2 hk le_rfl, e i2 k1 le_rfl hk, e i1 k1 le_rfl hk, e i2 k2 hk le_rfl]
    exact A1_cb (fun x => (M m x : ℤ))
      (fun y : ℤ => if 0 ≤ y ∧ y ≤ (m : ℤ) then (1 : ℤ) else 0) _ ih (A1_box_tp2 m)
      i1 i2 k1 k2 hi hk

theorem M_logconcave (m : ℕ) (j : ℤ) : M m (j - 1) * M m (j + 1) ≤ M m j ^ 2 := by
  have h := A1_tp2 m j (j + 1) 0 1 (by omega) (by omega)
  simp only [sub_zero, add_sub_cancel_right] at h
  rw [sq]
  exact_mod_cast h


-- BLOCK A2

theorem A2_M_succ (m : ℕ) (j : ℤ) : M (m + 1) j = ∑ r ∈ Finset.range (m + 1), M m (j - r) := by
  rfl

theorem A2_two_L (m : ℕ) : 2 * ((m : ℤ) * ((m : ℤ) - 1) / 2) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 1) := (Int.even_mul_pred_self (m : ℤ)).two_dvd
  exact Int.mul_ediv_cancel' h

theorem A2_L_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) * ((m : ℤ) - 1) / 2 + m := by
  have h : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) * ((m : ℤ) - 1) + m * 2 := by
    push_cast
    ring
  rw [h, Int.add_mul_ediv_right _ _ (by norm_num)]

theorem M_zero_of_neg (m : ℕ) (j : ℤ) (h : j < 0) : M m j = 0 := by
  induction m generalizing j with
  | zero =>
    simp only [M]
    rw [if_neg (by omega)]
  | succ m ih =>
    rw [A2_M_succ]
    apply Finset.sum_eq_zero
    intro r _
    exact ih _ (by omega)

theorem M_zero_of_gt (m : ℕ) (j : ℤ) (h : (m : ℤ) * ((m : ℤ) - 1) < 2 * j) : M m j = 0 := by
  induction m generalizing j with
  | zero =>
    simp only [M]
    rw [if_neg (by push_cast at h; omega)]
  | succ m ih =>
    rw [A2_M_succ]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_range] at hr
    apply ih
    have hr' : (r : ℤ) ≤ m := by omega
    push_cast at h
    nlinarith

theorem A2_zero_gt (m : ℕ) (j : ℤ) (h : (m : ℤ) * ((m : ℤ) - 1) / 2 < j) : M m j = 0 := by
  apply M_zero_of_gt
  have := A2_two_L m
  omega

theorem M_symm (m : ℕ) (j : ℤ) : M m j = M m ((m : ℤ) * ((m : ℤ) - 1) / 2 - j) := by
  induction m generalizing j with
  | zero =>
    simp only [M]
    push_cast
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg hj, if_neg (by omega)]
  | succ m ih =>
    rw [A2_L_succ, A2_M_succ, A2_M_succ]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    rw [ih (j - _)]
    congr 1
    have : ((m + 1 - 1 - r : ℕ) : ℤ) = (m : ℤ) - r := by omega
    rw [this]
    ring

theorem A2_shift (m : ℕ) (φ : ℤ → ℤ) :
    ∑ j ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2 + m), φ j * (M (m + 1) j : ℤ) =
      ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2),
        φ (i + r) * (M m i : ℤ) := by
  simp only [A2_M_succ, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  rw [← Finset.sum_subset (s₁ := Finset.Icc (r : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2 + r))]
  · apply Finset.sum_nbij' (fun j : ℤ => j - (r : ℤ)) (fun i : ℤ => i + (r : ℤ))
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a _
      simp
    · intro a _
      simp
    · intro a _
      simp
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    have : M m (x - r) = 0 := by
      by_cases h0 : x - r < 0
      · exact M_zero_of_neg m _ h0
      · apply A2_zero_gt
        omega
    rw [this]
    simp

theorem M_sum (m : ℕ) :
    ∑ j ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2), (M m j : ℤ) = (m.factorial : ℤ) := by
  induction m with
  | zero =>
    simp [M]
  | succ m ih =>
    rw [A2_L_succ]
    have h := A2_shift m (fun _ => 1)
    simp only [one_mul] at h
    rw [h, ih, Finset.sum_const, Finset.card_range, Nat.factorial_succ]
    push_cast
    ring

theorem A2_lin (n : ℕ) (c : ℤ) :
    ∑ r ∈ Finset.range n, (4 * (r : ℤ) - c) = 2 * n * (n - 1) - c * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem A2_quad (n : ℕ) (c : ℤ) :
    3 * ∑ r ∈ Finset.range n, (4 * (r : ℤ) - c) ^ 2 =
      8 * (n - 1) * n * (2 * n - 1) - 12 * c * n * (n - 1) + 3 * c ^ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem M_var (m : ℕ) :
    9 * ∑ j ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2),
        (4 * j - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 * (M m j : ℤ) =
      2 * (m.factorial : ℤ) * m * ((m : ℤ) - 1) * (2 * m + 5) := by
  induction m with
  | zero =>
    simp [M]
  | succ m ih =>
    rw [A2_L_succ]
    rw [A2_shift m (fun j => (4 * j - ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) ^ 2)]
    have key : ∀ r : ℕ,
        ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2),
          (4 * (i + (r : ℤ)) - ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) ^ 2 * (M m i : ℤ) =
        ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2),
          (4 * i - (m : ℤ) * ((m : ℤ) - 1)) ^ 2 * (M m i : ℤ)
        + (4 * (r : ℤ) - 2 * m) * (2 * ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2),
          (4 * i - (m : ℤ) * ((m : ℤ) - 1)) * (M m i : ℤ))
        + (4 * (r : ℤ) - 2 * m) ^ 2 *
          ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * ((m : ℤ) - 1) / 2), (M m i : ℤ) := by
      intro r
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    simp only [key]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Finset.sum_mul, ← Finset.sum_mul, A2_lin, M_sum, nsmul_eq_mul]
    have hq := A2_quad (m + 1) (2 * m)
    rw [Nat.factorial_succ]
    push_cast at hq ⊢
    linear_combination ((m : ℤ) + 1) * ih + 3 * (m.factorial : ℤ) * hq


-- BLOCK A3

/-- One step of the ratio monotonicity for a log-concave sequence with interval support. -/
theorem A3_step (p : ℤ → ℝ) (L : ℕ)
    (hnn : ∀ j, 0 ≤ p j) (hlc : ∀ j, p (j - 1) * p (j + 1) ≤ p j ^ 2)
    (hpos : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) → 0 < p j) (hneg : ∀ j, j < 0 → p j = 0)
    (hgt : ∀ j, (L : ℤ) < j → p j = 0) :
    ∀ n : ℕ, ∀ i : ℤ, p (i - 1) * p (i + n + 1) ≤ p i * p (i + n) := by
  intro n
  induction n with
  | zero =>
    intro i
    have h := hlc i
    simpa [sq] using h
  | succ n ih =>
    intro i
    have e3 : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by push_cast; ring
    rw [e3]
    by_cases h1 : i - 1 < 0
    · rw [hneg _ h1, zero_mul]; exact mul_nonneg (hnn _) (hnn _)
    by_cases h2 : (L : ℤ) < i + n + 1 + 1
    · rw [hgt _ h2, mul_zero]; exact mul_nonneg (hnn _) (hnn _)
    rw [not_lt] at h1 h2
    have hp : 0 < p (i + n) := hpos (i + n) (by omega) (by omega)
    have h3 := ih i
    have h4 := hlc (i + n + 1)
    have e1 : i + (n : ℤ) + 1 - 1 = i + n := by ring
    rw [e1] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (hnn (i - 1))
    have h6 := mul_le_mul_of_nonneg_right h3 (hnn (i + n + 1))
    have h7 : p (i - 1) * p (i + n + 1 + 1) * p (i + n) ≤ p i * p (i + n + 1) * p (i + n) := by
      nlinarith
    exact le_of_mul_le_mul_right h7 hp

/-- Chord inequality: p a * p d ≤ p b * p c when a ≤ b ≤ c and a + d = b + c. -/
theorem A3_quad (p : ℤ → ℝ) (L : ℕ)
    (hnn : ∀ j, 0 ≤ p j) (hlc : ∀ j, p (j - 1) * p (j + 1) ≤ p j ^ 2)
    (hpos : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) → 0 < p j) (hneg : ∀ j, j < 0 → p j = 0)
    (hgt : ∀ j, (L : ℤ) < j → p j = 0) :
    ∀ a b c d : ℤ, a ≤ b → b ≤ c → a + d = b + c → p a * p d ≤ p b * p c := by
  have hstep := A3_step p L hnn hlc hpos hneg hgt
  have hchain : ∀ k : ℕ, ∀ b c : ℤ, b ≤ c → p (b - k) * p (c + k) ≤ p b * p c := by
    intro k
    induction k with
    | zero => intro b c _; simp
    | succ k ih =>
      intro b c hbc
      have h1 := hstep ((c + k - (b - k)).toNat) (b - k)
      have e : (((c + k - (b - k)).toNat : ℕ) : ℤ) = c + k - (b - k) :=
        Int.toNat_of_nonneg (by omega)
      rw [e] at h1
      have e1 : b - k + (c + k - (b - k)) = c + k := by ring
      rw [e1] at h1
      have e2 : b - ((k + 1 : ℕ) : ℤ) = b - k - 1 := by push_cast; ring
      have e3 : c + ((k + 1 : ℕ) : ℤ) = c + k + 1 := by push_cast; ring
      rw [e2, e3]
      exact h1.trans (ih b c hbc)
  intro a b c d hab hbc habcd
  have h := hchain (b - a).toNat b c hbc
  have e : (((b - a).toNat : ℕ) : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  rw [e] at h
  have e1 : b - (b - a) = a := by ring
  have e2 : c + (b - a) = d := by omega
  rw [e1, e2] at h
  exact h

theorem A3_Icc_range (L : ℕ) (h : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) L, h i = ∑ n ∈ Finset.range (L + 1), h n := by
  refine Finset.sum_nbij' (fun i => i.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Icc]
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro n _
    simp
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1
    omega

theorem A3_split (L c : ℕ) (hc : c ≤ L) (h : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) L, h i =
      ∑ t ∈ Finset.range (c + 1), h ((c : ℤ) - t) +
        ∑ m ∈ Finset.range (L - c), h ((c : ℤ) + 1 + m) := by
  rw [A3_Icc_range]
  have e : L + 1 = (c + 1) + (L - c) := by omega
  rw [e, Finset.sum_range_add]
  have hl : ∑ x ∈ Finset.range (c + 1), h (x : ℤ) =
      ∑ t ∈ Finset.range (c + 1), h ((c : ℤ) - t) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_range] at ht
    congr 1
    omega
  have hr : ∑ x ∈ Finset.range (L - c), h (((c + 1 + x : ℕ)) : ℤ) =
      ∑ m ∈ Finset.range (L - c), h ((c : ℤ) + 1 + m) := by
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring_nf
  rw [hl, hr]

theorem A3_shift (G : ℕ → ℝ) (N w : ℕ) (hG : ∀ t, N ≤ t → G t = 0) :
    ∑ x ∈ Finset.range N, G (w + x) =
      ∑ t ∈ Finset.range N, G t - ∑ t ∈ Finset.range w, G t := by
  have h1 := Finset.sum_range_add G w N
  have h2 := Finset.sum_range_add G N w
  have h3 : ∑ x ∈ Finset.range w, G (N + x) = 0 :=
    Finset.sum_eq_zero (fun x _ => hG _ (by omega))
  rw [Nat.add_comm N w, h3, add_zero] at h2
  linarith

theorem A3_sum_le_card (n : ℕ) (g : ℕ → ℝ) (B : ℝ) (hg : ∀ t, t < n → g t ≤ B) :
    ∑ t ∈ Finset.range n, g t ≤ n * B := by
  have h : ∑ t ∈ Finset.range n, g t ≤ ∑ t ∈ Finset.range n, B :=
    Finset.sum_le_sum (fun t ht => hg t (Finset.mem_range.mp ht))
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

theorem A3_card_le_sum (n : ℕ) (g : ℕ → ℝ) (B : ℝ) (hg : ∀ t, t < n → B ≤ g t) :
    n * B ≤ ∑ t ∈ Finset.range n, g t := by
  have h : ∑ t ∈ Finset.range n, B ≤ ∑ t ∈ Finset.range n, g t :=
    Finset.sum_le_sum (fun t ht => hg t (Finset.mem_range.mp ht))
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

theorem flat_abstract : ∃ K : ℝ, 0 < K ∧ ∀ (p : ℤ → ℝ) (L : ℕ),
    (∀ j, 0 ≤ p j) →
    (∀ j, p (j - 1) * p (j + 1) ≤ p j ^ 2) →
    (∀ j, 0 ≤ j → j ≤ L → 0 < p j) →
    (∀ j, j < 0 → p j = 0) →
    (∀ j, (L : ℤ) < j → p j = 0) →
    (∀ j, p j = p (L - j)) →
    ∀ W : ℕ, 1 ≤ W →
    ∃ q : ℝ, (∀ i, p i ≤ q) ∧ ∀ j : ℤ, |2 * j - L| ≤ 2 * W →
      (q - p j) ^ 2 * (∑ i ∈ Finset.Icc (0 : ℤ) L, (2 * i - L) ^ 2 * p i) ≤
        K * W ^ 2 * (∑ i ∈ Finset.Icc (0 : ℤ) L, p i) * q ^ 2 := by
  refine ⟨2048, by norm_num, ?_⟩
  intro p L hnn hlc hpos0 hneg hgt hs W hW
  have hpos : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) → 0 < p j := by
    intro j h0 h1
    have h := hpos0 j.toNat (Nat.zero_le _) (by omega)
    rwa [Int.toNat_of_nonneg h0] at h
  have hq4 := A3_quad p L hnn hlc hpos hneg hgt
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ, c = L / 2 := ⟨_, rfl⟩
  have hc1 : 2 * c ≤ L := by omega
  have hc2 : L ≤ 2 * c + 1 := by omega
  have hc1r : 2 * (c : ℝ) ≤ L := by exact_mod_cast hc1
  have hc2r : (L : ℝ) ≤ 2 * c + 1 := by exact_mod_cast hc2
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, p (c : ℤ) = q := ⟨_, rfl⟩
  have hq : 0 < q := by rw [← hq_def]; exact hpos _ (by omega) (by omega)
  -- the maximum is at the center
  have hle : ∀ i, p i ≤ q := by
    intro i
    have hsq : p i * p i ≤ q * q := by
      rcases le_total i ((L : ℤ) - i) with h | h
      · have h' := hq4 i c ((L : ℤ) - c) ((L : ℤ) - i) (by omega) (by omega) (by ring)
        rwa [← hs i, ← hs (c : ℤ), hq_def] at h'
      · have h' := hq4 ((L : ℤ) - i) c ((L : ℤ) - c) i (by omega) (by omega) (by ring)
        rwa [← hs i, ← hs (c : ℤ), hq_def, mul_comm] at h'
    nlinarith [hnn i, hq]
  refine ⟨q, hle, ?_⟩
  intro j hj
  have hj' := abs_le.mp hj
  -- the left half, read from the center
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ t, f t = p ((c : ℤ) - t) := ⟨_, fun t => rfl⟩
  have hf0 : ∀ t, 0 ≤ f t := fun t => by rw [hf]; exact hnn _
  have hfq : ∀ t, f t ≤ q := fun t => by rw [hf]; exact hle _
  have hfN : ∀ t, c + 1 ≤ t → f t = 0 := fun t ht => by rw [hf]; exact hneg _ (by omega)
  have hf00 : f 0 = q := by rw [hf, ← hq_def]; simp
  have hF3 : ∀ x y : ℕ, f (x + y) * q ≤ f x * f y := by
    intro x y
    rw [hf, hf, hf, ← hq_def]
    rcases le_total x y with h | h
    · have h' := hq4 ((c : ℤ) - ((x + y : ℕ) : ℤ)) ((c : ℤ) - y) ((c : ℤ) - x) c
        (by push_cast; omega) (by omega) (by push_cast; ring)
      linarith
    · have h' := hq4 ((c : ℤ) - ((x + y : ℕ) : ℤ)) ((c : ℤ) - x) ((c : ℤ) - y) c
        (by push_cast; omega) (by omega) (by push_cast; ring)
      linarith
  -- window lower bound
  have hmj : f W ≤ p j := by
    rw [hf]
    have hsq : p ((c : ℤ) - W) * p ((c : ℤ) - W) ≤ p j * p j := by
      rcases le_total j ((L : ℤ) - j) with h | h
      · have h' := hq4 ((c : ℤ) - W) j ((L : ℤ) - j) ((L : ℤ) - ((c : ℤ) - W))
          (by omega) h (by ring)
        rwa [← hs j, ← hs ((c : ℤ) - W)] at h'
      · have h' := hq4 ((c : ℤ) - W) ((L : ℤ) - j) j ((L : ℤ) - ((c : ℤ) - W))
          (by omega) h (by ring)
        rwa [← hs j, ← hs ((c : ℤ) - W), mul_comm (p j)] at h'
    nlinarith [hnn j, hnn ((c : ℤ) - W)]
  -- sums
  have hsplitS := A3_split L c (by omega) (fun i => p i)
  have hsplitV := A3_split L c (by omega) (fun i : ℤ => (2 * (i : ℝ) - L) ^ 2 * p i)
  beta_reduce at hsplitS hsplitV
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, ∑ t ∈ Finset.range (c + 1), f t = A0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      ∑ t ∈ Finset.range (c + 1), ((t : ℝ) + 1) ^ 2 * f t = D := ⟨_, rfl⟩
  have hS : A0 ≤ ∑ i ∈ Finset.Icc (0 : ℤ) L, p i := by
    rw [hsplitS, ← hA0]
    have h1 : ∑ t ∈ Finset.range (c + 1), p ((c : ℤ) - t) =
        ∑ t ∈ Finset.range (c + 1), f t := Finset.sum_congr rfl (fun t _ => (hf t).symm)
    have h2 : 0 ≤ ∑ m ∈ Finset.range (L - c), p ((c : ℤ) + 1 + m) :=
      Finset.sum_nonneg (fun m _ => hnn _)
    linarith
  have hV : ∑ i ∈ Finset.Icc (0 : ℤ) L, (2 * (i : ℝ) - L) ^ 2 * p i ≤ 8 * D := by
    rw [hsplitV]
    have h1 : ∑ t ∈ Finset.range (c + 1), (2 * (((c : ℤ) - t : ℤ) : ℝ) - L) ^ 2 * p ((c : ℤ) - t)
        ≤ ∑ t ∈ Finset.range (c + 1), 4 * (((t : ℝ) + 1) ^ 2 * f t) := by
      apply Finset.sum_le_sum
      intro t _
      rw [hf]
      push_cast
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hX : (2 * ((c : ℝ) - t) - L) ^ 2 ≤ 4 * ((t : ℝ) + 1) ^ 2 := by
        nlinarith
      have := mul_le_mul_of_nonneg_right hX (hnn ((c : ℤ) - t))
      linarith
    have h2 : ∑ m ∈ Finset.range (L - c),
        (2 * (((c : ℤ) + 1 + m : ℤ) : ℝ) - L) ^ 2 * p ((c : ℤ) + 1 + m)
        ≤ ∑ m ∈ Finset.range (L - c), 4 * (((m : ℝ) + 1) ^ 2 * f m) := by
      apply Finset.sum_le_sum
      intro m _
      rw [hf]
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hX : (2 * ((c : ℝ) + 1 + m) - L) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
        nlinarith
      have hr : p ((c : ℤ) + 1 + m) ≤ p ((c : ℤ) - m) := by
        have h' := hq4 ((L : ℤ) - ((c : ℤ) + 1 + m)) ((c : ℤ) - m) ((L : ℤ) - ((c : ℤ) - m))
          ((c : ℤ) + 1 + m) (by omega) (by omega) (by ring)
        rw [← hs ((c : ℤ) + 1 + m), ← hs ((c : ℤ) - m)] at h'
        nlinarith [hnn ((c : ℤ) + 1 + m), hnn ((c : ℤ) - m)]
      have := mul_le_mul hX hr (hnn _) (by positivity)
      linarith
    have h3 : ∑ m ∈ Finset.range (L - c), 4 * (((m : ℝ) + 1) ^ 2 * f m)
        ≤ ∑ m ∈ Finset.range (c + 1), 4 * (((m : ℝ) + 1) ^ 2 * f m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun m _ _ => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hf0 m)))
    rw [← Finset.mul_sum, hD] at h1
    rw [← Finset.mul_sum] at h2
    rw [← Finset.mul_sum, ← Finset.mul_sum, hD] at h3
    linarith
  -- shifting
  have hshf : ∀ w : ℕ, ∑ x ∈ Finset.range (c + 1), f (w + x) =
      A0 - ∑ t ∈ Finset.range w, f t := by
    intro w
    rw [← hA0]
    exact A3_shift f (c + 1) w hfN
  have hshG : ∀ w : ℕ, ∑ x ∈ Finset.range (c + 1), ((w : ℝ) + x + 1) ^ 2 * f (w + x) =
      D - ∑ t ∈ Finset.range w, ((t : ℝ) + 1) ^ 2 * f t := by
    intro w
    rw [← hD]
    have h := A3_shift (fun t => ((t : ℝ) + 1) ^ 2 * f t) (c + 1) w
      (fun t ht => by simp only [hfN t ht, mul_zero])
    simp only [Nat.cast_add] at h
    exact h
  -- the width
  have hex : ∃ t, f t < q / 4 := ⟨c + 1, by rw [hfN (c + 1) le_rfl]; positivity⟩
  classical
  obtain ⟨w, hw1, hw2⟩ : ∃ w, f w < q / 4 ∧ ∀ t < w, q / 4 ≤ f t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => not_lt.mp (Nat.find_min hex ht)⟩
  have hwN : w ≤ c + 1 := by
    by_contra h
    have h' := hw2 (c + 1) (by omega)
    rw [hfN _ le_rfl] at h'
    linarith
  have hw0 : 1 ≤ w := by
    by_contra h
    have h0 : w = 0 := by omega
    rw [h0, hf00] at hw1
    linarith
  have hdecay : ∀ x, f (w + x) ≤ f x / 4 := by
    intro x
    have h1 := hF3 w x
    have h2 : f w * f x ≤ q / 4 * f x := mul_le_mul_of_nonneg_right hw1.le (hf0 x)
    have h3 : f (w + x) * q ≤ f x / 4 * q := by linarith
    exact le_of_mul_le_mul_right h3 hq
  have hA0up : 3 * A0 ≤ 4 * w * q := by
    have h1 := hshf w
    have h2 : ∑ x ∈ Finset.range (c + 1), f (w + x) ≤ ∑ x ∈ Finset.range (c + 1), f x / 4 :=
      Finset.sum_le_sum (fun x _ => hdecay x)
    rw [← Finset.sum_div, hA0] at h2
    have h3 := A3_sum_le_card w f q (fun t _ => hfq t)
    linarith
  have hA0low : w * q ≤ 4 * A0 := by
    have h1 := A3_card_le_sum w f (q / 4) (fun t ht => hw2 t ht)
    have h2 : ∑ t ∈ Finset.range w, f t ≤ ∑ t ∈ Finset.range (c + 1), f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hwN)
        (fun t _ _ => hf0 t)
    rw [hA0] at h2
    linarith
  have hDb : D ≤ 4 * w ^ 3 * q := by
    have h1 := hshG w
    have h2 : ∑ x ∈ Finset.range (c + 1), ((w : ℝ) + x + 1) ^ 2 * f (w + x) ≤
        ∑ x ∈ Finset.range (c + 1), ((w : ℝ) ^ 2 / 2 * f x + 1 / 2 * (((x : ℝ) + 1) ^ 2 * f x)) := by
      apply Finset.sum_le_sum
      intro x _
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have e1 := mul_le_mul_of_nonneg_left (hdecay x) (sq_nonneg ((w : ℝ) + x + 1))
      nlinarith [mul_nonneg (sq_nonneg ((w : ℝ) - x - 1)) (hf0 x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA0, hD] at h2
    have h3 := A3_sum_le_card w (fun t => ((t : ℝ) + 1) ^ 2 * f t) ((w : ℝ) ^ 2 * q)
      (by
        intro t ht
        have ht' : (t : ℝ) + 1 ≤ w := by exact_mod_cast ht
        have hsq : ((t : ℝ) + 1) ^ 2 ≤ (w : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht' 2
        exact mul_le_mul hsq (hfq t) (hf0 t) (sq_nonneg _))
    beta_reduce at h3
    have h4 := mul_le_mul_of_nonneg_left hA0up (sq_nonneg (w : ℝ))
    nlinarith
  have hmass : (q - f W) * A0 ≤ W * q ^ 2 := by
    have h1 := hshf W
    have h2 : q * ∑ x ∈ Finset.range (c + 1), f (W + x) ≤ f W * A0 := by
      rw [← hA0, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      have := hF3 W x
      linarith
    have h3 := A3_sum_le_card W f q (fun t _ => hfq t)
    have h4 := mul_le_mul_of_nonneg_left h3 hq.le
    rw [h1] at h2
    nlinarith
  -- combine
  generalize hVg : ∑ i ∈ Finset.Icc (0 : ℤ) L, (2 * (i : ℝ) - L) ^ 2 * p i = V at hV ⊢
  generalize hSg : ∑ i ∈ Finset.Icc (0 : ℤ) L, p i = S at hS ⊢
  have hVnn : 0 ≤ V := by
    rw [← hVg]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hnn i))
  have hV2 : V ≤ 32 * w ^ 3 * q := by linarith
  have e1 : 0 ≤ q - p j := by linarith [hle j]
  have e1' : q - p j ≤ q - f W := by linarith
  have e2 : (q - p j) ^ 2 ≤ (q - f W) ^ 2 := pow_le_pow_left₀ e1 e1' 2
  have hw0r : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have e3 : (q - f W) * w ≤ 4 * W * q := by
    have h1 : (q - f W) * (w * q) ≤ (q - f W) * (4 * A0) :=
      mul_le_mul_of_nonneg_left hA0low (by linarith)
    have h2 : (q - f W) * w * q ≤ 4 * W * q * q := by nlinarith
    exact le_of_mul_le_mul_right h2 hq
  have e4 : ((q - f W) * w) ^ 2 ≤ (4 * W * q) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hw0r) e3 2
  calc (q - p j) ^ 2 * V ≤ (q - f W) ^ 2 * (32 * w ^ 3 * q) :=
        mul_le_mul e2 hV2 hVnn (sq_nonneg _)
    _ = 32 * ((q - f W) * w) ^ 2 * (w * q) := by ring
    _ ≤ 32 * (4 * W * q) ^ 2 * (4 * A0) :=
        mul_le_mul (by linarith [e4]) hA0low (mul_nonneg hw0r hq.le) (by positivity)
    _ = 2048 * W ^ 2 * q ^ 2 * A0 := by ring
    _ ≤ 2048 * W ^ 2 * q ^ 2 * S := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2048 * W ^ 2 * S * q ^ 2 := by ring


-- BLOCK B

theorem B_fiber (l : List ℕ) (a : ℕ) (ha : a ∈ l) (Q : Word → Prop) [DecidablePred Q] :
    (((l.permutations.toFinset).filter Q).filter (fun w => w.headD 0 = a)).card =
      (((l.erase a).permutations.toFinset).filter (fun w => Q (a :: w))).card := by
  symm
  apply Finset.card_nbij' (List.cons a) List.tail
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      List.mem_permutations] at hw ⊢
    exact ⟨⟨(hw.1.cons a).trans (List.perm_cons_erase ha).symm, hw.2⟩, rfl⟩
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      List.mem_permutations] at hw ⊢
    obtain ⟨⟨hp, hq⟩, hh⟩ := hw
    cases w with
    | nil =>
      have h1 := hp.length_eq
      have h2 := List.length_pos_of_mem ha
      simp at h1
      omega
    | cons x w' =>
      simp only [List.headD_cons] at hh
      subst hh
      exact ⟨List.Perm.cons_inv (hp.trans (List.perm_cons_erase ha)), hq⟩
  · intro w _
    rfl
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      List.mem_permutations] at hw
    obtain ⟨⟨hp, _⟩, hh⟩ := hw
    cases w with
    | nil =>
      have h1 := hp.length_eq
      have h2 := List.length_pos_of_mem ha
      simp at h1
      omega
    | cons x w' =>
      simp only [List.headD_cons] at hh
      subst hh
      rfl

theorem B_inv_cons {l w : List ℕ} {a : ℕ} (h : (a :: w).Perm l) :
    invCount (a :: w) = (l.filter (fun x => x < a)).length + invCount w := by
  show (w.filter fun x => x < a).length + invCount w = _
  congr 1
  have := (h.filter (fun x => decide (x < a))).length_eq
  rw [List.filter_cons_of_neg (by simp)] at this
  exact this

theorem B_rank_sum (l : List ℕ) (hl : l.Nodup) (f : ℕ → ℕ) :
    ∑ a ∈ l.toFinset, f ((l.filter (fun x => x < a)).length) =
      ∑ r ∈ Finset.range l.length, f r := by
  have hr : ∀ a, (l.filter (fun x => x < a)).length =
      (l.toFinset.filter (fun x => x < a)).card := by
    intro a
    rw [← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1
    ext x
    simp
  have key : ∀ a ∈ l.toFinset, ∀ b ∈ l.toFinset, a < b →
      (l.filter (fun x => x < a)).length < (l.filter (fun x => x < b)).length := by
    intro a ha b hb h
    rw [hr, hr]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp only [Finset.mem_filter]; exact ⟨ha, h⟩, by simp⟩
    · intro x
      simp only [Finset.mem_filter]
      intro hx
      exact ⟨hx.1, hx.2.trans h⟩
  have hinj : Set.InjOn (fun a => (l.filter (fun x => x < a)).length) l.toFinset := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hab (key a ha b hb h).ne
    · exact absurd hab (key b hb a ha h).ne'
  rw [← Finset.sum_image hinj]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro r hr'
    simp only [Finset.mem_image] at hr'
    obtain ⟨a, ha, rfl⟩ := hr'
    rw [Finset.mem_range, hr, ← List.toFinset_card_of_nodup hl]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨a, ha, by simp⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range, List.toFinset_card_of_nodup hl]

theorem B_main (m : ℕ) : ∀ l : List ℕ, l.Nodup → l.length = m → ∀ j : ℤ,
    ((l.permutations.toFinset).filter (fun w => (invCount w : ℤ) = j)).card = M m j := by
  induction m with
  | zero =>
    intro l _ hlen j
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    have h0 : invCount [] = 0 := rfl
    simp only [List.permutations_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    by_cases hj : j = 0
    · subst hj
      rw [Finset.filter_singleton, if_pos (by simp [h0])]
      rfl
    · rw [Finset.filter_singleton, if_neg (by simp [h0]; exact Ne.symm hj)]
      simp [M, hj]
  | succ m ih =>
    intro l hl hlen j
    have hmaps : Set.MapsTo (fun w : Word => w.headD 0)
        ↑((l.permutations.toFinset).filter (fun w => (invCount w : ℤ) = j)) ↑l.toFinset := by
      intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
        Finset.mem_coe] at hw ⊢
      cases w with
      | nil =>
        have := hw.1.length_eq
        simp at this
        omega
      | cons x w' => exact hw.1.subset (by simp)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ a ∈ l.toFinset,
        (((l.permutations.toFinset).filter (fun w => (invCount w : ℤ) = j)).filter
          (fun w => w.headD 0 = a)).card =
          M m (j - ((l.filter (fun x => x < a)).length : ℕ)) := by
      intro a ha
      rw [List.mem_toFinset] at ha
      rw [B_fiber l a ha]
      rw [← ih (l.erase a) (hl.erase a) (by rw [List.length_erase_of_mem ha, hlen]; rfl)]
      congr 1
      apply Finset.filter_congr
      intro w hw
      simp only [List.mem_toFinset, List.mem_permutations] at hw
      rw [B_inv_cons ((hw.cons a).trans (List.perm_cons_erase ha).symm)]
      push_cast
      constructor <;> intro h <;> linarith
    rw [Finset.sum_congr rfl hfib, B_rank_sum l hl (fun r => M m (j - r)), hlen]
    rfl

theorem B_level_eq (n k : ℕ) : level n k =
    ↑((List.range n).permutations.toFinset.filter (fun w => (invCount w : ℤ) = (k : ℤ))) := by
  ext w
  simp [level, valid]

theorem level_finite (n k : ℕ) : (level n k).Finite := by
  rw [B_level_eq]
  exact Finset.finite_toSet _

theorem level_card (n k : ℕ) : Nat.card (level n k) = M n k := by
  rw [B_level_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact B_main n _ List.nodup_range List.length_range k

theorem B_range_rank (m a : ℕ) (h : a ≤ m) :
    ((List.range m).filter (fun x => x < a)).length = a := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have : ((List.range m).filter (fun x => x < a)).toFinset = Finset.range a := by
    ext x
    simp
    omega
  rw [this, Finset.card_range]

theorem B_erase_rank (m a b : ℕ) (ha : a < m) (hb : b < m) :
    (((List.range m).erase a).filter (fun x => x < b)).length = L2 a b := by
  have := ((List.perm_cons_erase (List.mem_range.2 ha)).filter
    (fun x => decide (x < b))).length_eq
  rw [B_range_rank m b hb.le] at this
  by_cases h : a < b
  · simp [h] at this
    simp [L2, h]
    omega
  · simp [h] at this
    simp [L2, h]
    omega

theorem level_card_split (n k : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    Nat.card {w : Word | w ∈ level (n + 2) k ∧ P (w.headD 0) (w.tail.headD 0)} =
      ∑ a ∈ Finset.range (n + 2), ∑ b ∈ (Finset.range (n + 2)).erase a,
        if P a b then M n ((k : ℤ) - a - L2 a b) else 0 := by
  have hset : {w : Word | w ∈ level (n + 2) k ∧ P (w.headD 0) (w.tail.headD 0)} =
      ↑(((List.range (n + 2)).permutations.toFinset).filter
        (fun w => invCount w = k ∧ P (w.headD 0) (w.tail.headD 0))) := by
    ext w
    simp [level, valid, and_assoc]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hmaps : Set.MapsTo (fun w : Word => w.headD 0)
      ↑(((List.range (n + 2)).permutations.toFinset).filter
        (fun w => invCount w = k ∧ P (w.headD 0) (w.tail.headD 0)))
      ↑(Finset.range (n + 2)) := by
    intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
      Finset.mem_coe] at hw ⊢
    cases w with
    | nil =>
      have := hw.1.length_eq
      simp at this
    | cons x w' =>
      have := hw.1.subset (List.mem_cons_self)
      simpa using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ∈ List.range (n + 2) := by simpa using ha
  rw [B_fiber _ a ha']
  have hmaps2 : Set.MapsTo (fun w : Word => w.headD 0)
      ↑((((List.range (n + 2)).erase a).permutations.toFinset).filter
        (fun w => invCount (a :: w) = k ∧ P ((a :: w).headD 0) ((a :: w).tail.headD 0)))
      ↑((Finset.range (n + 2)).erase a) := by
    intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
      Finset.mem_coe] at hw ⊢
    cases w with
    | nil =>
      have := hw.1.length_eq
      rw [List.length_erase_of_mem ha'] at this
      simp at this
    | cons x w' =>
      have := hw.1.subset (List.mem_cons_self)
      rw [List.Nodup.mem_erase_iff List.nodup_range] at this
      simpa using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps2]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : b ∈ (List.range (n + 2)).erase a := by
    rw [List.Nodup.mem_erase_iff List.nodup_range]
    simpa using hb
  have hbm : b < n + 2 := by simpa using (Finset.mem_erase.1 hb).2
  have ham : a < n + 2 := by simpa using ha
  rw [B_fiber _ b hb']
  split_ifs with hP
  · rw [← B_main n (((List.range (n + 2)).erase a).erase b)
      ((List.nodup_range.erase _).erase _)
      (by rw [List.length_erase_of_mem hb', List.length_erase_of_mem ha']; simp)
      ((k : ℤ) - a - L2 a b)]
    congr 1
    apply Finset.filter_congr
    intro w hw
    simp only [List.mem_toFinset, List.mem_permutations] at hw
    have h1 : (b :: w).Perm ((List.range (n + 2)).erase a) :=
      (hw.cons b).trans (List.perm_cons_erase hb').symm
    have h2 : (a :: b :: w).Perm (List.range (n + 2)) :=
      (h1.cons a).trans (List.perm_cons_erase ha').symm
    rw [B_inv_cons h2, B_inv_cons h1, B_range_rank _ _ ham.le, B_erase_rank _ _ _ ham hbm]
    simp only [List.headD_cons, List.tail_cons, hP, and_true]
    constructor <;> intro h <;> linarith
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    simp [hP]


-- BLOCK D

theorem D_invCount_cons (a : ℕ) (w : Word) :
    invCount (a :: w) = (w.filter fun x => x < a).length + invCount w := rfl

theorem D_invCount_append_perm (pre : Word) {s s' : Word} (h : s.Perm s') :
    invCount (pre ++ s) + invCount s' = invCount (pre ++ s') + invCount s := by
  induction pre with
  | nil => simp only [List.nil_append]; omega
  | cons x pre ih =>
    simp only [List.cons_append, D_invCount_cons]
    have : ((pre ++ s).filter fun y => y < x).length =
        ((pre ++ s').filter fun y => y < x).length :=
      ((List.Perm.append_left pre h).filter _).length_eq
    omega

theorem D_invCount_swap_core {a b : ℕ} (hab : a < b) (post : Word) :
    invCount (b :: a :: post) = invCount (a :: b :: post) + 1 := by
  simp only [D_invCount_cons, List.filter_cons, hab, not_lt.2 hab.le, decide_true, decide_false,
    if_true, List.length_cons]
  simp
  omega

theorem D_invCount_swap {a b : ℕ} (hab : a < b) (pre post : Word) :
    invCount (pre ++ b :: a :: post) = invCount (pre ++ a :: b :: post) + 1 := by
  have h1 := D_invCount_append_perm pre (List.Perm.swap a b post)
  have h2 := D_invCount_swap_core hab post
  omega

theorem D_perm_swap (a b : ℕ) (pre post : Word) :
    (pre ++ a :: b :: post).Perm (pre ++ b :: a :: post) :=
  List.Perm.append_left pre (List.Perm.swap b a post)

theorem Up_level {n k : ℕ} {u v : Word} (hu : u ∈ level n k) (h : Up u v) : v ∈ level n (k + 1) := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  have hu' : valid n (pre ++ a :: b :: post) ∧ invCount (pre ++ a :: b :: post) = k := hu
  have hp : (pre ++ a :: b :: post).Perm (List.range n) := hu'.1
  show valid n (pre ++ b :: a :: post) ∧ invCount (pre ++ b :: a :: post) = k + 1
  refine ⟨(D_perm_swap a b pre post).symm.trans hp, ?_⟩
  rw [D_invCount_swap hab, hu'.2]

theorem Up_heads {u v : Word} (h : Up u v) :
    v.headD 0 = u.headD 0 ∨ (v.tail.headD 0 = u.headD 0 ∧ u.headD 0 < v.headD 0) := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  cases pre with
  | nil => exact Or.inr ⟨rfl, hab⟩
  | cons x pre => exact Or.inl rfl

theorem D_invCount_eq_zero_iff (w : Word) : invCount w = 0 ↔ w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp [invCount]
  | cons a w ih =>
    rw [D_invCount_cons, List.pairwise_cons, ← ih, Nat.add_eq_zero_iff, List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    simp only [decide_eq_true_eq, not_lt]

theorem D_descent : ∀ w : Word, ¬ w.IsChain (· ≤ ·) →
    ∃ pre a b post, a < b ∧ w = pre ++ b :: a :: post
  | [], h => absurd List.isChain_nil h
  | [x], h => absurd (List.isChain_singleton x) h
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons] at h
    by_cases hxy : x ≤ y
    · have h' : ¬ (y :: t).IsChain (· ≤ ·) := fun h' => h ⟨hxy, h'⟩
      obtain ⟨pre, a, b, post, hab, he⟩ := D_descent (y :: t) h'
      exact ⟨x :: pre, a, b, post, hab, by rw [he]; rfl⟩
    · exact ⟨[], y, x, t, not_le.1 hxy, rfl⟩

theorem D_not_chain_of_pos {w : Word} (h : invCount w ≠ 0) : ¬ w.IsChain (· ≤ ·) := fun hc =>
  h ((D_invCount_eq_zero_iff w).2 (List.isChain_iff_pairwise.1 hc))

theorem D_down_of_split {n k : ℕ} {pre post : Word} {a b : ℕ} (hab : a < b)
    (hv : pre ++ b :: a :: post ∈ level n (k + 1)) :
    pre ++ a :: b :: post ∈ level n k ∧ Up (pre ++ a :: b :: post) (pre ++ b :: a :: post) := by
  have hv' : valid n (pre ++ b :: a :: post) ∧ invCount (pre ++ b :: a :: post) = k + 1 := hv
  have hp : (pre ++ b :: a :: post).Perm (List.range n) := hv'.1
  have hs := D_invCount_swap hab pre post
  refine ⟨?_, pre, a, b, post, hab, rfl, rfl⟩
  show valid n (pre ++ a :: b :: post) ∧ invCount (pre ++ a :: b :: post) = k
  exact ⟨(D_perm_swap a b pre post).trans hp, by omega⟩

theorem exists_down {n k : ℕ} {v : Word} (hv : v ∈ level n (k + 1)) :
    ∃ u ∈ level n k, Up u v := by
  have hv' : valid n v ∧ invCount v = k + 1 := hv
  have hpos : invCount v ≠ 0 := by rw [hv'.2]; omega
  obtain ⟨pre, a, b, post, hab, rfl⟩ := D_descent v (D_not_chain_of_pos hpos)
  obtain ⟨h1, h2⟩ := D_down_of_split hab hv
  exact ⟨_, h1, h2⟩

theorem exists_down_same_head {n k : ℕ} {v : Word} (hv : v ∈ level n (k + 1))
    (h : v.headD 0 < v.tail.headD 0) :
    ∃ u ∈ level n k, Up u v ∧ u.headD 0 = v.headD 0 := by
  have hv' : valid n v ∧ invCount v = k + 1 := hv
  rcases v with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [invCount] at hv'
  · simp [invCount] at hv'
  · have hxy : x < y := h
    have hnc : ¬ (y :: t).IsChain (· ≤ ·) := by
      intro hc
      apply D_not_chain_of_pos (w := x :: y :: t) (by omega)
      exact List.isChain_cons_cons.2 ⟨hxy.le, hc⟩
    obtain ⟨pre, a, b, post, hab, he⟩ := D_descent (y :: t) hnc
    rw [he] at hv ⊢
    obtain ⟨h1, h2⟩ := D_down_of_split (pre := x :: pre) hab hv
    exact ⟨_, h1, h2, rfl⟩

theorem exists_down_swap_head {n k : ℕ} {v : Word} (hv : v ∈ level n (k + 1))
    (h : v.tail.headD 0 < v.headD 0) :
    ∃ u ∈ level n k, Up u v ∧ u.headD 0 = v.tail.headD 0 := by
  have hv' : valid n v ∧ invCount v = k + 1 := hv
  rcases v with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [invCount] at hv'
  · simp [invCount] at hv'
  · have hyx : y < x := h
    obtain ⟨h1, h2⟩ := D_down_of_split (pre := []) (post := t) hyx hv
    exact ⟨_, h1, h2, rfl⟩

theorem lt_of_headD_lt {u v : Word} (hu : u ≠ []) (hv : v ≠ []) (h : u.headD 0 < v.headD 0) :
    u < v := by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  exact List.cons_lt_cons_iff.2 (Or.inl h)

theorem headD_le_of_le {u v : Word} (hu : u ≠ []) (hv : v ≠ []) (h : u ≤ v) :
    u.headD 0 ≤ v.headD 0 := by
  by_contra hc
  exact (not_lt.2 h) (lt_of_headD_lt hv hu (not_le.1 hc))

theorem level_zero (n : ℕ) : level n 0 = {List.range n} := by
  have hr : (List.range n).Pairwise (· ≤ ·) := List.pairwise_lt_range.imp le_of_lt
  ext w
  simp only [level, Set.mem_ofPred_eq, Set.mem_singleton_iff, valid]
  constructor
  · rintro ⟨hp, h0⟩
    have hs := (D_invCount_eq_zero_iff w).1 h0
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hs hr hp
  · rintro rfl
    exact ⟨List.Perm.refl _, (D_invCount_eq_zero_iff _).2 hr⟩

theorem level_mem_lt {n k : ℕ} {w : Word} (hw : w ∈ level n k) {x : ℕ} (hx : x ∈ w) : x < n := by
  have hw' : valid n w ∧ invCount w = k := hw
  have hp : w.Perm (List.range n) := hw'.1
  exact List.mem_range.1 (hp.subset hx)

theorem level_length {n k : ℕ} {w : Word} (hw : w ∈ level n k) : w.length = n := by
  have hw' : valid n w ∧ invCount w = k := hw
  have hp : w.Perm (List.range n) := hw'.1
  rw [hp.length_eq, List.length_range]

theorem D_invCount_le (w : Word) : 2 * invCount w ≤ w.length * (w.length - 1) := by
  induction w with
  | nil => simp [invCount]
  | cons a w ih =>
    rw [D_invCount_cons, List.length_cons]
    have h1 := List.length_filter_le (fun x => decide (x < a)) w
    have h2 : w.length * (w.length - 1) + 2 * w.length = (w.length + 1) * (w.length + 1 - 1) := by
      cases w.length with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega

theorem level_empty_of_gt {n k : ℕ} (hk : n * (n - 1) / 2 < k) : level n k = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have hl := level_length hw
  have hw' : valid n w ∧ invCount w = k := hw
  have h2 := D_invCount_le w
  rw [hl, hw'.2] at h2
  omega


-- BLOCK C

theorem C_firstIn_unique {A : Set Word} {u u' : Word} (h : firstIn A u) (h' : firstIn A u') :
    u = u' := by
  rcases h.2 u' h'.1 with h1 | ⟨h1, h2⟩
  · rcases h'.2 u h.1 with h3 | ⟨h3, _⟩ <;> omega
  · rcases h'.2 u h.1 with h3 | ⟨_, h4⟩
    · omega
    · exact le_antisymm h2 h4

theorem C_next_of_firstIn {A : Set Word} {u : Word} (h : firstIn A u) : next A = advance A u := by
  have hex : ∃ u, firstIn A u := ⟨u, h⟩
  unfold next
  rw [dif_pos hex]
  rw [C_firstIn_unique hex.choose_spec h]

theorem C_next_empty : next (∅ : Set Word) = ∅ := by
  have hex : ¬ ∃ u, firstIn (∅ : Set Word) u := by
    rintro ⟨u, hu, _⟩
    exact hu
  unfold next
  rw [dif_neg hex]

theorem C_cov_level (n k : ℕ) : {v | ∃ u ∈ level n k, Up u v} = level n (k + 1) := by
  ext v
  constructor
  · rintro ⟨u, hu, huv⟩
    exact Up_level hu huv
  · intro hv
    exact exists_down hv

theorem C_state_empty (n k : ℕ) : State n k ∅ = level n k := by
  ext v
  simp [State]

theorem C_state_full (n k : ℕ) : State n k (level n k) = State n (k + 1) ∅ := by
  rw [C_state_empty]
  unfold State
  rw [Set.sdiff_self, Set.empty_union]
  exact C_cov_level n k

theorem C_isInit_empty (n k : ℕ) : IsInit n k ∅ :=
  ⟨Set.empty_subset _, fun u hu => absurd hu (Set.notMem_empty u)⟩

theorem C_isInit_full (n k : ℕ) : IsInit n k (level n k) :=
  ⟨subset_rfl, fun _ _ _ hv _ => hv⟩

theorem C_step {n k : ℕ} {P : Set Word} (hP : IsInit n k P) {u : Word} (hu : u ∈ level n k)
    (huP : u ∉ P) (hmin : ∀ v ∈ level n k, v ∉ P → u ≤ v) :
    next (State n k P) = State n k (insert u P) ∧ IsInit n k (insert u P) := by
  have hcov : ∀ v, (∃ w ∈ P, Up w v) → v ∈ level n (k + 1) := by
    rintro v ⟨w, hw, hwv⟩
    exact Up_level (hP.1 hw) hwv
  have hfirst : firstIn (State n k P) u := by
    refine ⟨Or.inl ⟨hu, huP⟩, ?_⟩
    rintro v (⟨hv, hvP⟩ | hv)
    · right
      exact ⟨by rw [hu.2, hv.2], hmin v hv hvP⟩
    · left
      have h1 := (hcov v hv).2
      rw [hu.2, h1]
      omega
  refine ⟨?_, ?_⟩
  · rw [C_next_of_firstIn hfirst]
    have hne : ∀ v, (∃ w ∈ P, Up w v) → v ≠ u := by
      intro v hv hvu
      have h1 := (hcov v hv).2
      rw [hvu, hu.2] at h1
      omega
    ext v
    constructor
    · rintro (⟨(⟨hv, hvP⟩ | hv), hvu⟩ | hv)
      · exact Or.inl ⟨hv, fun h => h.elim (fun h => hvu h) (fun h => hvP h)⟩
      · obtain ⟨w, hw, hwv⟩ := hv
        exact Or.inr ⟨w, Or.inr hw, hwv⟩
      · exact Or.inr ⟨u, Or.inl rfl, hv⟩
    · rintro (⟨hv, hvP⟩ | ⟨w, hw, hwv⟩)
      · exact Or.inl ⟨Or.inl ⟨hv, fun h => hvP (Or.inr h)⟩, fun h => hvP (Or.inl h)⟩
      · rcases hw with rfl | hw
        · exact Or.inr hwv
        · exact Or.inl ⟨Or.inr ⟨w, hw, hwv⟩, hne v ⟨w, hw, hwv⟩⟩
  · refine ⟨Set.insert_subset hu hP.1, ?_⟩
    rintro w hw v hv hvw
    rcases hw with rfl | hw
    · by_cases hvP : v ∈ P
      · exact Or.inr hvP
      · exact Or.inl (le_antisymm hvw (hmin v hv hvP))
    · exact Or.inr (hP.2 w hw v hv hvw)

theorem C_next_state {n k : ℕ} {P : Set Word} (hP : IsInit n k P) :
    next (State n k P) = ∅ ∨ ∃ k' P', IsInit n k' P' ∧ next (State n k P) = State n k' P' := by
  by_cases hne : (level n k \ P).Nonempty
  · obtain ⟨u, ⟨hu, huP⟩, hmin⟩ :=
      Set.exists_min_image (level n k \ P) id ((level_finite n k).subset Set.sdiff_subset) hne
    obtain ⟨h1, h2⟩ := C_step hP hu huP (fun v hv hvP => hmin v ⟨hv, hvP⟩)
    exact Or.inr ⟨k, insert u P, h2, h1⟩
  · have hPeq : P = level n k := by
      apply Set.Subset.antisymm hP.1
      intro v hv
      by_contra hvP
      exact hne ⟨v, hv, hvP⟩
    rw [hPeq, C_state_full]
    by_cases hne2 : (level n (k + 1)).Nonempty
    · obtain ⟨u, hu, hmin⟩ :=
        Set.exists_min_image (level n (k + 1)) id (level_finite n (k + 1)) hne2
      obtain ⟨h1, h2⟩ :=
        C_step (C_isInit_empty n (k + 1)) hu (Set.notMem_empty u) (fun v hv _ => hmin v hv)
      exact Or.inr ⟨k + 1, insert u ∅, h2, h1⟩
    · left
      rw [C_state_empty, Set.not_nonempty_iff_eq_empty.mp hne2, C_next_empty]

theorem pending_form (n t : ℕ) :
    pending n t = ∅ ∨ ∃ k P, IsInit n k P ∧ pending n t = State n k P := by
  induction t with
  | zero =>
    right
    refine ⟨0, ∅, C_isInit_empty n 0, ?_⟩
    rw [C_state_empty, level_zero]
    rfl
  | succ t ih =>
    show next (pending n t) = ∅ ∨ ∃ k P, IsInit n k P ∧ next (pending n t) = State n k P
    rcases ih with h | ⟨k, P, hP, h⟩
    · left
      rw [h, C_next_empty]
    · rw [h]
      exact C_next_state hP

theorem C_reach_in_level {n k : ℕ} (h0 : ∃ t, pending n t = State n k ∅) :
    ∀ m (P : Set Word), IsInit n k P → P.ncard = m → ∃ t, pending n t = State n k P := by
  intro m
  induction m with
  | zero =>
    intro P hP hc
    have hfin : P.Finite := (level_finite n k).subset hP.1
    have hPe : P = ∅ := (Set.ncard_eq_zero hfin).mp hc
    subst hPe
    exact h0
  | succ m ih =>
    intro P hP hc
    have hfin : P.Finite := (level_finite n k).subset hP.1
    have hne : P.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      simp at hc
    obtain ⟨u, huP, hmax⟩ := Set.exists_max_image P id hfin hne
    have hP' : IsInit n k (P \ {u}) := by
      refine ⟨fun v hv => hP.1 hv.1, ?_⟩
      rintro w ⟨hwP, hwu⟩ v hv hvw
      refine ⟨hP.2 w hwP v hv hvw, ?_⟩
      intro hvu
      rw [Set.mem_singleton_iff] at hvu
      rw [hvu] at hvw
      exact hwu (Set.mem_singleton_iff.mpr (le_antisymm (hmax w hwP) hvw))
    have hc' : (P \ {u}).ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem huP, hc]
      rfl
    obtain ⟨t, ht⟩ := ih (P \ {u}) hP' hc'
    have hu : u ∈ level n k := hP.1 huP
    have huP' : u ∉ P \ {u} := fun h => h.2 rfl
    have hmin : ∀ v ∈ level n k, v ∉ P \ {u} → u ≤ v := by
      intro v hv hvP'
      by_cases hvP : v ∈ P
      · have hvu : v = u := by
          by_contra hvu
          exact hvP' ⟨hvP, hvu⟩
        rw [hvu]
      · rcases le_total u v with h | h
        · exact h
        · exact absurd (hP.2 u huP v hv h) hvP
    obtain ⟨h1, -⟩ := C_step hP' hu huP' hmin
    refine ⟨t + 1, ?_⟩
    show next (pending n t) = State n k P
    rw [ht, h1, Set.insert_sdiff_singleton, Set.insert_eq_of_mem huP]

theorem C_reach_base (n : ℕ) : ∀ k, ∃ t, pending n t = State n k ∅ := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [C_state_empty, level_zero]
    rfl
  | succ k ih =>
    rw [← C_state_full]
    exact C_reach_in_level ih _ (level n k) (C_isInit_full n k) rfl

theorem pending_reach (n k : ℕ) (P : Set Word) (hP : IsInit n k P) :
    ∃ t, pending n t = State n k P :=
  C_reach_in_level (C_reach_base n k) _ P hP rfl



theorem Asm_two_L (N : ℕ) : (2 : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have he : 2 * (N * (N - 1) / 2) = N * (N - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
    calc (2 : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) = ((2 * (N * (N - 1) / 2) : ℕ) : ℤ) := by
          rw [Nat.cast_mul]; rfl
      _ = ((N * (N - 1) : ℕ) : ℤ) := by rw [he]
      _ = (N : ℤ) * ((N : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega)]; simp

theorem Asm_flat (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N ≥ N0, ∃ q : ℝ, 0 < q ∧
    (∀ i, (M N i : ℝ) ≤ q) ∧
    ∀ j : ℤ, |4 * j - (N : ℤ) * ((N : ℤ) - 1)| ≤ 4 * ((N : ℤ) + 2) → (1 - ε) * q ≤ M N j := by
  obtain ⟨K, hK, hflat⟩ := flat_abstract
  refine ⟨max 2 ⌈72 * K / ε ^ 2⌉₊, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_left hN
  have hNK : 72 * K / ε ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
  set L : ℕ := N * (N - 1) / 2 with hLdef
  have hL2 : (2 : ℤ) * (L : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := Asm_two_L N
  have hLdiv : (N : ℤ) * ((N : ℤ) - 1) / 2 = (L : ℤ) := by
    generalize (N : ℤ) * ((N : ℤ) - 1) = X at hL2 ⊢
    omega
  obtain ⟨q, hqub, hqw⟩ := hflat (fun j => (M N j : ℝ)) L (fun j => by positivity)
    (fun j => by exact_mod_cast M_logconcave N j)
    (fun j _ h1 => by
      have h1' : ((j : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast h1
      have : 2 * (j : ℤ) ≤ (N : ℤ) * ((N : ℤ) - 1) := by linarith
      exact_mod_cast M_pos N j (by positivity) this)
    (fun j h => by simp [M_zero_of_neg N j h])
    (fun j h => by
      have : (N : ℤ) * ((N : ℤ) - 1) < 2 * j := by linarith
      simp [M_zero_of_gt N j this])
    (fun j => by
      have := M_symm N j
      rw [hLdiv] at this
      exact_mod_cast this)
    (N + 2) (by omega)
  have hS : (∑ i ∈ Finset.Icc (0 : ℤ) L, (M N i : ℝ)) = (N.factorial : ℝ) := by
    have := M_sum N
    rw [hLdiv] at this
    exact_mod_cast this
  have hVz := M_var N
  rw [hLdiv] at hVz
  have hVr : 9 * ∑ i ∈ Finset.Icc (0 : ℤ) L,
      (4 * (i : ℝ) - (N : ℝ) * ((N : ℝ) - 1)) ^ 2 * (M N i : ℝ) =
      2 * (N.factorial : ℝ) * N * ((N : ℝ) - 1) * (2 * N + 5) := by
    exact_mod_cast hVz
  have hL2r : (2 : ℝ) * (L : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by exact_mod_cast hL2
  have hV : (∑ i ∈ Finset.Icc (0 : ℤ) L, (2 * (i : ℝ) - (L : ℝ)) ^ 2 * (M N i : ℝ)) =
      (N.factorial : ℝ) * N * ((N : ℝ) - 1) * (2 * N + 5) / 18 := by
    have : (∑ i ∈ Finset.Icc (0 : ℤ) L, (2 * (i : ℝ) - (L : ℝ)) ^ 2 * (M N i : ℝ)) =
        (1 / 4) * ∑ i ∈ Finset.Icc (0 : ℤ) L,
          (4 * (i : ℝ) - (N : ℝ) * ((N : ℝ) - 1)) ^ 2 * (M N i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hL2r]; ring
    rw [this]; linarith
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hM0 : (0 : ℝ) < M N 0 := by
    have : 0 < M N 0 := M_pos N 0 le_rfl (by nlinarith)
    exact_mod_cast this
  have hq0 : 0 < q := lt_of_lt_of_le hM0 (hqub 0)
  refine ⟨q, hq0, hqub, fun j hj => ?_⟩
  have hjw : |2 * j - (L : ℤ)| ≤ 2 * ((N + 2 : ℕ) : ℤ) := by
    rw [abs_le] at hj ⊢
    push_cast
    constructor <;> nlinarith [hj.1, hj.2]
  have key := hqw j hjw
  rw [hS] at key
  rw [hV] at key
  push_cast at key
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hKN : 72 * K ≤ ε ^ 2 * N := by
    rw [div_le_iff₀ (by positivity)] at hNK; linarith
  have hD : 0 < (N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5) := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  have hpoly : 18 * K * ((N : ℝ) + 2) ^ 2 ≤ ε ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5)) := by
    have h1 : ((N : ℝ) + 2) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    have h2 : (N : ℝ) ^ 3 ≤ (N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5) := by nlinarith
    have h3 : 0 ≤ ε ^ 2 := by positivity
    calc 18 * K * ((N : ℝ) + 2) ^ 2 ≤ 18 * K * (4 * (N : ℝ) ^ 2) := by gcongr
      _ = (72 * K) * (N : ℝ) ^ 2 := by ring
      _ ≤ (ε ^ 2 * N) * (N : ℝ) ^ 2 := by gcongr
      _ = ε ^ 2 * (N : ℝ) ^ 3 := by ring
      _ ≤ ε ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5)) := by gcongr
  have hsq : (q - M N j) ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5)) ≤
      18 * K * ((N : ℝ) + 2) ^ 2 * q ^ 2 := by
    have := key
    have e1 : (q - M N j) ^ 2 * ((N.factorial : ℝ) * N * ((N : ℝ) - 1) * (2 * N + 5) / 18) =
        (N.factorial : ℝ) / 18 * ((q - M N j) ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5))) := by
      ring
    have e2 : K * ((N : ℝ) + 2) ^ 2 * (N.factorial : ℝ) * q ^ 2 =
        (N.factorial : ℝ) / 18 * (18 * K * ((N : ℝ) + 2) ^ 2 * q ^ 2) := by ring
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hsq2 : (q - M N j) ^ 2 ≤ (ε * q) ^ 2 := by
    have : (q - M N j) ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5)) ≤
        (ε * q) ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5)) := by
      calc _ ≤ 18 * K * ((N : ℝ) + 2) ^ 2 * q ^ 2 := hsq
        _ ≤ ε ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (2 * N + 5)) * q ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hD
  have hle : (M N j : ℝ) ≤ q := hqub j
  have h3 : q - M N j ≤ ε * q :=
    (pow_le_pow_iff_left₀ (sub_nonneg.2 hle) (by positivity) two_ne_zero).1 hsq2
  linarith

theorem Asm_sum_ite_le (n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (f : ℕ → ℕ → ℝ) (q : ℝ)
    (hf : ∀ a b, P a b → f a b ≤ q) :
    ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, (if P a b then f a b else 0) ≤
      q * ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, (if P a b then (1 : ℝ) else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun b _ => ?_)
  split_ifs with h
  · simpa using hf a b h
  · simp

theorem Asm_sum_ite_ge (n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (f : ℕ → ℕ → ℝ) (m : ℝ)
    (hf : ∀ a b, a < n → b < n → b ≠ a → P a b → m ≤ f a b) :
    m * ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, (if P a b then (1 : ℝ) else 0) ≤
      ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, (if P a b then f a b else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a ha => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun b hb => ?_)
  rw [Finset.mem_range] at ha
  rw [Finset.mem_erase, Finset.mem_range] at hb
  split_ifs with h
  · simpa using hf a b ha hb.2 hb.1 h
  · simp

theorem Asm_sum_filter_const (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ℝ) :
    ∑ a ∈ Finset.range n, (if p a then c else 0) = ((Finset.range n).filter p).card * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem Asm_inner_const (n a : ℕ) (ha : a ∈ Finset.range n) (c : ℝ) :
    ∑ _b ∈ (Finset.range n).erase a, c = ((n : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem ha, Finset.card_range, nsmul_eq_mul]
  rw [Finset.mem_range] at ha
  rw [Nat.cast_sub (by omega)]; simp

theorem Asm_count_all (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ _b ∈ (Finset.range n).erase a, (1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Finset.sum_congr rfl (fun a ha => Asm_inner_const n a ha 1)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem Asm_count_ge_tau (n τ : ℕ) (hτ : τ ≤ n) :
    ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, (if τ ≤ a then (1 : ℝ) else 0) =
      ((n : ℝ) - τ) * ((n : ℝ) - 1) := by
  have h1 : ∀ a ∈ Finset.range n,
      ∑ b ∈ (Finset.range n).erase a, (if τ ≤ a then (1 : ℝ) else 0) =
        if τ ≤ a then ((n : ℝ) - 1) else 0 := by
    intro a ha
    rw [Asm_inner_const n a ha]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Asm_sum_filter_const]
  have hf : (Finset.range n).filter (fun a => τ ≤ a) = Finset.Ico τ n := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hf, Nat.card_Ico, Nat.cast_sub hτ]

theorem Asm_count_or_le (n τ : ℕ) (hτ : τ < n) :
    ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a,
        (if a ≤ τ ∨ b ≤ τ then (1 : ℝ) else 0) ≤
      ((τ : ℝ) + 1) * ((n : ℝ) - 1) + ((n : ℝ) - 1 - τ) * ((τ : ℝ) + 1) := by
  have h1 : ∀ a ∈ Finset.range n,
      ∑ b ∈ (Finset.range n).erase a, (if a ≤ τ ∨ b ≤ τ then (1 : ℝ) else 0) ≤
        (if a ≤ τ then ((n : ℝ) - 1) else 0) + (if τ < a then ((τ : ℝ) + 1) else 0) := by
    intro a ha
    by_cases hat : a ≤ τ
    · have : ∀ b ∈ (Finset.range n).erase a,
          (if a ≤ τ ∨ b ≤ τ then (1 : ℝ) else 0) = 1 := fun b _ => by simp [hat]
      rw [Finset.sum_congr rfl this, Asm_inner_const n a ha]
      simp [hat, show ¬ τ < a by omega]
    · have : ∀ b ∈ (Finset.range n).erase a,
          (if a ≤ τ ∨ b ≤ τ then (1 : ℝ) else 0) = if b ≤ τ then (1 : ℝ) else 0 := fun b _ => by
        simp [hat]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : ((Finset.range n).erase a).filter (fun b => b ≤ τ) = Finset.range (τ + 1) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        omega
      rw [hf, Finset.card_range]
      simp [hat, show τ < a by omega]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Asm_sum_filter_const, Asm_sum_filter_const]
  have hf1 : (Finset.range n).filter (fun a => a ≤ τ) = Finset.range (τ + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hf2 : (Finset.range n).filter (fun a => τ < a) = Finset.Ico (τ + 1) n := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hf1, hf2, Finset.card_range, Nat.card_Ico, Nat.cast_sub (by omega)]
  push_cast; ring

theorem Asm_count_min_ge (n τ : ℕ) (hτ : τ ≤ n) :
    (τ : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) - τ) * τ ≤
      ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a,
        (if (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) then (1 : ℝ) else 0) := by
  have h1 : ∀ a ∈ Finset.range n,
      (if a < τ then ((n : ℝ) - 1) else 0) + (if τ ≤ a then (τ : ℝ) else 0) ≤
      ∑ b ∈ (Finset.range n).erase a,
        (if (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) then (1 : ℝ) else 0) := by
    intro a ha
    by_cases hat : a < τ
    · have : ∀ b ∈ (Finset.range n).erase a,
          (if (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) then (1 : ℝ) else 0) = 1 := by
        intro b hb
        rw [Finset.mem_erase] at hb
        have : (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) := by omega
        simp [this]
      rw [Finset.sum_congr rfl this, Asm_inner_const n a ha]
      simp [hat, show ¬ τ ≤ a by omega]
    · have : ∀ b ∈ (Finset.range n).erase a,
          (if (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) then (1 : ℝ) else 0) =
            if b < τ then (1 : ℝ) else 0 := by
        intro b hb
        rw [Finset.mem_erase] at hb
        by_cases hbt : b < τ
        · have : (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) := by omega
          rw [if_pos this, if_pos hbt]
        · have : ¬ ((a < b ∧ a < τ) ∨ (b < a ∧ b < τ)) := by omega
          rw [if_neg this, if_neg hbt]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : ((Finset.range n).erase a).filter (fun b => b < τ) = Finset.range τ := by
        ext b
        rw [Finset.mem_range] at ha
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        omega
      rw [hf, Finset.card_range]
      simp [hat, show τ ≤ a by omega]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
  rw [Finset.sum_add_distrib, Asm_sum_filter_const, Asm_sum_filter_const]
  have hf1 : (Finset.range n).filter (fun a => a < τ) = Finset.range τ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hf2 : (Finset.range n).filter (fun a => τ ≤ a) = Finset.Ico τ n := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hf1, hf2, Finset.card_range, Nat.card_Ico, Nat.cast_sub hτ]

theorem Asm_L2_le (N a b : ℕ) (ha : a < N + 2) (hb : b < N + 2) (hab : b ≠ a) : L2 a b ≤ N := by
  unfold L2; split_ifs <;> omega

theorem Asm_window (N a b k : ℕ) (ha : a < N + 2) (hb : b < N + 2) (hab : b ≠ a)
    (hk1 : ((N : ℤ) + 2) * ((N : ℤ) + 1) ≤ 4 * (k : ℤ) + 3)
    (hk2 : 4 * (k : ℤ) ≤ ((N : ℤ) + 2) * ((N : ℤ) + 1) + 4) :
    |4 * ((k : ℤ) - a - L2 a b) - (N : ℤ) * ((N : ℤ) - 1)| ≤ 4 * ((N : ℤ) + 2) := by
  have hl := Asm_L2_le N a b ha hb hab
  have hl' : ((L2 a b : ℕ) : ℤ) ≤ N := by exact_mod_cast hl
  have ha' : (a : ℤ) ≤ N + 1 := by omega
  have hX : ((N : ℤ) + 2) * ((N : ℤ) + 1) = (N : ℤ) * ((N : ℤ) - 1) + 4 * N + 2 := by ring
  have h0 : (0 : ℤ) ≤ ((L2 a b : ℕ) : ℤ) := by positivity
  have h0' : (0 : ℤ) ≤ (a : ℤ) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem Asm_card_split_real (N k : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (Nat.card {w : Word | w ∈ level (N + 2) k ∧ P (w.headD 0) (w.tail.headD 0)} : ℝ) =
      ∑ a ∈ Finset.range (N + 2), ∑ b ∈ (Finset.range (N + 2)).erase a,
        (if P a b then (M N ((k : ℤ) - a - L2 a b) : ℝ) else 0) := by
  rw [level_card_split]
  push_cast
  rfl

theorem Asm_ne_nil {n k : ℕ} {w : Word} (hw : w ∈ level (n + 2) k) : w ≠ [] := by
  intro h
  have := level_length hw
  rw [h] at this
  simp at this

theorem Asm_headD_mem {w : Word} (hw : w ≠ []) : w.headD 0 ∈ w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs => simp

theorem Asm_State_sub (n k : ℕ) (P : Set Word) (hP : IsInit n k P) :
    State n k P ⊆ level n k ∪ level n (k + 1) := by
  rintro w (hw | ⟨u, hu, hup⟩)
  · exact Or.inl hw.1
  · exact Or.inr (Up_level (hP.1 hu) hup)

theorem Asm_State_finite (n k : ℕ) (P : Set Word) (hP : IsInit n k P) :
    (State n k P).Finite :=
  ((level_finite n k).union (level_finite n (k + 1))).subset (Asm_State_sub n k P hP)

theorem Asm_card_le (N t : ℕ) (q : ℝ) (hq : ∀ i, (M N i : ℝ) ≤ q) :
    (Nat.card (pending (N + 2) t) : ℝ) ≤ 5 * ((N : ℝ) + 2) ^ 2 / 4 * q := by
  have hq0 : 0 ≤ q := le_trans (Nat.cast_nonneg _) (hq 0)
  rcases pending_form (N + 2) t with h | ⟨k, P, hP, h⟩
  · rw [h]; simp; positivity
  rw [h]
  by_cases hne : (level (N + 2) k \ P).Nonempty
  · set τ := sInf ((fun u : Word => u.headD 0) '' (level (N + 2) k \ P)) with hτdef
    have hτmem : τ ∈ (fun u : Word => u.headD 0) '' (level (N + 2) k \ P) :=
      Nat.sInf_mem (hne.image _)
    obtain ⟨u0, hu0, hu0τ'⟩ := hτmem
    have hu0τ : u0.headD 0 = τ := hu0τ'
    have hτlt : τ < N + 2 := by
      rw [← hu0τ]; exact level_mem_lt hu0.1 (Asm_headD_mem (Asm_ne_nil hu0.1))
    have hA : ∀ u ∈ level (N + 2) k \ P, τ ≤ u.headD 0 := fun u hu => Nat.sInf_le ⟨u, hu, rfl⟩
    have hP' : ∀ u ∈ P, u.headD 0 ≤ τ := by
      intro u hu
      by_contra hlt
      push_neg at hlt
      have hlt' : u0 < u := lt_of_headD_lt (Asm_ne_nil hu0.1) (Asm_ne_nil (hP.1 hu))
        (by rw [hu0τ]; exact hlt)
      exact hu0.2 (hP.2 u hu u0 hu0.1 hlt'.le)
    let A := {w : Word | w ∈ level (N + 2) k ∧ (fun a (_ : ℕ) => τ ≤ a) (w.headD 0) (w.tail.headD 0)}
    let B := {w : Word | w ∈ level (N + 2) (k + 1) ∧
      (fun a b => a ≤ τ ∨ b ≤ τ) (w.headD 0) (w.tail.headD 0)}
    have hsub : State (N + 2) k P ⊆ A ∪ B := by
      rintro w (hw | ⟨u, hu, hup⟩)
      · exact Or.inl ⟨hw.1, hA w hw⟩
      · refine Or.inr ⟨Up_level (hP.1 hu) hup, ?_⟩
        rcases Up_heads hup with h1 | ⟨h1, _⟩
        · left; show w.headD 0 ≤ τ; rw [h1]; exact hP' u hu
        · right; show w.tail.headD 0 ≤ τ; rw [h1]; exact hP' u hu
    have hAf : A.Finite := (level_finite _ _).subset (fun w hw => hw.1)
    have hBf : B.Finite := (level_finite _ _).subset (fun w hw => hw.1)
    have h1 : Nat.card (State (N + 2) k P) ≤ Nat.card A + Nat.card B := by
      calc Nat.card (State (N + 2) k P) ≤ Nat.card ↥(A ∪ B) := Nat.card_mono (hAf.union hBf) hsub
        _ ≤ Nat.card A + Nat.card B := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_union_le A B
    have h1r : (Nat.card (State (N + 2) k P) : ℝ) ≤ (Nat.card A : ℝ) + Nat.card B := by
      exact_mod_cast h1
    have hAc : (Nat.card A : ℝ) ≤ q * (((N + 2 : ℕ) : ℝ) - τ) * (((N + 2 : ℕ) : ℝ) - 1) := by
      have e := Asm_card_split_real N k (fun a (_ : ℕ) => τ ≤ a)
      have := Asm_sum_ite_le (N + 2) (fun a (_ : ℕ) => τ ≤ a)
        (fun a b => (M N ((k : ℤ) - a - L2 a b) : ℝ)) q (fun a b _ => hq _)
      rw [Asm_count_ge_tau (N + 2) τ hτlt.le] at this
      calc (Nat.card A : ℝ) = _ := e
        _ ≤ _ := this
        _ = _ := by ring
    have hBc : (Nat.card B : ℝ) ≤ q * (((τ : ℝ) + 1) * (((N + 2 : ℕ) : ℝ) - 1) +
        (((N + 2 : ℕ) : ℝ) - 1 - τ) * ((τ : ℝ) + 1)) := by
      have e := Asm_card_split_real N (k + 1) (fun a b => a ≤ τ ∨ b ≤ τ)
      have := Asm_sum_ite_le (N + 2) (fun a b => a ≤ τ ∨ b ≤ τ)
        (fun a b => (M N (((k + 1 : ℕ) : ℤ) - a - L2 a b) : ℝ)) q (fun a b _ => hq _)
      have hc := Asm_count_or_le (N + 2) τ hτlt
      calc (Nat.card B : ℝ) = _ := e
        _ ≤ _ := this
        _ ≤ _ := by gcongr
    have hτr : (τ : ℝ) + 1 ≤ (N : ℝ) + 2 := by
      have : τ + 1 ≤ N + 2 := hτlt
      exact_mod_cast this
    have hτ0 : (0 : ℝ) ≤ τ := by positivity
    push_cast at hAc hBc
    have hfin : ((N : ℝ) + 2 - τ) * ((N : ℝ) + 2 - 1) +
        (((τ : ℝ) + 1) * ((N : ℝ) + 2 - 1) + ((N : ℝ) + 2 - 1 - τ) * ((τ : ℝ) + 1)) ≤
        5 * ((N : ℝ) + 2) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((N : ℝ) + 2 - 2 * ((τ : ℝ) + 1))]
    calc (Nat.card (State (N + 2) k P) : ℝ) ≤ (Nat.card A : ℝ) + Nat.card B := h1r
      _ ≤ q * ((N : ℝ) + 2 - τ) * ((N : ℝ) + 2 - 1) + q * (((τ : ℝ) + 1) * ((N : ℝ) + 2 - 1) +
          ((N : ℝ) + 2 - 1 - τ) * ((τ : ℝ) + 1)) := add_le_add hAc hBc
      _ = q * (((N : ℝ) + 2 - τ) * ((N : ℝ) + 2 - 1) +
          (((τ : ℝ) + 1) * ((N : ℝ) + 2 - 1) + ((N : ℝ) + 2 - 1 - τ) * ((τ : ℝ) + 1))) := by ring
      _ ≤ q * (5 * ((N : ℝ) + 2) ^ 2 / 4) := by gcongr
      _ = 5 * ((N : ℝ) + 2) ^ 2 / 4 * q := by ring
  · -- everything at level k is processed: the state is a set of covers
    have hempty : level (N + 2) k \ P = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    let B := {w : Word | w ∈ level (N + 2) (k + 1) ∧ (fun (_ _ : ℕ) => True) (w.headD 0) (w.tail.headD 0)}
    have hsub : State (N + 2) k P ⊆ B := by
      rintro w (hw | ⟨u, hu, hup⟩)
      · rw [hempty] at hw; exact absurd hw (Set.notMem_empty w)
      · exact ⟨Up_level (hP.1 hu) hup, trivial⟩
    have hBf : B.Finite := (level_finite _ _).subset (fun w hw => hw.1)
    have h1 : (Nat.card (State (N + 2) k P) : ℝ) ≤ Nat.card B := by
      exact_mod_cast Nat.card_mono hBf hsub
    have e := Asm_card_split_real N (k + 1) (fun (_ _ : ℕ) => True)
    have := Asm_sum_ite_le (N + 2) (fun (_ _ : ℕ) => True)
      (fun a b => (M N (((k + 1 : ℕ) : ℤ) - a - L2 a b) : ℝ)) q (fun a b _ => hq _)
    have hc := Asm_count_all (N + 2)
    simp only [if_true] at this
    rw [hc] at this
    push_cast at this
    have hfin : ((N : ℝ) + 2) * ((N : ℝ) + 2 - 1) ≤ 5 * ((N : ℝ) + 2) ^ 2 / 4 := by nlinarith
    calc (Nat.card (State (N + 2) k P) : ℝ) ≤ Nat.card B := h1
      _ = _ := e
      _ ≤ q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)) := by simpa using this
      _ ≤ q * (5 * ((N : ℝ) + 2) ^ 2 / 4) := by gcongr
      _ = 5 * ((N : ℝ) + 2) ^ 2 / 4 * q := by ring

theorem Asm_k_bounds (N : ℕ) :
    ((N : ℤ) + 2) * ((N : ℤ) + 1) ≤ 4 * (((N + 2) * (N + 2 - 1) / 4 : ℕ) : ℤ) + 3 ∧
    4 * (((N + 2) * (N + 2 - 1) / 4 : ℕ) : ℤ) ≤ ((N : ℤ) + 2) * ((N : ℤ) + 1) := by
  have e : (N + 2) * (N + 2 - 1) = (N + 2) * (N + 1) := by
    congr 1
  rw [e]
  have hX : (((N + 2) * (N + 1) : ℕ) : ℤ) = ((N : ℤ) + 2) * ((N : ℤ) + 1) := by push_cast; ring
  rw [← hX]
  generalize (N + 2) * (N + 1) = X
  omega

theorem Asm_card_ge (N : ℕ) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ j : ℤ, |4 * j - (N : ℤ) * ((N : ℤ) - 1)| ≤ 4 * ((N : ℤ) + 2) → m ≤ M N j) :
    ∃ t, (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1) +
        ((N : ℝ) + 2 - (((N + 2) / 2 : ℕ) : ℝ)) * (((N + 2) / 2 : ℕ) : ℝ)) * m ≤
      Nat.card (pending (N + 2) t) := by
  set k := (N + 2) * (N + 2 - 1) / 4 with hk
  set τ := (N + 2) / 2 with hτ
  obtain ⟨hk1, hk2⟩ := Asm_k_bounds N
  have hk1' : ((N : ℤ) + 2) * ((N : ℤ) + 1) ≤ 4 * ((k + 1 : ℕ) : ℤ) + 3 := by
    push_cast; linarith
  have hk2' : 4 * ((k + 1 : ℕ) : ℤ) ≤ ((N : ℤ) + 2) * ((N : ℤ) + 1) + 4 := by
    push_cast; linarith
  have hk2'' : 4 * (k : ℤ) ≤ ((N : ℤ) + 2) * ((N : ℤ) + 1) + 4 := by linarith
  let P : Set Word := {u | u ∈ level (N + 2) k ∧ u.headD 0 < τ}
  have hP : IsInit (N + 2) k P := ⟨fun u hu => hu.1, fun u hu v hv hvu =>
    ⟨hv, lt_of_le_of_lt (headD_le_of_le (Asm_ne_nil hv) (Asm_ne_nil hu.1) hvu) hu.2⟩⟩
  obtain ⟨t, ht⟩ := pending_reach (N + 2) k P hP
  refine ⟨t, ?_⟩
  rw [ht]
  let A := {w : Word | w ∈ level (N + 2) k ∧ (fun a (_ : ℕ) => τ ≤ a) (w.headD 0) (w.tail.headD 0)}
  let B := {w : Word | w ∈ level (N + 2) (k + 1) ∧
      (fun a b => (a < b ∧ a < τ) ∨ (b < a ∧ b < τ)) (w.headD 0) (w.tail.headD 0)}
  have hsub : A ∪ B ⊆ State (N + 2) k P := by
    rintro w (⟨hw, hτw⟩ | ⟨hw, hc⟩)
    · left
      exact ⟨hw, fun hP' => absurd hP'.2 (not_lt.2 hτw)⟩
    · right
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨u, hu, hup, hhead⟩ := exists_down_same_head hw h1
        exact ⟨u, ⟨hu, by rw [hhead]; exact h2⟩, hup⟩
      · obtain ⟨u, hu, hup, hhead⟩ := exists_down_swap_head hw h1
        exact ⟨u, ⟨hu, by rw [hhead]; exact h2⟩, hup⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro w ⟨hw1, _⟩ ⟨hw2, _⟩
    have := hw1.2.symm.trans hw2.2
    omega
  have hAf : A.Finite := (level_finite _ _).subset (fun w hw => hw.1)
  have hBf : B.Finite := (level_finite _ _).subset (fun w hw => hw.1)
  have h1 : Nat.card A + Nat.card B ≤ Nat.card (State (N + 2) k P) := by
    calc Nat.card A + Nat.card B = Nat.card ↥(A ∪ B) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact (Set.ncard_union_eq hdisj hAf hBf).symm
      _ ≤ _ := Nat.card_mono (Asm_State_finite _ _ _ hP) hsub
  have h1r : (Nat.card A : ℝ) + Nat.card B ≤ Nat.card (State (N + 2) k P) := by
    exact_mod_cast h1
  have hτn : τ ≤ N + 2 := Nat.div_le_self _ _
  have hAc : m * ((((N + 2 : ℕ) : ℝ) - τ) * (((N + 2 : ℕ) : ℝ) - 1)) ≤ Nat.card A := by
    have e := Asm_card_split_real N k (fun a (_ : ℕ) => τ ≤ a)
    have := Asm_sum_ite_ge (N + 2) (fun a (_ : ℕ) => τ ≤ a)
      (fun a b => (M N ((k : ℤ) - a - L2 a b) : ℝ)) m
      (fun a b ha hb hab _ => hm _ (Asm_window N a b k ha hb hab hk1 hk2''))
    rw [Asm_count_ge_tau (N + 2) τ hτn] at this
    rw [e]
    exact this
  have hBc : m * ((τ : ℝ) * (((N + 2 : ℕ) : ℝ) - 1) + (((N + 2 : ℕ) : ℝ) - τ) * τ) ≤
      Nat.card B := by
    have e := Asm_card_split_real N (k + 1) (fun a b => (a < b ∧ a < τ) ∨ (b < a ∧ b < τ))
    have := Asm_sum_ite_ge (N + 2) (fun a b => (a < b ∧ a < τ) ∨ (b < a ∧ b < τ))
      (fun a b => (M N (((k + 1 : ℕ) : ℤ) - a - L2 a b) : ℝ)) m
      (fun a b ha hb hab _ => hm _ (Asm_window N a b (k + 1) ha hb hab hk1' hk2'))
    have hc := Asm_count_min_ge (N + 2) τ hτn
    rw [e]
    calc _ ≤ m * ∑ a ∈ Finset.range (N + 2), ∑ b ∈ (Finset.range (N + 2)).erase a,
          (if (a < b ∧ a < τ) ∨ (b < a ∧ b < τ) then (1 : ℝ) else 0) := by gcongr
      _ ≤ _ := this
  push_cast at hAc hBc
  calc _ = m * (((N : ℝ) + 2 - τ) * ((N : ℝ) + 2 - 1)) +
        m * ((τ : ℝ) * ((N : ℝ) + 2 - 1) + ((N : ℝ) + 2 - τ) * τ) := by ring
    _ ≤ (Nat.card A : ℝ) + Nat.card B := add_le_add hAc hBc
    _ ≤ _ := h1r

theorem Asm_middle (N : ℕ) (q m : ℝ) (hq : ∀ i, (M N i : ℝ) ≤ q)
    (hm : ∀ j : ℤ, |4 * j - (N : ℤ) * ((N : ℤ) - 1)| ≤ 4 * ((N : ℤ) + 2) → m ≤ M N j) :
    m * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)) ≤ middleSize (N + 2) ∧
    (middleSize (N + 2) : ℝ) ≤ q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)) := by
  set k := (N + 2) * (N + 2 - 1) / 4 with hk
  obtain ⟨hk1, hk2⟩ := Asm_k_bounds N
  have hk2'' : 4 * (k : ℤ) ≤ ((N : ℤ) + 2) * ((N : ℤ) + 1) + 4 := by linarith
  have hset : level (N + 2) k = {w : Word | w ∈ level (N + 2) k ∧
      (fun (_ _ : ℕ) => True) (w.headD 0) (w.tail.headD 0)} := by
    ext w; simp
  have e : (middleSize (N + 2) : ℝ) = ∑ a ∈ Finset.range (N + 2), ∑ b ∈ (Finset.range (N + 2)).erase a,
        (if (fun (_ _ : ℕ) => True) a b then (M N ((k : ℤ) - a - L2 a b) : ℝ) else 0) := by
    unfold middleSize
    rw [hset]
    exact Asm_card_split_real N k (fun (_ _ : ℕ) => True)
  have hc := Asm_count_all (N + 2)
  push_cast at hc
  constructor
  · have := Asm_sum_ite_ge (N + 2) (fun (_ _ : ℕ) => True)
      (fun a b => (M N ((k : ℤ) - a - L2 a b) : ℝ)) m
      (fun a b ha hb hab _ => hm _ (Asm_window N a b k ha hb hab hk1 hk2''))
    rw [e]
    simp only [if_true] at this ⊢
    rw [hc] at this
    exact this
  · have := Asm_sum_ite_le (N + 2) (fun (_ _ : ℕ) => True)
      (fun a b => (M N ((k : ℤ) - a - L2 a b) : ℝ)) q (fun a b _ => hq _)
    rw [e]
    simp only [if_true] at this ⊢
    rw [hc] at this
    exact this

theorem Asm_bdd (N : ℕ) (q : ℝ) (hq : ∀ i, (M N i : ℝ) ≤ q) :
    BddAbove (Set.range (fun t : ℕ => Nat.card (pending (N + 2) t))) := by
  refine ⟨⌈5 * ((N : ℝ) + 2) ^ 2 / 4 * q⌉₊, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h := (Asm_card_le N t q hq).trans (Nat.le_ceil _)
  exact_mod_cast h

theorem Asm_maxSpace_le (N : ℕ) (q : ℝ) (hq : ∀ i, (M N i : ℝ) ≤ q) :
    (maxSpace (N + 2) : ℝ) ≤ 5 * ((N : ℝ) + 2) ^ 2 / 4 * q := by
  unfold maxSpace
  obtain ⟨t, ht⟩ := Nat.sSup_mem (Set.range_nonempty _) (Asm_bdd N q hq)
  rw [← ht]
  exact Asm_card_le N t q hq

theorem Asm_maxSpace_ge (N t : ℕ) (q : ℝ) (hq : ∀ i, (M N i : ℝ) ≤ q) :
    (Nat.card (pending (N + 2) t) : ℝ) ≤ maxSpace (N + 2) := by
  unfold maxSpace
  exact_mod_cast le_csSup (Asm_bdd N q hq) ⟨t, rfl⟩

theorem Asm_tau (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) ≤ 4 * (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) * ((n / 2 : ℕ) : ℝ)) := by
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h1' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  have h0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]

theorem Asm_main :
    Tendsto (fun n : ℕ => (maxSpace n : ℝ) / (middleSize n : ℝ)) atTop (𝓝 (5 / 4 : ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := min ((5 - 4 * a) / 10) (1 / 2) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ (5 - 4 * a) / 10 := min_le_left _ _
    have hε2 : ε ≤ 1 / 2 := min_le_right _ _
    obtain ⟨N0, hN0⟩ := Asm_flat ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N0 + 2, fun n hn => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    obtain ⟨q, hq0, hqub, hqw⟩ := hN0 N (by omega)
    have hm0 : 0 ≤ (1 - ε) * q := by
      have : 0 ≤ 1 - ε := by linarith
      positivity
    obtain ⟨t, ht⟩ := Asm_card_ge N ((1 - ε) * q) hm0 hqw
    have hmax := Asm_maxSpace_ge N t q hqub
    obtain ⟨hmid1, hmid2⟩ := Asm_middle N q ((1 - ε) * q) hqub hqw
    have hτ := Asm_tau (N + 2)
    push_cast at hτ
    set τr : ℝ := (((N + 2) / 2 : ℕ) : ℝ)
    have hD : 0 < ((N : ℝ) + 2) * ((N : ℝ) + 2 - 1) := by
      have : (0 : ℝ) ≤ N := by positivity
      nlinarith
    have hmidpos : 0 < (middleSize (N + 2) : ℝ) := by
      have : 0 < (1 - ε) * q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)) := by
        have : 0 < 1 - ε := by linarith
        positivity
      linarith
    rw [lt_div_iff₀ hmidpos]
    -- a * mid ≤ a' * mid where a' = 5/4 (1-ε) bound
    have hkey : (5 / 4) * (1 - ε) * (q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1))) ≤
        (maxSpace (N + 2) : ℝ) := by
      calc (5 / 4) * (1 - ε) * (q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)))
          ≤ (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1) + ((N : ℝ) + 2 - τr) * τr) * ((1 - ε) * q) := by
            nlinarith [hτ, hm0, hq0]
        _ ≤ _ := ht
        _ ≤ _ := hmax
    have hlt : a < (5 / 4) * (1 - ε) := by nlinarith
    calc a * (middleSize (N + 2) : ℝ) ≤ max a 0 * (q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1))) := by
          rcases le_or_gt a 0 with h | h
          · have : a * (middleSize (N + 2) : ℝ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
            have : 0 ≤ max a 0 * (q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1))) := by
              have : 0 ≤ max a 0 := le_max_right _ _
              positivity
            linarith
          · rw [max_eq_left h.le]
            exact mul_le_mul_of_nonneg_left hmid2 h.le
      _ < (5 / 4) * (1 - ε) * (q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1))) := by
          have : 0 < q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)) := by positivity
          have : max a 0 < (5 / 4) * (1 - ε) := max_lt hlt (by nlinarith)
          exact mul_lt_mul_of_pos_right this (by positivity)
      _ ≤ _ := hkey
  · intro b hb
    set δ := b - 5 / 4 with hδdef
    have hδ : 0 < δ := by linarith
    have hb0 : 0 < b := by linarith
    set ε := min (1 / 2) (δ / (10 * b)) with hεdef
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε2 : ε ≤ 1 / 2 := min_le_left _ _
    have hε3 : ε ≤ δ / (10 * b) := min_le_right _ _
    have hbε : b * ε ≤ δ / 10 := by
      calc b * ε ≤ b * (δ / (10 * b)) := by gcongr
        _ = δ / 10 := by field_simp
    obtain ⟨N0, hN0⟩ := Asm_flat ε hε
    rw [Filter.eventually_atTop]
    refine ⟨max (N0 + 2) (⌈2 / δ⌉₊ + 2), fun n hn => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by have := le_of_max_le_left hn; omega⟩
    have hN1 : N0 ≤ N := by have := le_of_max_le_left hn; omega
    have hN2 : ⌈2 / δ⌉₊ ≤ N := by have := le_of_max_le_right hn; omega
    have hN2r : 2 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
    have hNδ : 2 ≤ δ * N := by
      rw [div_le_iff₀ hδ] at hN2r; linarith
    obtain ⟨q, hq0, hqub, hqw⟩ := hN0 N hN1
    have hm0 : 0 ≤ (1 - ε) * q := by
      have : 0 ≤ 1 - ε := by linarith
      positivity
    obtain ⟨hmid1, hmid2⟩ := Asm_middle N q ((1 - ε) * q) hqub hqw
    have hmax := Asm_maxSpace_le N q hqub
    have hN0r : (0 : ℝ) ≤ N := by positivity
    have hmidpos : 0 < (middleSize (N + 2) : ℝ) := by
      have : 0 < (1 - ε) * q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1)) := by
        have : 0 < 1 - ε := by linarith
        have : 0 < ((N : ℝ) + 2) * ((N : ℝ) + 2 - 1) := by nlinarith
        positivity
      linarith
    rw [div_lt_iff₀ hmidpos]
    -- 5 n^2 q / 4 < b * (1-ε) q n (n-1)
    have hcore : 5 * ((N : ℝ) + 2) ^ 2 / 4 * q <
        b * ((1 - ε) * q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1))) := by
      have hb1 : 5 / 4 + 9 * δ / 10 ≤ b * (1 - ε) := by nlinarith
      have hpos : 0 < q * ((N : ℝ) + 2) := by positivity
      have h3 : 5 * ((N : ℝ) + 2) / 4 < (5 / 4 + 9 * δ / 10) * ((N : ℝ) + 2 - 1) := by
        nlinarith
      have h4 : (5 / 4 + 9 * δ / 10) * ((N : ℝ) + 2 - 1) ≤ b * (1 - ε) * ((N : ℝ) + 2 - 1) := by
        have : (0 : ℝ) ≤ (N : ℝ) + 2 - 1 := by linarith
        exact mul_le_mul_of_nonneg_right hb1 this
      have h5 : 5 * ((N : ℝ) + 2) / 4 < b * (1 - ε) * ((N : ℝ) + 2 - 1) := lt_of_lt_of_le h3 h4
      have := mul_lt_mul_of_pos_left h5 hpos
      nlinarith
    calc (maxSpace (N + 2) : ℝ) ≤ 5 * ((N : ℝ) + 2) ^ 2 / 4 * q := hmax
      _ < b * ((1 - ε) * q * (((N : ℝ) + 2) * ((N : ℝ) + 2 - 1))) := hcore
      _ ≤ b * (middleSize (N + 2) : ℝ) := by
          have := hmid1
          exact mul_le_mul_of_nonneg_left (by linarith) hb0.le


end OMA.S_mo_289686

theorem OMA.solution : type_of% @OMA.S_mo_289686.main := OMA.S_mo_289686.Asm_main
