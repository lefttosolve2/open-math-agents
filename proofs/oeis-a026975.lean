import OMAStatements.S_oeis_a026975

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a026975.lean (via LTS Wiki)
-- Keep the boundary formulas for T and act on weights two rows at a time.
namespace OMA.P026975

open OMA.S_oeis_a026975 Finset

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

lemma T_gt : ∀ n k : ℕ, n < k → T n k = 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => by rw [T]
  | 1, 0, h => by omega
  | 1, k + 1, h => by
    rw [T]
    rw [if_neg (by omega)]
  | n + 2, 0, h => by omega
  | n + 2, k + 1, h => by
    rw [T]
    rw [if_neg (by omega), if_neg (by omega)]

lemma T_diag : ∀ n : ℕ, T n n = 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [T]
    rw [if_pos rfl]

lemma T_rec (n k : ℕ) : T (n + 2) (k + 1)
    = T (n + 1) k + T (n + 1) (k + 1) + (if n % 2 = 0 ∧ k % 2 = 0 then T n k else 0) := by
  conv_lhs => rw [T]
  by_cases h1 : k + 1 = n + 2
  · have hk : k = n + 1 := by omega
    subst hk
    rw [if_pos h1, T_diag (n + 1), T_gt (n + 1) (n + 1 + 1) (by omega), if_neg (by omega)]
    norm_num
  · by_cases h2 : k + 1 < n + 2
    · rw [if_neg h1, if_pos h2]
      by_cases hc : (n + 2) % 2 = 0 ∧ (k + 1) % 2 = 1
      · rw [if_pos hc, if_pos (by omega)]
        ring
      · rw [if_neg hc, if_neg (by omega)]
        ring
    · rw [if_neg h1, if_neg h2, T_gt (n + 1) k (by omega), T_gt (n + 1) (k + 1) (by omega),
        T_gt n k (by omega)]
      simp

def W (n : ℕ) (g : ℕ → ℤ) := ∑ k ∈ range (n + 1), g k * T n k

lemma plus (n : ℕ) (g h : ℕ → ℤ) :
    W n g + W n h = W n (fun k => g k + h k) := by
  simp [W, add_mul, sum_add_distrib]

lemma pad (n : ℕ) (g : ℕ → ℤ) :
    W n g = ∑ k ∈ range (n + 2), g k * T n k := by
  unfold W
  rw [sum_range_succ _ (n + 1), T_gt n (n + 1) (by omega), mul_zero, add_zero]

lemma step (n : ℕ) (g : ℕ → ℤ) :
    W (n + 2) g = W (n + 1) g + W (n + 1) (fun k => g (k + 1)) +
      W n (fun k => if n % 2 = 0 ∧ k % 2 = 0 then g (k + 1) else 0) := by
  have shift : W (n + 1) g =
      (∑ k ∈ range (n + 2), g (k + 1) * T (n + 1) (k + 1)) + g 0 := by
    rw [pad, sum_range_succ', T_zero, mul_one]
  rw [shift, pad n]
  unfold W
  rw [sum_range_succ' _ (n + 2), T_zero, mul_one,
    add_right_comm _ (g 0), add_right_comm _ (g 0),
    ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (· + g 0) (sum_congr rfl ?_)
  intro k _
  rw [T_rec]
  split <;> ring

lemma oddRow (n : ℕ) (hn : n % 2 = 0) (g : ℕ → ℤ) :
    W (n + 1) g = W n (fun k => g k + g (k + 1)) := by
  cases n with
  | zero =>
    unfold W
    rw [sum_range_succ _ (0 + 1), sum_range_succ _ 0, sum_range_succ _ 0]
    simp [T]
  | succ n =>
    have h : n % 2 ≠ 0 := by omega
    rw [step, plus]
    simp [W, h]

def L (g : ℕ → ℤ) (k : ℕ) :=
  g k + (if k % 2 = 0 then 3 else 2) * g (k + 1) + g (k + 2)

lemma evenRow (n : ℕ) (hn : n % 2 = 0) (g : ℕ → ℤ) :
    W (n + 2) g = W n (L g) := by
  rw [step, plus, oddRow n hn, plus]
  unfold W
  refine sum_congr rfl ?_
  intro k _
  simp only [L, hn, true_and]
  split <;> ring

-- The operator L² - 4L - 2 turns affine weights with alternating offsets
-- into period-two weights. A second application therefore gives zero.
lemma residual (n : ℕ) (hn : n % 2 = 0) (g : ℕ → ℤ) (u v w : ℤ)
    (hg : ∀ k, g k = u * k + if k % 2 = 0 then v else w) :
    W (n + 4) g - 4 * W (n + 2) g - 2 * W n g =
      W n (fun k => if k % 2 = 0 then 24 * u else 20 * u) := by
  have h4 : W (n + 4) g = W n (L (L g)) :=
    (evenRow (n + 2) (by omega) g).trans (evenRow n hn _)
  rw [h4, evenRow n hn]
  unfold W
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro k _
  have s (i : ℕ) : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
  have t (i : ℕ) : (i + 2) % 2 = 0 ↔ i % 2 = 0 := by omega
  by_cases hk : k % 2 = 0 <;>
    simp only [L, hg, s, hk, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      not_true_eq_false, not_false_eq_true, if_true, if_false] <;> ring

lemma core (n : ℕ) (hn : n % 2 = 0) (g : ℕ → ℤ) (u v : ℤ)
    (hg : ∀ k, g k = u * k + v) :
    W (n + 8) g = 8 * W (n + 6) g - 12 * W (n + 4) g - 16 * W (n + 2) g - 4 * W n g := by
  have h (k : ℕ) : g k = u * k + if k % 2 = 0 then v else v := by simp [hg]
  let f : ℕ → ℤ := fun k => if k % 2 = 0 then 24 * u else 20 * u
  have hf : W (n + 4) f - 4 * W (n + 2) f - 2 * W n f = 0 := by
    rw [residual n hn f 0 (24 * u) (20 * u) (by intro k; simp [f])]
    simp [W]
  dsimp [f] at hf
  linarith only [residual n hn g u v v h, residual (n + 2) (by omega) g u v v h,
    residual (n + 4) (by omega) g u v v h, hf]

end OMA.P026975

open OMA.S_oeis_a026975 OMA.P026975 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026975.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
  rw [show j + 8 - 2 = j + 6 by omega, show j + 8 - 4 = j + 4 by omega,
    show j + 8 - 6 = j + 2 by omega, show j + 8 - 8 = j by omega]
  let g : ℕ → ℤ := fun k => (k : ℤ) + 1
  by_cases hj : j % 2 = 0
  · exact core j hj g 1 1 (by intro k; simp [g])
  · obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    have hh := core b (by omega) (fun k => g k + g (k + 1)) 2 3
      (by intro k; simp [g]; ring)
    have hodd (m : ℕ) (hm : m % 2 = 0) :
        W m (fun k => g k + g (k + 1)) = a (m + 1) := (oddRow m hm g).symm
    rw [hodd (b + 8) (by omega), hodd (b + 6) (by omega), hodd (b + 4) (by omega),
      hodd (b + 2) (by omega), hodd b (by omega)] at hh
    exact hh
