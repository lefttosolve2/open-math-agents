import OMAStatements.S_arxiv_1809_03462
import Mathlib

/-!
Proof of arxiv-1809.03462 (Lemma 2). With `c n = C(2n, n) / 4ⁿ` one has
`w k = c (k-1) - c k` (from `(k+1) C(2k+2, k+1) = 2(2k+1) C(2k, k)`) and the convolution
`∑_{i ≤ m} c i c (m-i) = 1` (proved via `∑ C(2i,i) C(2(m-i),m-i) = 4^m`, by symmetrizing
`∑ i C(2i,i) C(2(m-i),m-i)`). Then `∑_{k=1}^{n} c (n-k) w k = 1 - (1 - c n) = c n`, and strong
induction on `r` gives `p r = c (r-1)`.
-/

namespace OMA.P_arxiv_1809_03462

open Finset

noncomputable def b (i : ℕ) : ℝ := (Nat.centralBinom i : ℝ)

theorem b_succ (i : ℕ) : ((i : ℝ) + 1) * b (i + 1) = 2 * (2 * i + 1) * b i := by
  have := Nat.succ_mul_centralBinom_succ i
  unfold b
  exact_mod_cast this

noncomputable def S (m : ℕ) : ℝ := ∑ i ∈ range (m + 1), b i * b (m - i)
noncomputable def T (m : ℕ) : ℝ := ∑ i ∈ range (m + 1), (i : ℝ) * (b i * b (m - i))

theorem T_symm (m : ℕ) : 2 * T m = m * S m := by
  have h : T m = ∑ i ∈ range (m + 1), ((m : ℝ) - i) * (b i * b (m - i)) := by
    unfold T
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega,
      Nat.cast_sub (by omega)]
    ring
  have : 2 * T m = T m + ∑ i ∈ range (m + 1), ((m : ℝ) - i) * (b i * b (m - i)) := by rw [← h]; ring
  rw [this, T, ← sum_add_distrib, S, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem T_succ (n : ℕ) : T (n + 1) = 4 * T n + 2 * S n := by
  unfold T S
  rw [sum_range_succ', mul_sum, mul_sum, ← sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [show n + 1 - (j + 1) = n - j by omega]
  have := b_succ j
  push_cast
  linear_combination (b (n - j)) * this

theorem S_eq (m : ℕ) : S m = 4 ^ m := by
  induction m with
  | zero => simp [S, b]
  | succ n ih =>
    have h1 := T_symm (n + 1)
    have h2 := T_symm n
    rw [T_succ] at h1
    have : ((n : ℝ) + 1) * S (n + 1) = ((n : ℝ) + 1) * (4 * 4 ^ n) := by
      push_cast at h1; rw [← ih]; linarith
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ]; linarith [mul_left_cancel₀ hn this]

noncomputable def c (n : ℕ) : ℝ := b n / 4 ^ n

theorem conv (m : ℕ) : ∑ i ∈ range (m + 1), c i * c (m - i) = 1 := by
  have h := S_eq m
  unfold S at h
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  have : ∑ i ∈ range (m + 1), c i * c (m - i) = (∑ i ∈ range (m + 1), b i * b (m - i)) / 4 ^ m := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    unfold c
    rw [show (4 : ℝ) ^ m = 4 ^ i * 4 ^ (m - i) by rw [← pow_add]; congr 1; omega]
    field_simp
  rw [this, h, div_self h4]

theorem w_eq (k : ℕ) (hk : 1 ≤ k) :
    2 / (k : ℝ) * ((2 * k - 2).choose (k - 1) : ℝ) / 4 ^ k = c (k - 1) - c k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hb := b_succ j
  unfold c
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (j + 1) - 2 = 2 * j by omega]
  have hbj : ((2 * j).choose j : ℝ) = b j := rfl
  rw [hbj]
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hb1 : b (j + 1) = 2 * (2 * j + 1) * b j / ((j : ℝ) + 1) := by
    field_simp; linarith
  rw [hb1, pow_succ]
  push_cast
  field_simp
  ring

theorem key (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, c (n - k) * (c (k - 1) - c k) = c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hI : Icc 1 (m + 1) = Ico 1 (m + 2) := by ext x; simp; omega
  rw [hI, sum_Ico_eq_sum_range]
  simp only [show m + 2 - 1 = m + 1 by omega, mul_sub, sum_sub_distrib]
  have e1 : ∑ k ∈ range (m + 1), c (m + 1 - (1 + k)) * c (1 + k - 1) = 1 := by
    rw [← conv m, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show m + 1 - (1 + (m + 1 - 1 - i)) = i by omega,
      show 1 + (m + 1 - 1 - i) - 1 = m - i by omega]
  have e2 : ∑ k ∈ range (m + 1), c (m + 1 - (1 + k)) * c (1 + k) = 1 - c (m + 1) := by
    have h := conv (m + 1)
    rw [sum_range_succ'] at h
    simp only [Nat.sub_zero] at h
    have hc0 : c 0 = 1 := by simp [c, b]
    rw [hc0, one_mul] at h
    rw [← h]
    have : ∑ k ∈ range (m + 1), c (m + 1 - (1 + k)) * c (1 + k) =
        ∑ k ∈ range (m + 1), c (k + 1) * c (m + 1 - (k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [add_comm 1 k]; ring
    rw [this]; ring
  rw [e1, e2]; ring

theorem main_aux : ∀ p : ℕ → ℝ, p 1 = 1 →
    (∀ r : ℕ, 2 ≤ r → p r = ∑ k ∈ Finset.Icc 1 (r - 1),
      p (r - k) * (2 / (k : ℝ) * ((2 * k - 2).choose (k - 1) : ℝ) / 4 ^ k)) →
    ∀ r : ℕ, 1 ≤ r → p r = ((2 * r - 2).choose (r - 1) : ℝ) / 4 ^ (r - 1) := by
  intro p h1 hrec r hr
  have hc : ∀ r, 1 ≤ r → ((2 * r - 2).choose (r - 1) : ℝ) / 4 ^ (r - 1) = c (r - 1) := by
    intro r hr
    unfold c b Nat.centralBinom
    rw [show 2 * r - 2 = 2 * (r - 1) by omega]
  rw [hc r hr]
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases h : r = 1
    · subst h; rw [h1]; simp [c, b]
    · have hr2 : 2 ≤ r := by omega
      rw [hrec r hr2, ← key (r - 1) (by omega)]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_Icc.1 hk
      rw [ih (r - k) (by omega) (by omega), w_eq k hk'.1, show r - k - 1 = r - 1 - k by omega]

end OMA.P_arxiv_1809_03462

open OMA.S_arxiv_1809_03462 OMA.P_arxiv_1809_03462 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03462.main := by
  intro p h1 hrec
  exact main_aux p h1 (fun r hr => by rw [hrec r hr]; rfl)
