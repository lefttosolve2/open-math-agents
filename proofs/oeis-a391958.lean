import OMAStatements.S_oeis_a391958
import Mathlib

/-!
Proof of the two conjectured rules of OEIS A391958.

With v = the 2-adic valuation, a(n) = Sum_{k=1..n} (4k - 2n - 1) v(k) and, writing
S(N) = Sum_{k=1..N} v(k):
* a(N+1) = a(N) + (2N+1) v(N+1) - 2 S(N), S(N+1) = S(N) + v(N+1);
* a(2M) = 2 a(M) + 3M + S(M) and S(2M) = M + S(M) (induction on M), which with
  S(2^t) = 2^t - 1 gives Eq.1;
* if 2^m divides M and j < 2^m then v(M+i) = v(i) for 0 < i <= j, hence
  a(M+j) = a(M) + a(j) + 2M S(j) - 2j S(M) (induction on j); with M = n*2^m, j = 2^(m-1),
  S(n*2^m) = n(2^m - 1) + S(n) and Sum_{i=1..n} A001511(i) = n + S(n) this is Eq.2.
-/

namespace OMA.A391958Proof

open OMA.S_oeis_a391958

/-- S(N) = Sum_{k=1..N} v(k). -/
def S (N : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 N, (padicValNat 2 k : ℤ)

theorem a_eq (n : ℕ) :
    a n = ∑ k ∈ Finset.Icc 1 n, (4 * (k : ℤ) - 2 * n - 1) * (padicValNat 2 k : ℤ) := by
  unfold a A391956
  have key : ∀ s : Finset ℕ, (∀ k ∈ s, k ≠ 0) →
      padicValRat 2 (∏ k ∈ s, (k : ℚ) ^ (4 * (k : ℤ) - 2 * n - 1)) =
        ∑ k ∈ s, (4 * (k : ℤ) - 2 * n - 1) * (padicValNat 2 k : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      intro hs
      have hx0 : x ≠ 0 := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ k ∈ s, k ≠ 0 := fun k hk => hs k (Finset.mem_insert_of_mem hk)
      rw [Finset.prod_insert hx, Finset.sum_insert hx, padicValRat.mul, padicValRat.zpow,
        padicValRat.of_nat, ih hs']
      · exact zpow_ne_zero _ (by exact_mod_cast hx0)
      · exact Finset.prod_ne_zero_iff.mpr fun k hk => zpow_ne_zero _ (by exact_mod_cast hs' k hk)
  exact key _ fun k hk => by simp at hk; omega

theorem a_zero : a 0 = 0 := by rw [a_eq]; simp

theorem S_zero : S 0 = 0 := by simp [S]

theorem a_succ (N : ℕ) :
    a (N + 1) = a N + (2 * (N : ℤ) + 1) * (padicValNat 2 (N + 1) : ℤ) - 2 * S N := by
  rw [a_eq, a_eq, Finset.sum_Icc_succ_top (by omega)]
  unfold S
  have h : ∑ k ∈ Finset.Icc 1 N, (4 * (k : ℤ) - 2 * ((N + 1 : ℕ) : ℤ) - 1) *
      (padicValNat 2 k : ℤ) = ∑ k ∈ Finset.Icc 1 N, (4 * (k : ℤ) - 2 * N - 1) *
      (padicValNat 2 k : ℤ) - 2 * ∑ k ∈ Finset.Icc 1 N, (padicValNat 2 k : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [h]
  push_cast
  ring

theorem S_succ (N : ℕ) : S (N + 1) = S N + (padicValNat 2 (N + 1) : ℤ) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem v_even {k : ℕ} (hk : k ≠ 0) : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
  rw [padicValNat.mul (by norm_num) hk, padicValNat_self]

theorem v_odd (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem double (M : ℕ) : a (2 * M) = 2 * a M + 3 * M + S M ∧ S (2 * M) = M + S M := by
  induction M with
  | zero => simp [a_zero, S_zero]
  | succ M ih =>
    obtain ⟨IH1, IH2⟩ := ih
    have h1 := a_succ (2 * M)
    have h2 := a_succ (2 * M + 1)
    have h3 := S_succ (2 * M)
    have h4 := S_succ (2 * M + 1)
    have h7 := a_succ M
    have h8 := S_succ M
    rw [v_odd] at h1 h3
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, v_even (by omega)] at h2 h4
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring] at h2 h4 ⊢
    push_cast at h1 h2 h3 h4 h7 h8 ⊢
    constructor
    · linear_combination h2 + h1 - 2 * h3 + IH1 - 4 * IH2 - 2 * h7 - h8
    · linear_combination h4 + h3 + IH2 - h8

theorem S_pow (t : ℕ) : S (2 ^ t) = 2 ^ t - 1 := by
  induction t with
  | zero => simp [S]
  | succ t ih =>
    rw [pow_succ, mul_comm, (double (2 ^ t)).2, ih]
    push_cast
    ring

theorem S_mul (n m : ℕ) : S (n * 2 ^ m) = (n : ℤ) * (2 ^ m - 1) + S n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n * 2 ^ (m + 1) = 2 * (n * 2 ^ m) by ring, (double _).2, ih]
    push_cast
    ring

theorem v_shift {m M j : ℕ} (hM : 2 ^ m ∣ M) (hj0 : 0 < j) (hj : j < 2 ^ m) :
    padicValNat 2 (M + j) = padicValNat 2 j := by
  have hdj : 2 ^ padicValNat 2 j ∣ j := pow_padicValNat_dvd
  have hndj : ¬ 2 ^ (padicValNat 2 j + 1) ∣ j := pow_succ_padicValNat_not_dvd (by omega)
  have htm : padicValNat 2 j < m := by
    by_contra hc
    push Not at hc
    have h1 : 2 ^ m ≤ 2 ^ padicValNat 2 j := Nat.pow_le_pow_right (by norm_num) hc
    have h2 : 2 ^ padicValNat 2 j ≤ j := Nat.le_of_dvd hj0 hdj
    omega
  have hM1 : 2 ^ (padicValNat 2 j + 1) ∣ M := (pow_dvd_pow 2 htm).trans hM
  have hMt : 2 ^ padicValNat 2 j ∣ M := (pow_dvd_pow 2 htm.le).trans hM
  apply le_antisymm
  · by_contra h
    push Not at h
    have : 2 ^ (padicValNat 2 j + 1) ∣ M + j := (padicValNat_dvd_iff_le (by omega)).mpr h
    exact hndj ((Nat.dvd_add_right hM1).mp this)
  · exact (padicValNat_dvd_iff_le (by omega)).mp (dvd_add hMt hdj)

theorem block {m M : ℕ} (hM : 2 ^ m ∣ M) : ∀ j : ℕ, j < 2 ^ m →
    a (M + j) = a M + a j + 2 * (M : ℤ) * S j - 2 * (j : ℤ) * S M ∧ S (M + j) = S M + S j := by
  intro j
  induction j with
  | zero => intro _; simp [a_zero, S_zero]
  | succ j ih =>
    intro hj
    obtain ⟨IH1, IH2⟩ := ih (by omega)
    have hA := a_succ (M + j)
    have hB := a_succ j
    have hC := S_succ j
    have hD := S_succ (M + j)
    rw [show M + j + 1 = M + (j + 1) by ring, v_shift hM (by omega) hj] at hA hD
    rw [show M + (j + 1) = M + j + 1 by ring] at hA hD ⊢
    push_cast at hA hB hC hD ⊢
    constructor
    · linear_combination hA + IH1 - 2 * IH2 - hB - 2 * (M : ℤ) * hC
    · linear_combination hD + IH2 - hC

theorem sum_ruler (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (A001511 i : ℤ) = n + S n := by
  unfold S A001511
  rw [Finset.sum_congr rfl (g := fun i => (1 : ℤ) + (padicValNat 2 i : ℤ)), Finset.sum_add_distrib]
  · simp
  · intro i hi
    simp at hi
    rw [v_even (by omega)]
    push_cast
    ring

end OMA.A391958Proof

open OMA.A391958Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a391958.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h := a_succ 0
    simp [a_zero, S_zero] at h
    exact h
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    have hA := (double (2 ^ t)).1
    have hS := S_pow t
    push_cast at hA
    linear_combination hA + hS
  · intro n m hn hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hB := (block (m := r + 1) (M := n * 2 ^ (r + 1)) (dvd_mul_left _ _) (2 ^ r)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))).1
    have hSpow := S_pow r
    have hSmul := S_mul n (r + 1)
    have hSum := sum_ruler n
    push_cast at hB
    linear_combination hB + (2 * (n : ℤ) * 2 ^ (r + 1)) * hSpow - 2 * 2 ^ r * hSmul +
      2 ^ (r + 1) * hSum
