import OMAStatements.S_oeis_a353063
import Mathlib
namespace OMA.W
open OMA.S_oeis_a353063

def o : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N+1, k => k % 2 + o N (A k)

lemma it_succ (N k : ℕ) : A^[N+1] k = A^[N] (A k) := Function.iterate_succ_apply A N k

lemma A_add (k c N : ℕ) :
    A (k + c * 2^(N+1)) = A k + (if k % 2 = 0 then c else 3*c) * 2^N := by
  have e : c * 2^(N+1) = 2 * (c * 2^N) := by ring
  have par : (k + c * 2^(N+1)) % 2 = k % 2 := by omega
  unfold A
  rw [par]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp only [h, if_true]; rw [e]; omega
  · simp only [h, one_ne_zero, if_false]; rw [e, mul_assoc]; omega

lemma L1 : ∀ N k c : ℕ,
    A^[N] (k + c * 2^N) = A^[N] k + c * 3^(o N k) ∧ o N (k + c * 2^N) = o N k := by
  intro N
  induction N with
  | zero => intro k c; simp [o]
  | succ N ih =>
    intro k c
    have hpar : (k + c * 2^(N+1)) % 2 = k % 2 := by
      have e : c * 2^(N+1) = 2 * (c * 2^N) := by ring
      omega
    rw [it_succ, it_succ]
    simp only [o, hpar, A_add]
    by_cases h : k % 2 = 0
    · simp only [h, if_true]
      obtain ⟨h1, h2⟩ := ih (A k) c
      rw [h1, h2]; simp
    · simp only [h, if_false]
      obtain ⟨h1, h2⟩ := ih (A k) (3*c)
      rw [h1, h2]
      have h' : k % 2 = 1 := by omega
      rw [h']
      constructor
      · ring
      · rfl

lemma o_zero (N : ℕ) : o N 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [o, A, ih]

lemma it_zero (N : ℕ) : A^[N] 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [it_succ]; simpa [A] using ih

lemma L2 : ∀ N m : ℕ, m < 2^N → A^[N] m < 3^(o N m) := by
  intro N
  induction N with
  | zero => intro m hm; simp at hm; simp [hm, o]
  | succ N ih =>
    intro m hm
    rw [it_succ]
    simp only [o]
    rw [pow_succ] at hm
    by_cases h : m % 2 = 0
    · have : A m < 2^N := by unfold A; rw [if_pos h]; omega
      simpa [h] using ih _ this
    · have hv : A m < 3 * 2^N := by unfold A; rw [if_neg h]; omega
      have hpos : 0 < 2^N := by positivity
      have hf : A m / 2^N ≤ 2 := by
        have : A m / 2^N < 3 := (Nat.div_lt_iff_lt_mul hpos).2 hv
        omega
      obtain ⟨h1, h2⟩ := L1 N (A m % 2^N) (A m / 2^N)
      have e : A m % 2^N + A m / 2^N * 2^N = A m := by
        rw [mul_comm]; exact Nat.mod_add_div _ _
      rw [e] at h1 h2
      have ihm := ih (A m % 2^N) (Nat.mod_lt _ hpos)
      have h' : m % 2 = 1 := by omega
      rw [h1, h2, h', pow_add, pow_one]
      have := Nat.mul_le_mul_right (3 ^ o N (A m % 2 ^ N)) hf
      omega

lemma T_even (N k : ℕ) (hk : k % 2 = 0) : T (N+2) k = T (N+1) (k/2) := by
  rw [T]; simp [hk]

lemma T_hi (N k : ℕ) (hk : k % 2 = 1) (h : 2 * 2^N < k) :
    |T (N+2) k| = 3 * |T (N+1) (2^N + (3 * (k - 2 * 2^N) + 1) / 2 % 2^N)| := by
  rw [T]; simp only [hk, h, if_true, one_ne_zero, if_false]
  split_ifs <;> simp [abs_mul]

lemma T_lo (N k : ℕ) (hk : k % 2 = 1) (h : ¬ 2 * 2^N < k)
    (hs : T (N+1) (2^N + (3 * k + 1) / 2 % 2^N) ≠ 0) :
    |T (N+2) k| = abs (2 * (2 - (((3 * k + 1) / 2 / 2^N : ℕ) : ℤ)) *
      abs (T (N+1) (2^N + (if (3 * k + 1) / 2 % 2^N = 0 then 2^N else (3 * k + 1) / 2 % 2^N))) +
      abs (T (N+1) (if (3 * k + 1) / 2 % 2^N = 0 then 2^N else (3 * k + 1) / 2 % 2^N))) := by
  rw [T]
  simp only [hk, h, if_false, one_ne_zero]
  rw [abs_mul, abs_neg]
  have : abs (Int.sign (3 * T (N + 1) (2 ^ N + (3 * k + 1) / 2 % 2 ^ N) *
      (-1) ^ (if (3 * k + 1) / 2 % 2 ^ N = 0 then (3 * k + 1) / 2 / 2 ^ N - 1
        else (3 * k + 1) / 2 / 2 ^ N))) = 1 := by
    rw [Int.abs_sign_of_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero _ (by norm_num))
  rw [this, mul_one]

lemma A_odd (k : ℕ) (hk : k % 2 = 1) : A k = (3 * k + 1) / 2 := by
  unfold A; rw [if_neg (by omega)]

lemma A_even (k : ℕ) (hk : k % 2 = 0) : A k = k / 2 := by
  unfold A; rw [if_pos hk]

lemma key : ∀ N : ℕ,
    (∀ k, 1 ≤ k → k ≤ 2^N → |T (N+1) (2^N + k)| = 3^(o N k)) ∧
    (∀ k, 1 ≤ k → k < 2^N → |T (N+1) k| = 2 * 3^(o N k) - 2 * (A^[N] k : ℤ) - 1) ∧
    |T (N+1) (2^N)| = 1 := by
  intro N
  induction N with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro k h1 h2; simp [T, o]
    · intro k h1 h2; simp at h2; omega
    · simp [T]
  | succ N ih =>
    obtain ⟨iha, ihb, ihc⟩ := ih
    have hpos : 0 < 2^N := by positivity
    have hpow : 2^(N+1) = 2 * 2^N := by ring
    have ohN : o N (2^N) = 0 := by
      have := (L1 N 0 1).2
      simpa [o_zero] using this
    have hiaN : |T (N+1) (2^N + 2^N)| = 1 := by
      rw [iha _ hpos le_rfl, ohN]; simp
    have odd_facts : ∀ j, j % 2 = 1 → j < 2 * 2^N →
        |T (N+1) (2^N + A j % 2^N)| = 3^(o N (A j)) ∧
        abs (2 * (2 - ((A j / 2^N : ℕ) : ℤ)) *
          abs (T (N+1) (2^N + (if A j % 2^N = 0 then 2^N else A j % 2^N))) +
          abs (T (N+1) (if A j % 2^N = 0 then 2^N else A j % 2^N)))
          = 2 * (3 * 3^(o N (A j))) - 2 * (A^[N] (A j) : ℤ) - 1 := by
      intro j hj hjlt
      have hv : A j < 3 * 2^N := by rw [A_odd j hj]; omega
      have hf : A j / 2^N ≤ 2 := by
        have : A j / 2^N < 3 := (Nat.div_lt_iff_lt_mul hpos).2 hv
        omega
      obtain ⟨h1, h2⟩ := L1 N (A j % 2^N) (A j / 2^N)
      have e : A j % 2^N + A j / 2^N * 2^N = A j := by
        rw [mul_comm]; exact Nat.mod_add_div _ _
      rw [e] at h1 h2
      have hmlt : A j % 2^N < 2^N := Nat.mod_lt _ hpos
      have hfz : ((A j / 2^N : ℕ) : ℤ) ≤ 2 := by exact_mod_cast hf
      by_cases hm : A j % 2^N = 0
      · rw [hm] at h1 h2
        rw [o_zero] at h2
        rw [it_zero, o_zero] at h1
        simp only [hm, if_true, add_zero]
        rw [ihc, hiaN, h1, h2]
        refine ⟨by simp, ?_⟩
        rw [abs_of_nonneg (by nlinarith)]
        push_cast; ring
      · have hm1 : 1 ≤ A j % 2^N := by omega
        simp only [hm, if_false]
        rw [iha _ hm1 hmlt.le, ihb _ hm1 hmlt, h1, h2]
        refine ⟨rfl, ?_⟩
        have hB := L2 N _ hmlt
        have hBz : (A^[N] (A j % 2^N) : ℤ) < 3 ^ o N (A j % 2^N) := by exact_mod_cast hB
        have hD : (0:ℤ) < 3 ^ o N (A j % 2^N) := by positivity
        rw [abs_of_nonneg (by nlinarith)]
        push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · intro k hk1 hk2
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [T_even _ _ (by omega)]
        have : (2^(N+1) + k) / 2 = 2^N + k / 2 := by omega
        rw [this, iha _ (by omega) (by omega)]
        simp only [o, hk, zero_add, A_even k hk]
      · have hklt : k < 2 * 2^N := by omega
        rw [T_hi _ _ (by omega) (by omega)]
        have : 2^(N+1) + k - 2 * 2^N = k := by omega
        rw [this, ← A_odd k hk, (odd_facts k hk hklt).1]
        simp only [o, hk, pow_add, pow_one]
    · intro k hk1 hk2
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [T_even _ _ hk, ihb _ (by omega) (by omega), it_succ]
        simp only [o, hk, zero_add, A_even k hk]
      · have hklt : k < 2 * 2^N := by omega
        have hX := (odd_facts k hk hklt).1
        rw [A_odd k hk] at hX
        rw [T_lo _ _ hk (by omega) (by
          intro h0; rw [h0] at hX; simp at hX; exact absurd hX.symm (by positivity)),
          ← A_odd k hk, (odd_facts k hk hklt).2, it_succ]
        simp only [o, hk, pow_add, pow_one]
    · rw [T_even _ _ (by omega)]
      have : 2^(N+1) / 2 = 2^N := by omega
      rw [this, ihc]

lemma A_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ A k := by
  unfold A; split_ifs <;> omega

lemma it_pos (N k : ℕ) (hk : 1 ≤ k) : 1 ≤ A^[N] k := by
  induction N generalizing k with
  | zero => simpa using hk
  | succ N ih => rw [it_succ]; exact ih _ (A_pos k hk)

end OMA.W

theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  intro H m hm
  obtain ⟨n, hn, hq⟩ := H m hm
  rcases n with _ | _ | N
  · simp at hn; omega
  · simp at hn; omega
  · have e : N + 1 + 1 - 1 = N + 1 := by omega
    rw [e] at hn hq
    obtain ⟨ka, kb, -⟩ := OMA.W.key (N+1)
    rw [ka m hm hn.le, kb m hm hn] at hq
    have h2 : (2 * 3 ^ OMA.W.o (N+1) m - 2 * (OMA.S_oeis_a353063.A^[N+1] m : ℤ) - 1 + 1) / 2
        = 3 ^ OMA.W.o (N+1) m - (OMA.S_oeis_a353063.A^[N+1] m : ℤ) := by
      have : (2 * 3 ^ OMA.W.o (N+1) m - 2 * (OMA.S_oeis_a353063.A^[N+1] m : ℤ) - 1 + 1)
        = 2 * (3 ^ OMA.W.o (N+1) m - (OMA.S_oeis_a353063.A^[N+1] m : ℤ)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [h2] at hq
    have hB : OMA.S_oeis_a353063.A^[N+1] m ≤ 2 := by
      have : (OMA.S_oeis_a353063.A^[N+1] m : ℤ) ≤ 2 := by linarith
      exact_mod_cast this
    have hB1 := OMA.W.it_pos (N+1) m hm
    rcases Nat.lt_or_ge (OMA.S_oeis_a353063.A^[N+1] m) 2 with h | h
    · exact ⟨N+1, by omega⟩
    · refine ⟨N+2, ?_⟩
      rw [Function.iterate_succ_apply']
      have : OMA.S_oeis_a353063.A^[N+1] m = 2 := by omega
      rw [this]; rfl
