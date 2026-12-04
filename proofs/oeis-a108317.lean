import OMAStatements.S_oeis_a108317
import Mathlib

open OMA.S_oeis_a108317

lemma rep_succ_aux (n k : ℕ) :
    repeatDigits n (k + 1) = n + 10 ^ (Nat.digits 10 n).length * repeatDigits n k := by
  simp [repeatDigits, List.replicate_succ, List.flatten_cons, Nat.ofDigits_append,
    Nat.ofDigits_digits]

lemma rep_modEq_aux (n m d : ℕ) (hd : (Nat.digits 10 n).length = d) (h : 10 ^ d ≡ 1 [MOD m]) :
    ∀ k, repeatDigits n k ≡ k * n [MOD m]
  | 0 => by simp [repeatDigits]; rfl
  | k + 1 => by
    rw [rep_succ_aux, hd]
    have := (Nat.ModEq.refl n).add (h.mul (rep_modEq_aux n m d hd h k))
    simpa [add_mul, add_comm] using this

lemma rep_ge_aux (n k : ℕ) (hk : 0 < k) : n ≤ repeatDigits n k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rep_succ_aux]; omega

lemma key_aux (n k m d : ℕ) (hk : 0 < k) (hd : (Nat.digits 10 n).length = d)
    (h : 10 ^ d ≡ 1 [MOD m]) (hm : m ∣ n + 1) (hm2 : m < n + 1) (hm1 : 1 < m) :
    ¬ (repeatDigits n k + k).Prime := by
  intro hp
  have h1 : repeatDigits n k + k ≡ k * n + k * 1 [MOD m] :=
    (rep_modEq_aux n m d hd h k).add (by simp; rfl)
  have h2 : m ∣ repeatDigits n k + k := by
    rw [← mul_add] at h1
    exact (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2
      (dvd_mul_of_dvd_right hm k))))
  have h3 := rep_ge_aux n k hk
  rcases hp.eq_one_or_self_of_dvd m h2 with h4 | h4 <;> omega

lemma pow3_aux (d : ℕ) : 10 ^ d ≡ 1 [MOD 3] := by
  simpa using (show 10 ≡ 1 [MOD 3] by decide).pow d

theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := by
  intro n hn k hk
  fin_cases hn <;>
    first
    | exact key_aux _ k 3 _ hk rfl (pow3_aux _) (by decide) (by decide) (by decide)
    | exact key_aux _ k 11 2 hk (by norm_num) (by decide) (by decide) (by decide) (by decide)
