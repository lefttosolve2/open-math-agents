import OMAReductions.R_oeis_a269329_R1
import Mathlib

/-!
# Proof of `oeis-a269329.R1.H1`

A table gives the two distinct primes for each 6 < n <= 300; it is checked by the kernel with a
structural trial-division test proved equivalent to `Nat.Prime`.
-/

namespace A269

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def W : List ℕ := [0, 0, 0, 0, 0, 0, 0, 2003, 3005, 2005, 3007, 2007, 5007, 3007, 3011, 2011, 3013, 2013, 5013, 3013, 3017, 2017, 3019, 2019, 5019, 3019, 3023, 2023, 5023, 3023, 7023, 7017, 3029, 2029, 3031, 2031, 5031, 3031, 7031, 5029, 3037, 2037, 5037, 3037, 3041, 2041, 3043, 2043, 5043, 3043, 3047, 2047, 5047, 3047, 7047, 7041, 3053, 2053, 5053, 3053, 7053, 7047, 3059, 2059, 3061, 2061, 5061, 3061, 7061, 5059, 3067, 2067, 5067, 3067, 3071, 2071, 3073, 2073, 5073, 3073, 7073, 5071, 3079, 2079, 5079, 3079, 3083, 2083, 5083, 3083, 7083, 19053, 3089, 2089, 5089, 3089, 7089, 7083, 19079, 5089, 3097, 2097, 5097, 3097, 3101, 2101, 3103, 2103, 5103, 3103, 3107, 2107, 3109, 2109, 5109, 3109, 3113, 2113, 5113, 3113, 7113, 7107, 13109, 5113, 11113, 11103, 13113, 7113, 19109, 11107, 3127, 2127, 5127, 3127, 3131, 2131, 5131, 3131, 7131, 13113, 3137, 2137, 3139, 2139, 5139, 3139, 7139, 5137, 11137, 5139, 11139, 7137, 3149, 2149, 3151, 2151, 5151, 3151, 7151, 5149, 3157, 2157, 5157, 3157, 7157, 7151, 3163, 2163, 5163, 3163, 3167, 2167, 5167, 3167, 7167, 13149, 3173, 2173, 5173, 3173, 7173, 7167, 3179, 2179, 3181, 2181, 5181, 3181, 7181, 5179, 11179, 5181, 11181, 7179, 3191, 2191, 3193, 2193, 5193, 3193, 3197, 2197, 3199, 2199, 5199, 3199, 7199, 5197, 11197, 5199, 11199, 7197, 13199, 7199, 3211, 2211, 5211, 3211, 7211, 11197, 23197, 5211, 11211, 13197, 13211, 7211, 3223, 2223, 5223, 3223, 3227, 2227, 3229, 2229, 5229, 3229, 3233, 2233, 5233, 3233, 7233, 7227, 3239, 2239, 3241, 2241, 5241, 3241, 7241, 5239, 11239, 5241, 11241, 7239, 3251, 2251, 5251, 3251, 7251, 13233, 3257, 2257, 5257, 3257, 7257, 7251, 3263, 2263, 5263, 3263, 7263, 7257, 3269, 2269, 3271, 2271, 5271, 3271, 7271, 5269, 3277, 2277, 5277, 3277, 3281, 2281, 3283, 2283, 5283, 3283, 7283, 5281, 11281, 5283, 11283, 7281, 3293, 2293, 5293, 3293, 7293]

def ok (n : ℕ) : Bool :=
  ptest (W.getD n 0 / 1000) && ptest (W.getD n 0 % 1000) &&
    decide (W.getD n 0 / 1000 ≠ W.getD n 0 % 1000) &&
    (if n % 2 = 0 then decide (n = W.getD n 0 / 1000 + W.getD n 0 % 1000)
      else decide (n = 2 * (W.getD n 0 / 1000) + W.getD n 0 % 1000))

lemma all_ok : (List.range 301).all (fun n => decide (n ≤ 6) || ok n) = true := by decide +kernel

end A269

theorem OMA.solution : OMA.R_oeis_a269329_R1.H1 := by
  intro n hn h6
  have h := List.all_eq_true.mp A269.all_ok n (List.mem_range.mpr (by omega))
  have h6' : decide (n ≤ 6) = false := by simp; omega
  simp only [h6', Bool.false_or, A269.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hq⟩, hne⟩, hs⟩ := h
  constructor
  · intro he
    have h2 : n % 2 = 0 := Nat.even_iff.mp he
    rw [if_pos h2] at hs
    simp only [decide_eq_true_eq] at hs
    exact ⟨_, _, (A269.ptest_iff _).mp hp, (A269.ptest_iff _).mp hq, hne, hs⟩
  · intro ho
    have h2 : ¬ n % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
    rw [if_neg h2] at hs
    simp only [decide_eq_true_eq] at hs
    exact ⟨_, _, (A269.ptest_iff _).mp hp, (A269.ptest_iff _).mp hq, hne, hs⟩
