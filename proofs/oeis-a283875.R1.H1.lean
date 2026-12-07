import OMAReductions.R_oeis_a283875_R1
import Mathlib

/-!
# Proof of `oeis-a283875.R1.H1`

A table gives, for each 7 < n <= 300, at most four twin primes summing to n; the table is checked by
the kernel with a structural trial-division test proved equivalent to `Nat.Prime`.
-/

namespace A283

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


def T : List ℕ := [3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61, 71, 73, 101, 103, 107, 109, 137, 139, 149, 151, 179, 181, 191, 193, 197, 199, 227, 229, 239, 241, 269, 271, 281, 283, 311, 313]

def W : List (List ℕ) := [[], [], [], [], [], [], [], [], [3, 5], [3, 3, 3], [3, 7], [11], [5, 7], [13], [3, 11], [3, 5, 7], [3, 13], [17], [5, 13], [19], [3, 17], [3, 5, 13], [3, 19], [3, 3, 17], [5, 19], [3, 3, 19], [7, 19], [3, 5, 19], [11, 17], [29], [11, 19], [31], [3, 29], [3, 11, 19], [3, 31], [3, 3, 29], [5, 31], [3, 3, 31], [7, 31], [3, 5, 31], [11, 29], [41], [11, 31], [43], [3, 41], [3, 11, 31], [3, 43], [3, 3, 41], [5, 43], [3, 3, 43], [7, 43], [3, 5, 43], [11, 41], [3, 7, 43], [11, 43], [3, 11, 41], [13, 43], [3, 11, 43], [17, 41], [59], [17, 43], [61], [3, 59], [3, 17, 43], [3, 61], [3, 3, 59], [5, 61], [3, 3, 61], [7, 61], [3, 5, 61], [11, 59], [71], [11, 61], [73], [3, 71], [3, 11, 61], [3, 73], [3, 3, 71], [5, 73], [3, 3, 73], [7, 73], [3, 5, 73], [11, 71], [3, 7, 73], [11, 73], [3, 11, 71], [13, 73], [3, 11, 73], [17, 71], [3, 13, 73], [17, 73], [3, 17, 71], [19, 73], [3, 17, 73], [3, 3, 17, 71], [3, 19, 73], [3, 3, 17, 73], [5, 19, 73], [3, 3, 19, 73], [7, 19, 73], [29, 71], [101], [29, 73], [103], [3, 101], [3, 29, 73], [3, 103], [107], [5, 103], [109], [3, 107], [3, 5, 103], [3, 109], [3, 3, 107], [5, 109], [3, 3, 109], [7, 109], [3, 5, 109], [11, 107], [3, 7, 109], [11, 109], [3, 11, 107], [13, 109], [3, 11, 109], [17, 107], [3, 13, 109], [17, 109], [3, 17, 107], [19, 109], [3, 17, 109], [29, 101], [3, 19, 109], [29, 103], [3, 29, 101], [31, 103], [3, 29, 103], [29, 107], [137], [29, 109], [139], [3, 137], [3, 29, 109], [3, 139], [3, 3, 137], [5, 139], [3, 3, 139], [7, 139], [3, 5, 139], [11, 137], [149], [11, 139], [151], [3, 149], [3, 11, 139], [3, 151], [3, 3, 149], [5, 151], [3, 3, 151], [7, 151], [3, 5, 151], [11, 149], [3, 7, 151], [11, 151], [3, 11, 149], [13, 151], [3, 11, 151], [17, 149], [3, 13, 151], [17, 151], [3, 17, 149], [19, 151], [3, 17, 151], [71, 101], [3, 19, 151], [71, 103], [3, 71, 101], [73, 103], [3, 71, 103], [29, 149], [179], [29, 151], [181], [3, 179], [3, 29, 151], [3, 181], [3, 3, 179], [5, 181], [3, 3, 181], [7, 181], [3, 5, 181], [11, 179], [191], [11, 181], [193], [3, 191], [3, 11, 181], [3, 193], [197], [5, 193], [199], [3, 197], [3, 5, 193], [3, 199], [3, 3, 197], [5, 199], [3, 3, 199], [7, 199], [3, 5, 199], [11, 197], [3, 7, 199], [11, 199], [3, 11, 197], [13, 199], [3, 11, 199], [17, 197], [3, 13, 199], [17, 199], [3, 17, 197], [19, 199], [3, 17, 199], [29, 191], [3, 19, 199], [29, 193], [3, 29, 191], [31, 193], [3, 29, 193], [29, 197], [227], [29, 199], [229], [3, 227], [3, 29, 199], [3, 229], [3, 3, 227], [5, 229], [3, 3, 229], [7, 229], [3, 5, 229], [11, 227], [239], [11, 229], [241], [3, 239], [3, 11, 229], [3, 241], [3, 3, 239], [5, 241], [3, 3, 241], [7, 241], [3, 5, 241], [11, 239], [3, 7, 241], [11, 241], [3, 11, 239], [13, 241], [3, 11, 241], [17, 239], [3, 13, 241], [17, 241], [3, 17, 239], [19, 241], [3, 17, 241], [71, 191], [3, 19, 241], [71, 193], [3, 71, 191], [73, 193], [3, 71, 193], [29, 239], [269], [29, 241], [271], [3, 269], [3, 29, 241], [3, 271], [3, 3, 269], [5, 271], [3, 3, 271], [7, 271], [3, 5, 271], [11, 269], [281], [11, 271], [283], [3, 281], [3, 11, 271], [3, 283], [3, 3, 281], [5, 283], [3, 3, 283], [7, 283], [3, 5, 283], [11, 281], [3, 7, 283], [11, 283], [3, 11, 281], [13, 283], [3, 11, 283], [17, 281], [3, 13, 283], [17, 283]]

lemma T_twin : T.all (fun t => ptest t && (ptest (t - 2) || ptest (t + 2))) = true := by
  decide +kernel

def ok (n : ℕ) : Bool :=
  decide ((W.getD n []).length ≤ 4) && (W.getD n []).all (fun p => T.contains p) &&
    decide ((W.getD n []).sum = n)

lemma all_ok : (List.range 301).all (fun n => decide (n ≤ 7) || ok n) = true := by decide +kernel

lemma twin_of_mem (t : ℕ) (ht : t ∈ T) : OMA.S_oeis_a283875.IsTwinPrime t := by
  have h := List.all_eq_true.mp T_twin t ht
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨(ptest_iff _).mp h1, ?_⟩
  rcases h2 with h2 | h2
  · exact Or.inl ((ptest_iff _).mp h2)
  · exact Or.inr ((ptest_iff _).mp h2)

end A283

theorem OMA.solution : OMA.R_oeis_a283875_R1.H1 := by
  intro n hn h7
  have h := List.all_eq_true.mp A283.all_ok n (List.mem_range.mpr (by omega))
  have h7' : decide (n ≤ 7) = false := by simp; omega
  simp only [h7', Bool.false_or, A283.ok, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hlen, hmem⟩, hsum⟩ := h
  exact ⟨_, hlen, fun p hp => A283.twin_of_mem p (by simpa using hmem p hp), hsum⟩
