import OMAReductions.R_oeis_a279756_R1
import Mathlib

/-!
# Step `oeis-a279756.R1.H1`: the finite range q ≤ 20000

For every prime `q ≤ 20000` a prime `p = 2 + j q` with `q ≤ p < q ^ 2` is found by a kernel
search over `j < 90`, with a trial-division primality test proved equal to `Nat.Prime`.
-/

namespace A279756H1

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

def ok (n : ℕ) : Bool :=
  (List.range 90).any fun j => decide (n ≤ 2 + j * n) && decide (2 + j * n < n ^ 2) &&
    ptest (2 + j * n)

def allok : Bool := (List.range 20001).all fun n => !ptest n || ok n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allok_true : allok = true := by decide +kernel

lemma ok_sound (n : ℕ) (h : ok n = true) :
    ∃ p : ℕ, Nat.Prime p ∧ n ≤ p ∧ p ≡ 2 [MOD n] ∧ p < n ^ 2 := by
  simp only [ok, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, -, ⟨⟨h1, h2⟩, h3⟩⟩ := h
  exact ⟨2 + j * n, (ptest_iff _).mp h3, h1, Nat.add_mul_mod_self_right 2 j n, h2⟩

end A279756H1

theorem OMA.solution : OMA.R_oeis_a279756_R1.H1 := by
  intro q hq hq2
  have h := A279756H1.allok_true
  simp only [A279756H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h q (by omega) with h2 | h2
  · rw [(A279756H1.ptest_iff q).mpr hq] at h2
    exact absurd h2 (by decide)
  · exact A279756H1.ok_sound q h2
