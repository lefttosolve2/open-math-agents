import OMAReductions.R_oeis_a293833_R1
import Mathlib

/-!
# oeis-a293833.R1.H1: two primes between b(n) and b(n+1) for 16 ≤ n < 1024

With c = 2^(size n) + 1, b(n) = n c and b(n+1) ≥ (n+1) c. For each n a Boolean search finds two primes
n c + i < n c + j with 1 ≤ i < j < c, using a trial-division test proved equal to Nat.Prime.
-/

namespace A293833F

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

/-- Nat.size on 16 ≤ n < 1024, as an explicit case split. -/
def szf (n : ℕ) : ℕ :=
  if n < 32 then 5 else if n < 64 then 6 else if n < 128 then 7 else if n < 256 then 8
  else if n < 512 then 9 else 10

lemma size_eq (n : ℕ) (h1 : 16 ≤ n) (h2 : n < 1024) : Nat.size n = szf n := by
  have key : ∀ m : ℕ, 2 ^ (m - 1) ≤ n → n < 2 ^ m → 1 ≤ m → Nat.size n = m := by
    intro m ha hb hm
    apply le_antisymm (Nat.size_le.mpr hb)
    have := Nat.lt_size.mpr ha
    omega
  unfold szf
  split_ifs <;> apply key <;> norm_num <;> omega

def two (n c : ℕ) : Bool :=
  (List.range c).any fun i => decide (1 ≤ i) && ptest (n * c + i) &&
    (List.range c).any fun j => decide (i < j) && ptest (n * c + j)

def allok : Bool := (List.range 1024).all fun n => decide (n < 16) || two n (2 ^ szf n + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A293833F

open OMA.S_oeis_a293833 in
theorem OMA.solution : OMA.R_oeis_a293833_R1.H1 := by
  intro n h16 h1024
  have h := A293833F.allok_true
  simp only [A293833F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h n h1024 with h1 | h1
  · omega
  rw [← A293833F.size_eq n h16 h1024] at h1
  set c := 2 ^ Nat.size n + 1 with hc
  have hbn : b n = n * c := rfl
  have hbn1 : (n + 1) * c ≤ b (n + 1) := by
    show (n + 1) * c ≤ (n + 1) * (2 ^ Nat.size (n + 1) + 1)
    apply Nat.mul_le_mul_left
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.size_le_size (Nat.le_succ n))
    exact Nat.add_le_add_right this 1
  simp only [A293833F.two, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h1
  obtain ⟨i, hi, ⟨hi1, hpi⟩, j, hj, hij, hpj⟩ := h1
  apply Finset.one_lt_card.mpr
  refine ⟨n * c + i, ?_, n * c + j, ?_, by omega⟩
  · rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, ?_⟩, (A293833F.ptest_iff _).mp hpi⟩
    have : n * c + i < (n + 1) * c := by rw [add_mul, one_mul]; omega
    omega
  · rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, ?_⟩, (A293833F.ptest_iff _).mp hpj⟩
    have : n * c + j < (n + 1) * c := by rw [add_mul, one_mul]; omega
    omega
