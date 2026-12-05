import OMAReductions.R_oeis_a186255_R1

namespace Fin4

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else td n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d : ℕ, td n f d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro d h m hm hmm hdvd
    unfold td at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hm hm
      omega
    · split at h
      · exact absurd h Bool.false_ne_true
      · rename_i hne
        rcases Nat.eq_or_lt_of_le hm with rfl | hl
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hl hmm hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true] at h
  have h2 := of_decide_eq_true h.1
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hs => td_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

def run (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => g s
  | d + 1, s => run g d s && run g d (s + 2 ^ d)

theorem run_spec (g : ℕ → Bool) : ∀ d s : ℕ, run g d s = true →
    ∀ x, s ≤ x → x < s + 2 ^ d → g x = true := by
  intro d
  induction d with
  | zero =>
    intro s h x h1 h2
    rw [pow_zero] at h2
    have : x = s := by omega
    subst this
    exact h
  | succ d ih =>
    intro s h x h1 h2
    unfold run at h
    rw [Bool.and_eq_true] at h
    by_cases hx : x < s + 2 ^ d
    · exact ih s h.1 x h1 hx
    · refine ih (s + 2 ^ d) h.2 x (by omega) ?_
      rw [pow_succ] at h2
      omega

def find (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, s => g s || find g f (s + 1)

theorem find_spec (g : ℕ → Bool) : ∀ f s : ℕ, find g f s = true → ∃ x, g x = true := by
  intro f
  induction f with
  | zero => intro s h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro s h
    unfold find at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨s, h⟩
    · exact ih _ h

def ok (n v : ℕ) : Bool := !(decide (v = 0)) || decide (n ≤ 2) || isP (3 * n + 2)

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, v => ok n v && go f (n + 1) (if n = 0 then 1 else Int.natAbs ((v : ℤ) - (Nat.gcd v (3 * (n + 1) - 1) : ℤ)))

theorem go_spec : ∀ f n : ℕ, go f n (OMA.S_oeis_a186255.u n) = true → ∀ m, n ≤ m → m < n + f →
    ok m (OMA.S_oeis_a186255.u m) = true := by
  intro f
  induction f with
  | zero => intro n _ m h1 h2; omega
  | succ f ih =>
    intro n h m h1 h2
    unfold go at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · refine ih (n + 1) ?_ m h1 (by omega)
      have e : (if n = 0 then 1 else Int.natAbs (((OMA.S_oeis_a186255.u n) : ℤ) - (Nat.gcd (OMA.S_oeis_a186255.u n) (3 * (n + 1) - 1) : ℤ))) = OMA.S_oeis_a186255.u (n + 1) := by
        cases n with
        | zero => simp [OMA.S_oeis_a186255.u]
        | succ n => exact (if_neg (Nat.succ_ne_zero n)).trans (OMA.S_oeis_a186255.u.eq_3 n).symm
      rw [← e]
      exact h.2

set_option maxRecDepth 100000 in
theorem table : go 3000 1 (OMA.S_oeis_a186255.u 1) = true := by decide +kernel

end Fin4

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := by
  intro n h1 h2 h0
  have h := Fin4.go_spec _ _ Fin4.table n (by omega) (by omega)
  unfold Fin4.ok at h
  rw [h0] at h
  simp only [decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact Fin4.isP_sound _ h
