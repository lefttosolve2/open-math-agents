import OMAReductions.R_oeis_a167495_R1
import Mathlib

/-! Step H1 of oeis-a167495.R1: for `1 ≤ n ≤ 3000`, a record value `d n > 3` of the differences is
the greater member of a twin prime pair.
The kernel runs through `n = 1, …, 3000` once, computing `a` iteratively (`a k = step k (a (k - 1))`)
and keeping the running maximum `mx` of the earlier differences. A record `d n` exceeds `mx`; every
difference above `mx` and above `3` is checked to be a twin prime by trial division. -/

namespace OMA.A167495H1

open OMA.S_oeis_a167495

def step (k v : ℕ) : ℕ := if k % 2 = 1 then v + Nat.gcd k v else v + Nat.gcd (k - 2) v

theorem a_step (k : ℕ) (hk : 2 ≤ k) : a k = step k (a (k - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  simp only [a, step, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem isPB_iff (n : ℕ) : isPB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms hdvd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m ⟨hm, hm2⟩ hmod => h m hm (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def good (x mx : ℕ) : Bool := decide (x ≤ mx) || decide (x ≤ 3) || (isPB x && isPB (x - 2))

/-- `run fuel k v mx`: `v = a (k - 1)`, the differences `d (k - 1), …, d (k - 2 + fuel)` are checked. -/
def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, k, v, mx => good (step k v - v) mx && run fuel (k + 1) (step k v) (max mx (step k v - v))

theorem run_sound : ∀ fuel k mx, 2 ≤ k → run fuel k (a (k - 1)) mx = true →
    ∀ i, i < fuel → (∀ j, j < i → d (k - 1 + j) < d (k - 1 + i)) → mx < d (k - 1 + i) →
    3 < d (k - 1 + i) → (d (k - 1 + i)).Prime ∧ (d (k - 1 + i) - 2).Prime := by
  intro fuel
  induction fuel with
  | zero => intro k mx _ _ i hi; omega
  | succ fuel ih =>
    intro k mx hk h i hi hrec hmx h3
    simp only [run, Bool.and_eq_true] at h
    have hd : d (k - 1) = step k (a (k - 1)) - a (k - 1) := by
      unfold d; rw [show k - 1 + 1 = k by omega, a_step k hk]
    rcases i with _ | i
    · simp only [Nat.add_zero] at hmx h3 ⊢
      have hg := h.1
      rw [← hd] at hg
      simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
      rcases hg with (hg | hg) | ⟨p1, p2⟩
      · omega
      · omega
      · exact ⟨(isPB_iff _).mp p1, (isPB_iff _).mp p2⟩
    · have h2 := h.2
      rw [← hd, ← a_step k hk, show a k = a (k + 1 - 1) by rw [Nat.add_sub_cancel]] at h2
      have e : ∀ t, k - 1 + (t + 1) = k + 1 - 1 + t := fun t => by omega
      have hrec' : ∀ j, j < i → d (k + 1 - 1 + j) < d (k + 1 - 1 + i) := by
        intro j hj
        have := hrec (j + 1) (by omega)
        rwa [e j, e i] at this
      have h0 := hrec 0 (by omega)
      rw [Nat.add_zero, e i] at h0
      rw [e i] at hmx h3 ⊢
      exact ih (k + 1) _ (by omega) h2 i (by omega) hrec' (max_lt hmx h0) h3

theorem run_ok : run 3000 2 2 0 = true := by
  decide +kernel

theorem step_main : OMA.R_oeis_a167495_R1.H1 := by
  intro n h1 h2 hrec h3
  have := run_sound 3000 2 0 (by omega) (by rw [show a (2 - 1) = 2 from rfl]; exact run_ok) (n - 1) (by omega)
    (fun j hj => by
      have := hrec (1 + j) (by omega) (by omega)
      rwa [show 2 - 1 + j = 1 + j by omega, show 2 - 1 + (n - 1) = n by omega])
    (by rw [show 2 - 1 + (n - 1) = n by omega]; omega)
    (by rw [show 2 - 1 + (n - 1) = n by omega]; exact h3)
  rwa [show 2 - 1 + (n - 1) = n by omega] at this

end OMA.A167495H1

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := OMA.A167495H1.step_main
