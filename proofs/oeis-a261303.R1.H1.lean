import OMAReductions.R_oeis_a261303_R1
import Mathlib

-- Step oeis-a261303.R1.H1: hypothesis H1 of reduction oeis-a261303.R1

/-!
Finite range `n ≤ 3000`. A fuelled scan, proved to follow the recurrence of `a`, walks
from `n = 1` to `n = 3000` in the kernel and checks at each `n` that `a n ≠ 0` or that
`3 n + 2` passes a trial-division primality test proved equal to `Nat.Prime`.
-/

namespace OMAa261303H1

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

def stepf (n v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (Nat.gcd v (3 * n + 2) : ℤ))

def okc (n v : ℕ) : Bool := decide (n < 3) || v != 0 || ptest (3 * n + 2)

def force {α : Type} (y : ℕ) (k : ℕ → α) : α :=
  match y with
  | 0 => k 0
  | y' + 1 => k (y' + 1)

lemma force_eq {α : Type} (y : ℕ) (k : ℕ → α) : force y k = k y := by
  cases y <;> rfl

noncomputable def scan (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih n v => force (n + 1) (fun m => force (stepf n v)
      (fun w => okc n v && ih m w))) f

lemma scan_succ (f n v : ℕ) : scan (f + 1) n v = (okc n v && scan f (n + 1) (stepf n v)) := by
  show force (n + 1) (fun m => force (stepf n v) (fun w => okc n v && scan f m w)) = _
  rw [force_eq, force_eq]

lemma a_succ (n : ℕ) (h : 1 ≤ n) : OMA.S_oeis_a261303.a (n + 1) = stepf n (OMA.S_oeis_a261303.a n) := by
  rw [OMA.S_oeis_a261303.a, if_neg (by omega)]
  rfl

lemma scan_spec : ∀ f n, 1 ≤ n → scan f n (OMA.S_oeis_a261303.a n) = true →
    ∀ m, n ≤ m → m < n + f → okc m (OMA.S_oeis_a261303.a m) = true := by
  intro f
  induction f with
  | zero => intro n _ _ m h1 h2; omega
  | succ f ih =>
    intro n hn h m hm1 hm2
    rw [scan_succ, Bool.and_eq_true, ← a_succ n hn] at h
    rcases Nat.eq_or_lt_of_le hm1 with e | e
    · subst e; exact h.1
    · exact ih (n + 1) (by omega) h.2 m (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_ok : scan 3000 1 (OMA.S_oeis_a261303.a 1) = true := by
  decide +kernel

end OMAa261303H1

open OMAa261303H1 in
theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  unfold OMA.R_oeis_a261303_R1.H1
  intro n h1 h2 h0
  have hc := scan_spec 3000 1 le_rfl scan_ok n (by omega) (by omega)
  simp only [okc, h0, bne_self_eq_false, Bool.false_or, ptest_iff,
    show decide (n < 3) = false by simp; omega] at hc
  exact hc
