import OMAReductions.R_mse_4571438_R1
import Mathlib

/-!
# mse-4571438.R1.H1: the finite range q ≤ 30000

For every odd q with 11 ≤ q ≤ 30000 that passes the primality test, some odd prime p1 < 84 makes
q - 3 (p1 - 1) an odd prime. Checked by the kernel with a trial-division test proved equal to
Nat.Prime.
-/

namespace M4571438F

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

def rep (q : ℕ) : Bool :=
  (List.range 84).any fun p1 => ptest p1 && p1 != 2 && decide (3 * (p1 - 1) ≤ q) &&
    ptest (q - 3 * (p1 - 1)) && (q - 3 * (p1 - 1) != 2)

def allok : Bool := (List.range 30001).all fun q =>
  decide (q < 11) || q % 2 == 0 || rep q || !ptest q

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end M4571438F

theorem OMA.solution : OMA.R_mse_4571438_R1.H1 := by
  intro q hq h2 h3 h5 h7 hq30
  have hodd : q % 2 = 1 := by
    by_contra hc
    have h2d : 2 ∣ q := by omega
    rcases hq.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
  have h11 : 11 ≤ q := by
    by_contra hc
    have h2le := hq.two_le
    interval_cases q <;> first | omega | (norm_num at hq)
  have h1 := List.all_eq_true.mp M4571438F.allok_true q (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h1
  rcases h1 with ((h1 | h1) | h1) | h1
  · omega
  · omega
  · simp only [M4571438F.rep, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq] at h1
    obtain ⟨p1, -, ⟨⟨⟨hp1, hp12⟩, hle⟩, hp2⟩, hp22⟩ := h1
    exact ⟨p1, q - 3 * (p1 - 1), (M4571438F.ptest_iff _).mp hp1, hp12,
      (M4571438F.ptest_iff _).mp hp2, hp22, by omega⟩
  · rw [(M4571438F.ptest_iff q).mpr hq] at h1
    exact absurd h1 (by decide)
