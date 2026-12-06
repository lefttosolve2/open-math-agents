import OMAReductions.R_oeis_a398183_R1
import Mathlib

/-! For `3 ≤ n ≤ 200` outside `3, 4, 6`, a table gives two Goldbach partners `p < q ≤ n` (checked
by trial division in the kernel); for `n = 3, 4, 6` a case check shows there are no two. -/

namespace OMA.Step_oeis_a398183_R1_H1

open OMA.S_oeis_a398183

def isP (p : ℕ) : Bool := 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm hmp hdvd => ?_⟩
  rcases h.2 m hmp with h' | h'
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hdvd)

def T : List (ℕ × ℕ) := [(0, 0), (0, 0), (3, 5), (0, 0), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (3, 11), (5, 11), (3, 7), (5, 17), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 31), (3, 17), (5, 19), (3, 7), (5, 23), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (7, 13), (3, 17), (5, 11), (3, 7), (5, 23), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (7, 13), (11, 17), (11, 13), (13, 19), (3, 17), (5, 17), (7, 19), (23, 29), (11, 23), (13, 31), (3, 29), (5, 17), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (5, 17), (7, 17), (3, 19), (5, 11), (7, 13), (3, 37), (5, 11), (7, 13), (3, 31), (3, 5), (5, 7), (7, 37), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (11, 23), (11, 13), (3, 13), (5, 17), (7, 17), (19, 31), (11, 23), (13, 23), (31, 37), (3, 17), (5, 19), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 61), (3, 17), (5, 19), (7, 31), (3, 23), (5, 11), (7, 13), (29, 53), (11, 17), (3, 13), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (7, 37), (3, 17), (5, 11), (7, 13), (3, 23), (5, 11), (3, 7), (5, 29), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11)]

def good (i : ℕ) : Bool :=
  ((i + 3 == 3) || (i + 3 == 4) || (i + 3 == 6)) ||
    (decide ((T.getD i (0, 0)).1 < (T.getD i (0, 0)).2) &&
      decide ((T.getD i (0, 0)).2 ≤ i + 3) &&
      isP (T.getD i (0, 0)).1 && isP (2 * (i + 3) - (T.getD i (0, 0)).1) &&
      isP (T.getD i (0, 0)).2 && isP (2 * (i + 3) - (T.getD i (0, 0)).2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_good : (List.range 198).all good = true := by decide +kernel

theorem main (n : ℕ) (h1 : n ≤ 200) (h2 : 3 ≤ n) :
    ((¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q) ↔
      n = 3 ∨ n = 4 ∨ n = 6) := by
  constructor
  · intro hno
    by_contra hne
    apply hno
    have ha := all_good
    rw [List.all_eq_true] at ha
    have hg := ha (n - 3) (List.mem_range.2 (by omega))
    simp only [good, show n - 3 + 3 = n by omega, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ((h3 | h4) | h6) | ⟨⟨⟨⟨⟨hpq, hqn⟩, hp⟩, hp'⟩, hq⟩, hq'⟩
    · exact absurd (Or.inl h3) hne
    · exact absurd (Or.inr (Or.inl h4)) hne
    · exact absurd (Or.inr (Or.inr h6)) hne
    · exact ⟨_, _, hpq, ⟨by omega, isP_sound _ hp, isP_sound _ hp'⟩,
        ⟨hqn, isP_sound _ hq, isP_sound _ hq'⟩⟩
  · rintro (rfl | rfl | rfl) <;> rintro ⟨p, q, hpq, hp, hq⟩ <;>
      obtain ⟨hp1, hp2, hp3⟩ := hp <;> obtain ⟨hq1, hq2, hq3⟩ := hq <;>
      interval_cases q <;> interval_cases p <;> norm_num at *

end OMA.Step_oeis_a398183_R1_H1

theorem OMA.solution : OMA.R_oeis_a398183_R1.H1 :=
  OMA.Step_oeis_a398183_R1_H1.main
