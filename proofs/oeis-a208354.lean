import OMAStatements.S_oeis_a208354
import Mathlib

-- Problem: OEIS A208354, compositions with at most one even part vs one run of ones.
-- Upstream: statements/oeis-a208354.lean (declaration OMA.S_oeis_a208354.main)
-- Credit: @marcusbuffett

/-!
Proof outline. Count the lists of completions r k passing each filter with an extra state:
NA r k s (at most 1 - s further even parts) depends only on the parity of k, and
NB r k ph (run-of-ones phase ph) only on whether k = 1. The states s = 1 and ph = 1, 2 give
Fibonacci numbers, and both main counts satisfy T(r+2) = T(r+1) + T(r) + F(r+1) with T(0) = 1,
T(1) = 2, so they agree.
-/
namespace A208354Proof
open OMA.S_oeis_a208354

def evens (l : List ℕ) : ℕ := (l.filter (fun k => k % 2 == 0)).length

def NA (r k s : ℕ) : ℕ := ((completions r k).filter (fun l => decide (evens l + s ≤ 1))).length
def NB (r k ph : ℕ) : ℕ := ((completions r k).filter (oneRun ph)).length

def ev (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 0

lemma evens_cons (k : ℕ) (l : List ℕ) : evens (k :: l) = evens l + ev k := by
  unfold evens ev
  rw [List.filter_cons]
  by_cases h : k % 2 = 0 <;> simp [h]

lemma NA_zero (k s : ℕ) : NA 0 k s = if ev k + s ≤ 1 then 1 else 0 := by
  unfold NA; simp only [completions]
  rw [List.filter_cons, List.filter_nil]
  have e : evens [k] = ev k := by
    have := evens_cons k []; simpa [evens] using this
  by_cases h : ev k + s ≤ 1 <;> simp [e, h]

lemma NA_succ (r k s : ℕ) : NA (r+1) k s = NA r (k+1) s + NA r 1 (s + ev k) := by
  unfold NA; simp only [completions]
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr
  intro l _
  simp only [Function.comp, evens_cons]
  congr 1
  apply propext; omega

lemma NB_zero (k ph : ℕ) : NB 0 k ph = if k = 1 then (if ph = 2 then 0 else 1) else 1 := by
  unfold NB; simp only [completions]
  rw [List.filter_cons]
  by_cases hk : k = 1 <;> by_cases hp : ph = 2 <;> by_cases hp1 : ph = 1 <;> simp [oneRun, hk, hp, hp1]

lemma NB_succ (r k ph : ℕ) : NB (r+1) k ph = NB r (k+1) ph +
    (if k = 1 then (if ph = 2 then 0 else NB r 1 1) else NB r 1 (if ph = 1 then 2 else ph)) := by
  unfold NB; simp only [completions]
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 1
  by_cases hk : k = 1
  · subst hk
    by_cases hp : ph = 2
    · simp only [hp, if_true]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro l _; simp [oneRun]
    · simp only [hp, if_false, if_true]
      congr 1; apply List.filter_congr; intro l _; simp [oneRun, hp]
  · simp only [hk, if_false]
    congr 1; apply List.filter_congr; intro l _; simp [oneRun, hk]

lemma NA_two (r k : ℕ) : NA r k 2 = 0 := by
  unfold NA; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro l _; simp

lemma NA_par (r : ℕ) : ∀ k s, NA r (k+2) s = NA r k s := by
  induction r with
  | zero =>
    intro k s; rw [NA_zero, NA_zero]
    have : (k+2) % 2 = k % 2 := by omega
    have e : ev (k+2) = ev k := by simp only [ev, this]
    rw [e]
  | succ r ih =>
    intro k s
    rw [NA_succ, NA_succ, ih (k+1)]
    simp [ev, Nat.add_mod_right]

lemma NA_one (r : ℕ) : NA r 1 1 = Nat.fib (r+1) ∧ NA r 2 1 = Nat.fib r := by
  induction r with
  | zero => simp [NA_zero, ev]
  | succ r ih =>
    have a1 : NA (r+1) 1 1 = NA r 2 1 + NA r 1 1 := by rw [NA_succ]; simp [ev]
    have a2 : NA (r+1) 2 1 = NA r 1 1 := by
      rw [NA_succ, NA_par r 1 1]; simp [ev, NA_two]
    rw [a1, a2, ih.1, ih.2, Nat.fib_add_two]; constructor <;> ring

lemma NB_ge (r : ℕ) : ∀ k ph, 2 ≤ k → NB r k ph = NB r 2 ph := by
  induction r with
  | zero => intro k ph hk; rw [NB_zero, NB_zero]; simp [show k ≠ 1 by omega]
  | succ r ih =>
    intro k ph hk
    rw [NB_succ, NB_succ, ih (k+1) ph (by omega), ih 3 ph (by omega)]
    simp [show k ≠ 1 by omega]

lemma NB_fib (r : ℕ) : NB r 1 1 = Nat.fib (r+2) ∧ NB r 2 1 = Nat.fib (r+1) ∧
    NB r 1 2 = Nat.fib r ∧ NB r 2 2 = Nat.fib (r+1) := by
  induction r with
  | zero => simp [NB_zero]
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [NB_succ]; simp only [if_true, show (1:ℕ) ≠ 2 by omega, if_false]
      rw [h2, h1, Nat.fib_add_two (n := r+1)]; (try ring)
    · rw [NB_succ, NB_ge r 3 1 (by omega)]; simp only [show (2:ℕ) ≠ 1 by omega, if_false, if_true]
      rw [h2, h3, Nat.fib_add_two (n := r)]; (try ring)
    · rw [NB_succ]; simp only [if_true]
      rw [h4]; simp
    · rw [NB_succ, NB_ge r 3 2 (by omega)]
      simp only [show (2:ℕ) ≠ 1 by omega, if_false, show (2:ℕ) ≠ 1 by omega]
      rw [h4, h3, Nat.fib_add_two (n := r)]; (try ring)

lemma TA_rec (r : ℕ) : NA (r+2) 1 0 = NA (r+1) 1 0 + NA r 1 0 + Nat.fib (r+1) := by
  rw [NA_succ (r+1) 1 0, show ev 1 = 0 by simp [ev], NA_succ r 2 0, NA_par r 1 0,
    show ev 2 = 1 by simp [ev], (NA_one r).1]
  ring

lemma TB_rec (r : ℕ) : NB (r+2) 1 0 = NB (r+1) 1 0 + NB r 1 0 + Nat.fib (r+1) := by
  have e1 : NB (r+2) 1 0 = NB (r+1) 2 0 + NB (r+1) 1 1 := by rw [NB_succ]; simp
  have e2 : NB (r+1) 2 0 = NB r 2 0 + NB r 1 0 := by
    rw [NB_succ, NB_ge r 3 0 (by omega)]; simp
  have e3 : NB (r+1) 1 0 = NB r 2 0 + NB r 1 1 := by rw [NB_succ]; simp
  rw [e1, e2, e3, (NB_fib (r+1)).1, (NB_fib r).1, Nat.fib_add_two (n := r+1), Nat.fib_add_two (n := r)]
  (try ring)

lemma T_eq (r : ℕ) : NA r 1 0 = NB r 1 0 ∧ NA (r+1) 1 0 = NB (r+1) 1 0 := by
  induction r with
  | zero => constructor <;> simp [NA_zero, NA_succ, NB_zero, NB_succ, ev]
  | succ r ih => exact ⟨ih.2, by rw [TA_rec, TB_rec, ih.1, ih.2]⟩

end A208354Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a208354.main := by
  intro n
  rcases n with _ | n
  · decide
  · have h := (A208354Proof.T_eq n).1
    unfold A208354Proof.NA A208354Proof.NB at h
    simp only [OMA.S_oeis_a208354.a, OMA.S_oeis_a208354.b, OMA.S_oeis_a208354.compositions]
    rw [← h]
    congr 1
