import OMAReductions.R_oeis_a285681_R1
import Mathlib
namespace OMA.Proof
open OMA.S_oeis_a285681
inductive Good : List ℕ → Prop
| nil : Good []
| A {l} : Good l → Good (0::1::0::0::1::l)
| B {l} : Good l → Good (0::1::0::l)
lemma good_sig (l : List ℕ) : Good (sig (sig (sig l))) := by
  induction l with
  | nil => exact Good.nil
  | cons x l ih => cases x with
    | zero => simpa [sig] using Good.A ih
    | succ x => simpa [sig] using Good.B ih
lemma good_zero {l} (h : Good l) : l.getD 0 0 = 0 := by cases h <;> simp
lemma good_three {l} (h : Good l) : l.getD 3 0 = 0 := by
  cases h with
  | nil => rfl
  | A h => rfl
  | B h => simpa using good_zero h
lemma good_binary {l} (h : Good l) (i : ℕ) : l.getD i 0 = 0 ∨ l.getD i 0 = 1 := by
  induction h generalizing i with
  | nil => simp
  | A h ih =>
    rcases i with _ | _ | _ | _ | _ | i
    all_goals simp_all
  | B h ih =>
    rcases i with _ | _ | _ | i
    all_goals simp_all
lemma good_pattern {l} (h : Good l) (i : ℕ) :
    l.getD i 0 = 1 → l.getD (i+1) 0 = 0 ∧ (l.getD (i+2) 0 = 1 → l.getD (i+4) 0 = 0) := by
  induction h generalizing i with
  | nil => simp
  | @A l h ih =>
    have hz := good_zero h
    have ht := good_three h
    rcases i with _ | _ | _ | _ | _ | i
    all_goals simp_all
  | @B l h ih =>
    have hz := good_zero h
    have ht := good_three h
    rcases i with _ | _ | _ | i
    all_goals simp_all
lemma sig_append (l k : List ℕ) : sig (l++k) = sig l ++ sig k := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [sig, ih]
lemma fib_cat (n : ℕ) : fib (n+2) = fib (n+1) ++ fib n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [fib, sig_append] using congrArg sig ih
lemma fib_len (n : ℕ) : n+1 ≤ (fib n).length := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fib]
  | one => simp [fib, sig]
  | more n ih ih' => rw [fib_cat, List.length_append]; omega
lemma fib_pref (n : ℕ) : fib n <+: fib (n+1) := by
  cases n with
  | zero => exact ⟨[1], rfl⟩
  | succ n => rw [show n+1+1=n+2 by omega, fib_cat]; exact List.prefix_append _ _
lemma fib_pref_le {m n : ℕ} (h : m ≤ n) : fib m <+: fib n := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => exact ih.trans (fib_pref n)
lemma fw_eq {i n : ℕ} (h : i+1 ≤ n) : fw i = (fib n).getD i 0 := by
  obtain ⟨l, hl⟩ := fib_pref_le h
  unfold fw
  rw [← hl, List.getD_append _ _ _ _ (by have := fib_len (i+1); omega)]
lemma fib_good (i : ℕ) : Good (fib (i+6)) := by
  simpa only [show i+6=(i+3)+1+1+1 by omega, fib] using good_sig (fib (i+3))
lemma fw_binary (i : ℕ) : fw i = 0 ∨ fw i = 1 := by
  rw [fw_eq (n:=i+6) (by omega)]
  exact good_binary (fib_good i) i
lemma fw_pattern (i : ℕ) : fw i = 1 → fw (i+1) = 0 ∧ (fw (i+2) = 1 → fw (i+4) = 0) := by
  rw [fw_eq (n:=i+6) (by omega), fw_eq (i:=i+1) (n:=i+6) (by omega), fw_eq (i:=i+2) (n:=i+6) (by omega), fw_eq (i:=i+4) (n:=i+6) (by omega)]
  exact good_pattern (fib_good i) i
lemma w_zero {k : ℕ} (h : fw (pos k) = 0) : w k = 0 := by simp [w, h]
lemma w_next (k : ℕ) (h : w k ≠ 0) : w (k+1) = 0 := by
  apply w_zero
  have hn : fw (pos k) = 1 := (fw_binary (pos k)).resolve_left (fun hz => h (w_zero hz))
  have hp := fw_pattern (pos k) hn
  rw [pos]
  split_ifs with hh
  · exact hp.2 hh.2.2.1
  · exact hp.1
lemma next_zero (k : ℕ) : ∃ j, k < j ∧ j ≤ k+2 ∧ w j = 0 := by
  by_cases h : w (k+1) = 0
  · exact ⟨k+1, by omega, by omega, h⟩
  · exact ⟨k+2, by omega, by omega, w_next (k+1) h⟩
lemma zeros_infinite : (Set.ofPred (fun k => w k = 0)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨j, hj, _, hz⟩ := next_zero k
  exact ⟨j, hz, hj⟩
lemma nth_gap (m : ℕ) : Nat.nth (fun k => w k = 0) (m+1) - Nat.nth (fun k => w k = 0) m = 1 ∨
    Nat.nth (fun k => w k = 0) (m+1) - Nat.nth (fun k => w k = 0) m = 2 := by
  classical
  let p := fun k => w k = 0
  have hs : StrictMono (Nat.nth p) := Nat.nth_strictMono zeros_infinite
  obtain ⟨j, hj, hb, hz⟩ := next_zero (Nat.nth p m)
  have he : Nat.nth p (Nat.count p j) = j := Nat.nth_count hz
  have hi : m < Nat.count p j := hs.lt_iff_lt.mp (by simpa only [he] using hj)
  have hu : Nat.nth p (m+1) ≤ j := by
    rw [← he]
    exact hs.monotone (by omega)
  have hl := hs (show m < m+1 by omega)
  change Nat.nth p (m+1) - Nat.nth p m = 1 ∨ Nat.nth p (m+1) - Nat.nth p m = 2
  omega
end OMA.Proof

theorem OMA.solution : OMA.R_oeis_a285681_R1.H2 := by
  intro n hn
  have h := OMA.Proof.nth_gap (n-2)
  have he : n-2+1 = n-1 := by omega
  have he' : n-1-1 = n-2 := by omega
  simpa only [OMA.S_oeis_a285681.a, he, he', Nat.add_sub_add_right] using h
