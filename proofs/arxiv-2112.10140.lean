import OMAStatements.S_arxiv_2112_10140
import Mathlib

namespace Local
open OMA.S_arxiv_2112_10140
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (p : ℕ) [CharP k p] (A : Module.End k V) (α : k)
lemma periodic (q n : ℕ) : step A α (q*p+n) = step A α n := by
  simp [step, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p]
lemma blocks (q n : ℕ) :
    transition A α (q*p+n) = transition A α n * transition A α (q*p) := by
  induction n with
  | zero => simp [transition]
  | succ n ih =>
    rw [show q*p+(n+1) = (q*p+n)+1 by omega, transition, periodic, ih]
    rw [transition, mul_assoc]
lemma powers (q : ℕ) : transition A α (q*p) = transition A α p ^ q := by
  induction q with
  | zero => simp [transition]
  | succ q ih =>
    rw [Nat.succ_mul, blocks, ih, pow_succ']

def seq (b : ℕ → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => step A α n (seq b v n) + b n

lemma tail (b : ℕ → V) (v : V) (N : ℕ) (hN : ∀ n ≥ N, b n = 0)
    (hp : 0 < p) (n : ℕ) :
    seq A α b v (N*p+n) = transition A α n (seq A α b v (N*p)) := by
  induction n with
  | zero => simp [transition]
  | succ n ih =>
    have hn : N ≤ N*p+n := by nlinarith
    rw [show N*p+(n+1) = (N*p+n)+1 by omega, seq, hN _ hn, add_zero,
      periodic, ih, transition]
    rfl
end Local

open OMA.S_arxiv_2112_10140
 theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨N, hN⟩ := hb
  obtain ⟨q, hq⟩ := hnil
  let a := Local.seq A α b v
  have ha : ∀ n, a (n+1) = step A α n (a n) + b n := fun n => rfl
  have hz : a (N*p+q*p) = 0 := by
    rw [show a (N*p+q*p) = transition A α (q*p) (a (N*p)) from
      Local.tail p A α b v N hN hp (q*p), Local.powers, hq]
    rfl
  refine ⟨a, ⟨?_, rfl, ha⟩, ?_⟩
  · refine ⟨N*p+q*p, ?_⟩
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d with
    | zero => simpa using hz
    | succ d ih =>
      rw [show N*p+q*p+(d+1) = (N*p+q*p+d)+1 by omega, ha, ih, map_zero,
        hN _ (by nlinarith)]
      simp
  · intro c hc
    funext n
    induction n with
    | zero => exact hc.2.1
    | succ n ih => rw [hc.2.2, ha, ih]
