import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1

open Erdos208.erdos208

/-- Uniform elementary sieve. Each d from 2 through √L removes at most
L/d² + 1 offsets, and the sum of 1/d² over these d is bounded away from 3/4
(by telescoping from d = 4 onwards). -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ x L : ℕ, B ≤ L →
    ∃ A : Finset ℕ, L < 4 * A.card ∧ ∀ i ∈ A, 0 < i ∧ i ≤ L ∧
      ∀ d : ℕ, 2 ≤ d → d * d ≤ L → ¬ d * d ∣ x + i

/-- Large-square estimate. Count distinct primes whose squares exceed the
window length and have a multiple in the window, allowing arbitrary overlaps. -/
def H2 : Prop :=
  ∃ C X : ℕ, 0 < C ∧ ∀ x : ℕ, X ≤ x →
    let L := C * Nat.log 2 x
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ L < p * p ∧
      ∃ i : ℕ, 0 < i ∧ i ≤ L ∧ p * p ∣ x + i) → 4 * P.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H2 := by
  intro h₁ h₂
  obtain ⟨B, sieve⟩ := h₁
  obtain ⟨C, X, hc, tail⟩ := h₂
  refine ⟨C, max X (2 ^ B), ?_⟩
  intro n hn
  have inf : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
    Nat.infinite_setOfPred_prime.mono fun p (hp : Nat.Prime p) => hp.prime.squarefree
  let x := s n
  let L := C * Nat.log 2 x
  have hx : max X (2 ^ B) ≤ x := hn.trans ((Nat.nth_strictMono inf).id_le n)
  have hb : B ≤ L :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_max_le_right hx)).trans
      (Nat.le_mul_of_pos_left _ hc)
  obtain ⟨A, size, good⟩ := sieve x L hb
  by_contra! gap
  change x + L < s (n + 1) at gap
  have hits : ∀ i ∈ A, ∃ p : ℕ, Nat.Prime p ∧ L < p * p ∧ p * p ∣ x + i := by
    intro i hi
    obtain ⟨pos, bound, avoid⟩ := good i hi
    have bad : ¬ Squarefree (x + i) := by
      intro sf
      have le : x + i ≤ x :=
        Nat.le_nth_of_lt_nth_succ (lt_of_le_of_lt (Nat.add_le_add_left bound x) gap) sf
      omega
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p, hp, hd⟩ := bad
    exact ⟨p, hp, lt_of_not_ge fun h => avoid p hp.two_le h hd, hd⟩
  choose! f hf using hits
  have ordered : ∀ i ∈ A, ∀ j ∈ A, f i = f j → i ≤ j := by
    intro i hi j hj eq
    by_contra! lt
    have dj := (hf j hj).2.2
    rw [← eq] at dj
    have h := Nat.le_of_dvd (show 0 < x + i - (x + j) by omega)
      (Nat.dvd_sub (hf i hi).2.2 dj)
    have := (good i hi).2.1
    have := (hf i hi).2.1
    omega
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj eq
    exact le_antisymm (ordered i hi j hj eq) (ordered j hj i hi eq.symm)
  have small : 4 * (A.image f).card ≤ L := by
    apply tail x (le_of_max_le_left hx)
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hf i hi).1, (hf i hi).2.1, i, (good i hi).1, (good i hi).2.1, (hf i hi).2.2⟩
  rw [Finset.card_image_of_injOn inj] at small
  exact (not_lt_of_ge small) size

end OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1
