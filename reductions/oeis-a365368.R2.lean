import OMAStatements.S_oeis_a365368
import Mathlib

/-!
# Reduction to an aperiodic signed expansion

Let T(x)=⌊(5x+1)/3⌋ and u(j)=T^[j](n). Unless the original orbit
has reached a larger integer, its rounding errors s(j)=3u(j+1)−5u(j)
are signs. H1 is the finite coding statement: a prescribed word of k
residues of u(j) modulo three selects a unique input modulo 3^k.
In particular exactly 2^k of those 3^k representatives avoid zero.

H1 rules out any periodic tail of signs: the two starting values of
that tail would agree in arbitrarily long words despite being distinct.
H2 asks whether a signed series at 3/5 with no periodic tail can
represent a negative integer multiple of five in the 3-adics. It
is stated purely as an obstruction to simultaneous integer congruences.
-/

namespace OMA.R_oeis_a365368_R2

open OMA.S_oeis_a365368 Function Finset

def H1 : Prop :=
  ∀ k : ℕ, Function.Bijective
    (fun x : Fin (3^k) => fun j : Fin k =>
      (⟨((fun t : ℕ => (5*t+1)/3)^[j.val] x.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : ℕ → ℤ, (∀ j, s j = 1 ∨ s j = -1) →
    (∀ a b : ℕ, a < b → ∃ j : ℕ, s (a+j) ≠ s (b+j)) →
    ∃ k : ℕ, ¬ (3:ℤ)^k ∣ 5^k * (n:ℤ) +
      ∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j

private theorem rounds (n k : ℕ) :
    round (orb n k) = (((fun t : ℕ => (5*t+1)/3)^[k] n : ℕ) : ℤ) := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [orb, ih, round_eq_iff, iterate_succ_apply']
    let a := (fun t : ℕ => (5*t+1)/3)^[k] n
    let b := (5*a+1)/3
    have h : 3 * (b:ℚ) ≤ 5*a + 1 := by exact_mod_cast (show 3*b ≤ 5*a + 1 by omega)
    have h' : 5 * (a:ℚ) ≤ 3*b + 1 := by exact_mod_cast (show 5*a ≤ 3*b + 1 by omega)
    rw [Set.mem_Ico]
    simp only [Int.cast_natCast]
    change (b:ℚ) - 1/2 ≤ (5/3:ℚ) * a ∧ (5/3:ℚ) * a < (b:ℚ) + 1/2
    constructor <;> linarith

private theorem expansion (u : ℕ → ℕ) (s : ℕ → ℤ)
    (hs : ∀ j, s j = 3*(u (j+1):ℤ) - 5*(u j:ℤ)) (k : ℕ) :
    5^k * (u 0:ℤ) + (∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j)
      = 3^k * (u k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : (∑ j ∈ range k, (3:ℤ)^j * 5^(k+1-1-j) * s j)
        = 5*(∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      have := mem_range.mp hj
      rw [show k+1-1-j = k-1-j+1 by omega,pow_succ]
      ring
    rw [sum_range_succ,eq,show k+1-1-k=0 by omega,pow_zero,hs,pow_succ,pow_succ]
    linear_combination 5*ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365368.main := by
  intro coding obstruction n hn
  let T := fun t : ℕ => (5*t+1)/3
  let u := fun j : ℕ => T^[j] n
  let s := fun j => 3*(u (j+1):ℤ) - 5*(u j:ℤ)
  have step (j : ℕ) : u (j+1) = (5*u j+1)/3 := iterate_succ_apply' T j n
  have h0 : u 0 = n := rfl
  have lower (j : ℕ) : n ≤ u j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [step];omega
  have grow : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [step]
    have := lower j
    omega
  by_contra bad
  have avoid (j : ℕ) : ¬ 3 ∣ u j := by
    rintro ⟨q,hq⟩
    have := lower j
    apply bad
    refine ⟨j+1, by omega, ((5*q:ℕ):ℤ), ?_, by omega⟩
    rw [orb,rounds]
    change (5/3 : ℚ) * ((u j:ℤ):ℚ) = _
    rw [hq]
    push_cast
    ring
  have signs (j : ℕ) : s j = 1 ∨ s j = -1 := by
    have := avoid j
    unfold s
    rw [step]
    omega
  have distinct (a b : ℕ) (hab : a < b) : ∃ j : ℕ, s (a+j) ≠ s (b+j) := by
    by_contra! he
    let k := u b
    have kb : u b < 3^k := Nat.lt_pow_self (by decide : 1 < 3)
    have ka := (grow hab).trans kb
    have same := (coding k).injective
    have eq : (⟨u a,ka⟩ : Fin (3^k)) = ⟨u b,kb⟩ := by
      apply same
      funext i
      apply Fin.ext
      change T^[i.val] (u a) % 3 = T^[i.val] (u b) % 3
      have iter (m : ℕ) : T^[i.val] (u m) = u (m+i.val) := by
        unfold u
        rw [add_comm,iterate_add_apply]
      rw [iter,iter]
      have congr := he i.val
      unfold s at congr
      rw [step (a+i.val),step (b+i.val)] at congr
      omega
    exact (grow hab).ne (congrArg Fin.val eq)
  obtain ⟨k,hk⟩ := obstruction n hn s signs distinct
  apply hk
  rw [← h0]
  exact ⟨(u k:ℤ), expansion u s (fun _ => rfl) k⟩

end OMA.R_oeis_a365368_R2
