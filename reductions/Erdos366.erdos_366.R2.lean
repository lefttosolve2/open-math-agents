import FormalConjectures.ErdosProblems.«366»
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.R2 of Erdős Problem 366
-- Credit: @wwise657

/-!
# Canonical Mixed Squarefree-Cubefree Mordell Reduction for Erdős Problem 366

Decomposes every positive `2`-full integer `n` as `n = A * X^2` with `Squarefree A` and `rad(A) ∣ X`,
and every positive `3`-full integer `n + 1` as `n + 1 = B * Y^3` with cubefree `B` and `rad(B) ∣ Y`,
yielding the coprime Diophantine equation `A * X^2 + 1 = B * Y^3` together with the explicit integral
Mordell-curve point `(A * B * Y, A^2 * B * X)` on `V^2 + A^3 * B^2 = U^3` and the local `2`-adic
congruence `n % 4 = 0 ∨ n % 8 = 7`:

* `H1` (Mixed `(2, 3)`-full reconstruction criterion, standalone provable theorem):
  whenever `A, B, X, Y > 0` with `rad(A) ∣ X` and `rad(B) ∣ Y`, `A * X^2` is `2`-full and
  `B * Y^3` is `3`-full.
* `H2` (Canonical mixed squarefree-cubefree Mordell system `A * X^2 + 1 = B * Y^3`).

We prove the full converse `mixed_mordell_of_erdos_366` inside this module, certifying
`Erdos366.erdos_366 ↔ H2`.
-/

open Finset

namespace OMA.R_Erdos366_erdos_366_R2

/-- Mixed `(2, 3)`-full reconstruction criterion: if every prime factor of `A` divides `X` and
every prime factor of `B` divides `Y`, then `A * X^2` is `2`-full and `B * Y^3` is `3`-full. -/
def H1 : Prop :=
  ∀ A B X Y : ℕ, 0 < A → 0 < B → 0 < X → 0 < Y →
    (∀ p ∈ A.primeFactors, p ∣ X) →
    (∀ p ∈ B.primeFactors, p ∣ Y) →
    Nat.Full 2 (A * X ^ 2) ∧ Nat.Full 3 (B * Y ^ 3)

/-- Canonical mixed squarefree-cubefree Mordell system `A * X^2 + 1 = B * Y^3` with integral
point `(A * B * Y, A^2 * B * X)` on `V^2 + A^3 * B^2 = U^3` and `2`-adic obstruction. -/
def H2 : Prop :=
  ∃ A B X Y : ℕ,
    0 < A ∧ 0 < B ∧ 0 < X ∧ 0 < Y ∧
    Squarefree A ∧ Nat.Coprime A B ∧
    (∀ p ∈ A.primeFactors, p ∣ X) ∧
    (∀ p ∈ B.primeFactors, p ∣ Y ∧ ¬ p ^ 3 ∣ B) ∧
    A * X ^ 2 + 1 = B * Y ^ 3 ∧
    (A ^ 2 * B * X) ^ 2 + A ^ 3 * B ^ 2 = (A * B * Y) ^ 3 ∧
    ((A * X ^ 2) % 4 = 0 ∨ (A * X ^ 2) % 8 = 7)

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    refine ⟨?_, haP.squarefree, ih hsP⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))

lemma prime_dvd_prod_pow_mem {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpq | hps
    · have hqP : q.Prime := hS q (Finset.mem_insert_self q s)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp (hp.dvd_of_dvd_pow hpq)
      exact heq ▸ Finset.mem_insert_self q s
    · exact Finset.mem_insert_of_mem (ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) hps)

lemma coprime_prod_erase_pow {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hp : p.Prime) :
    Nat.Coprime p (∏ q ∈ S.erase p, q ^ f q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqP : q.Prime := hS q (Finset.mem_erase.mp hq).2
  exact ((Nat.coprime_primes hp hqP).mpr hne.symm).pow_right (f q)

/-- Converse certifying losslessness: every witness to `Erdos366.erdos_366` yields a canonical
mixed squarefree-cubefree Mordell witness solving `H2`. -/
theorem mixed_mordell_of_erdos_366 (h : type_of% @Erdos366.erdos_366) : H2 := by
  obtain ⟨n, hn, hfn2, hfn3⟩ := h
  have hn1pos : 0 < n + 1 := by omega
  let Pn := n.primeFactors
  let en := n.factorization
  have hpn : ∀ p ∈ Pn, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  let Sn := Pn.filter (fun p => en p % 2 = 1)
  let A := ∏ p ∈ Sn, p
  let X := ∏ p ∈ Pn, p ^ (en p / 2)
  have hApos : 0 < A := Finset.prod_pos fun p hp => (hpn p (Finset.mem_filter.mp hp).1).pos
  have hXpos : 0 < X := Finset.prod_pos fun p hp => pow_pos (hpn p hp).pos _
  have hAsf : Squarefree A := squarefree_prod_primes Sn fun p hp => hpn p (Finset.mem_filter.mp hp).1
  have hAX2 : A * X ^ 2 = n := by
    have hA_ite : A = ∏ p ∈ Pn, p ^ (en p % 2) := by
      dsimp [A, Sn]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hmod2 : en p % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases h1 : en p % 2 = 1
      · simp [h1]
      · have h0 : en p % 2 = 0 := by omega
        simp [h0]
    rw [hA_ite]
    dsimp [X]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    change _ = ∏ p ∈ Pn, p ^ en p
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hArad : ∀ p ∈ A.primeFactors, p ∣ X := by
    intro p hp
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpSn : p ∈ Sn := by
      have : p ∣ ∏ q ∈ Sn, q ^ 1 := by simpa using hpDvd
      exact prime_dvd_prod_pow_mem (fun q hq => hpn q (Finset.mem_filter.mp hq).1) hpPrime this
    have hpPn : p ∈ Pn := (Finset.mem_filter.mp hpSn).1
    have he2 : 2 ≤ en p := (hpPrime.pow_dvd_iff_le_factorization hn.ne').mp (hfn2 p hpPn)
    have hdiv1 : 1 ≤ en p / 2 := by omega
    exact dvd_trans (by simpa using pow_dvd_pow p hdiv1)
      (Finset.dvd_prod_of_mem (fun q => q ^ (en q / 2)) hpPn)
  let Pm := (n + 1).primeFactors
  let em := (n + 1).factorization
  have hpm : ∀ p ∈ Pm, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  let B := ∏ p ∈ Pm, p ^ (em p % 3)
  let Y := ∏ p ∈ Pm, p ^ (em p / 3)
  have hBpos : 0 < B := Finset.prod_pos fun p hp => pow_pos (hpm p hp).pos _
  have hYpos : 0 < Y := Finset.prod_pos fun p hp => pow_pos (hpm p hp).pos _
  have hBY3 : B * Y ^ 3 = n + 1 := by
    dsimp [B, Y]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn1pos.ne']
    change _ = ∏ p ∈ Pm, p ^ em p
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hBrad : ∀ p ∈ B.primeFactors, p ∣ Y ∧ ¬ p ^ 3 ∣ B := by
    intro p hp
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpPm : p ∈ Pm := prime_dvd_prod_pow_mem hpm hpPrime hpDvd
    have he3 : 3 ≤ em p := (hpPrime.pow_dvd_iff_le_factorization hn1pos.ne').mp (hfn3 p hpPm)
    have hdiv1 : 1 ≤ em p / 3 := by omega
    refine ⟨dvd_trans (by simpa using pow_dvd_pow p hdiv1)
      (Finset.dvd_prod_of_mem (fun q => q ^ (em q / 3)) hpPm), ?_⟩
    intro hp3B
    have hsplit : B = p ^ (em p % 3) * ∏ q ∈ Pm.erase p, q ^ (em q % 3) :=
      (Finset.mul_prod_erase Pm (fun q => q ^ (em q % 3)) hpPm).symm
    have hcop_rest : Nat.Coprime (p ^ 3) (∏ q ∈ Pm.erase p, q ^ (em q % 3)) :=
      (coprime_prod_erase_pow hpm hpPrime).pow_left 3
    rw [hsplit] at hp3B
    have hp3_pow : p ^ 3 ∣ p ^ (em p % 3) := hcop_rest.dvd_of_dvd_mul_right hp3B
    have hle : 3 ≤ em p % 3 := (Nat.pow_dvd_pow_iff_le_right hpPrime.one_lt).mp hp3_pow
    have hlt3 : em p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have hcopAB : Nat.Coprime A B := by
    have hcop_nn1 : Nat.Coprime n (n + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    have hAn : A ∣ n := ⟨X ^ 2, hAX2.symm⟩
    have hBn1 : B ∣ n + 1 := ⟨Y ^ 3, hBY3.symm⟩
    exact Nat.Coprime.coprime_dvd_left hAn (Nat.Coprime.coprime_dvd_right hBn1 hcop_nn1)
  have hgap : A * X ^ 2 + 1 = B * Y ^ 3 := by
    rw [hAX2, hBY3]
  have hmordell : (A ^ 2 * B * X) ^ 2 + A ^ 3 * B ^ 2 = (A * B * Y) ^ 3 := by
    calc
      (A ^ 2 * B * X) ^ 2 + A ^ 3 * B ^ 2
          = A ^ 3 * B ^ 2 * (A * X ^ 2 + 1) := by ring
      _ = A ^ 3 * B ^ 2 * (B * Y ^ 3) := by rw [hgap]
      _ = (A * B * Y) ^ 3 := by ring
  have hmod2 : (A * X ^ 2) % 4 = 0 ∨ (A * X ^ 2) % 8 = 7 := by
    rw [hAX2]
    by_cases h2n : 2 ∣ n
    · left
      have h4n : 2 ^ 2 ∣ n := hfn2 2 (Nat.prime_two.mem_primeFactors h2n hn.ne')
      omega
    · right
      have h2n1 : 2 ∣ n + 1 := by omega
      have h8n1 : 2 ^ 3 ∣ n + 1 := hfn3 2 (Nat.prime_two.mem_primeFactors h2n1 hn1pos.ne')
      omega
  exact ⟨A, B, X, Y, hApos, hBpos, hXpos, hYpos, hAsf, hcopAB, hArad, hBrad, hgap, hmordell, hmod2⟩

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366 := by
  rintro hCrit ⟨A, B, X, Y, hA, hB, hX, hY, _, _, hArad, hBrad, hgap, _, _⟩
  obtain ⟨hf2, hf3⟩ := hCrit A B X Y hA hB hX hY hArad (fun p hp => (hBrad p hp).1)
  refine ⟨A * X ^ 2, by positivity, hf2, ?_⟩
  rw [hgap]
  exact hf3

end OMA.R_Erdos366_erdos_366_R2
