import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R17
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R17.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R17.H1

/-!
# Core Trichotomy (`c = 1` vs. `3 ∣ c` vs. `6`-Coprime), 2-Adic Ledger, and Mod-3 Forcing

Reduces `Erdos1052.erdos_1052.R2.H2.R17.H1` (fixed-core finiteness for all odd powerful cores `c`
outside `5^k · 11^h · 23^j`) by proving unconditionally:

1. **Unitary sum factorization, seed divisibility, and 2-adic count bound**: for every odd `c`
   and `a ≥ 5`, `u = (1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`,
   `1 + 2^a ∣ c * ∏ p ∈ S, p`, and `c.primeFactors.card + S.card ≤ a + 1`.
2. **Odd-squarefree core `c = 1` (`H1`)**: `1 + 2^a ∣ ∏ p ∈ S, p` forces `Squarefree (1 + 2^a)`,
   `(1 + 2^a).primeFactors ⊆ S`, and the exact 2-adic ledger `∑ p ∈ S, (1 + p).factorization 2 = a + 1`.
3. **`3`-divisible odd powerful cores `3 ∣ c` (`H2`)**: powerfullness forces `9 ∣ c`, excludes
   `3 ∉ S`, and forces every simple prime `p ∈ S` to satisfy `5 ≤ p`.
4. **Nontrivial `6`-coprime odd powerful cores `1 < c ∧ ¬ 3 ∣ c` (`H3`)**: forces `Nat.Coprime c 6`,
   `25 ≤ c`, `∀ q ∈ c.primeFactors, 5 ≤ q ∧ 2 ≤ c.factorization q`, and proves the mod-3 forcing
   implication: any prime `q ∈ c.primeFactors` with `q % 3 = 2` and `Odd (c.factorization q)` forces `3 ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R17_H1_R1

open Finset
open scoped BigOperators

/-- Odd-squarefree core `c = 1`: finiteness of `a ≥ 5` admitting a simple odd-prime set `S`
with `4 ≤ S.card`, carrying `Squarefree (1 + 2^a)`, `(1 + 2^a).primeFactors ⊆ S`,
`1 + 2^a ∣ ∏ p ∈ S, p`, and the exact 2-adic ledger `∑ p ∈ S, (1 + p).factorization 2 = a + 1`. -/
def H1 : Prop :=
  {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 (1 + 2^a) ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a) ∧
      Squarefree (1 + 2^a) ∧
      (1 + 2^a).primeFactors ⊆ S ∧
      1 + 2^a ∣ ∏ p ∈ S, p ∧
      ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
      (1 + 2^a) * (∏ p ∈ S, (1 + p)) = 2^(a + 1) * ∏ p ∈ S, p}.Finite

/-- `3`-divisible odd powerful cores (`3 ∣ c`, hence `9 ∣ c`): finiteness carrying `3 ∉ S`,
`∀ p ∈ S, 5 ≤ p`, exact factorization of `u`, `1 + 2^a ∣ c * ∏ p ∈ S, p`, and
`c.primeFactors.card + S.card ≤ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → 3 ∣ c → 9 ∣ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2^a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ 3 ∉ S ∧
                 (∀ p ∈ S, 5 ≤ p) ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u = (1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧
                 1 + 2^a ∣ c * ∏ p ∈ S, p ∧
                 c.primeFactors.card + S.card ≤ a + 1 ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Nontrivial `6`-coprime odd powerful cores (`1 < c`, `¬ 3 ∣ c`, outside `5^k · 11^h · 23^j`):
finiteness carrying `25 ≤ c`, `Nat.Coprime c 6`, `∀ q ∈ c.primeFactors, 5 ≤ q ∧ 2 ≤ c.factorization q`,
exact factorization of `u`, `1 + 2^a ∣ c * ∏ p ∈ S, p`, `c.primeFactors.card + S.card ≤ a + 1`,
and mod-3 forcing `(∃ q ∈ c.primeFactors, q % 3 = 2 ∧ Odd (c.factorization q)) → 3 ∈ S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c → ¬ 3 ∣ c → 25 ≤ c → Nat.Coprime c 6 →
    (∀ p ∈ c.primeFactors, 5 ≤ p ∧ 2 ≤ c.factorization p) →
    (¬ ∃ k h j : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ 2 ≤ j ∧ c = 5^k * 11^h * 23^j) →
    {a : ℕ | let b := 2^a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u = (1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧
                 1 + 2^a ∣ c * ∏ p ∈ S, p ∧
                 c.primeFactors.card + S.card ≤ a + 1 ∧
                 ((∃ q ∈ c.primeFactors, q % 3 = 2 ∧ Odd (c.factorization q)) → 3 ∈ S) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

lemma odd_ne_zero {c : ℕ} (hc : Odd c) : c ≠ 0 := by
  obtain ⟨t, rfl⟩ := hc
  omega

lemma sigma_two_pow_mul {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    ∏ q ∈ (2^a * c).primeFactors, (1 + q ^ (2^a * c).factorization q) =
      (1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  rw [Core846519025Seed.sigma_power_two_times ha hc (odd_ne_zero hc), add_comm (2^a) 1]

lemma odd_one_add_two_pow {a : ℕ} (ha : 0 < a) : Odd (1 + 2^a) := by
  have h2 : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  obtain ⟨t, ht⟩ := h2
  exact ⟨t, by omega⟩

lemma one_add_two_pow_dvd {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hbal : (∏ q ∈ (2^a * c).primeFactors, (1 + q ^ (2^a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2^a * c)) * ∏ p ∈ S, p) :
    1 + 2^a ∣ c * ∏ p ∈ S, p := by
  have hu := sigma_two_pow_mul ha hc
  have hdvd : 1 + 2^a ∣ 2^(a + 1) * (c * ∏ p ∈ S, p) := by
    have hmul : (2 * (2^a * c)) * ∏ p ∈ S, p = 2^(a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ]
      ring
    rw [← hmul, ← hbal, hu]
    exact (dvd_mul_right (1 + 2^a) _).mul_right _
  have hcop : Nat.Coprime (1 + 2^a) 2 := (Nat.coprime_two_left.mpr (odd_one_add_two_pow ha)).symm
  exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hdvd

lemma odd_finset_prod {S : Finset ℕ} (hS : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact odd_one
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    exact (hS p (Finset.mem_insert_self p T)).mul
      (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))

lemma card_core_add_card_simple_le {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c)
    (hbal : (∏ q ∈ (2^a * c).primeFactors, (1 + q ^ (2^a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2^a * c)) * ∏ p ∈ S, p) :
    c.primeFactors.card + S.card ≤ a + 1 := by
  have hodd_c : ∀ q ∈ c.primeFactors, 2 ∣ 1 + q ^ c.factorization q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqc : q ∣ c := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hc
      obtain ⟨s, hs⟩ := hqc
      omega
    have hqo : Odd q := hqp.odd_of_ne_two hq2
    rw [add_comm, ← even_iff_two_dvd]
    exact hqo.pow.add_one
  have hodd_S_elem : ∀ p ∈ S, Odd p := by
    intro p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (hS 2 hp).2 ((dvd_pow_self 2 ha.ne').mul_right c)
    exact (hS p hp).1.odd_of_ne_two hp2
  have hodd_S : ∀ p ∈ S, 2 ∣ 1 + p := by
    intro p hp
    rw [add_comm, ← even_iff_two_dvd]
    exact (hodd_S_elem p hp).add_one
  have hdvd_c : 2 ^ c.primeFactors.card ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hodd_c
  have hdvd_S : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hodd_S
  have hdvd_tot : 2 ^ (c.primeFactors.card + S.card) ∣ 2^(a + 1) * (c * ∏ p ∈ S, p) := by
    have hmul : (2 * (2^a * c)) * ∏ p ∈ S, p = 2^(a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ]
      ring
    rw [pow_add, ← hmul, ← hbal, sigma_two_pow_mul ha hc, mul_assoc]
    exact (mul_dvd_mul hdvd_c hdvd_S).trans (dvd_mul_left _ _)
  have hodd_rhs : Odd (c * ∏ p ∈ S, p) := hc.mul (odd_finset_prod hodd_S_elem)
  have hcop : Nat.Coprime (2 ^ (c.primeFactors.card + S.card)) (c * ∏ p ∈ S, p) :=
    (Nat.coprime_two_left.mpr hodd_rhs).pow_left _
  have hpow_dvd : 2 ^ (c.primeFactors.card + S.card) ∣ 2 ^ (a + 1) :=
    hcop.dvd_of_dvd_mul_right hdvd_tot
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hpow_dvd

lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT, Nat.squarefree_mul_iff]
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    refine ⟨?_, hp.squarefree, ih hT⟩
    exact Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))

lemma primeFactors_subset_of_dvd_prod_primes {S : Finset ℕ} {M : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hdvd : M ∣ ∏ p ∈ S, p) :
    M.primeFactors ⊆ S := by
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp (hrM.trans hdvd)
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hrp (hS p hpS)).mp hrp_dvd
  exact heq ▸ hpS

lemma sum_two_factorization_eq_of_core_one {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a)
    (hbal : (1 + 2^a) * (∏ p ∈ S, (1 + p)) = 2^(a + 1) * ∏ p ∈ S, p) :
    ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
  have h1ne : ∀ p ∈ S, 1 + p ≠ 0 := fun _ _ => by omega
  have hpne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hodd_seed : (1 + 2^a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨t, ht⟩ := odd_one_add_two_pow ha
    omega
  have hzero_S : ∑ p ∈ S, p.factorization 2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd ?_
    intro h2p
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2p).symm
    have hnot2 := (hS p hp).2
    rw [hp2] at hnot2
    exact hnot2 (dvd_pow_self 2 ha.ne')
  have hv := congrArg (fun x : ℕ => x.factorization 2) hbal
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr h1ne),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpne),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply h1ne, Nat.factorization_prod_apply hpne,
    hodd_seed, hzero_S, zero_add, add_zero] at hv
  exact hv

lemma prime_ge_five_of_ne_two_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    5 ≤ p := by
  by_contra hlt
  have h2le : 2 ≤ p := hp.two_le
  interval_cases p
  · exact hp2 rfl
  · exact hp3 rfl
  · exact absurd hp (by decide)

lemma three_dvd_one_add_odd_pow {x e : ℕ} (hx : x % 3 = 2) (he : Odd e) :
    3 ∣ 1 + x ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hpow : ∀ t : ℕ, x ^ (2 * t + 1) % 3 = 2 := by
    intro t
    induction t with
    | zero => simpa using hx
    | succ r ih =>
      have hxx : (x * x) % 3 = 1 := by rw [Nat.mul_mod, hx]
      have hstep : x ^ (2 * (r + 1) + 1) = x ^ (2 * r + 1) * (x * x) := by ring
      rw [hstep, Nat.mul_mod, ih, hxx]
  have hm := hpow m
  omega

lemma three_mem_of_mod_three_odd_exp {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (h3c : ¬ 3 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c)
    (hbal : (∏ q ∈ (2^a * c).primeFactors, (1 + q ^ (2^a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2^a * c)) * ∏ p ∈ S, p)
    (hex : ∃ q ∈ c.primeFactors, q % 3 = 2 ∧ Odd (c.factorization q)) :
    3 ∈ S := by
  obtain ⟨q, hqc, hq3, hqodd⟩ := hex
  have h3q : 3 ∣ 1 + q ^ c.factorization q := three_dvd_one_add_odd_pow hq3 hqodd
  have h3u : 3 ∣ (1 + 2^a) * ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r) :=
    (h3q.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ c.factorization r) hqc)).mul_left _
  have h3rhs : 3 ∣ (2 * (2^a * c)) * ∏ p ∈ S, p := by
    rw [← hbal, sigma_two_pow_mul ha hc]
    exact h3u.mul_right _
  have h3not : ¬ 3 ∣ 2 * (2^a * c) := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h | h
    · norm_num at h
    · rcases Nat.prime_three.dvd_mul.mp h with h | h
      · have h32 := Nat.prime_three.dvd_of_dvd_pow h
        norm_num at h32
      · exact h3c h
  have h3prod : 3 ∣ ∏ p ∈ S, p := (Nat.prime_three.dvd_mul.mp h3rhs).resolve_left h3not
  obtain ⟨p, hpS, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3prod
  have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hpS).1).mp h3p
  exact hp3 ▸ hpS

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R17.H1 := by
  intro h1 h2 h3 c hc hpow hnot511
  have hc0 : c ≠ 0 := odd_ne_zero hc
  by_cases hc1 : c = 1
  · subst hc1
    refine h1.subset ?_
    rintro a ⟨ha5, S, hcard, hsub, hSp, hbal⟩
    have ha0 : 0 < a := by omega
    have hu1 : ∏ q ∈ (2^a * 1).primeFactors, (1 + q ^ (2^a * 1).factorization q) = 1 + 2^a := by
      rw [sigma_two_pow_mul ha0 hc, Nat.primeFactors_one, Finset.prod_empty, mul_one]
    have hSp' : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a := by
      intro p hp
      simpa using hSp p hp
    have hsub' : S ⊆ Finset.Icc 3 (1 + 2^a) := by
      rw [hu1] at hsub
      exact hsub
    have hbal' : (1 + 2^a) * (∏ p ∈ S, (1 + p)) = 2^(a + 1) * ∏ p ∈ S, p := by
      rw [hu1] at hbal
      rw [hbal, pow_succ]
      ring
    have hseed : 1 + 2^a ∣ ∏ p ∈ S, p := by
      simpa using one_add_two_pow_dvd ha0 hc hbal
    have hsq : Squarefree (1 + 2^a) :=
      (squarefree_prod_primes fun p hp => (hSp' p hp).1).squarefree_of_dvd hseed
    have hpf : (1 + 2^a).primeFactors ⊆ S :=
      primeFactors_subset_of_dvd_prod_primes (fun p hp => (hSp' p hp).1) hseed
    have hled := sum_two_factorization_eq_of_core_one ha0 hSp' hbal'
    exact ⟨ha5, S, hcard, hsub', hSp', hsq, hpf, hseed, hled, hbal'⟩
  · by_cases h3c : 3 ∣ c
    · have h3mem : 3 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3c, hc0⟩
      have h9c : 9 ∣ c := by
        have h32 : 3 ^ 2 ∣ c := (Nat.prime_three.pow_dvd_iff_le_factorization hc0).mpr (hpow 3 h3mem)
        simpa using h32
      refine (h2 c hc h3c h9c hpow).subset ?_
      rintro a ⟨ha5, S, hcard, hsub, hSp, hbal⟩
      have ha0 : 0 < a := by omega
      have h3notS : 3 ∉ S := fun h3S => (hSp 3 h3S).2 (h3c.mul_left _)
      have hS5 : ∀ p ∈ S, 5 ≤ p := by
        intro p hp
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact (hSp 2 hp).2 ((dvd_pow_self 2 ha0.ne').mul_right c)
        have hp3 : p ≠ 3 := fun h => h3notS (h ▸ hp)
        exact prime_ge_five_of_ne_two_three (hSp p hp).1 hp2 hp3
      exact ⟨ha5, S, hcard, h3notS, hS5, hsub, hSp,
        sigma_two_pow_mul ha0 hc, one_add_two_pow_dvd ha0 hc hbal,
        card_core_add_card_simple_le ha0 hc hSp hbal, hbal⟩
    · have hcgt1 : 1 < c := by omega
      have hcop6 : Nat.Coprime c 6 := by
        refine Nat.coprime_of_dvd fun p hp hpc hp6 => ?_
        have h6 : (6 : ℕ) = 2 * 3 := by norm_num
        rw [h6] at hp6
        rcases hp.dvd_mul.mp hp6 with hp2 | hp3
        · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
          subst hp_eq
          obtain ⟨t, ht⟩ := hc
          obtain ⟨s, hs⟩ := hpc
          omega
        · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
          subst hp_eq
          exact h3c hpc
      have hpf5 : ∀ p ∈ c.primeFactors, 5 ≤ p ∧ 2 ≤ c.factorization p := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨t, ht⟩ := hc
          obtain ⟨s, hs⟩ := hpc
          omega
        have hp3 : p ≠ 3 := by
          rintro rfl
          exact h3c hpc
        exact ⟨prime_ge_five_of_ne_two_three hpp hp2 hp3, hpow p hp⟩
      have hc25 : 25 ≤ c := by
        have hmp : c.minFac.Prime := Nat.minFac_prime (by omega)
        have hmc : c.minFac ∣ c := Nat.minFac_dvd c
        have hmm : c.minFac ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hmp, hmc, hc0⟩
        obtain ⟨hm5, hm2⟩ := hpf5 c.minFac hmm
        have hsq_dvd : c.minFac ^ 2 ∣ c := (hmp.pow_dvd_iff_le_factorization hc0).mpr hm2
        have hle : c.minFac ^ 2 ≤ c := Nat.le_of_dvd (by omega) hsq_dvd
        nlinarith
      refine (h3 c hc hcgt1 h3c hc25 hcop6 hpf5 hnot511).subset ?_
      rintro a ⟨ha5, S, hcard, hsub, hSp, hbal⟩
      have ha0 : 0 < a := by omega
      exact ⟨ha5, S, hcard, hsub, hSp,
        sigma_two_pow_mul ha0 hc, one_add_two_pow_dvd ha0 hc hbal,
        card_core_add_card_simple_le ha0 hc hSp hbal,
        three_mem_of_mod_three_odd_exp ha0 hc h3c hSp hbal, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R17_H1_R1
