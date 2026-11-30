import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R1.H1`:
1. Every `p ∈ Sker` reaches some `t ∈ S` with `t ∣ uodd`; either `p = t ∣ uodd` or its first
   step goes to `y ∈ Sker` with `p ∣ ordCompl[2] (1 + y)`. Since elements of `Sker` are distinct
   primes, `∏ p ∈ Sker, p ∣ uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x)`.
2. Multiplying by `2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2)` yields
   `2 ^ E * (∏ p ∈ Sker, p) ≤ uc * (∏ x ∈ Sker, (1 + x))`.
3. From `(2^a + 1) * uc * ∏_{p ∈ S} (1 + p) = 2 * 2^a * c * ∏_{p ∈ S} p`, since `2^a < 2^a + 1`
   and `p ≤ 1 + p` on `S \ Sker`, we get `uc * (∏ x ∈ Sker, (1 + x)) < 2 * c * (∏ p ∈ Sker, p)`.
4. Canceling `∏ p ∈ Sker, p > 0` gives `2 ^ E < 2 * c`.
-/

namespace OMA.Proof_Erdos1052_Up80398_H1

open Finset
open scoped BigOperators Classical

private lemma prod_distinct_primes_dvd {P : Finset ℕ} {M : ℕ}
    (hpr : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ M) : (∏ p ∈ P, p) ∣ M := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp_pr : p.Prime := hpr p (mem_insert_self p s)
    have hs_dvd : (∏ q ∈ s, q) ∣ M :=
      ih (fun q hq => hpr q (mem_insert_of_mem hq)) (fun q hq => hdvd q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := hpr q (mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s)) hs_dvd

private lemma sigma_power_two_times_local {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private lemma two_pow_sum_eq_prod {S : Finset ℕ} (f : ℕ → ℕ) :
    2 ^ (∑ x ∈ S, f x) = ∏ x ∈ S, 2 ^ f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs, pow_add, ih]

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1.H1 := by
  intro c a S hc ha
  dsimp only
  intro hSprime hbal
  set b := 2 ^ a * c
  set uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  set uodd := ordCompl[2] uc
  let step : ℕ → ℕ → Prop := fun x y => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ ordCompl[2] (1 + y)
  let reaches := Relation.ReflTransGen step
  let Sker := S.filter (fun x => ∃ t ∈ S, t ∣ uodd ∧ reaches x t)
  have hu_eq : (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) = (2 ^ a + 1) * uc :=
    sigma_power_two_times_local (by omega) hc
  -- Step 1: Every p ∈ Sker divides uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x)
  have hp_dvd : ∀ p ∈ Sker, p ∣ uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpS, t, htS, htu, hreach⟩
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact dvd_mul_of_dvd_left htu _
    | @head x y hxy hy_reach _ =>
      have hySker : y ∈ Sker := mem_filter.mpr ⟨hxy.2.1, t, htS, htu, hy_reach⟩
      have hd_mem : ordCompl[2] (1 + y) ∣ ∏ z ∈ Sker, ordCompl[2] (1 + z) :=
        Finset.dvd_prod_of_mem (fun z => ordCompl[2] (1 + z)) hySker
      exact dvd_mul_of_dvd_right (dvd_trans hxy.2.2.2 hd_mem) uodd
  have hprod_dvd : (∏ p ∈ Sker, p) ∣ uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x) :=
    prod_distinct_primes_dvd (fun p hp => (hSprime p (mem_filter.mp hp).1).1) hp_dvd
  have huc_pos : 0 < uc :=
    Finset.prod_pos fun p _ => by omega
  have huodd_pos : 0 < uodd := by
    have h1 : 2 ^ uc.factorization 2 * uodd = uc := Nat.ordProj_mul_ordCompl_eq_self uc 2
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
  have hodd_prod_pos : 0 < uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x) := by
    refine Nat.mul_pos huodd_pos (Finset.prod_pos fun x _ => ?_)
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
  have hprod_le : ∏ p ∈ Sker, p ≤ uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x) :=
    Nat.le_of_dvd hodd_prod_pos hprod_dvd
  -- Step 2: Multiply by 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2)
  let E := uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2
  have h2E_rhs : 2 ^ E * (uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x)) = uc * ∏ x ∈ Sker, (1 + x) := by
    have hpow_sum : 2 ^ (∑ x ∈ Sker, (1 + x).factorization 2) = ∏ x ∈ Sker, 2 ^ (1 + x).factorization 2 :=
      two_pow_sum_eq_prod _
    have huc_split : 2 ^ uc.factorization 2 * uodd = uc := Nat.ordProj_mul_ordCompl_eq_self uc 2
    have hprod_split : (∏ x ∈ Sker, 2 ^ (1 + x).factorization 2) * (∏ x ∈ Sker, ordCompl[2] (1 + x)) =
        ∏ x ∈ Sker, (1 + x) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
    dsimp only [E]
    rw [pow_add, hpow_sum]
    calc 2 ^ uc.factorization 2 * (∏ x ∈ Sker, 2 ^ (1 + x).factorization 2) *
          (uodd * ∏ x ∈ Sker, ordCompl[2] (1 + x))
        = (2 ^ uc.factorization 2 * uodd) *
          ((∏ x ∈ Sker, 2 ^ (1 + x).factorization 2) * ∏ x ∈ Sker, ordCompl[2] (1 + x)) := by ring
      _ = uc * ∏ x ∈ Sker, (1 + x) := by rw [huc_split, hprod_split]
  have hstep2 : 2 ^ E * ∏ p ∈ Sker, p ≤ uc * ∏ x ∈ Sker, (1 + x) := by
    rw [← h2E_rhs]
    exact Nat.mul_le_mul_left (2 ^ E) hprod_le
  -- Step 3: From unitary balance, uc * ∏ x ∈ Sker, (1 + x) < 2 * c * ∏ p ∈ Sker, p
  have hSker_sub : Sker ⊆ S := filter_subset _ _
  have hS_split1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ Sker, (1 + p)) * ∏ p ∈ S \ Sker, (1 + p) := by
    rw [mul_comm]; exact (Finset.prod_sdiff hSker_sub).symm
  have hS_split2 : ∏ p ∈ S, p = (∏ p ∈ Sker, p) * ∏ p ∈ S \ Sker, p := by
    rw [mul_comm]; exact (Finset.prod_sdiff hSker_sub).symm
  have hrem_le : ∏ p ∈ S \ Sker, p ≤ ∏ p ∈ S \ Sker, (1 + p) :=
    Finset.prod_le_prod' fun p _ => by omega
  have hrem_pos : 0 < ∏ p ∈ S \ Sker, p :=
    Finset.prod_pos fun p hp => (hSprime p (mem_sdiff.mp hp).1).1.pos
  have hker_pos : 0 < ∏ p ∈ Sker, p :=
    Finset.prod_pos fun p hp => (hSprime p (mem_filter.mp hp).1).1.pos
  have hker1_pos : 0 < ∏ p ∈ Sker, (1 + p) :=
    Finset.prod_pos fun _ _ => by omega
  have hbal' : (2 ^ a + 1) * uc * ((∏ p ∈ Sker, (1 + p)) * ∏ p ∈ S \ Sker, (1 + p)) =
      2 * (2 ^ a * c) * ((∏ p ∈ Sker, p) * ∏ p ∈ S \ Sker, p) := by
    rw [hu_eq, hS_split1, hS_split2] at hbal
    exact hbal
  have hstrict : (2 ^ a * ∏ p ∈ S \ Sker, p) * (uc * ∏ p ∈ Sker, (1 + p)) <
      (2 ^ a * ∏ p ∈ S \ Sker, p) * (2 * c * ∏ p ∈ Sker, p) := by
    have hlt1 : 2 ^ a * (uc * ∏ p ∈ Sker, (1 + p)) < (2 ^ a + 1) * (uc * ∏ p ∈ Sker, (1 + p)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos huc_pos hker1_pos)
    calc (2 ^ a * ∏ p ∈ S \ Sker, p) * (uc * ∏ p ∈ Sker, (1 + p))
        = (2 ^ a * (uc * ∏ p ∈ Sker, (1 + p))) * ∏ p ∈ S \ Sker, p := by ring
      _ < ((2 ^ a + 1) * (uc * ∏ p ∈ Sker, (1 + p))) * ∏ p ∈ S \ Sker, p :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrem_pos
      _ ≤ ((2 ^ a + 1) * (uc * ∏ p ∈ Sker, (1 + p))) * ∏ p ∈ S \ Sker, (1 + p) :=
          Nat.mul_le_mul_left _ hrem_le
      _ = (2 ^ a + 1) * uc * ((∏ p ∈ Sker, (1 + p)) * ∏ p ∈ S \ Sker, (1 + p)) := by ring
      _ = 2 * (2 ^ a * c) * ((∏ p ∈ Sker, p) * ∏ p ∈ S \ Sker, p) := hbal'
      _ = (2 ^ a * ∏ p ∈ S \ Sker, p) * (2 * c * ∏ p ∈ Sker, p) := by ring
  have hstep3 : uc * ∏ p ∈ Sker, (1 + p) < 2 * c * ∏ p ∈ Sker, p :=
    Nat.lt_of_mul_lt_mul_left hstrict
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hstep2 hstep3)

end OMA.Proof_Erdos1052_Up80398_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1.H1 :=
  OMA.Proof_Erdos1052_Up80398_H1.solution_aux
