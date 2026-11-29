import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2
-- Credit: @defahuman

/-!
# Double-shift terminal `3` elimination and `7`-bit vs `≥ 9`-bit dyadic split (`R2.H2.R4.H2.R2`)

For `d q = ordCompl[2] (1 + q)` and `E = S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)`:
1. `ordCompl_inj_on_S` & `card_dd_eq_three_le_one`: `d` is injective on `{q ∈ S | d q ∈ S}`, so at
   most one `q ∈ E` with `d q ∈ E` satisfies `d (d q) = 3`.
2. `exceptional_jump_dichotomy`: whenever `q ∈ E`, `d q ∈ E`, `¬ 5 ∣ (1 + q).factorization 2`, and
   `d (d q) ≠ 3`, none of `q`, `d q`, `d (d q)` is divisible by `3`, forcing `q % 3 = 1`,
   `d q % 3 = 1`, and odd `(1 + q).factorization 2 ≥ 5`. Since `¬ 5 ∣ (1 + q).factorization 2`
   excludes `5`, either `1 + q = 128 * d q` (`H1`, exact `7`-bit jump) or `512 ∣ 1 + q` (`H2`,
   `≥ 9`-bit jump).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R2

open Finset
open scoped BigOperators Classical

lemma pow_two_mul_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    rfl

lemma ordCompl_inj_on_S {c a q₁ q₂ : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S)
    (hdS : ordCompl[2] (1 + q₁) ∈ S)
    (heq : ordCompl[2] (1 + q₁) = ordCompl[2] (1 + q₂)) :
    q₁ = q₂ := by
  by_contra hne
  set r := ordCompl[2] (1 + q₁)
  have hrP : r.Prime := (hS r hdS).1
  have hrnb : ¬ r ∣ 2 ^ a * c := (hS r hdS).2
  have hr2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hrnb
    exact hrnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hr_q1 : r ∣ 1 + q₁ := Nat.ordCompl_dvd (1 + q₁) 2
  have hr_q2 : r ∣ 1 + q₂ := heq ▸ Nat.ordCompl_dvd (1 + q₂) 2
  have hq2_er : q₂ ∈ S.erase q₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hq₂⟩
  have hmul_dvd : (1 + q₁) * (1 + q₂) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + p) hq₁]
    exact mul_dvd_mul_left (1 + q₁) (Finset.dvd_prod_of_mem (fun p => 1 + p) hq2_er)
  have hr2_rhs : r * r ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact (mul_dvd_mul hr_q1 hr_q2).trans (hmul_dvd.trans (dvd_mul_left _ _))
  have hrcop1 : Nat.Coprime r (2 * (2 ^ a * c)) := by
    refine hrP.coprime_iff_not_dvd.mpr fun hd => ?_
    rcases hrP.dvd_mul.mp hd with hd2 | hdb
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp hd2)
    · exact hrnb hdb
  have hr2_prod : r * r ∣ ∏ p ∈ S, p :=
    (hrcop1.mul_left hrcop1).dvd_of_dvd_mul_left hr2_rhs
  rw [← Finset.mul_prod_erase S (fun p => p) hdS] at hr2_prod
  have hr_er : r ∣ ∏ p ∈ S.erase r, p := Nat.dvd_of_mul_dvd_mul_left hrP.pos hr2_prod
  obtain ⟨t, ht_er, hrt⟩ := (hrP.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hr_er
  have htP : t.Prime := (hS t (Finset.mem_of_mem_erase ht_er)).1
  exact (Finset.mem_erase.mp ht_er).1 ((Nat.prime_dvd_prime_iff_eq hrP htP).mp hrt).symm

lemma step_ge_95 {u q : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 3 u)
    (hdS : ordCompl[2] (1 + q) ∈ S) (h32 : 32 ∣ 1 + q) :
    2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q ∧
      5 ≤ (1 + q).factorization 2 ∧ 95 ≤ q := by
  have hd3 : 3 ≤ ordCompl[2] (1 + q) := (Finset.mem_Icc.mp (hsub hdS)).1
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h32' : 2 ^ 5 ∣ 1 + q := by simpa using h32
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h32'
  have hpow : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide) hv5
  have hle : 32 * ordCompl[2] (1 + q) ≤ 1 + q := by
    calc 32 * ordCompl[2] (1 + q)
        ≤ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := Nat.mul_le_mul_right _ hpow
      _ = 1 + q := hmul
  exact ⟨hmul, hv5, by omega⟩

lemma not_three_dvd_two_pow_mul {k r : ℕ} (hr : ¬ 3 ∣ r) : ¬ 3 ∣ 2 ^ k * r := by
  intro hd
  rcases Nat.prime_three.dvd_mul.mp hd with hd2 | hdr
  · have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd2; omega
  · exact hr hdr

lemma exceptional_jump_dichotomy {b u q : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 3 u)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hqS : q ∈ S)
    (hdS : ordCompl[2] (1 + q) ∈ S) (h32q : 32 ∣ 1 + q)
    (hddS : ordCompl[2] (1 + ordCompl[2] (1 + q)) ∈ S)
    (h32dq : 32 ∣ 1 + ordCompl[2] (1 + q))
    (hnot5 : ¬ 5 ∣ (1 + q).factorization 2)
    (hdd3 : ordCompl[2] (1 + ordCompl[2] (1 + q)) ≠ 3) :
    q % 3 = 1 ∧ ordCompl[2] (1 + q) % 3 = 1 ∧
      (1 + q = 128 * ordCompl[2] (1 + q) ∨ 512 ∣ 1 + q) := by
  obtain ⟨hmul_q, hv5_q, h95_q⟩ := step_ge_95 hsub hdS h32q
  obtain ⟨hmul_dq, _, h95_dq⟩ := step_ge_95 hsub hddS h32dq
  have hno3_q : ¬ 3 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q hqS).1).mp hd; omega
  have hno3_dq : ¬ 3 ∣ ordCompl[2] (1 + q) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS _ hdS).1).mp hd; omega
  have hno3_ddq : ¬ 3 ∣ ordCompl[2] (1 + ordCompl[2] (1 + q)) := fun hd =>
    hdd3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS _ hddS).1).mp hd).symm
  have hno3_1dq : ¬ 3 ∣ 1 + ordCompl[2] (1 + q) :=
    hmul_dq ▸ not_three_dvd_two_pow_mul hno3_ddq
  have hno3_1q : ¬ 3 ∣ 1 + q :=
    hmul_q ▸ not_three_dvd_two_pow_mul hno3_dq
  have hmod_q : q % 3 = 1 := by omega
  have hmod_dq : ordCompl[2] (1 + q) % 3 = 1 := by omega
  set k := (1 + q).factorization 2
  have hk_odd : k % 2 = 1 := by
    by_contra hne
    have hkeven : k = 2 * (k / 2) := by omega
    have hpow1 : 2 ^ k % 3 = 1 := by
      rw [hkeven]; exact pow_two_mul_mod_three (k / 2)
    have hlhs : (2 ^ k * ordCompl[2] (1 + q)) % 3 = 1 := by
      rw [Nat.mul_mod, hpow1, hmod_dq]
    rw [hmul_q] at hlhs
    omega
  have hk_ne5 : k ≠ 5 := fun h5 => hnot5 ⟨1, by omega⟩
  refine ⟨hmod_q, hmod_dq, ?_⟩
  by_cases hk7 : k = 7
  · left
    have hpow7 : 2 ^ k = 128 := by rw [hk7]; norm_num
    exact hmul_q.symm.trans (congrArg (· * ordCompl[2] (1 + q)) hpow7)
  · right
    have hk9 : 9 ≤ k := by omega
    have hdvd9 : 2 ^ 9 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk9
    have hdvd_lhs : 2 ^ k ∣ 1 + q := ⟨ordCompl[2] (1 + q), hmul_q.symm⟩
    simpa only [show (2 : ℕ) ^ 9 = 512 by norm_num] using hdvd9.trans hdvd_lhs

/-- Uniform bound on exact `7`-bit internal jumps (`1 + q = 128 * d q`) with `d q ∈ E` and
`1 (mod 3)` locking on `q` and `d q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      (E.filter (fun q => d q ∈ E ∧ q % 3 = 1 ∧ d q % 3 = 1 ∧ 1 + q = 128 * d q)).card ≤ K₁

/-- Uniform bound on super-high (`≥ 9`-bit, `512 ∣ 1 + q`) exceptional internal jumps in `E`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2 ∧ 512 ∣ 1 + q)).card ≤ K₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  refine ⟨K₁ + K₂ + 1, ?_⟩
  intro a S b u d E ha hS4 hsub hS hbal hcons hEbud
  let J := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2)
  let J₃ := E.filter (fun q => d q ∈ E ∧ d (d q) = 3)
  let J₇ := E.filter (fun q => d q ∈ E ∧ q % 3 = 1 ∧ d q % 3 = 1 ∧ 1 + q = 128 * d q)
  let J₉ := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2 ∧ 512 ∣ 1 + q)
  have hJ3_le : J₃.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
    obtain ⟨hq₁E, hdq₁E, hdd₁⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂E, hdq₂E, hdd₂⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨hq₁S, hdq₁S, _⟩ := Finset.mem_filter.mp hq₁E
    obtain ⟨hq₂S, hdq₂S, _⟩ := Finset.mem_filter.mp hq₂E
    obtain ⟨_, hddq₁S, _⟩ := Finset.mem_filter.mp hdq₁E
    have hd_eq : d q₁ = d q₂ :=
      ordCompl_inj_on_S ha hS hbal hdq₁S hdq₂S hddq₁S (hdd₁.trans hdd₂.symm)
    exact ordCompl_inj_on_S ha hS hbal hq₁S hq₂S hdq₁S hd_eq
  have hsub_all : J ⊆ (J₇ ∪ J₉) ∪ J₃ := by
    intro q hq
    obtain ⟨hqE, hdqE, hnot5⟩ := Finset.mem_filter.mp hq
    by_cases hdd3 : d (d q) = 3
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqE, hdqE, hdd3⟩)
    · obtain ⟨hqS, hdqS, h32q⟩ := Finset.mem_filter.mp hqE
      obtain ⟨_, hddqS, h32dq⟩ := Finset.mem_filter.mp hdqE
      obtain ⟨hmq, hmdq, hcase⟩ :=
        exceptional_jump_dichotomy hsub hS hqS hdqS h32q hddqS h32dq hnot5 hdd3
      rcases hcase with h128 | h512
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqE, hdqE, hmq, hmdq, h128⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqE, hdqE, hnot5, h512⟩))
  calc J.card
      ≤ ((J₇ ∪ J₉) ∪ J₃).card := Finset.card_le_card hsub_all
    _ ≤ (J₇ ∪ J₉).card + J₃.card := Finset.card_union_le _ _
    _ ≤ (J₇.card + J₉.card) + J₃.card := Nat.add_le_add_right (Finset.card_union_le J₇ J₉) _
    _ ≤ (K₁ + K₂) + 1 := Nat.add_le_add
        (Nat.add_le_add (hK₁ a S ha hS4 hsub hS hbal hcons hEbud)
          (hK₂ a S ha hS4 hsub hS hbal hcons hEbud)) hJ3_le

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R2
