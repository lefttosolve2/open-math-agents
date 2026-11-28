import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

-- The fixed-core source dichotomy follows note #199630.
-- uses note #199630

-- A shift supported by just one simple child has a cofactor dividing the core.
def H1 : Prop := ∀ (S : Finset ℕ) (b t q : ℕ),
    (∀ s ∈ S, s.Prime) → q ∈ S → q ∣ 1+t →
    1+t ∣ (2*b) * ∏ s ∈ S, s →
    (∀ s ∈ S, s ∣ 1+t → s = q) → (1+t)/q ∣ 2*b

-- A fork below a prime supplier of the form q*k-1, where k divides 2*b.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2^a+1 →
        (∃ t ∈ S, q ∣ 1+t ∧ (1+t)/q ∣ 2*b ∧ ∀ s ∈ S, s ∣ 1+t → s = q) →
        ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → min p r ≤ B

-- Two successive forks: a shift supplying q and another simple prime.
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2^a+1 →
        (∃ t ∈ S, ∃ s ∈ S, s ≠ q ∧ q*s ∣ 1+t) →
        ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → min p r ≤ B

theorem unary_cofactor : H1 := by
  intro S b t q hS hq hqt ht hun
  have hqp := hS q hq
  have hsplit := Finset.mul_prod_erase S (fun s => s) hq
  have heq := Nat.mul_div_cancel' hqt
  have hc : Nat.Coprime ((1+t)/q) (∏ s ∈ S.erase q, s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro s hs
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
    apply ((hS s hs).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hne (hun s hs (h.trans (Nat.div_dvd_of_dvd hqt)))
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hqp.pos
  rw [heq]
  simpa [← hsplit, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2 := by
  classical
  intro unary hchain hfork c hc hcPow
  obtain ⟨B, hb⟩ := hchain c hc hcPow
  obtain ⟨D, hd⟩ := hfork c hc hcPow
  let W := ∏ s ∈ c.primeFactors, (1+s^c.factorization s)
  refine ⟨max W (max B D), ?_⟩
  intro a S b u ha hcard hsub hS E q hq hn p r hp hr hps hrs hne hpr
  have hqp := (hS q hq).1
  have hqu : q ∣ u * (∏ s ∈ S, (1+s)) := by
    rw [E]; exact (Finset.dvd_prod_of_mem (fun s => s) hq).mul_left _
  rcases hqp.dvd_mul.mp hqu with hu | hprod
  · change q ∣ ∏ s ∈ (2^a*c).primeFactors, (1+s^(2^a*c).factorization s) at hu
    rw [sigma_power_two_times (by omega) hc] at hu
    have hw : q ∣ W := (hqp.dvd_mul.mp hu).resolve_left hn
    have hwp : 0 < W := Finset.prod_pos fun s _ => by positivity
    have hqW := Nat.le_of_dvd hwp hw
    have hle := Nat.le_of_dvd (by omega : 0 < 1+q) hpr
    have hpp := hp.two_le
    have hrr := hr.two_le
    have hpq : p ≤ q := by nlinarith
    omega
  · obtain ⟨t, ht, hqt⟩ := ((hqp.prime.dvd_finsetProd_iff (fun s => 1+s)).mp hprod)
    by_cases hother : ∃ s ∈ S, s ≠ q ∧ s ∣ 1+t
    · obtain ⟨s,hs,hsq,hsd⟩ := hother
      have hmul := (hqp.coprime_iff_not_dvd.mpr (fun v => hsq ((Nat.prime_dvd_prime_iff_eq hqp (hS s hs).1).mp v).symm)).mul_dvd_of_dvd_of_dvd hqt hsd
      exact (hd a S ha hcard hsub hS E q hq hn ⟨t,ht,s,hs,hsq,hmul⟩ p r hp hr hps hrs hne hpr).trans (by omega)
    · have hun : ∀ s ∈ S, s ∣ 1+t → s=q := by
        intro s hs hs'; by_contra h; exact hother ⟨s,hs,h,hs'⟩
      have htD : 1+t ∣ (2*b)*(∏ s ∈ S,s) := by
        rw [← E]; exact (Finset.dvd_prod_of_mem (fun s => 1+s) ht).mul_left _
      have hv := unary S b t q (fun s hs => (hS s hs).1) hq hqt htD hun
      exact (hb a S ha hcard hsub hS E q hq hn ⟨t,ht,hqt,hv,hun⟩ p r hp hr hps hrs hne hpr).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1
