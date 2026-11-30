import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔     0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

open Finset

namespace UPX

lemma F_fact (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ t, p ^ n.factorization p).factorization q =
      if q ∈ t then n.factorization q else 0 := by
  have hp : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht hp)
  rw [Nat.factorization_prod (fun p hp' => pow_ne_zero _ (hp p hp').ne_zero)]
  rw [Finset.sum_apply']
  have key : ∀ p ∈ t, (p ^ n.factorization p).factorization q =
      if p = q then n.factorization q else 0 := by
    intro p hp'
    rw [(hp p hp').factorization_pow, Finsupp.single_apply]
    split_ifs with h <;> simp_all
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']

lemma F_ne (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero

lemma F_dvd (n : ℕ) (hn : n ≠ 0) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p) ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (F_ne n t ht) hn, Finsupp.le_def]
  intro q
  rw [F_fact n t ht]
  split_ifs <;> simp

lemma F_cop (n : ℕ) (hn : n ≠ 0) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ t, p ^ n.factorization p) (n / ∏ p ∈ t, p ^ n.factorization p) := by
  have hd := F_dvd n hn t ht
  have hF := F_ne n t ht
  have hq0 : n / (∏ p ∈ t, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hF)).ne'
  apply Nat.coprime_of_dvd
  intro k hk h1 h2
  rw [hk.dvd_iff_one_le_factorization hF, F_fact n t ht] at h1
  rw [hk.dvd_iff_one_le_factorization hq0, Nat.factorization_div hd, Finsupp.tsub_apply,
    F_fact n t ht] at h2
  split_ifs at h1 h2 <;> omega

lemma mem_supp (m q : ℕ) : q ∈ m.primeFactors ↔ m.factorization q ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]

lemma F_pf (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p).primeFactors = t := by
  ext q
  rw [mem_supp, F_fact n t ht]
  constructor
  · intro h; by_contra hq; rw [if_neg hq] at h; exact h rfl
  · intro hq; rw [if_pos hq]; exact (mem_supp n q).mp (ht hq)

lemma F_uni (n : ℕ) (hn : n ≠ 0) (d : ℕ) (hd : d ∣ n) (hc : Nat.Coprime d (n / d)) :
    (∏ p ∈ d.primeFactors, p ^ n.factorization p) = d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hd)
  have ht : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn
  have hnd0 : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  apply Nat.eq_of_factorization_eq (F_ne n _ ht) hd0
  intro q
  rw [F_fact n _ ht]
  split_ifs with hq
  · have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hnot : ¬ q ∣ n / d :=
      (Nat.Prime.coprime_iff_not_dvd hqp).mp (Nat.Coprime.coprime_dvd_left hqd hc)
    have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    conv_lhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  · have := (mem_supp d q).not.mp hq
    push Not at this
    exact this.symm

lemma U_eq (n : ℕ) (hn : n ≠ 0) :
    (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      n.primeFactors.powerset.image (fun t => ∏ p ∈ t, p ^ n.factorization p) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨-, hd, hc⟩
    exact ⟨d.primeFactors, Nat.primeFactors_mono hd hn, F_uni n hn d hd hc⟩
  · rintro ⟨t, ht, rfl⟩
    have hd := F_dvd n hn t ht
    exact ⟨⟨Nat.pos_of_ne_zero (F_ne n t ht), Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩,
      hd, F_cop n hn t ht⟩

lemma sumU (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [U_eq n hn, Finset.sum_image]
  · rw [show (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) by
          exact Finset.prod_congr rfl fun p _ => add_comm _ _, Finset.prod_add]
    simp
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
    rw [← F_pf n s hs, ← F_pf n t ht]
    exact congrArg Nat.primeFactors hst

lemma U_insert (n : ℕ) (hn : n ≠ 0) :
    (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases Nat.lt_or_ge d n with h | h
    · exact Or.inr ⟨⟨h1, h⟩, h3⟩
    · exact Or.inl (by omega)
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨⟨Nat.pos_of_ne_zero hn, le_rfl⟩, dvd_rfl, ?_⟩
      rw [Nat.div_self (Nat.pos_of_ne_zero hn)]
      exact Nat.coprime_one_right _
    · exact ⟨⟨h1, h2.le⟩, h3⟩

theorem main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨hs, hpos⟩
    refine ⟨hpos, ?_⟩
    have hn := hpos.ne'
    rw [← sumU n hn, U_insert n hn, Finset.sum_insert, hs]
    · ring
    · simp [Erdos1052.properUnitaryDivisors]
  · rintro ⟨hpos, hp⟩
    have hn := hpos.ne'
    refine ⟨?_, hpos⟩
    have h := sumU n hn
    rw [U_insert n hn, Finset.sum_insert, hp] at h
    · omega
    · simp [Erdos1052.properUnitaryDivisors]

end UPX

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 := by
  exact UPX.main

