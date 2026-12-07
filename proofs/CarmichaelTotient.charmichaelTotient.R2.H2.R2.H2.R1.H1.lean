import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H2_R1

namespace CarGame

open Nat

def singleD (S₂ S₃ S₄ U : Finset ℕ) : ℕ :=
  (2 * (∏ p ∈ S₂, p) * (∏ p ∈ S₃, p ^ 2) * (∏ p ∈ S₄, p ^ 3)) *
    (∏ p ∈ U, (p - 1))

private theorem factorization_pow_prod (T : Finset ℕ) (k r : ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p ^ k).factorization r = if r ∈ T then k else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero k (hT p hp).ne_zero)]
  have hterm (p : ℕ) (hp : p ∈ T) :
      (p ^ k).factorization r = if p = r then k else 0 := by
    rw [(hT p hp).factorization_pow, Finsupp.single_apply]
  calc
    _ = ∑ p ∈ T, if p = r then k else 0 := Finset.sum_congr rfl hterm
    _ = _ := by simp

private theorem single_mem_divisors_iff {S₂ S₃ S₄ U : Finset ℕ} {d : ℕ}
    (hprime : ∀ p ∈ insert 2 (S₂ ∪ S₃ ∪ S₄), p.Prime)
    (h₂ : 2 ∉ S₂) (h₃ : 2 ∉ S₃) (h₄ : 2 ∉ S₄)
    (h₂₃ : Disjoint S₂ S₃) (h₂₄ : Disjoint S₂ S₄) (h₃₄ : Disjoint S₃ S₄)
    (hU : U ⊆ S₂)
    (hprev : ∀ p ∈ U, (p - 1).primeFactors ⊆ insert 2 (S₂ ∪ S₃ ∪ S₄))
    (hd : d ≠ 0) :
    d ∈ (singleD S₂ S₃ S₄ U).divisors ↔
      d.primeFactors ⊆ insert 2 (S₂ ∪ S₃ ∪ S₄) ∧
      (∀ r ∈ insert 2 S₂, d.factorization r ≤ 1 + ∑ p ∈ U, (p - 1).factorization r) ∧
      (∀ r ∈ S₃, d.factorization r ≤ 2 + ∑ p ∈ U, (p - 1).factorization r) ∧
      (∀ r ∈ S₄, d.factorization r ≤ 3 + ∑ p ∈ U, (p - 1).factorization r) := by
  let S := insert 2 (S₂ ∪ S₃ ∪ S₄)
  let T := insert 2 S₂
  change _ ↔ d.primeFactors ⊆ S ∧ _
  have hmem (r : ℕ) : r ∈ S ↔ r ∈ T ∨ r ∈ S₃ ∨ r ∈ S₄ := by
    simp only [S, T, Finset.mem_insert, Finset.mem_union]
    tauto
  have hpT (p : ℕ) (hp : p ∈ T) : p.Prime := hprime p ((hmem p).2 (Or.inl hp))
  have hp₃ (p : ℕ) (hp : p ∈ S₃) : p.Prime := hprime p ((hmem p).2 (Or.inr (Or.inl hp)))
  have hp₄ (p : ℕ) (hp : p ∈ S₄) : p.Prime := hprime p ((hmem p).2 (Or.inr (Or.inr hp)))
  have hsub (p : ℕ) (hp : p ∈ U) : p - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (hpT p (Finset.mem_insert_of_mem (hU hp))).one_lt
  have hT₃ : Disjoint T S₃ := Finset.disjoint_insert_left.mpr ⟨h₃, h₂₃⟩
  have hT₄ : Disjoint T S₄ := Finset.disjoint_insert_left.mpr ⟨h₄, h₂₄⟩
  have hnT : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hpT p hp).ne_zero
  have hn₃ : (∏ p ∈ S₃, p ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero 2 (hp₃ p hp).ne_zero
  have hn₄ : (∏ p ∈ S₄, p ^ 3) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero 3 (hp₄ p hp).ne_zero
  have hnU : (∏ p ∈ U, (p - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hsub
  have hD : singleD S₂ S₃ S₄ U =
      ((∏ p ∈ T, p) * (∏ p ∈ S₃, p ^ 2) * (∏ p ∈ S₄, p ^ 3)) *
        (∏ p ∈ U, (p - 1)) := by
    simp [singleD, T, Finset.prod_insert h₂]
  have hnD : singleD S₂ S₃ S₄ U ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnT hn₃) hn₄) hnU
  have hfac (r : ℕ) : (singleD S₂ S₃ S₄ U).factorization r =
      (if r ∈ T then 1 else 0) + (if r ∈ S₃ then 2 else 0) +
      (if r ∈ S₄ then 3 else 0) + ∑ p ∈ U, (p - 1).factorization r := by
    have hfT := factorization_pow_prod T 1 r hpT
    simp only [pow_one] at hfT
    rw [hD, Nat.factorization_mul (mul_ne_zero (mul_ne_zero hnT hn₃) hn₄) hnU,
      Nat.factorization_mul (mul_ne_zero hnT hn₃) hn₄, Nat.factorization_mul hnT hn₃]
    simp only [Finsupp.add_apply, hfT, factorization_pow_prod S₃ 2 r hp₃,
      factorization_pow_prod S₄ 3 r hp₄, Nat.factorization_prod_apply hsub]
  have hfacT (r : ℕ) (hr : r ∈ T) : (singleD S₂ S₃ S₄ U).factorization r =
      1 + ∑ p ∈ U, (p - 1).factorization r := by
    simp [hfac r, hr, Finset.disjoint_left.mp hT₃ hr, Finset.disjoint_left.mp hT₄ hr]
  have hfac₃ (r : ℕ) (hr : r ∈ S₃) : (singleD S₂ S₃ S₄ U).factorization r =
      2 + ∑ p ∈ U, (p - 1).factorization r := by
    simp [hfac r, hr, Finset.disjoint_left.mp hT₃.symm hr, Finset.disjoint_left.mp h₃₄ hr]
  have hfac₄ (r : ℕ) (hr : r ∈ S₄) : (singleD S₂ S₃ S₄ U).factorization r =
      3 + ∑ p ∈ U, (p - 1).factorization r := by
    simp [hfac r, hr, Finset.disjoint_left.mp hT₄.symm hr, Finset.disjoint_left.mp h₃₄.symm hr]
  have hfzero (r : ℕ) (hr : r ∉ S) : (singleD S₂ S₃ S₄ U).factorization r = 0 := by
    have hsum : (∑ p ∈ U, (p - 1).factorization r) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact Finsupp.notMem_support_iff.mp (by
        rw [Nat.support_factorization]
        exact fun hm => hr (hprev p hp hm))
    rw [hmem] at hr
    push Not at hr
    simp [hfac r, hr.1, hr.2.1, hr.2.2, hsum]
  rw [Nat.mem_divisors, ← Nat.factorization_le_iff_dvd hd hnD, and_iff_left hnD,
    Finsupp.le_def]
  constructor
  · intro hle
    refine ⟨?_, fun r hr => hfacT r hr ▸ hle r, fun r hr => hfac₃ r hr ▸ hle r,
      fun r hr => hfac₄ r hr ▸ hle r⟩
    intro r hr
    by_contra hout
    have hpos := (Nat.mem_primeFactors.mp hr).1.factorization_pos_of_dvd hd
      (Nat.mem_primeFactors.mp hr).2.1
    have h := hle r
    rw [hfzero r hout] at h
    exact (not_lt_of_ge h) hpos
  · rintro ⟨hsupp, hcapT, hcap₃, hcap₄⟩ r
    by_cases hr : r ∈ S
    · rcases (hmem r).1 hr with hr | hr | hr
      · rw [hfacT r hr]
        exact hcapT r hr
      · rw [hfac₃ r hr]
        exact hcap₃ r hr
      · rw [hfac₄ r hr]
        exact hcap₄ r hr
    · have hz : d.factorization r = 0 := Finsupp.notMem_support_iff.mp (by
        rw [Nat.support_factorization]
        exact fun hm => hr (hsupp hm))
      rw [hz]
      exact Nat.zero_le _

theorem single_iff {S₂ S₃ S₄ : Finset ℕ}
    (hprime : ∀ p ∈ insert 2 (S₂ ∪ S₃ ∪ S₄), p.Prime)
    (h₂ : 2 ∉ S₂) (h₃ : 2 ∉ S₃) (h₄ : 2 ∉ S₄)
    (h₂₃ : Disjoint S₂ S₃) (h₂₄ : Disjoint S₂ S₄) (h₃₄ : Disjoint S₃ S₄) :
    let S := insert 2 (S₂ ∪ S₃ ∪ S₄)
    (∀ (U : Finset ℕ) (P : ℕ), U ⊆ S₂ → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ insert 2 S₂ \ U, (P - 1).factorization r ≤ 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S₃, (P - 1).factorization r ≤ 2 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S₄, (P - 1).factorization r ≤ 3 + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S) ↔
    (∀ U ∈ S₂.powerset, (∀ p ∈ U, (p - 1).primeFactors ⊆ S) →
      ∀ d ∈ (singleD S₂ S₃ S₄ U).divisors, (d + 1).Prime →
      (∀ r ∈ U, d.factorization r = 1 + ∑ p ∈ U, (p - 1).factorization r) →
      d + 1 ∈ S) := by
  let S := insert 2 (S₂ ∪ S₃ ∪ S₄)
  have hsupport {n : ℕ} (hn : n ≠ 0) :
      n.primeFactors ⊆ S ↔ ∀ r : ℕ, r.Prime → r ∣ n → r ∈ S := by
    simp only [Finset.subset_iff, Nat.mem_primeFactors_of_ne_zero hn, and_imp]
  have hsub {U : Finset ℕ} (hU : U ⊆ S₂) (p : ℕ) (hp : p ∈ U) : p - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (hprime p (by simp [hU hp])).one_lt
  dsimp only
  constructor
  · intro h U hU hprev d hd hP heq
    have hU' := Finset.mem_powerset.mp hU
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2
      (Nat.mem_divisors.mp hd).1
    obtain ⟨hs, hcap₂, hcap₃, hcap₄⟩ :=
      (single_mem_divisors_iff hprime h₂ h₃ h₄ h₂₃ h₂₄ h₃₄ hU' hprev hd0).mp hd
    apply h U (d + 1) hU' hP (fun p hp => (hsupport (hsub hU' p hp)).mp (hprev p hp))
    · simpa only [Nat.add_sub_cancel] using (hsupport hd0).mp hs
    · simpa only [Nat.add_sub_cancel] using heq
    · simpa only [Nat.add_sub_cancel] using
        (fun r hr => hcap₂ r (Finset.mem_sdiff.mp hr).1 : ∀ r ∈ insert 2 S₂ \ U,
          d.factorization r ≤ 1 + ∑ p ∈ U, (p - 1).factorization r)
    · simpa only [Nat.add_sub_cancel] using hcap₃
    · simpa only [Nat.add_sub_cancel] using hcap₄
  · intro h U P hU hP hprev hs heq hcap₂ hcap₃ hcap₄
    have hprev' (p : ℕ) (hp : p ∈ U) := (hsupport (hsub hU p hp)).mpr (hprev p hp)
    have hd0 := Nat.sub_ne_zero_of_lt hP.one_lt
    have hd : (P - 1) ∈ (singleD S₂ S₃ S₄ U).divisors := by
      apply (single_mem_divisors_iff hprime h₂ h₃ h₄ h₂₃ h₂₄ h₃₄ hU hprev' hd0).mpr
      refine ⟨(hsupport hd0).mpr hs, ?_, hcap₃, hcap₄⟩
      intro r hr
      by_cases hrU : r ∈ U
      · exact (heq r hrU).le
      · exact hcap₂ r (Finset.mem_sdiff.mpr ⟨hr, hrU⟩)
    have hP' : (P - 1 + 1).Prime := by simpa only [Nat.sub_add_cancel hP.one_lt.le] using hP
    simpa only [Nat.sub_add_cancel hP.one_lt.le] using
      h U (Finset.mem_powerset.mpr hU) hprev' (P - 1) hd hP' heq

end CarGame

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H2_R1.H1 := by
  intro A B C S hp ha hb hc hab hac hbc
  exact CarGame.single_iff hp ha hb hc hab hac hbc
