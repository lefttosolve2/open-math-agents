import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun r => let p := ordCompl[2] (1 + r)
        p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => (¬ p ∣ 2 ^ a + 1 ∧ ∃ r ∈ S, ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ≠ p ∧
          (t ∣ c ∨ t ∈ S) ∧ p * t ∣ 1 + r) ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1.H2 := by
  classical
  intro hu hb c hc hpow
  obtain ⟨A, hA⟩ := hu c hc hpow
  obtain ⟨B, hB⟩ := hb c hc hpow
  refine ⟨A + B, ?_⟩
  intro a S b u ha hcard hsub hS heq
  let U := S.filter (fun r => let p := ordCompl[2] (1 + r)
        p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))
  let V := S.filter (fun p => (¬ p ∣ 2 ^ a + 1 ∧ ∃ r ∈ S, ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ≠ p ∧
          (t ∣ c ∨ t ∈ S) ∧ p * t ∣ 1 + r) ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))
  apply le_trans _ (Nat.add_le_add (show U.card ≤ A from hA a S ha hcard hsub hS heq)
    (show V.card ≤ B from hB a S ha hcard hsub hS heq))
  apply le_trans _ (Finset.card_union_le (U.image (fun r => ordCompl[2] (1 + r))) V |>.trans
    (Nat.add_le_add_right Finset.card_image_le _))
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpS, ⟨hseed, r, hrS, hpr⟩, hP⟩ := Finset.mem_filter.mp hp
  by_cases hunary : ordCompl[2] (1 + r) = p
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hunary⟩
    dsimp only
    rw [hunary]
    exact ⟨hpS, hseed, hP⟩
  apply Finset.mem_union_right
  refine Finset.mem_filter.mpr ⟨hpS, ⟨hseed, r, hrS, ?_⟩, hP⟩
  have hqP := (hS p hpS).1
  have hqgt3 := (Finset.mem_Icc.mp (hsub hpS)).1
  have hqnc : ¬ p ∣ c := fun h => (hS p hpS).2 (dvd_mul_of_dvd_right h _)
  have hprod_dvd := prod_ordCompl_dvd (by omega : 0 < a) hc S heq
  have hq_ordp : p ∣ ordCompl[2] (1 + r) := by
    have h1 : p ∣ 2 ^ (1 + r).factorization 2 * ordCompl[2] (1 + r) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hpr
    have hcop : Nat.Coprime p (2 ^ (1 + r).factorization 2) :=
      (hqP.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_two.dvd_iff_eq hqP.ne_one).mp h; omega).pow_right _
    exact hcop.dvd_of_dvd_mul_left h1
  set m := ordCompl[2] (1 + r) / p
  have hm_mul : p * m = ordCompl[2] (1 + r) := Nat.mul_div_cancel' hq_ordp
  have hm_ne1 : m ≠ 1 := fun h1 => hunary (by rw [← hm_mul, h1, mul_one])
  obtain ⟨t, hrP, hrm⟩ := Nat.exists_prime_and_dvd hm_ne1
  have hr_ordp : t ∣ ordCompl[2] (1 + r) := hrm.trans ⟨p, by rw [mul_comm, hm_mul]⟩
  have hr2 : t ≠ 2 := fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + r ≠ 0) (h ▸ hr_ordp)
  have hrq : t ≠ p := by
    intro h; subst h
    have hq2_ord : t * t ∣ ordCompl[2] (1 + r) := by
      rw [← hm_mul]
      exact Nat.mul_dvd_mul_left t hrm
    have hdem : ordCompl[2] (1 + r) ∣ c * ∏ s ∈ S, s :=
      (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x)) hrS).trans hprod_dvd
    exact hqnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hrP (hq2_ord.trans hdem))
  have hqr_dvd : p * t ∣ 1 + r := by
    have h1 : p * t ∣ ordCompl[2] (1 + r) := by
      rw [← hm_mul]
      exact Nat.mul_dvd_mul_left p hrm
    exact h1.trans (Nat.ordCompl_dvd (1 + r) 2)
  have hr_loc : t ∣ c ∨ t ∈ S := by
    by_cases hrc : t ∣ c
    · exact Or.inl hrc
    · right
      have hdem : ordCompl[2] (1 + r) ∣ c * ∏ s ∈ S, s :=
        (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x)) hrS).trans hprod_dvd
      exact mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hrP hrc (hr_ordp.trans hdem)
  exact ⟨t, hrP, hr2, hrq, hr_loc, hqr_dvd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R1
