import OMAStatements.S_oeis_a306746
import Mathlib

open OMA.S_oeis_a306746

private lemma no_card_two_of_lt {m p q : ℕ} (hpq : p < q)
    (hgs : IsGoldbugSet m {p, q}) : False := by
  rcases hgs with ⟨hP, hfac, hne, hlo, hhi⟩
  have hmax : ({p, q} : Finset ℕ).max' hne = q := by
    rw [Finset.max'_eq_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  rw [hmax] at hlo hhi
  have hp : p.Prime ∧ ¬ p ∣ 2 * m := hP p (by simp)
  have hq : q.Prime ∧ ¬ q ∣ 2 * m := hP q (by simp)
  have hp2 : p ≠ 2 := fun h => hp.2 (h ▸ dvd_mul_right 2 m)
  have hq2 : q ≠ 2 := fun h => hq.2 (h ▸ dvd_mul_right 2 m)
  have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq.1) (by decide)
  have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
  have hq5 : 5 ≤ q := by omega
  set a : ℕ := 2 * m - p
  have ha_pos : 0 < a := by omega
  have hprod_ne : (∏ x ∈ ({p, q} : Finset ℕ), (2 * m - x)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have ha_dvd_prod : a ∣ ∏ x ∈ ({p, q} : Finset ℕ), (2 * m - x) :=
    Finset.dvd_prod_of_mem (fun x => 2 * m - x) (by simp)
  have honly : ∀ r, r.Prime → r ∣ a → r = q := by
    intro r hr hrd
    have hrmem : r ∈ (∏ x ∈ ({p, q} : Finset ℕ), (2 * m - x)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrd ha_dvd_prod, hprod_ne⟩
    have hrP := hfac hrmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrP
    rcases hrP with rfl | rfl
    · exfalso
      have hsum : r ∣ a + r := dvd_add hrd (dvd_refl r)
      have hadd : a + r = 2 * m := by omega
      rw [hadd] at hsum
      exact hp.2 hsum
    · rfl
  have ha_supp : a.factorization.support ⊆ {q} := by
    intro r hr
    rw [Nat.support_factorization] at hr
    exact Finset.mem_singleton.mpr
      (honly r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
  have ha_pow : a = q ^ a.factorization q := by
    have hprod := Nat.prod_factorization_pow_eq_self ha_pos.ne'
    rw [Finsupp.prod_of_support_subset a.factorization ha_supp
      (fun x y => x ^ y) (fun _ _ => pow_zero _)] at hprod
    simpa using hprod.symm
  set b := a.factorization q
  rcases lt_or_ge b 2 with hb | hb
  · interval_cases b
    · simp at ha_pow; omega
    · simp at ha_pow; omega
  · have hq2le : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right hq.1.pos hb
    have h4q : 4 * q < q ^ 2 := by nlinarith
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a306746.main := by
  intro m ⟨⟨P, hgs, hcard⟩, _⟩
  rcases Finset.card_eq_two.mp hcard with ⟨p, q, hpq, rfl⟩
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact no_card_two_of_lt hlt hgs
  · rw [Finset.pair_comm] at hgs
    exact no_card_two_of_lt hgt hgs
