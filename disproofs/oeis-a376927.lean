import OMAStatements.S_oeis_a376927
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a376927

private lemma totient_eq_four_le (m : ℕ) (hm : Nat.totient m = 4) : m ≤ 12 := by
  by_contra hgt
  push_neg at hgt
  -- Any prime p dividing m satisfies p - 1 ∣ 4, so p ∈ {2, 3, 5}.
  have hp_dvd : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp hpm
    have hphi_dvd : p - 1 ∣ Nat.totient m := by
      have h1 : Nat.totient p ∣ Nat.totient m := Nat.totient_dvd_of_dvd hpm
      rwa [Nat.totient_prime hp] at h1
    rw [hm] at hphi_dvd
    have hle : p - 1 ≤ 4 := Nat.le_of_dvd (by omega) hphi_dvd
    have hp2 : 2 ≤ p := hp.two_le
    have hp5 : p ≤ 5 := by omega
    interval_cases p
    · left; rfl
    · right; left; rfl
    · exact absurd hp (by decide)
    · right; right; rfl
  -- Check bounded powers of 2, 3, 5 dividing m:
  have h16 : ¬ 16 ∣ m := by
    intro hd
    have h1 := Nat.totient_dvd_of_dvd hd
    rw [hm] at h1
    have h16t : Nat.totient 16 = 8 := by decide
    rw [h16t] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h9 : ¬ 9 ∣ m := by
    intro hd
    have h1 := Nat.totient_dvd_of_dvd hd
    rw [hm] at h1
    have h9t : Nat.totient 9 = 6 := by decide
    rw [h9t] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h25 : ¬ 25 ∣ m := by
    intro hd
    have h1 := Nat.totient_dvd_of_dvd hd
    rw [hm] at h1
    have h25t : Nat.totient 25 = 20 := by decide
    rw [h25t] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h15 : ¬ 15 ∣ m := by
    intro hd
    have h1 := Nat.totient_dvd_of_dvd hd
    rw [hm] at h1
    have h15t : Nat.totient 15 = 8 := by decide
    rw [h15t] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h20 : ¬ 20 ∣ m := by
    intro hd
    have h1 := Nat.totient_dvd_of_dvd hd
    rw [hm] at h1
    have h20t : Nat.totient 20 = 8 := by decide
    rw [h20t] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h24 : ¬ 24 ∣ m := by
    intro hd
    have h1 := Nat.totient_dvd_of_dvd hd
    rw [hm] at h1
    have h24t : Nat.totient 24 = 8 := by decide
    rw [h24t] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- Express m = 2^a * 3^b * 5^c
  have hm_ne : m ≠ 0 := by omega
  have hsupp : m.factorization.support ⊆ {2, 3, 5} := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp (Nat.support_factorization m ▸ hp)
    rcases hp_dvd p hp'.1 hp'.2.1 with rfl | rfl | rfl <;> simp
  have hprod : m = 2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) * 5 ^ (m.factorization 5) := by
    have hfac := Nat.factorization_prod_pow_eq_self hm_ne
    rw [Finsupp.prod, Finset.prod_subset hsupp] at hfac
    · simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        OfNat.ofNat_ne_zero, or_self, not_false_eq_true, Nat.reduceEqDiff] at hfac
      linarith [hfac]
    · intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx]
  set a := m.factorization 2
  set b := m.factorization 3
  set c := m.factorization 5
  have ha : a ≤ 3 := by
    by_contra ha4
    have : 16 ∣ m := by
      rw [hprod]
      have h24' : 2 ^ 4 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h24' _) _
    exact h16 this
  have hb : b ≤ 1 := by
    by_contra hb2
    have : 9 ∣ m := by
      rw [hprod]
      have h32 : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h32 _) _
    exact h9 this
  have hc : c ≤ 1 := by
    by_contra hc2
    have : 25 ∣ m := by
      rw [hprod]
      have h52 : 5 ^ 2 ∣ 5 ^ c := Nat.pow_dvd_pow 5 (by omega)
      exact dvd_mul_of_dvd_right h52 _
    exact h25 this
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

private lemma S_four_eq : S 4 = ({5, 8, 10, 12} : Finset ℕ) := by
  ext m
  simp only [S, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hm
    have hle := totient_eq_four_le m hm
    interval_cases m
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · left; rfl
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · right; left; rfl
    · exact absurd hm (by decide)
    · right; right; left; rfl
    · exact absurd hm (by decide)
    · right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl) <;> decide

end OMA.S_oeis_a376927

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376927.main) := by
  intro h
  have h4 := h 4 (by omega)
  have hS := OMA.S_oeis_a376927.S_four_eq
  have hcard : (OMA.S_oeis_a376927.S 4).ncard = 4 := by
    rw [hS, Set.ncard_coe_finset]
    decide
  have hrhs : Even (OMA.S_oeis_a376927.S 4).ncard ∧
      ∀ m ∈ OMA.S_oeis_a376927.S 4, Odd m →
        (OMA.S_oeis_a376927.S 4 ∩ {k | k < m}).ncard < (OMA.S_oeis_a376927.S 4).ncard / 2 := by
    refine ⟨?_, ?_⟩
    · rw [hcard]; exact ⟨2, rfl⟩
    · intro m hm hodd
      rw [hcard]
      rw [hS] at hm ⊢
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · have hempty : (({5, 8, 10, 12} : Finset ℕ) : Set ℕ) ∩ {k | k < 5} = ∅ := by
          ext k; simp; omega
        rw [hempty, Set.ncard_empty]
        norm_num
      · exact absurd hodd (by decide)
      · exact absurd hodd (by decide)
      · exact absurd hodd (by decide)
  have hP4 : OMA.S_oeis_a376927.P 4 := h4.mpr hrhs
  rcases hP4 with ⟨A, hAS, h2A, _, hU⟩
  have h12 : (12 : ℕ) ∈ OMA.S_oeis_a376927.S 4 := by rw [hS]; simp
  rw [hU] at h12
  rcases h12 with h12A | ⟨x, hxA, hx12⟩
  · have h24 : (24 : ℕ) ∈ OMA.S_oeis_a376927.S 4 := h2A 12 h12A
    rw [hS] at h24
    simp at h24
  · dsimp only at hx12
    have hx6 : x = 6 := by omega
    subst hx6
    have h6S : (6 : ℕ) ∈ OMA.S_oeis_a376927.S 4 := hAS hxA
    rw [hS] at h6S
    simp at h6S
