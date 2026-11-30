import OMAReductions.R_mo_195995_R1
import Mathlib

/-!
# The finite congruence construction of mo-195995.R1

Two Chinese remainder steps (the primes `q j` for omitted offsets, then the modulus `4`) give the
representative; an offset in `S` is odd and misses every `q j` by less than `q j`, an omitted offset
`j` is hit by `q j`; uniqueness holds modulo the pairwise coprime product.
-/

open Finset

namespace A5CRT

open Function

theorem modEq_prod {t : Finset ℕ} {q : ℕ → ℕ} (hq : Set.Pairwise (t : Set ℕ) (Nat.Coprime on q))
    {x y : ℕ} (h : ∀ j ∈ t, x ≡ y [MOD q j]) : x ≡ y [MOD ∏ j ∈ t, q j] := by
  induction t using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    have hcop : Nat.Coprime (q i) (∏ j ∈ t, q j) := Nat.coprime_prod_right_iff.2 fun j hj =>
      hq (Finset.mem_coe.2 (Finset.mem_insert_self i t))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) (by rintro rfl; exact hi hj)
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h i (by simp), ih ?_ ?_⟩
    · exact hq.mono (by intro z hz; simp [hz])
    · exact fun j hj => h j (by simp [hj])

end A5CRT

open Finset Function in
theorem OMA.solution : OMA.R_mo_195995_R1.H1 := by
  intro S B q hS hq hinj T M
  have hT : ∀ j ∈ T, j ≤ B ∧ j ∉ S := fun j hj => by
    simp only [T, mem_sdiff, mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hqT : ∀ j ∈ T, (q j).Prime ∧ 4 < q j ∧ B < q j := fun j hj => hq j (hT j hj).1
  have hpp : Set.Pairwise (T : Set ℕ) (Nat.Coprime on q) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hqT i hi).1 (hqT j hj).1).2 (fun h => hij (hinj h))
  have hne : ∀ j ∈ T, q j ≠ 0 := fun j hj => (hqT j hj).1.ne_zero
  set P := ∏ j ∈ T, q j with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have h4P : Nat.Coprime 4 P := Nat.coprime_prod_right_iff.2 fun j hj => by
    have h2 : Nat.Coprime 2 (q j) := (Nat.coprime_primes Nat.prime_two (hqT j hj).1).2
      (by have := (hqT j hj).2.1; omega)
    simpa using Nat.Coprime.pow_left 2 h2
  let b := Nat.chineseRemainderOfFinset (fun j => q j - j) q T hne hpp
  let c := Nat.chineseRemainder h4P 0 (b : ℕ)
  have hcM : (c : ℕ) < M := Nat.chineseRemainder_lt_mul h4P 0 b (by norm_num) hP0
  have hc4 : (c : ℕ) ≡ 0 [MOD 4] := c.2.1
  have hcb : (c : ℕ) ≡ b [MOD P] := c.2.2
  have hres : ∀ j ∈ T, (c : ℕ) ≡ q j - j [MOD q j] := fun j hj =>
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem q hj) hcb).trans (b.2 j hj)
  have h4c : 4 ∣ (c : ℕ) := Nat.modEq_zero_iff_dvd.1 hc4
  refine ⟨c, hcM, h4c, hres, ?_, ?_⟩
  · intro d hd
    constructor
    · intro hcop
      by_contra hdS
      have hdT : d ∈ T := by simp only [T, mem_sdiff, mem_range]; exact ⟨by omega, hdS⟩
      obtain ⟨hpr, -, hBq⟩ := hqT d hdT
      have h1 : (c : ℕ) + d ≡ q d - d + d [MOD q d] := (hres d hdT).add_right d
      have h2 : q d - d + d = q d := by omega
      rw [h2] at h1
      have hdvd : q d ∣ (c : ℕ) + d := (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))
      have hdvdM : q d ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hdT) 4
      have := Nat.dvd_gcd hdvd hdvdM
      rw [hcop.gcd_eq_one, Nat.dvd_one] at this
      exact hpr.one_lt.ne' this
    · intro hdS
      obtain ⟨-, hd4⟩ := hS d hdS
      apply Nat.Coprime.mul_right
      · have hm : (c : ℕ) + d ≡ d [MOD 4] := by
          unfold Nat.ModEq; have := h4c; omega
        rw [Nat.Coprime, hm.gcd_eq]
        exact hd4
      · refine Nat.coprime_prod_right_iff.2 fun j hj => ?_
        obtain ⟨hjB, hjS⟩ := hT j hj
        obtain ⟨hpr, -, hBq⟩ := hqT j hj
        refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpr).2 ?_)
        intro hdvd
        have h1 : (c : ℕ) + d ≡ q j - j + d [MOD q j] := (hres j hj).add_right d
        have h2 : q j ∣ q j - j + d := (Nat.modEq_zero_iff_dvd.1 (h1.symm.trans
          (Nat.modEq_zero_iff_dvd.2 hdvd)))
        have hjd : j ≠ d := by rintro rfl; exact hjS hdS
        rcases Nat.lt_or_gt_of_ne hjd with hlt | hlt
        · have h3 : q j - j + d = q j + (d - j) := by omega
          rw [h3] at h2
          have h4 := (Nat.dvd_add_right (dvd_refl (q j))).1 h2
          have := Nat.le_of_dvd (by omega) h4
          omega
        · have := Nat.le_of_dvd (by omega) h2
          omega
  · intro a' ha' h4a' hres'
    have hm4 : a' ≡ (c : ℕ) [MOD 4] :=
      (Nat.modEq_zero_iff_dvd.2 h4a').trans (Nat.modEq_zero_iff_dvd.2 h4c).symm
    have hmP : a' ≡ (c : ℕ) [MOD P] :=
      A5CRT.modEq_prod hpp fun j hj => (hres' j hj).trans (hres j hj).symm
    have hmM : a' ≡ (c : ℕ) [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul h4P).1 ⟨hm4, hmP⟩
    exact Nat.ModEq.eq_of_lt_of_lt hmM ha' hcM
