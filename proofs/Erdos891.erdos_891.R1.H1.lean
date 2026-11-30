import OMAReductions.R_Erdos891_erdos_891_R1

-- Credit: @Oceanswave
/-! Primorial equivalence `∏ i ∈ range k, nth Prime i = ∏ p ≤ P, p` and `ω m = m.primeFactors.card`
bridge (`Erdos891.erdos_891.R1.H1`). -/

open Nat Filter Finset
open scoped ArithmeticFunction.omega

theorem OMA.solution : OMA.R_Erdos891_erdos_891_R1.H1 := by
  intro h2 k hk
  let P := Nat.nth Nat.Prime (k - 1)
  have hP_prime : P.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hset_eq : (Finset.Icc 1 P).filter Nat.Prime = (Finset.range k).image (Nat.nth Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpP⟩, hp⟩
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
      have hcnt_P : Nat.count Nat.Prime P = k - 1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k - 1)
      have hle : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime P := Nat.count_monotone Nat.Prime hpP
      omega
    · rintro ⟨i, hik, rfl⟩
      have hi_prime : (Nat.nth Nat.Prime i).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      exact ⟨⟨hi_prime.one_le, hmono.monotone (by omega : i ≤ k - 1)⟩, hi_prime⟩
  have hcard : ((Finset.Icc 1 P).filter Nat.Prime).card = k := by
    rw [hset_eq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
  have hprod : (∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, p) = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := by
    rw [hset_eq, Finset.prod_image (fun a _ b _ h => hmono.injective h)]
  obtain ⟨N, hN⟩ := h2 k P hk hP_prime hcard
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, hj_lt, hj_pf⟩ := hN n hn
  rw [hprod] at hj_lt
  refine ⟨n + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right n j, Nat.add_lt_add_left hj_lt n⟩, ?_⟩
  have homega : ArithmeticFunction.cardDistinctFactors (n + j) = (n + j).primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    rfl
  change k < ArithmeticFunction.cardDistinctFactors (n + j)
  rwa [homega]
