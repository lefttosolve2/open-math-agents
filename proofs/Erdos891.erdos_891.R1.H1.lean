import OMAReductions.R_Erdos891_erdos_891_R1
import Mathlib

namespace OMA.Aux_Erdos891_erdos_891_R1_H1

lemma inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma filt (k : ℕ) (hk : 1 ≤ k) :
    (Finset.Icc 1 (Nat.nth Nat.Prime (k - 1))).filter Nat.Prime =
      (Finset.range k).image (Nat.nth Nat.Prime) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ Nat.nth Nat.Prime (k - 1) := by
      rw [Nat.nth_count hp]; exact hle
    have h2 := (Nat.nth_le_nth inf).mp h1
    omega
  · rintro ⟨i, hi, rfl⟩
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite inf i
    exact ⟨⟨hp.one_le, (Nat.nth_le_nth inf).mpr (by omega)⟩, hp⟩

end OMA.Aux_Erdos891_erdos_891_R1_H1

open OMA.Aux_Erdos891_erdos_891_R1_H1 in
theorem OMA.solution : OMA.R_Erdos891_erdos_891_R1.H1 := by
  intro h k hk
  have hf := filt k (by omega)
  have hcard : ((Finset.Icc 1 (Nat.nth Nat.Prime (k - 1))).filter Nat.Prime).card = k := by
    rw [hf, Finset.card_image_of_injective _ (Nat.nth_injective inf), Finset.card_range]
  have hprod : ∏ p ∈ (Finset.Icc 1 (Nat.nth Nat.Prime (k - 1))).filter Nat.Prime, p =
      ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := by
    rw [hf, Finset.prod_image (fun a _ b _ hab => Nat.nth_injective inf hab)]
  obtain ⟨N, hN⟩ := h k _ hk (Nat.nth_mem_of_infinite inf (k - 1)) hcard
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, hj, hjk⟩ := hN n hn
  refine ⟨n + j, Finset.mem_Ico.mpr ⟨by omega, by rw [← hprod]; omega⟩, ?_⟩
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  exact hjk
