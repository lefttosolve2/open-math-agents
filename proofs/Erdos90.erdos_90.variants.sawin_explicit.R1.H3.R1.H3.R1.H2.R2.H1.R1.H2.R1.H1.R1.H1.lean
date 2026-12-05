import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1
-- Credit: @edwardlee23

/-!
The primes of K over P are the factors of P O_K, and there are at most [K : F] = 2 of them
(Ideal.card_primesOverFinset_le_finrank), so at most two have relative norm P.
-/

namespace OMA.HeckeSplitBound
open NumberField

theorem bound (K : Type) [Field K] [NumberField K] [IsCMField K]
    (P : Ideal (𝓞 (maximalRealSubfield K))) (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧
      Ideal.relNorm (𝓞 (maximalRealSubfield K)) Q = P} ≤ 2 := by
  haveI : P.IsMaximal := hP.isMaximal h0
  haveI : NoZeroSMulDivisors (𝓞 (maximalRealSubfield K)) (𝓞 K) :=
    ⟨fun {c x} h => by
      rw [Algebra.smul_def] at h
      rcases mul_eq_zero.mp h with h | h
      · left
        exact (FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield K)) (𝓞 K)) (by rw [h, map_zero])
      · right
        exact h⟩
  have hc := Ideal.card_primesOverFinset_le_finrank (𝓞 K) (maximalRealSubfield K) K h0
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at hc
  have hfin := (IsDedekindDomain.primesOverFinset P (𝓞 K)).finite_toSet
  rw [IsDedekindDomain.coe_primesOverFinset h0] at hfin
  calc Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 (maximalRealSubfield K)) Q = P}
      ≤ Nat.card (P.primesOver (𝓞 K)) := by
        haveI := hfin.to_subtype
        exact Nat.card_le_card_of_injective (fun Q => ⟨Q.1, Q.2.1⟩) (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    _ = (IsDedekindDomain.primesOverFinset P (𝓞 K)).card := by
        rw [← IsDedekindDomain.coe_primesOverFinset h0, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ ≤ 2 := hc

end OMA.HeckeSplitBound

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 :=
  fun K _ _ _ P hP h0 => OMA.HeckeSplitBound.bound K P hP h0
