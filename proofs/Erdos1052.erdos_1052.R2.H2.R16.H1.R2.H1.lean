import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2
import Mathlib

-- Credit: @longvvy

namespace BoundedUnitarySupport

/-- Dickson's lemma applies because a fixed product of the ratios (1+x)/x
gives an antichain. Cross multiplication keeps the argument in ℕ. -/
private theorem finite_tuples (ι : Type) [Fintype ι] {A : ℕ} (hA : 0 < A) (B : ℕ) :
    {x : ι → ℕ | (∀ i, 0 < x i) ∧ A * (∏ i, (1 + x i)) = B * ∏ i, x i}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  rintro x ⟨hx, ex⟩ y ⟨_, ey⟩ hne hle
  obtain ⟨_, j, hj⟩ := Pi.lt_def.mp (lt_of_le_of_ne hle hne)
  have h : (∏ i, (1 + y i) * x i) < ∏ i, (1 + x i) * y i := by
    apply Finset.prod_lt_prod
    · exact fun i _ => Nat.mul_pos (by omega) (hx i)
    · intro i _
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y i)]
      exact Nat.add_le_add_right (hle i) _
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y j)]
      exact Nat.add_lt_add_right hj _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h
  have h' := Nat.mul_lt_mul_of_pos_left h hA
  rw [← mul_assoc, ey, ← mul_assoc A, ex, mul_right_comm] at h'
  exact (lt_irrefl _) h'

/-- For a positive binary exponent the factor at 2 splits off the odd core. -/
private theorem split_two {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) =
      (1 + 2^a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have h2 : ¬2 ∣ c := by obtain ⟨m, hm⟩ := hc; omega
  have hc0 : c ≠ 0 := by omega
  have h2a : (2:ℕ)^a ≠ 0 := by positivity
  have hnot : 2 ∉ c.primeFactors := fun h => h2 (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hnot, Nat.factorization_mul h2a hc0,
    Nat.prime_two.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : p ≠ 2 := by rintro rfl; exact hnot hp
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]

theorem bounded (c K : ℕ) (hc : Odd c) :
    {a : ℕ | let b := 2^a*c
             let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
             ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, p.Prime ∧ ¬p∣b) ∧
               u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite := by
  let A := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hA : 0 < A := Finset.prod_pos fun _ _ => by omega
  -- The coordinate none holds 2^a. The other coordinates enumerate S.
  let values (k : ℕ) : Set ℕ := (fun x : Option (Fin k) → ℕ => x none) ''
    {x | (∀ i, 0 < x i) ∧ A * (∏ i, (1 + x i)) = (2*c) * ∏ i, x i}
  have hv (k : ℕ) : (values k).Finite :=
    (finite_tuples (Option (Fin k)) hA (2*c)).image _
  have hf : (⋃ k ∈ Set.Iic K, values k).Finite :=
    (Set.finite_Iic K).biUnion fun k _ => hv k
  have hinj : Function.Injective (fun a : ℕ => (2:ℕ)^a) :=
    (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective
  apply ((hf.preimage hinj.injOn).insert 0).subset
  rintro a ⟨S, hk, hp, heq⟩
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  refine Set.mem_iUnion₂.mpr ⟨S.card, hk, ?_⟩
  let f := S.orderEmbOfFin rfl
  let v : Option (Fin S.card) → ℕ := fun o => o.elim (2^a) f
  refine ⟨v, ⟨?_, ?_⟩, rfl⟩
  · rintro (_ | i)
    · exact pow_pos (by decide : 0 < (2:ℕ)) a
    · exact (hp _ (S.orderEmbOfFin_mem rfl i)).1.pos
  · have prod (g : ℕ → ℕ) : (∏ i, g (f i)) = ∏ p ∈ S, g p := by
      rw [← Finset.prod_image f.injective.injOn, S.image_orderEmbOfFin_univ rfl]
    rw [Fintype.prod_option, Fintype.prod_option]
    change A * ((1 + 2^a) * ∏ i, (1 + f i)) = 2*c * (2^a * ∏ i, f i)
    rw [prod (fun p => 1+p), prod (fun p => p)]
    rw [split_two ha hc] at heq
    simpa only [A, mul_comm, mul_left_comm, mul_assoc] using heq

end BoundedUnitarySupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2.H1 :=
  BoundedUnitarySupport.bounded
