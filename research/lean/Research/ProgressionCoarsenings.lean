import Mathlib.Data.List.Prime
import Research.LongSophieGermainProgressions
import Research.LeastProgressionCutoffs

/-!
The largest first index obtainable by passing to a proper divisor of a fixed
modulus is attained after removing just one prime factor. The maximal proper
divisors below five specified Sophie Germain progressions are checked here.
-/

namespace A066818

/-- First available shift indices on coarser progressions obtained by replacing
the modulus with a proper divisor. -/
def properDivisorIndices (a D : ℕ) : Set ℕ :=
  {k | ∃ m : ℕ, 0 < m ∧ m ∣ D ∧ m < D ∧ FirstAvailableIndex a m k}

/-- A whole residue class is contained in another exactly when the latter
modulus divides the former and the residues agree there. -/
theorem class_subset_iff {a b D m : ℕ} :
    (∀ n : ℕ, n ≡ a [MOD D] → n ≡ b [MOD m]) ↔ m ∣ D ∧ a ≡ b [MOD m] := by
  constructor
  · intro h
    have center := h a Nat.ModEq.rfl
    have jump : a+D ≡ a [MOD D] := by simp [Nat.ModEq]
    have equal : a+D ≡ a+0 [MOD m] := (h (a+D) jump).trans center.symm
    exact ⟨Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a equal),center⟩
  · rintro ⟨hm,ha⟩ n hn
    exact (hn.of_dvd hm).trans ha

/-- It suffices to check the maximal proper divisors, one per prime in D. -/
theorem greatest_proper_divisor_of_data {a D m₀ K : ℕ}
    (hm : 0 < m₀) (dv : m₀ ∣ D) (sm : m₀ < D)
    (hK : 0 < K) (limit : K ≤ 153)
    (table : ∀ i : Fin K, (a+longPrefixOffsets.getD i.val 0).Coprime m₀ ↔ i.val+1 = K)
    (ps : List ℕ) (product : ps.prod = D) (prime : ∀ p ∈ ps, p.Prime)
    (cover : ∀ p ∈ ps, ∃ i : Fin K, (a+longPrefixOffsets.getD i.val 0).Coprime (D/p)) :
    IsGreatest (properDivisorIndices a D) K := by
  have actual (i : Fin K) : partialSum (i.val+1) = longPrefixOffsets.getD i.val 0 :=
    partialSum_longPrefix ⟨i.val,lt_of_lt_of_le i.isLt limit⟩
  have data (j : ℕ) (hj : 0 < j) (h : j ≤ K) : (a+partialSum j).Coprime m₀ ↔ j=K := by
    let i : Fin K := ⟨j-1,by omega⟩
    have hj' : i.val+1 = j := Nat.sub_add_cancel hj
    simpa only [← actual i,hj'] using table i
  constructor
  · refine ⟨m₀,hm,dv,sm,(firstAvailableIndex_iff hm).mpr ⟨hK,(data K hK le_rfl).mpr rfl,?_⟩⟩
    intro j hj hjK hcop
    exact hjK.ne ((data j hj hjK.le).mp hcop)
  · rintro k ⟨m,hm,hmD,less,first⟩
    obtain ⟨q,e⟩ := hmD
    have qne : q ≠ 1 := by rintro rfl; simp_all
    obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd qne
    have pD : p ∣ D := by rw [e]; exact hpq.trans (dvd_mul_left q m)
    have mD : m ∣ D/p := (Nat.dvd_div_iff_mul_dvd pD).mpr (by rw [e,mul_comm p m]; exact Nat.mul_dvd_mul_left m hpq)
    have psdiv : p ∣ ps.prod := product.symm ▸ pD
    have inList := mem_list_primes_of_dvd_prod hp.prime (fun x hx => (prime x hx).prime) psdiv
    obtain ⟨i,hfree⟩ := cover p inList
    by_contra! h
    have earlier := ((firstAvailableIndex_iff hm).mp first).2.2 (i.val+1) (by omega) (by omega)
    exact earlier (by rw [actual i]; exact hfree.coprime_dvd_right mD)

set_option maxRecDepth 32768 in
theorem greatest_coarsening_of_74 :
    IsGreatest (properDivisorIndices 103999322 1774489290) 38 :=
  greatest_proper_divisor_of_data (m₀ := 354897858)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) [2, 3, 5, 7, 31, 37, 53, 139] (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_coarsening_of_85 :
    IsGreatest (properDivisorIndices 2227676923043 2968385317170) 61 :=
  greatest_proper_divisor_of_data (m₀ := 95754365070)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) [2, 3, 5, 7, 13, 17, 31, 769, 2683] (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_coarsening_of_103 :
    IsGreatest (properDivisorIndices 320351322067 435719774490) 37 :=
  greatest_proper_divisor_of_data (m₀ := 22932619710)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) [2, 3, 5, 7, 11, 13, 17, 19, 29, 1549] (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_coarsening_of_123 :
    IsGreatest (properDivisorIndices 2451264420813 5651086751310) 51 :=
  greatest_proper_divisor_of_data (m₀ := 11797675890)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 479] (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_coarsening_of_153 :
    IsGreatest (properDivisorIndices 129582926692429 156745784665470) 91 :=
  greatest_proper_divisor_of_data (m₀ := 12057368051190)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) [2, 3, 5, 7, 11, 13, 23, 29, 31, 41, 47, 131] (by decide) (by decide +kernel) (by decide +kernel)

end A066818

#print axioms A066818.greatest_proper_divisor_of_data

#print axioms A066818.greatest_coarsening_of_74
#print axioms A066818.greatest_coarsening_of_85
#print axioms A066818.greatest_coarsening_of_103
#print axioms A066818.greatest_coarsening_of_123
#print axioms A066818.greatest_coarsening_of_153

#print axioms A066818.class_subset_iff
