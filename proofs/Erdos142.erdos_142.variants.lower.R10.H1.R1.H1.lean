import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R10.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R10.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R10_H1_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H1
  intro N hN
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N + 1) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

end ODStep_Erdos142_erdos_142_variants_lower_R10_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H1 := ODStep_Erdos142_erdos_142_variants_lower_R10_H1_R1_H1.leaf
