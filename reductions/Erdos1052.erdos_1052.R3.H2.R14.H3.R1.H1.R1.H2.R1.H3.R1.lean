import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1_H3_R1

/-- Reducing prime exponents modulo three gives bounded cube-free coefficients. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    (∀ q ∈ n.primeFactors, q ≤ B) →
    ∃ a u : ℕ, 0 < a ∧ a ≤ C ∧ n = a * u ^ 3

/-- Fixed positive coefficients give finitely many solutions of the diagonal cubic.
For a reducible cubic this follows by factoring a difference of cubes. -/
def H2 : Prop :=
  ∀ a b : ℕ, ∃ K : ℕ, ∀ u v : ℕ, 0 < a → 0 < b →
    a * u ^ 3 + 2 = b * v ^ 3 → u ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1.H3 := by
  intro decompose cubic B
  classical
  obtain ⟨C, hC⟩ := decompose B
  choose K hK using cubic
  let S := Finset.range (C + 1)
  let L := S.sup fun a => S.sup (K a)
  refine ⟨C * L ^ 3 + 1, ?_⟩
  intro x hx hl hr
  obtain ⟨a, u, ha, hac, hu⟩ := hC (x - 1) (by omega) hl
  obtain ⟨b, v, hb, hbc, hv⟩ := hC (x + 1) (by omega) hr
  have hab := hK a b u v ha hb (by omega)
  have hbS : b ∈ S := Finset.mem_range.mpr (by omega)
  have haS : a ∈ S := Finset.mem_range.mpr (by omega)
  have huL : u ≤ L := hab.trans ((Finset.le_sup (f := K a) hbS).trans
    (Finset.le_sup (f := fun i => S.sup (K i)) haS))
  have hprod := Nat.mul_le_mul hac (Nat.pow_le_pow_left huL 3)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H2_R1_H3_R1
