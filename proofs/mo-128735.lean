import OMAStatements.S_mo_128735

universe u

namespace MO128735Proof

open OMA.S_mo_128735

section Identities

variable {k : Type u} [CommRing k]

lemma comm_x_eq (a b c : k) : g k a b c * x k - x k * g k a b c =
    (-(b ^ 3)) • (x k * x k * r1 k a b c) +
    (b ^ 3) • (x k * r1 k a b c * x k) +
    (-(a * c ^ 2)) • (y k * z k * r1 k a b c) +
    (a * c ^ 2) • (r1 k a b c * y k * z k) +
    (-(c ^ 3)) • (x k * y k * r2 k a b c) +
    (b ^ 3) • (x k * r2 k a b c * y k) +
    (-(a ^ 2 * b)) • (y k * x k * r2 k a b c) +
    (c ^ 3) • (y k * r2 k a b c * x k) +
    (-(a * b * c)) • (z k * r2 k a b c * z k) +
    (b ^ 2 * c) • (r2 k a b c * z k * z k) +
    (-(b ^ 3)) • (x k * z k * r3 k a b c) +
    (a ^ 2 * b) • (r3 k a b c * x k * z k) +
    (-(b ^ 2 * c)) • (y k * y k * r3 k a b c) +
    (a * b * c) • (y k * r3 k a b c * y k) := by
  simp only [g, r1, r2, r3,
    add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

lemma comm_y_eq (a b c : k) : g k a b c * y k - y k * g k a b c =
    (a * b ^ 2) • (x k * y k * r1 k a b c) +
    (-(c ^ 3)) • (x k * r1 k a b c * y k) +
    (c ^ 3) • (y k * x k * r1 k a b c) +
    (-(a ^ 3)) • (y k * r1 k a b c * x k) +
    (a * b * c) • (z k * r1 k a b c * z k) +
    (-(a ^ 2 * c)) • (r1 k a b c * z k * z k) +
    (b * c ^ 2) • (x k * z k * r2 k a b c) +
    (-(b * c ^ 2)) • (r2 k a b c * x k * z k) +
    (a ^ 3) • (y k * y k * r2 k a b c) +
    (-(a ^ 3)) • (y k * r2 k a b c * y k) +
    (a ^ 2 * c) • (x k * x k * r3 k a b c) +
    (-(a * b * c)) • (x k * r3 k a b c * x k) +
    (a ^ 3) • (y k * z k * r3 k a b c) +
    (-(a * b ^ 2)) • (r3 k a b c * y k * z k) := by
  simp only [g, r1, r2, r3,
    add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

lemma comm_z_eq (a b c : k) : g k a b c * z k - z k * g k a b c =
    (b ^ 3) • (x k * r1 k a b c * z k) +
    (a ^ 3 - c ^ 3) • (r1 k a b c * x k * z k) +
    (a ^ 2 * c) • (y k * y k * r1 k a b c) +
    (-(a * b * c)) • (y k * r1 k a b c * y k) +
    (b ^ 2 * c) • (r1 k a b c * y k * y k) +
    (c ^ 3) • (z k * x k * r1 k a b c) +
    (-(b ^ 2 * c)) • (x k * x k * r2 k a b c) +
    (a * b * c) • (x k * r2 k a b c * x k) +
    (-(a ^ 2 * c)) • (r2 k a b c * x k * x k) +
    (c ^ 3 - a ^ 3) • (y k * r2 k a b c * z k) +
    (-(b ^ 3)) • (r2 k a b c * y k * z k) +
    (-(c ^ 3)) • (z k * r2 k a b c * y k) +
    (-(a * c ^ 2)) • (x k * y k * r3 k a b c) +
    (a * c ^ 2) • (r3 k a b c * x k * y k) := by
  simp only [g, r1, r2, r3,
    add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

end Identities

lemma main_proof : type_of% @OMA.S_mo_128735.main := by
  intro k _ a b c
  let π : FreeAlgebra k (Fin 3) →ₐ[k] SklyaninAlgebra k a b c :=
    RingQuot.mkAlgHom k (Rel k a b c)
  have hr1 : π (r1 k a b c) = 0 := by
    simpa [π] using RingQuot.mkAlgHom_rel k (Rel.rel1 (k := k) (a := a) (b := b) (c := c))
  have hr2 : π (r2 k a b c) = 0 := by
    simpa [π] using RingQuot.mkAlgHom_rel k (Rel.rel2 (k := k) (a := a) (b := b) (c := c))
  have hr3 : π (r3 k a b c) = 0 := by
    simpa [π] using RingQuot.mkAlgHom_rel k (Rel.rel3 (k := k) (a := a) (b := b) (c := c))
  have hcx : π (g k a b c) * π (x k) = π (x k) * π (g k a b c) := by
    have h := congrArg π (comm_x_eq a b c)
    simp only [map_sub, map_add, map_smul, map_mul, hr1, hr2, hr3, mul_zero, zero_mul, smul_zero,
      add_zero] at h
    exact sub_eq_zero.mp h
  have hcy : π (g k a b c) * π (y k) = π (y k) * π (g k a b c) := by
    have h := congrArg π (comm_y_eq a b c)
    simp only [map_sub, map_add, map_smul, map_mul, hr1, hr2, hr3, mul_zero, zero_mul, smul_zero,
      add_zero] at h
    exact sub_eq_zero.mp h
  have hcz : π (g k a b c) * π (z k) = π (z k) * π (g k a b c) := by
    have h := congrArg π (comm_z_eq a b c)
    simp only [map_sub, map_add, map_smul, map_mul, hr1, hr2, hr3, mul_zero, zero_mul, smul_zero,
      add_zero] at h
    exact sub_eq_zero.mp h
  rw [Subalgebra.mem_center_iff]
  intro s
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) s
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.commutes]
  | grade1 i =>
    fin_cases i
    · exact hcx.symm
    · exact hcy.symm
    · exact hcz.symm
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, add_mul, mul_add, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [map_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]

end MO128735Proof

theorem OMA.solution : type_of% @OMA.S_mo_128735.main :=
  MO128735Proof.main_proof
