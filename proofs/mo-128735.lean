import OMAStatements.S_mo_128735
import Mathlib

open OMA.S_mo_128735

universe u

-- The commutators of g with the generators are explicit combinations of the relations.
theorem OMA.cert_x (k : Type u) [CommRing k] (a b c : k) :
    g k a b c * x k - x k * g k a b c =
      (a ^ 2 * b) • (r3 k a b c * (x k * z k)) +
      (a * c ^ 2) • (r1 k a b c * (y k * z k)) +
      (b ^ 2 * c) • (r2 k a b c * (z k * z k)) +
      (b ^ 3) • (x k * (r1 k a b c * x k)) +
      (b ^ 3) • (x k * (r2 k a b c * y k)) +
      (c ^ 3) • (y k * (r2 k a b c * x k)) +
      (a * b * c) • (y k * (r3 k a b c * y k)) +
      (-(a * b * c)) • (z k * (r2 k a b c * z k)) +
      (-(b ^ 3)) • (x k * (x k * r1 k a b c)) +
      (-(c ^ 3)) • (x k * (y k * r2 k a b c)) +
      (-(b ^ 3)) • (x k * (z k * r3 k a b c)) +
      (-(a ^ 2 * b)) • (y k * (x k * r2 k a b c)) +
      (-(b ^ 2 * c)) • (y k * (y k * r3 k a b c)) +
      (-(a * c ^ 2)) • (y k * (z k * r1 k a b c)) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc,
    smul_smul, mul_assoc]
  module

theorem OMA.cert_y (k : Type u) [CommRing k] (a b c : k) :
    g k a b c * y k - y k * g k a b c =
      (-(c ^ 3)) • (r1 k a b c * (x k * y k)) +
      (-(b * c ^ 2)) • (r2 k a b c * (x k * z k)) +
      (-(c ^ 3)) • (r2 k a b c * (y k * y k)) +
      (-(a * b ^ 2)) • (r3 k a b c * (y k * z k)) +
      (-(c ^ 3)) • (r3 k a b c * (z k * y k)) +
      (-(a ^ 2 * c)) • (r1 k a b c * (z k * z k)) +
      (-(a * b * c)) • (x k * (r3 k a b c * x k)) +
      (-(a ^ 3) + c ^ 3) • (y k * (r1 k a b c * x k)) +
      (-(a ^ 3) + 2 * c ^ 3) • (y k * (r2 k a b c * y k)) +
      (c ^ 3) • (y k * (r3 k a b c * z k)) +
      (c ^ 3) • (z k * (r3 k a b c * y k)) +
      (a * b * c) • (z k * (r1 k a b c * z k)) +
      (a ^ 2 * c) • (x k * (x k * r3 k a b c)) +
      (a * b ^ 2) • (x k * (y k * r1 k a b c)) +
      (b * c ^ 2) • (x k * (z k * r2 k a b c)) +
      (-(c ^ 3) + a ^ 3) • (y k * (y k * r2 k a b c)) +
      (a ^ 3 - c ^ 3) • (y k * (z k * r3 k a b c)) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc,
    smul_smul, mul_assoc]
  module

theorem OMA.cert_z (k : Type u) [CommRing k] (a b c : k) :
    g k a b c * z k - z k * g k a b c =
      (a * c ^ 2) • (r3 k a b c * (x k * y k)) +
      (a ^ 3 - c ^ 3) • (r1 k a b c * (x k * z k)) +
      (b ^ 2 * c) • (r1 k a b c * (y k * y k)) +
      (a ^ 3 - b ^ 3) • (r2 k a b c * (y k * z k)) +
      (a ^ 2 * b) • (r2 k a b c * (z k * y k)) +
      (a * b * c) • (x k * (r2 k a b c * x k)) +
      (b ^ 3) • (x k * (r1 k a b c * z k)) +
      (-(a * b * c)) • (y k * (r1 k a b c * y k)) +
      (-(a ^ 3) + c ^ 3) • (y k * (r2 k a b c * z k)) +
      (c ^ 3) • (z k * (r1 k a b c * x k)) +
      (c ^ 3) • (z k * (r3 k a b c * z k)) +
      (-(b ^ 2 * c)) • (x k * (x k * r2 k a b c)) +
      (-(a * c ^ 2)) • (x k * (y k * r3 k a b c)) +
      (-(a ^ 2 * b)) • (x k * (z k * r1 k a b c)) +
      (-(a ^ 3)) • (z k * (x k * r1 k a b c)) +
      (-(c ^ 3)) • (z k * (y k * r2 k a b c)) +
      (-(c ^ 3)) • (z k * (z k * r3 k a b c)) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc,
    smul_smul, mul_assoc]
  module

theorem OMA.comm_gen (k : Type u) [CommRing k] (a b c : k) (t : FreeAlgebra k (Fin 3))
    (h : ∃ e : FreeAlgebra k (Fin 3), g k a b c * t - t * g k a b c = e ∧
      RingQuot.mkAlgHom k (Rel k a b c) e = 0) :
    RingQuot.mkAlgHom k (Rel k a b c) t * RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) =
      RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) * RingQuot.mkAlgHom k (Rel k a b c) t := by
  obtain ⟨e, he, he0⟩ := h
  have h1 := congrArg (RingQuot.mkAlgHom k (Rel k a b c)) he
  rw [he0, map_sub, map_mul, map_mul, sub_eq_zero] at h1
  exact h1.symm

theorem OMA.solution : type_of% @OMA.S_mo_128735.main := by
  intro k _ a b c
  have q1 : RingQuot.mkAlgHom k (Rel k a b c) (r1 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel1, map_zero]
  have q2 : RingQuot.mkAlgHom k (Rel k a b c) (r2 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel2, map_zero]
  have q3 : RingQuot.mkAlgHom k (Rel k a b c) (r3 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel3, map_zero]
  have hx := OMA.comm_gen k a b c (x k) ⟨_, OMA.cert_x k a b c, by
    simp only [map_add, map_smul, map_mul, q1, q2, q3, mul_zero, zero_mul, smul_zero, add_zero]⟩
  have hy := OMA.comm_gen k a b c (y k) ⟨_, OMA.cert_y k a b c, by
    simp only [map_add, map_smul, map_mul, q1, q2, q3, mul_zero, zero_mul, smul_zero, add_zero]⟩
  have hz := OMA.comm_gen k a b c (z k) ⟨_, OMA.cert_z k a b c, by
    simp only [map_add, map_smul, map_mul, q1, q2, q3, mul_zero, zero_mul, smul_zero, add_zero]⟩
  rw [Subalgebra.mem_center_iff]
  intro q
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) q
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r _
  | grade1 i =>
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  | mul p q hp hq =>
    rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
  | add p q hp hq =>
    rw [map_add, add_mul, mul_add, hp, hq]
