import OMAStatements.S_mo_128735
import Mathlib
open OMA.S_mo_128735

namespace Skl128735
theorem cert0 (k : Type*) [CommRing k] (a b c : k) :
    g k a b c * x k - x k * g k a b c =
      (a * c ^ 2) • ((r1 k a b c) * y k * z k)
      + (-(c ^ 3) + b ^ 3) • (x k * y k * (r2 k a b c))
      + (a ^ 2 * b) • ((r3 k a b c) * x k * z k)
      + (b ^ 2 * c) • ((r2 k a b c) * z k * z k)
      + (-(a ^ 2 * b)) • (y k * x k * (r2 k a b c))
      + (a * b * c) • (y k * (r3 k a b c) * y k)
      + (c ^ 3) • (y k * (r2 k a b c) * x k)
      + (-(b ^ 3)) • (x k * (r3 k a b c) * z k)
      + (-(b ^ 2 * c)) • (y k * y k * (r3 k a b c))
      + (-(a * b * c)) • (z k * (r2 k a b c) * z k)
      + (-(a * c ^ 2)) • (y k * z k * (r1 k a b c)) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, ← mul_assoc]
  module

theorem cert1 (k : Type*) [CommRing k] (a b c : k) :
    g k a b c * y k - y k * g k a b c =
      (-(a ^ 2 * c)) • ((r1 k a b c) * z k * z k)
      + (a * b ^ 2) • (x k * y k * (r1 k a b c))
      + (-(c ^ 3)) • (x k * (r1 k a b c) * y k)
      + (-(b * c ^ 2)) • ((r2 k a b c) * x k * z k)
      + (c ^ 3 - a ^ 3) • (y k * x k * (r1 k a b c))
      + (b * c ^ 2) • (x k * z k * (r2 k a b c))
      + (-(a * b * c)) • (x k * (r3 k a b c) * x k)
      + (a ^ 3) • (y k * (r3 k a b c) * z k)
      + (a * b * c) • (z k * (r1 k a b c) * z k)
      + (-(a * b ^ 2)) • ((r3 k a b c) * y k * z k)
      + (a ^ 2 * c) • (x k * x k * (r3 k a b c)) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, ← mul_assoc]
  module

theorem cert2 (k : Type*) [CommRing k] (a b c : k) :
    g k a b c * z k - z k * g k a b c =
      (-(c ^ 3) + a ^ 3) • ((r1 k a b c) * x k * z k)
      + (b ^ 2 * c) • ((r1 k a b c) * y k * y k)
      + (a * c ^ 2) • ((r3 k a b c) * x k * y k)
      + (a * b * c) • (x k * (r2 k a b c) * x k)
      + (b ^ 3) • (x k * (r1 k a b c) * z k)
      + (-(b ^ 3)) • ((r2 k a b c) * y k * z k)
      + (-(a ^ 2 * c)) • ((r2 k a b c) * x k * x k)
      + (-(a * b * c)) • (y k * (r1 k a b c) * y k)
      + (c ^ 3 - a ^ 3) • (y k * (r2 k a b c) * z k)
      + (a ^ 2 * c) • (y k * y k * (r1 k a b c))
      + (-(a * c ^ 2)) • (x k * y k * (r3 k a b c))
      + (-(b ^ 2 * c)) • (x k * x k * (r2 k a b c))
      + (c ^ 3) • (z k * x k * (r1 k a b c))
      + (-(c ^ 3)) • (z k * (r2 k a b c) * y k) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, ← mul_assoc]
  module

theorem zero_of_cert (k : Type*) [CommRing k] (a b c : k) (w : FreeAlgebra k (Fin 3)) (rhs : FreeAlgebra k (Fin 3))
    (hc : g k a b c * w - w * g k a b c = rhs)
    (hr : RingQuot.mkAlgHom k (Rel k a b c) rhs = 0) :
    RingQuot.mkAlgHom k (Rel k a b c) w * RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) =
      RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) * RingQuot.mkAlgHom k (Rel k a b c) w := by
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, hc, hr, neg_zero]

theorem gen_comm (k : Type*) [CommRing k] (a b c : k) (i : Fin 3) :
    RingQuot.mkAlgHom k (Rel k a b c) (FreeAlgebra.ι k i) * RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) =
      RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) * RingQuot.mkAlgHom k (Rel k a b c) (FreeAlgebra.ι k i) := by
  have h1 : RingQuot.mkAlgHom k (Rel k a b c) (r1 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel1, map_zero]
  have h2 : RingQuot.mkAlgHom k (Rel k a b c) (r2 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel2, map_zero]
  have h3 : RingQuot.mkAlgHom k (Rel k a b c) (r3 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel3, map_zero]
  have e0 := zero_of_cert k a b c _ _ (cert0 k a b c) (by simp [map_add, map_smul, map_mul, h1, h2, h3])
  have e1 := zero_of_cert k a b c _ _ (cert1 k a b c) (by simp [map_add, map_smul, map_mul, h1, h2, h3])
  have e2 := zero_of_cert k a b c _ _ (cert2 k a b c) (by simp [map_add, map_smul, map_mul, h1, h2, h3])
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

end Skl128735

theorem OMA.solution : type_of% @OMA.S_mo_128735.main := by
  intro k _ a b c
  rw [Subalgebra.mem_center_iff]
  intro q
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) q
  induction f using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 i => exact Skl128735.gen_comm k a b c i
  | mul f1 f2 h1 h2 => rw [map_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  | add f1 f2 h1 h2 => rw [map_add, add_mul, mul_add, h1, h2]
