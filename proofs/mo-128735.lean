import OMAStatements.S_mo_128735

open OMA.S_mo_128735

namespace OMA.X_mo_128735

private theorem comm_x (k : Type*) [CommRing k] (a b c : k) :
    g k a b c * x k - x k * g k a b c =
      (c^3) • (y k * r2 k a b c * x k + x k * x k * r1 k a b c - (r1 k a b c * x k * x k + x k * y k * r2 k a b c))
      + (b * c^2) • (z k * y k * r1 k a b c - (r1 k a b c * z k * y k))
      + (b^2 * c) • (r2 k a b c * z k * z k - (y k * y k * r3 k a b c))
      + (b^3) • (x k * y k * r2 k a b c - (x k * r3 k a b c * z k))
      + (a * b * c) • (y k * r3 k a b c * y k - (z k * r2 k a b c * z k))
      + (a^2 * b) • (r3 k a b c * x k * z k - (y k * x k * r2 k a b c)) := by
  simp only [g,r1,r2,r3,add_mul,mul_add,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
    smul_add,smul_sub,smul_smul,mul_assoc]
  module

private theorem comm_y (k : Type*) [CommRing k] (a b c : k) :
    g k a b c * y k - y k * g k a b c =
      (c^3) • (y k * x k * r1 k a b c - (x k * r1 k a b c * y k))
      + (b * c^2) • (x k * z k * r2 k a b c - (r2 k a b c * x k * z k))
      + (b^2 * c) • (r3 k a b c * x k * x k - (z k * z k * r1 k a b c))
      + (b^3) • (r3 k a b c * z k * y k - (y k * x k * r1 k a b c))
      + (a * b * c) • (z k * r1 k a b c * z k - (x k * r3 k a b c * x k))
      + (a^2 * c) • (x k * x k * r3 k a b c - (r1 k a b c * z k * z k))
      + (a^3) • (y k * r3 k a b c * z k - (y k * x k * r1 k a b c)) := by
  simp only [g,r1,r2,r3,add_mul,mul_add,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
    smul_add,smul_sub,smul_smul,mul_assoc]
  module

private theorem comm_z (k : Type*) [CommRing k] (a b c : k) :
    g k a b c * z k - z k * g k a b c =
      (c^3) • (r2 k a b c * y k * z k + z k * r1 k a b c * x k - (x k * r1 k a b c * z k + z k * y k * r2 k a b c))
      + (b * c^2) • (y k * x k * r3 k a b c - (r3 k a b c * y k * x k))
      + (b^2 * c) • (r1 k a b c * y k * y k - (x k * x k * r2 k a b c))
      + (b^3) • (x k * r1 k a b c * z k - (r2 k a b c * y k * z k))
      + (a * b * c) • (x k * r2 k a b c * x k - (y k * r1 k a b c * y k))
      + (a^2 * c) • (y k * y k * r1 k a b c - (r2 k a b c * x k * x k))
      + (a^3) • (r1 k a b c * x k * z k - (y k * r2 k a b c * z k)) := by
  simp only [g,r1,r2,r3,add_mul,mul_add,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
    smul_add,smul_sub,smul_smul,mul_assoc]
  module

end OMA.X_mo_128735

open OMA.X_mo_128735

theorem OMA.solution : type_of% @OMA.S_mo_128735.main := by
  intro k _ a b c
  let φ := RingQuot.mkAlgHom k (Rel k a b c)
  let G := φ (g k a b c)
  have h₁ : φ (r1 k a b c) = 0 := (RingQuot.mkAlgHom_rel k (Rel.rel1 : Rel k a b c _ 0)).trans (map_zero _)
  have h₂ : φ (r2 k a b c) = 0 := (RingQuot.mkAlgHom_rel k (Rel.rel2 : Rel k a b c _ 0)).trans (map_zero _)
  have h₃ : φ (r3 k a b c) = 0 := (RingQuot.mkAlgHom_rel k (Rel.rel3 : Rel k a b c _ 0)).trans (map_zero _)
  change G ∈ Subalgebra.center k (SklyaninAlgebra k a b c)
  apply Subalgebra.mem_center_iff.mpr
  intro u
  obtain ⟨v,rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) u
  change φ v * G = G * φ v
  induction v using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r G
  | grade1 i =>
    fin_cases i
    · symm
      apply sub_eq_zero.mp
      change φ (g k a b c) * φ (x k) - φ (x k) * φ (g k a b c) = 0
      rw [← map_mul,← map_mul,← map_sub,comm_x]
      simp [h₁,h₂,h₃]
    · symm
      apply sub_eq_zero.mp
      change φ (g k a b c) * φ (y k) - φ (y k) * φ (g k a b c) = 0
      rw [← map_mul,← map_mul,← map_sub,comm_y]
      simp [h₁,h₂,h₃]
    · symm
      apply sub_eq_zero.mp
      change φ (g k a b c) * φ (z k) - φ (z k) * φ (g k a b c) = 0
      rw [← map_mul,← map_mul,← map_sub,comm_z]
      simp [h₁,h₂,h₃]
  | mul u v hu hv =>
    rw [map_mul,mul_assoc,hv,← mul_assoc,hu,mul_assoc]
  | add u v hu hv =>
    rw [map_add,add_mul,mul_add,hu,hv]
