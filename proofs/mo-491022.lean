import OMAStatements.S_mo_491022
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Tactic.NormNum

/-!
# A proper real set with countably many affine images

Alexander Pruss asks for a nonempty proper subset of the real line whose images
under all nondegenerate affine maps form a countable family. Pull the unit ball
of a separable algebraically closed ultrametric field back along a field embedding.

Source: https://mathoverflow.net/questions/491022
-/

open Set Cardinal Metric
open scoped Cardinal Topology
noncomputable section
namespace OMA.AffineOrbit
-- First take the rational algebraic elements, then close this countable field topologically.
private abbrev B := algebraicClosure ℚ ℂ_[2]
private abbrev B₀ : Subfield ℂ_[2] := (algebraicClosure ℚ ℂ_[2]).toSubfield
private abbrev K := B₀.topologicalClosure
private def inc : B →+* K := Subfield.inclusion B₀.le_topologicalClosure
private theorem inc_dense : DenseRange inc := 
  (denseRange_inclusion_iff (s := (B₀ : Set ℂ_[2])) subset_closure).2 subset_rfl

private theorem countableB : Countable B := by
  change ((algebraicClosure ℚ ℂ_[2] : IntermediateField ℚ ℂ_[2]) : Set ℂ_[2]).Countable
  exact (Algebraic.countable ℚ ℂ_[2]).mono (fun _ hx => mem_algebraicClosure_iff.mp hx)

private theorem norm_two : ‖(2 : K)‖ = 1/2 := by
  change ‖(2 : ℂ_[2])‖ = _
  have h := PadicComplex.norm_extends' 2 (2 : ℚ_[2])
  have h' := Padic.norm_p (p := 2)
  calc
    _ = ‖(2 : ℚ_[2])‖ := by simpa only [PadicComplex.coe_eq, map_ofNat] using h
    _ = _ := by simpa [one_div] using h'

-- This separable closed field has continuum cardinality and is abstractly isomorphic to ℂ.
private theorem fld_embed : Nonempty (ℝ →+* K) := by
  classical
  let : Countable B := countableB
  let : TopologicalSpace.SeparableSpace K :=
    ⟨⟨Set.range inc, Set.countable_range _, inc_dense⟩⟩
  let : CompleteSpace K := B₀.isClosed_topologicalClosure.completeSpace_coe
  let : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨(2:K)⁻¹, by rw [norm_inv, norm_two]; norm_num⟩ }
  let : IsUltrametricDist K := IsUltrametricDist.subtype _
  let : Algebra B K := inc.toAlgebra
  let : IsAlgClosed B := (algebraicClosure.isAlgClosure ℚ ℂ_[2]).1
  let : IsAlgClosed K := IsAlgClosed.of_denseRange (K := B) inc_dense
  obtain ⟨g, hg⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := K)
  let g' : K → ℕ → ℝ := fun x n => (g x n : ℝ)
  have hg' : Function.Injective g' := by
    intro x y e
    apply hg.injective
    funext n
    exact Subtype.ext (congrFun e n)
  have hcard : #K = 𝔠 := le_antisymm
    ((Cardinal.mk_le_of_injective hg').trans_eq (by simp [Cardinal.mk_real]))
    (continuum_le_cardinal_of_nontriviallyNormedField K)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (Cardinal.mk_complex.trans hcard.symm))
  exact ⟨e.toRingHom.comp Complex.ofRealHom⟩

theorem affine_result : ∃ A : Set ℝ, A.Nonempty ∧ A ≠ Set.univ ∧
    {S : Set ℝ | ∃ x y : ℝ, y ≠ 0 ∧ S = (fun t : ℝ => x + y * t) '' A}.Countable := by
  classical
  obtain ⟨f⟩ := fld_embed
  let A : Set ℝ := {z | ‖f z‖ ≤ 1}
  refine ⟨A, ⟨0, by simp [A]⟩, ?_, ?_⟩
  · intro h
    have : (2:ℝ)⁻¹ ∈ A := h.symm ▸ Set.mem_univ _
    change ‖f (2:ℝ)⁻¹‖ ≤ 1 at this
    rw [map_inv₀, map_ofNat, norm_inv, norm_two] at this
    norm_num at this
  · let : IsUltrametricDist K := IsUltrametricDist.subtype _
    let : Countable B := countableB
    -- Choose a dense point for the ball center and one on its radius sphere.
    let code : B × B → Set ℝ := fun p => f ⁻¹' closedBall (inc p.1) ‖inc p.2‖
    apply (Set.countable_range code).mono
    rintro S ⟨x,y,hy,rfl⟩
    have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
    have hpos : 0 < ‖f y‖ := norm_pos_iff.mpr hfy
    obtain ⟨b, hb⟩ := inc_dense.exists_mem_open
      (IsUltrametricDist.isOpen_closedBall (f x) hpos.ne') ⟨_, mem_closedBall_self hpos.le⟩
    obtain ⟨d, hd⟩ := inc_dense.exists_mem_open
      (IsUltrametricDist.isOpen_sphere (0 : K) hpos.ne') ⟨f y, by simp⟩
    have hr : ‖inc d‖ = ‖f y‖ := by simpa using hd
    refine ⟨(b,d), ?_⟩
    change f ⁻¹' closedBall (inc b) ‖inc d‖ = _
    rw [hr, ← IsUltrametricDist.closedBall_eq_of_mem hb]
    ext z
    change dist (f z) (f x) ≤ ‖f y‖ ↔ _
    rw [dist_eq_norm, ← map_sub]
    constructor
    · intro hz
      refine ⟨(z-x)/y, ?_, ?_⟩
      · change ‖f ((z - x) / y)‖ ≤ 1
        rwa [map_div₀, norm_div, div_le_one hpos]
      · field_simp [hy]
        ring
    · rintro ⟨w, hw, rfl⟩
      change ‖f w‖ ≤ 1 at hw
      simpa [map_mul, norm_mul] using (mul_le_mul_of_nonneg_left hw (norm_nonneg (f y)))
end OMA.AffineOrbit
end

theorem OMA.solution : type_of% @OMA.S_mo_491022.main :=
  OMA.AffineOrbit.affine_result
