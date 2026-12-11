import OMAStatements.S_mo_477225
import Mathlib

-- Problem: mo-477225
-- Upstream: https://mathoverflow.net/questions/477225
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_477225

open MvPolynomial OMA.S_mo_477225

private theorem span_pair_congr {R : Type*} [CommRing R] {t f g : R}
    (h : f - g ∈ Ideal.span {t}) :
    Ideal.span {t, f} = Ideal.span {t, g} := by
  rw [Ideal.span_insert t {f}, Ideal.span_insert t {g}]
  have hf : f ∈ Ideal.span {t} ⊔ Ideal.span {f} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  have hg : g ∈ Ideal.span {t} ⊔ Ideal.span {g} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [sub_add_cancel] using Ideal.add_mem _ (Ideal.mem_sup_left h) hg
  · refine sup_le le_sup_left ?_
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ hf (Ideal.mem_sup_left h)

private theorem quad_sub_const_mem {k : Type*} [Field k]
    (q : QuadraticCoefficients k) (chart : Bool) :
    quadOnChart q chart - C (q 0) ∈ Ideal.span {X 1} := by
  rw [Ideal.mem_span_singleton]
  let s : ChartRing k := X 0
  let t : ChartRing k := X 1
  cases chart
  · refine ⟨C (q 1) + C (q 2) * s + C (q 3) * t +
      C (q 4) * t * s + C (q 5) * t * s ^ 2, ?_⟩
    change quadOnChart q false - C (q 0) = t * _
    simp only [quadOnChart, Bool.false_eq_true, if_false, s, t]
    ring
  · refine ⟨C (q 1) * s + C (q 2) + C (q 3) * t * s ^ 2 +
      C (q 4) * t * s + C (q 5) * t, ?_⟩
    change quadOnChart q true - C (q 0) = t * _
    simp only [quadOnChart, if_true, s, t]
    ring

theorem intersection_eq {k : Type*} [Field k]
    (a : k) (q : QuadraticCoefficients k) (chart : Bool) :
    intersectionIdeal a q chart =
      Ideal.span {X 1, (C a * X 2 + C (q 0) * X 3 : ChartRing k)} := by
  unfold intersectionIdeal
  apply span_pair_congr
  convert (Ideal.span ({X 1} : Set (ChartRing k))).mul_mem_right (X 3)
    (quad_sub_const_mem q chart) using 1
  ring

end OMA.Aux_mo_477225

theorem OMA.solution : type_of% @OMA.S_mo_477225.main := by
  intro k _ a q chart
  rw [OMA.Aux_mo_477225.intersection_eq]
  open MvPolynomial in
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have hfactor :
        C a * X 2 + C (q 0) * X 3 =
          (C a * (X 2 + C (q 0 / a) * X 3) : OMA.S_mo_477225.ChartRing k) := by
      have hcoeff : a * (q 0 / a) = q 0 := by
        rw [mul_comm, div_mul_cancel₀ _ ha]
      rw [mul_add, ← mul_assoc, ← map_mul, hcoeff]
    have hu : IsUnit (C a : OMA.S_mo_477225.ChartRing k) :=
      (isUnit_iff_ne_zero.mpr ha).map C
    rw [hfactor, Ideal.span_insert, Ideal.span_insert,
      Ideal.span_singleton_mul_left_unit hu]
  · intro ha hq
    have hu : IsUnit (C (q 0) : OMA.S_mo_477225.ChartRing k) :=
      (isUnit_iff_ne_zero.mpr hq).map C
    rw [ha, map_zero, zero_mul, zero_add, Ideal.span_insert, Ideal.span_insert,
      Ideal.span_singleton_mul_left_unit hu]
  · intro ha hq
    simp [ha, hq]
