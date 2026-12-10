import OMAStatements.S_mo_448036
import Mathlib.Topology.Algebra.Group.Pointwise

open OMA.S_mo_448036

theorem OMA.solution : type_of% @OMA.S_mo_448036.main := by
  intro K _ _ _
  constructor
  · intro h hi
    letI := h
    letI := hi
    exact zero_ne_one (Inseparable.all (0 : K) 1).eq
  · intro h
    have ht : T0Space K := by
      apply (t0Space_iff_inseparable K).2
      intro x y hxy
      by_contra hn
      have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
      have hc : Continuous (fun z : K => (z - x) * (y - x)⁻¹) :=
        (continuous_id.sub continuous_const).mul_const _
      have h01 : Inseparable (0 : K) 1 := by
        simpa [hd] using hxy.map hc
      apply h
      apply IndiscreteTopology.of_forall_inseparable
      intro a b
      have hc' : Continuous (fun z : K => z * (b - a) + a) :=
        (continuous_id.mul_const _).add continuous_const
      simpa using h01.map hc'
    letI := ht
    infer_instance
