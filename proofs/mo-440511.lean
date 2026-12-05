import OMAStatements.S_mo_440511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  constructor
  · intro hf x h
    have hh := hf.norm_sub_le x (x + h)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hh
  · intro h x y
    have hh := h x (y - x)
    have ho : ENNReal.ofReal |f (x + (y - x)) - f x| ≤
        ENNReal.ofReal (K * |y - x|) := ENNReal.ofReal_le_ofReal hh
    simpa [edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.ofReal_mul] using ho
