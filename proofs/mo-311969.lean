import OMAStatements.S_mo_311969
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

namespace D8RationalCircle
open Set
abbrev Circle := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def qMap (q : ℚ) : Circle := ((q : ℝ) : Circle)

def H : AddSubgroup Circle where
  carrier := {x | ∃ q : ℚ, x = qMap q}
  zero_mem' := ⟨0, by simp [qMap]⟩
  add_mem' := by
    rintro x y ⟨q, rfl⟩ ⟨r, rfl⟩
    exact ⟨q + r, by simp [qMap]⟩
  neg_mem' := by
    rintro x ⟨q, rfl⟩
    exact ⟨-q, by simp [qMap]⟩

theorem countable_H : (H : Set Circle).Countable := by
  have he : (H : Set Circle) = range qMap := by ext x; simp [H, eq_comm]
  rw [he]
  exact countable_range qMap

theorem dense_H : Dense (H : Set Circle) := by
  apply QuotientAddGroup.dense_preimage_mk.mp
  apply Rat.denseRange_cast.mono
  rintro x ⟨q, rfl⟩
  exact ⟨q, rfl⟩

theorem irrational_not_mem : ((Real.sqrt 2 : ℝ) : Circle) ∉ H := by
  rintro ⟨q, hq⟩
  have he : (((Real.sqrt 2 - q : ℝ)) : Circle) = 0 := by
    rw [AddCircle.coe_sub, hq]
    simp [qMap]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp he
  simp only [zsmul_eq_mul, mul_one] at hz
  have hr : Real.sqrt 2 = ((q + (z : ℚ) : ℚ) : ℝ) := by push_cast; linarith
  exact irrational_sqrt_two.ne_rat (q + (z : ℚ)) hr

theorem not_closed : ¬ IsClosed (H : Set Circle) := by
  intro hc
  have hu : (H : Set Circle) = univ := hc.closure_eq.symm.trans dense_H.closure_eq
  apply irrational_not_mem
  change ((Real.sqrt 2 : ℝ) : Circle) ∈ (H : Set Circle)
  rw [hu]
  trivial

theorem full_target : TotallyDisconnectedSpace H ∧ ¬ DiscreteTopology H ∧ ¬ CompactSpace H := by
  have hcount : Countable H := countable_H
  letI := hcount
  refine ⟨inferInstance, ?_, ?_⟩
  · intro hd
    letI := hd
    exact not_closed (inferInstance : IsClosed (H : Set Circle))
  · intro hc
    have hcompact : IsCompact (H : Set Circle) := isCompact_iff_compactSpace.mpr hc
    exact not_closed hcompact.isClosed

end D8RationalCircle

/-- The rational classes have the stated subspace topology properties. -/
theorem OMA.solution : type_of% @OMA.S_mo_311969.main := by
  change TotallyDisconnectedSpace D8RationalCircle.H ∧
    ¬ DiscreteTopology D8RationalCircle.H ∧ ¬ CompactSpace D8RationalCircle.H
  exact D8RationalCircle.full_target
