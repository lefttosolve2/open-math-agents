import CompatibleRows
import AxisCatalogue
namespace TriLower

/-- Three rows expressed in their own primitive scales retain the common width
ratios and the barycentric equation of every tile. -/
theorem no_compatible_catalog {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14) (P : CompatibleRows n)
    (rows : ∀ i,∃ (d : ℕ) (W A : Fin n→ℤ),0<d ∧
      AxisRow.mk d (List.ofFn W) (List.ofFn A) ∈ axisCatalog n ∧
      (∀ v,(d:ℤ)*P.w v=(P.D:ℤ)*W v) ∧
      (∀ v,(d:ℤ)*(P.row i).height ((P.row i).tail v)=(P.D:ℤ)*A v)) : False := by
  choose den wide base pos inCat widths bases using rows
  have realD : (0:ℝ)<P.D := by exact_mod_cast P.positive
  have denD : (0:ℤ)<P.D := by exact_mod_cast P.positive
  have ratio (i : Fin 3) (y x : ℤ) (h : (den i:ℤ)*x=(P.D:ℤ)*y) : (y:ℝ)/(den i)=(x:ℝ)/P.D := by
    apply (div_eq_div_iff (by exact_mod_cast (pos i).ne') realD.ne').mpr
    have hh : (den i:ℝ)*(x:ℝ)=(P.D:ℝ)*(y:ℝ) := by exact_mod_cast h
    linarith
  refine no_axis_catalog_normalized_triple hn den wide base inCat ?_ pos ?_
  · intro i v
    apply mul_left_cancel₀ denD.ne'
    calc
      _ = ((P.D:ℤ)*wide i v)*(den 0:ℤ) := by ring
      _ = ((den i:ℤ)*P.w v)*(den 0:ℤ) := by rw [widths]
      _ = ((den 0:ℤ)*P.w v)*(den i:ℤ) := by ring
      _ = (P.D:ℤ)*(wide 0 v*(den i:ℤ)) := by rw [widths]; ring
  · intro v
    rw [ratio 0 _ _ (widths 0 v)]
    simp_rw [fun i => ratio i _ _ (bases i v)]
    rw [←Finset.sum_div,←add_div,div_eq_one_iff_eq realD.ne']
    exact_mod_cast P.tile v

end TriLower
