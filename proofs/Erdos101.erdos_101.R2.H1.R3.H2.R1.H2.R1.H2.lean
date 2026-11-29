import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1
-- Credit: @Atlascassiel

/-! Line-injective non-vertical triples: a horizontal or unit-slope line through a fixed
first point is unique, so mapping each such triple to its first point is injective. -/

open EuclideanGeometry

namespace OMA.Erdos101UnitSlopeTriples

/-- If `b` and `b'` lie on the unit-slope line through `a` and `b` differs from `a` in the first
coordinate, then `b'` lies on the line through `a` and `b`. -/
lemma mem_line_of_unitSlope {a b b' : EuclideanSpace ℝ (Fin 2)}
    (h0 : a 0 ≠ b 0) (h1 : a 0 - a 1 = b 0 - b 1) (h1' : a 0 - a 1 = b' 0 - b' 1) :
    b' ∈ line[ℝ, a, b] := by
  have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
  have hb' : b' = AffineMap.lineMap a b ((b' 0 - a 0) / (b 0 - a 0)) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [Fin.mk_one, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      show b' 1 = (b' 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
      have hb1 : b 1 - a 1 = b 0 - a 0 := by linarith
      rw [hb1, div_mul_cancel₀ _ hne]
      linarith
  rw [hb']
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- Two unit-slope segments from the same point `a` span the same line. -/
lemma line_eq_of_unitSlope {a b b' : EuclideanSpace ℝ (Fin 2)}
    (h0 : a 0 ≠ b 0) (h0' : a 0 ≠ b' 0) (h1 : a 0 - a 1 = b 0 - b 1)
    (h1' : a 0 - a 1 = b' 0 - b' 1) :
    line[ℝ, a, b] = line[ℝ, a, b'] := by
  apply le_antisymm
  · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ a b')
      (mem_line_of_unitSlope h0' h1' h1)
  · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ a b)
      (mem_line_of_unitSlope h0 h1 h1')

end OMA.Erdos101UnitSlopeTriples

open OMA.Erdos101UnitSlopeTriples in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro S T₁ hinj hx
  classical
  calc (T₁.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 =
        (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)).card
      ≤ (Finset.univ : Finset S).card := by
        apply Finset.card_le_card_of_injOn (fun e => e.1)
        · intro e _
          exact Finset.mem_univ _
        · intro e he e' he' heq
          have he1 := Finset.mem_filter.mp he
          have he1' := Finset.mem_filter.mp he'
          apply hinj he1.1 he1'.1
          have ha : ((e'.1 : S) : ℝ²) = ((e.1 : S) : ℝ²) := by
            simp only at heq
            rw [heq]
          show line[ℝ, ((e.1 : S) : ℝ²), ((e.2.1 : S) : ℝ²)] =
            line[ℝ, ((e'.1 : S) : ℝ²), ((e'.2.1 : S) : ℝ²)]
          rw [ha]
          have h0' := hx e' he1'.1
          have h1' := he1'.2
          rw [ha] at h0' h1'
          exact line_eq_of_unitSlope (hx e he1.1) h0' he1.2 h1'
    _ = S.card := by simp
