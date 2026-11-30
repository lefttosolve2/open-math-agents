import OMAStatements.S_mo_459313

open MeasureTheory OMA.S_mo_459313
open scoped ENNReal

private theorem measurable_near {n : ℕ} (σ ε : ℝ) :
    MeasurableSet (nearBoth (n := n) σ ε) := by
  have h (s : ℝ) : Continuous (endpoint (n := n) s) := by
    unfold endpoint direction
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun x : Fin n → Phase => x i) := continuous_apply i
    exact (continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle (T := 1)).comp hi)).const_smul (((i.val + 1 : ℕ) : ℝ) ^ (-s) : ℝ)
  exact (measurableSet_lt (h σ).norm.measurable measurable_const).inter
    (measurableSet_lt (h (1 - σ)).norm.measurable measurable_const)

private noncomputable def shift (n : ℕ) (a : Phase) : Fin (n + 1) → Phase :=
  Fin.cons a 0

private theorem endpoint_sub (n : ℕ) (σ : ℝ) (x : Fin (n+1) → Phase) (a b : Phase) :
    endpoint σ (shift n a + x) - endpoint σ (shift n b + x) =
      direction a * direction (x 0) - direction b * direction (x 0) := by
  unfold endpoint
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Pi.add_apply, shift, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_add,
    Fin.val_zero, zero_add, Nat.cast_one, Real.one_rpow, one_smul, add_sub_add_right_eq_sub]
  simp [direction, AddCircle.toCircle_add]

private theorem packing (n : ℕ) (σ ε : ℝ) (S : Finset Phase)
    (hS : (↑S : Set Phase).Pairwise
      (fun a b => 2 * ε ≤ ‖direction a - direction b‖)) :
    (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
  classical
  let μ := phases (n + 1)
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ, phases]
    infer_instance
  have hinv : Measure.IsAddLeftInvariant μ := by
    dsimp [μ, phases]
    infer_instance
  let E : Set (Fin (n+1) → Phase) := nearBoth σ ε
  have hE : MeasurableSet E := measurable_near σ ε
  let U (a : Phase) := (fun x => shift n a + x) ⁻¹' E
  have hp (a : Phase) : MeasurePreserving (fun x => shift n a + x) μ μ :=
    measurePreserving_add_left μ _
  have hd : (↑S : Set Phase).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have h1 : ‖endpoint σ (shift n a + x)‖ < ε := hxa.1
    have h2 : ‖endpoint σ (shift n b + x)‖ < ε := hxb.1
    have he : ‖endpoint σ (shift n a + x) - endpoint σ (shift n b + x)‖ =
        ‖direction a - direction b‖ := by
      rw [endpoint_sub, ← sub_mul, norm_mul]
      rw [show ‖direction (x 0)‖ = 1 from Circle.norm_coe _ , mul_one]
    have ht := norm_sub_le (endpoint σ (shift n a + x)) (endpoint σ (shift n b + x))
    rw [he] at ht
    linarith [hS ha hb hab]
  have hU (a : Phase) : μ (U a) = μ E := (hp a).measure_preimage hE.nullMeasurableSet
  change (S.card : ℝ≥0∞) * μ E ≤ 1
  calc
    _ = ∑ a ∈ S, μ (U a) := by
      simp only [hU, Finset.sum_const, nsmul_eq_mul]
    _ = μ (⋃ a ∈ S, U a) :=
      (measure_biUnion_finset hd fun a _ => hE.preimage (hp a).measurable).symm
    _ ≤ 1 := prob_le_one

private theorem direction_half : direction ((1 / 2 : ℝ) : Phase) = -1 := by
  unfold direction
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  rw [show 2 * Real.pi / (1 : ℝ) * (1 / 2) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  classical
  refine ⟨packing, ?_⟩
  intro n σ ε hε
  let a : Phase := ((1 / 2 : ℝ) : Phase)
  have ha : a ≠ 0 := by
    intro h
    have hd := direction_half
    change direction a = -1 at hd
    rw [h] at hd
    simp [direction] at hd
    norm_num at hd
  have hsep : (↑({0, a} : Finset Phase) : Set Phase).Pairwise
      (fun x y => 2 * ε ≤ ‖direction x - direction y‖) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · rw [show direction a = -1 from direction_half, show direction 0 = 1 by simp [direction]]
      norm_num
      linarith
    · rw [norm_sub_rev, show direction a = -1 from direction_half,
        show direction 0 = 1 by simp [direction]]
      norm_num
      linarith
    · exact (hxy rfl).elim
  have h := packing n σ ε {0, a} hsep
  simp [Finset.card_insert_of_notMem, Ne.symm ha] at h
  exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2 (by simpa [mul_comm] using h)
