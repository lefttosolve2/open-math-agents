import OMAStatements.S_mo_448418

namespace OMA.X_mo_448418

open OMA.S_mo_448418 Set MeasureTheory

lemma variation_bound {f : ℝ → ℝ} (hf : Continuous f) {x δ y : ℝ}
    (hy : y ∈ Icc x (x + δ)) : |f y - f x| ≤ variation f x δ := by
  rw [abs_sub_comm, variation]
  have hc : Continuous fun z => |f x - f z| := (continuous_const.sub hf).abs
  exact le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn) ⟨y, hy, rfl⟩

lemma mesh_bound {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) :
    |f ((i : ℝ) * δ) - f 0| ≤
      ∑ j ∈ Finset.range i, variation f ((j : ℝ) * δ) δ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : ((i + 1 : ℕ) : ℝ) * δ = (i : ℝ) * δ + δ := by push_cast; ring
    rw [Finset.sum_range_succ]
    calc
      _ ≤ |f (((i + 1 : ℕ) : ℝ) * δ) - f ((i : ℝ) * δ)| +
          |f ((i : ℝ) * δ) - f 0| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [add_comm]
        refine add_le_add ih (variation_bound hf ?_)
        rw [hstep]
        exact ⟨by linarith, le_rfl⟩

end OMA.X_mo_448418

open OMA.X_mo_448418 OMA.S_mo_448418 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n hδ hkc hca hkn hcn
  dsimp only
  let M := sSup ((fun x => |f x|) '' Icc 0 a)
  let u (i : ℕ) := min c ((i : ℝ) * δ)
  let B (i : ℕ) := min (M + |f 0|)
    (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ)
  change |∫ x in (k : ℝ) * δ..c, f x - f 0| ≤
    ∑ i ∈ Finset.Ico k n, (u (i + 1) - u i) * B i
  have hu0 : u k = (k : ℝ) * δ := min_eq_right hkc
  have hun : u n = c := min_eq_left hcn
  have hc0 : 0 ≤ c := (mul_nonneg (Nat.cast_nonneg k) hδ.le).trans hkc
  have hf_int : Continuous (fun x => f x - f 0) := hf.sub continuous_const
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := u) hkn (fun i _ => hf_int.intervalIntegrable (μ := volume) (u i) (u (i + 1)))
  rw [hu0, hun] at hsplit
  rw [← hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hui : u i ≤ u (i + 1) := min_le_min_left _ (by gcongr; exact Nat.le_succ i)
  by_cases hsame : u i = u (i + 1)
  · rw [hsame]
    simp
  have hstart : u i = (i : ℝ) * δ := by
    by_contra hn
    have hl : c ≤ (i : ℝ) * δ := by
      by_contra! hc
      exact hn (min_eq_right hc.le)
    apply hsame
    exact (min_eq_left hl).trans ((min_eq_left (hl.trans (by gcongr; exact Nat.le_succ i))).symm)
  have hbdd : BddAbove ((fun x => |f x|) '' Icc 0 a) :=
    isCompact_Icc.bddAbove_image hf.abs.continuousOn
  have hpoint (x : ℝ) (hx : x ∈ uIoc (u i) (u (i + 1))) : |f x - f 0| ≤ B i := by
    rw [uIoc_of_le hui] at hx
    have hxlo : (i : ℝ) * δ ≤ x := by simpa only [← hstart] using hx.1.le
    have hxhi : x ≤ (i : ℝ) * δ + δ := by
      calc
        x ≤ u (i + 1) := hx.2
        _ ≤ (((i + 1 : ℕ) : ℝ)) * δ := min_le_right _ _
        _ = _ := by push_cast; ring
    have hxa : x ∈ Icc 0 a :=
      ⟨(mul_nonneg (Nat.cast_nonneg i) hδ.le).trans hxlo,
        hx.2.trans ((min_le_left _ _).trans hca)⟩
    apply le_min
    · have hM : |f x| ≤ M := le_csSup hbdd ⟨x, hxa, rfl⟩
      exact (abs_sub _ _).trans (add_le_add hM le_rfl)
    · rw [Finset.sum_range_succ, add_comm]
      exact (abs_sub_le (f x) (f ((i : ℝ) * δ)) (f 0)).trans
        (add_le_add (variation_bound hf ⟨hxlo, hxhi⟩) (mesh_bound hf hδ.le i))
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - f 0) (fun x hx => by simpa only [Real.norm_eq_abs] using hpoint x hx)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hui), mul_comm (B i)] using hbound
