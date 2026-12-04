import OMAStatements.S_mo_319506

open OMA.S_mo_319506

open scoped ContDiff
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319506.main := by
  classical
  rintro ⟨m, p, w, h⟩
  let f : ℝ → ℝ := fun x => ∏ i : Fin m, (x - p i) ^ 2
  have hf' (s : Finset (Fin m)) :
      ContDiff ℝ ∞ (fun x : ℝ => ∏ i ∈ s, (x - p i) ^ 2) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)))
    | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi, id_eq] using
        (((contDiff_id.sub contDiff_const).pow 2 :
          ContDiff ℝ ∞ (fun x : ℝ => (x - p i) ^ 2)).mul ih)
  have hf : ContDiff ℝ ∞ f := hf' Finset.univ
  have hnonneg (x : ℝ) : 0 ≤ f x := Finset.prod_nonneg fun i _ => sq_nonneg (x - p i)
  have hz (i : Fin m) : f (p i) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hzero : (∫ x in (0 : ℝ)..1, f x) = 0 := by simp [h f hf, hz]
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hinf : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite h01
  have hnot : ¬ Ioo (0 : ℝ) 1 ⊆ range p :=
    fun hsub => hinf ((finite_range p).subset hsub)
  obtain ⟨x, hx, hxp⟩ := not_subset.mp hnot
  have hpos : 0 < f x := by
    apply Finset.prod_pos
    intro i _
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun he => hxp ⟨i, he.symm⟩))
  have hc : Continuous f := hf.continuous
  have hI : 0 < ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_pos h01 hc.continuousOn (fun t _ => hnonneg t)
      ⟨x, ⟨hx.1.le, hx.2.le⟩, hpos⟩
  exact hI.ne' hzero
