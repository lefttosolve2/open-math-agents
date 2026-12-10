import OMAStatements.S_mo_473058
import Mathlib

-- Problem: mo-473058
-- Upstream: https://mathoverflow.net/questions/473058
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_473058

noncomputable def T : unitInterval → unitInterval := fun x =>
  ⟨|2 * (x : ℝ) - 1|, abs_nonneg _, abs_le.2 ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

lemma T_cont : Continuous T :=
  Continuous.subtype_mk (((continuous_const.mul continuous_subtype_val).sub
    continuous_const).abs) _

noncomputable def F : unitInterval × unitInterval → unitInterval × unitInterval :=
  fun p => (p.2, T p.1)

noncomputable def h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

end OMA.Aux_mo_473058

theorem OMA.solution : type_of% @OMA.S_mo_473058.main := by
  open OMA.Aux_mo_473058 in
  refine ⟨F, continuous_snd.prodMk (T_cont.comp continuous_fst), ?_, ?_⟩
  · have hne1 : (Set.Ioi h).Nonempty := ⟨1, show (1 / 2 : ℝ) < 1 by norm_num⟩
    have hne0 : (Set.Iio h).Nonempty := ⟨0, show (0 : ℝ) < 1 / 2 by norm_num⟩
    refine ⟨2, le_rfl, ![Set.Iic h ×ˢ Set.univ, Set.Ici h ×ˢ Set.univ], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ⟨(isClosed_Iic.prod isClosed_univ).isCompact, ?_⟩
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [interior_prod_eq, interior_univ, interior_Iic' hne1]
        exact ⟨(0, 0), show (0 : ℝ) < 1 / 2 by norm_num, trivial⟩
      · refine ⟨(isClosed_Ici.prod isClosed_univ).isCompact, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [interior_prod_eq, interior_univ, interior_Ici' hne0]
        exact ⟨(1, 0), show (1 / 2 : ℝ) < 1 by norm_num, trivial⟩
    · have hd : Disjoint (interior (Set.Iic h ×ˢ (Set.univ : Set unitInterval)))
          (interior (Set.Ici h ×ˢ (Set.univ : Set unitInterval))) := by
        rw [interior_prod_eq, interior_prod_eq, interior_Iic' hne1, interior_Ici' hne0]
        rw [Set.disjoint_left]
        rintro p ⟨hp1, -⟩ ⟨hp2, -⟩
        exact lt_asymm (Set.mem_Iio.1 hp1) (Set.mem_Ioi.1 hp2)
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij
    · intro q _
      simp only [Set.mem_iInter]
      intro i
      fin_cases i
      · refine ⟨(⟨(1 - (q.2 : ℝ)) / 2, by linarith [q.2.2.2], by linarith [q.2.2.1]⟩, q.1),
          ⟨?_, trivial⟩, ?_⟩
        · show (1 - (q.2 : ℝ)) / 2 ≤ 1 / 2
          linarith [q.2.2.1]
        · refine Prod.ext rfl (Subtype.ext ?_)
          show |2 * ((1 - (q.2 : ℝ)) / 2) - 1| = q.2
          rw [show 2 * ((1 - (q.2 : ℝ)) / 2) - 1 = -q.2 by ring, abs_neg,
            abs_of_nonneg q.2.2.1]
      · refine ⟨(⟨(1 + (q.2 : ℝ)) / 2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩, q.1),
          ⟨?_, trivial⟩, ?_⟩
        · show (1 / 2 : ℝ) ≤ (1 + (q.2 : ℝ)) / 2
          linarith [q.2.2.1]
        · refine Prod.ext rfl (Subtype.ext ?_)
          show |2 * ((1 + (q.2 : ℝ)) / 2) - 1| = q.2
          rw [show 2 * ((1 + (q.2 : ℝ)) / 2) - 1 = q.2 by ring, abs_of_nonneg q.2.2.1]
  · rintro ⟨K, -, ⟨⟨x0, y0⟩, hp0⟩, G, ⟨f, g, -, -, hG⟩, hFG⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (isOpen_interior.mem_nhds hp0)
    have hv' : v ∩ {y | y ≠ y0} ∈ nhdsWithin y0 {y0}ᶜ :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hv) self_mem_nhdsWithin
    obtain ⟨y1, hy1v, hy1⟩ := Filter.nonempty_of_mem hv'
    have k0 : (x0, y0) ∈ K := interior_subset (huv ⟨mem_of_mem_nhds hu, mem_of_mem_nhds hv⟩)
    have k1 : (x0, y1) ∈ K := interior_subset (huv ⟨mem_of_mem_nhds hu, hy1v⟩)
    have e0 := congrArg Prod.fst ((hFG k0).trans (hG _))
    have e1 := congrArg Prod.fst ((hFG k1).trans (hG _))
    exact hy1 (e1.trans e0.symm)
