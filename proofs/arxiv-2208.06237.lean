import OMAStatements.S_arxiv_2208_06237

namespace OMA.S_arxiv_2208_06237

theorem eval_eq_iff_value_eq {K : Type*} [Field K] {k : ℕ}
    (v : AddValuation K (Value k)) (f g : Kˣ) :
    eval v f = eval v g ↔ v (f : K) = v (g : K) := by
  have hf := (v.ne_top_iff).2 f.ne_zero
  have hg := (v.ne_top_iff).2 g.ne_zero
  simp only [eval, ofLex_inj, WithTop.untopD_eq_untopD_iff, hf, hg,
    and_false, false_and, or_false]

end OMA.S_arxiv_2208_06237

open OMA.S_arxiv_2208_06237

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  let _ : TopologicalSpace S := tropicalTopology S
  change IsClosed {v : S | v.val (f : K) ≤ 0}
  by_cases h : (f : K) + 1 = 0
  · have hneg : (f : K) = -1 := eq_neg_of_add_eq_zero_left h
    have hset : {v : S | v.val (f : K) ≤ 0} = Set.univ :=
      Set.eq_univ_of_forall fun v => by
        simp only [Set.mem_ofPred_eq, hneg, AddValuation.map_neg, AddValuation.map_one, le_refl]
    rw [hset]
    exact isClosed_univ
  · let g : Kˣ := Units.mk0 ((f : K) + 1) h
    have hcont (u : Kˣ) : Continuous (fun v : S => eval v.val u) :=
      (continuous_apply u).comp
        (continuous_induced_dom (f := fun v : S => fun a : Kˣ => eval v.val a))
    have hset : {v : S | v.val (f : K) ≤ 0} =
        {v : S | eval v.val f = eval v.val 1} ∪ {v : S | eval v.val g = eval v.val f} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, eval_eq_iff_value_eq, Units.val_one,
        AddValuation.map_one]
      change v.val (f : K) ≤ 0 ↔
        v.val (f : K) = 0 ∨ v.val ((f : K) + 1) = v.val (f : K)
      constructor
      · intro hv
        rcases lt_or_eq_of_le hv with hv | hv
        · exact Or.inr (v.val.map_add_eq_of_lt_left (by simpa only [v.val.map_one] using hv))
        · exact Or.inl hv
      · intro hv
        by_contra! hpos
        have hsum : v.val ((f : K) + 1) = 0 := by
          simpa only [v.val.map_one] using
            v.val.map_add_eq_of_lt_right (x := (f : K)) (y := 1)
              (by simpa only [v.val.map_one] using hpos)
        rcases hv with heq | heq
        · exact hpos.ne heq.symm
        · exact hpos.ne (hsum.symm.trans heq)
    rw [hset]
    exact (isClosed_eq (hcont f) (hcont 1)).union (isClosed_eq (hcont g) (hcont f))
