import OMAStatements.S_mo_57629
open Filter MeasureTheory ProbabilityTheory OMA.S_mo_57629
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro G X _ _ _ _ Ω Ω' _ _ _ _ P P' _ _ U A M Z block ind ident unif law
  refine ⟨?_,?_,?_⟩
  · intro n g
    have hu := ind.precomp (Fin.val_injective (n := n))
    let S : Fin n → Set Ω := fun i => {ω | U i.val ω = g i}
    have eq : {ω | ∀ i : Fin n, U i.val ω = g i} = ⋂ i, S i := by
      ext ω
      simp [S]
    rw [eq,hu.meas_iInter]
    · simp [S,unif]
    · exact fun i => ⟨{g i}, measurableSet_singleton _, rfl⟩
  · let T : G → ℝ := score A
    have ht : Measurable T := measurable_of_finite _
    have hi : iIndepFun (fun i => T ∘ U i) P := ind.comp (fun _ => T) (fun _ => ht)
    have hd : ∀ i, IdentDistrib (T ∘ U i) (T ∘ U 0) P P := fun i => (ident i).comp ht
    obtain ⟨C,hC⟩ := (Set.finite_range (fun g => ‖T g‖)).bddAbove
    have hl : MemLp (T ∘ U 0) 2 P := MemLp.of_bound (hd 0).aemeasurable_fst.aestronglyMeasurable
      C (Eventually.of_forall fun ω => hC (Set.mem_range_self (U 0 ω)))
    have eq (n : ℕ) (ω : Ω) : diagonal n (M n) (fun i => U i.val ω) =
        ∑ i ∈ Finset.range n, (T ∘ U i) ω := by
      rw [diagonal,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
      simp only [block,T,score,Function.comp_apply]
    simp_rw [eq]
    exact tendstoInDistribution_inv_sqrt_mul_sum_sub law hl hi hd
  · intro f
    refine ⟨fun x y => f (y*x⁻¹) / Fintype.card G,?_,fun _ _ => rfl⟩
    intro g
    have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn]
