import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1

open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

theorem OMA.solution : OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H1 := by
  intro hcore d M _ _ _ _ _ _ r hr f p hnw o m hor s t K hK ε hε
  by_cases hper : ∃ n : ℕ, 0 < n ∧ ((f : M → M)^[n]) p = p
  · refine ⟨f, hper, fun i => ⟨(hK i).2, fun l _ z _ => ?_⟩⟩
    simpa only [sub_self, norm_zero] using hε
  · push_neg at hper
    by_cases hd0 : d = 0
    · subst hd0
      exfalso
      have hdisc : DiscreteTopology M := by
        rw [discreteTopology_iff_isOpen_singleton]
        intro x
        let φ := chartAt (Euclidean 0) x
        have hsing : φ.source = {x} := by
          ext y
          constructor
          · intro hy
            have heq : φ y = φ x := Subsingleton.elim (φ y) (φ x)
            exact φ.injOn hy (mem_chart_source (Euclidean 0) x) heq
          · intro hy
            rw [Set.mem_singleton_iff.mp hy]
            exact mem_chart_source (Euclidean 0) x
        rw [← hsing]
        exact φ.open_source
      haveI : DiscreteTopology M := hdisc
      have hfin : Finite M := finite_of_compact_of_discrete
      haveI : Fintype M := Fintype.ofFinite M
      have hinj_f : Function.Injective (f : M → M) := f.toHomeomorph.injective
      let g : Fin (Fintype.card M + 1) → M := fun k => ((f : M → M)^[k.1]) p
      have hnotinj : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hne_val : i.1 ≠ j.1 := fun h => hij_ne (Fin.ext h)
      have hstep : ∀ a b : ℕ, a < b → ((f : M → M)^[a]) p = ((f : M → M)^[b]) p →
          ((f : M → M)^[b - a]) p = p := by
        intro a b hab hEq
        have hba : a + (b - a) = b := by omega
        have hcomp : ((f : M → M)^[a]) (((f : M → M)^[b - a]) p) = ((f : M → M)^[a]) p := by
          rw [← Function.iterate_add_apply, hba, hEq]
        exact (hinj_f.iterate a) hcomp
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hper (j.1 - i.1) (by omega) (hstep i.1 j.1 hlt hij_eq)
      · exact hper (i.1 - j.1) (by omega) (hstep j.1 i.1 hgt hij_eq.symm)
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      set o' : ℕ := max o 1
      have ho'1 : 1 ≤ o' := le_max_right o 1
      have ho'r : (o' : ℕ∞) ≤ r := by
        by_cases ho0 : o = 0
        · subst ho0; simpa [o'] using hr
        · have : o' = o := max_eq_left (by omega)
          rw [this]; exact hor
      obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
      have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < ε * (k : ℝ) := by
          have := (inv_lt_iff_one_lt_mul₀' hε).mp hk
          linarith
        linarith
      obtain ⟨g, hgp, hgfit⟩ := hcore d M hd1 r hr f p hnw hper o' m ho'1 ho'r s t K hK k
      refine ⟨g, hgp, fun i => ⟨(hgfit i).1, fun l hl z hz => ?_⟩⟩
      exact lt_trans ((hgfit i).2 l (le_trans hl (le_max_left o 1)) z hz) hk_lt
