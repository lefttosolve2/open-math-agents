import OMAStatements.S_mo_184400
import Mathlib

-- Credit: @Oceanswave

open MeasureTheory MeasureTheory.Measure ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_184400.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ μ _ _
  have : MeasurableMul G :=
    ⟨fun _ => (continuous_const_mul _).measurable, fun _ => (continuous_mul_const _).measurable⟩
  let Fix : Set X := {x : X | ∀ g : G, g • x = x}
  let A₀ : NonUnitalSubalgebra ℂ C(X, ℂ) :=
    NonUnitalAlgebra.adjoin ℂ (OMA.S_mo_184400.OrbitOdd (X := X) μ)
  let I : Set C(X, ℂ) := {f : C(X, ℂ) | ∀ x ∈ Fix, f x = 0}
  have hOdd_sub : OMA.S_mo_184400.OrbitOdd (X := X) μ ⊆ I := by
    intro f hf x hx
    have h0 : ∫ g : G, f (g • x) ∂μ = 0 := hf x
    have hfun : (fun g : G => f (g • x)) = fun _ => f x := by
      funext g; rw [hx g]
    rw [hfun, integral_const, probReal_univ, one_smul] at h0
    exact h0
  have hA₀_sub : (A₀ : Set C(X, ℂ)) ⊆ I := by
    intro f hf
    refine NonUnitalAlgebra.adjoin_induction
      (mem := fun g hg => hOdd_sub hg)
      (add := fun g₁ g₂ _ _ h1 h2 x hx => by simp [h1 x hx, h2 x hx])
      (zero := fun x _ => rfl)
      (mul := fun g₁ g₂ _ _ h1 h2 x hx => by simp [h1 x hx, h2 x hx])
      (smul := fun c g _ h1 x hx => by simp [h1 x hx]) hf
  have hI_closed : IsClosed I := by
    have hI_eq : I = ⋂ x ∈ Fix, {f : C(X, ℂ) | f x = 0} := by
      ext f
      simp only [I, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hI_eq]
    exact isClosed_biInter fun x _ => isClosed_eq (continuous_eval_const x) continuous_const
  have hOdd_star : ∀ f ∈ OMA.S_mo_184400.OrbitOdd (X := X) μ,
      star f ∈ OMA.S_mo_184400.OrbitOdd (X := X) μ := by
    intro f hf x
    have hfun : (fun g : G => (star f) (g • x)) = fun g : G => starRingEnd ℂ (f (g • x)) := by
      funext g; rfl
    rw [hfun, integral_conj, hf x, map_zero]
  have hA₀_star : ∀ f ∈ A₀, star f ∈ A₀ := by
    intro f hf
    refine NonUnitalAlgebra.adjoin_induction
      (mem := fun g hg => NonUnitalAlgebra.subset_adjoin ℂ (hOdd_star g hg))
      (add := fun g₁ g₂ _ _ h1 h2 => by rw [star_add]; exact add_mem h1 h2)
      (zero := by rw [star_zero]; exact zero_mem _)
      (mul := fun g₁ g₂ _ _ h1 h2 => by rw [star_mul]; exact mul_mem h2 h1)
      (smul := fun c g _ h1 => by rw [star_smul]; exact SMulMemClass.smul_mem (star c) h1) hf
  have hdiff_mem : ∀ (h : C(X, ℂ)) (g₀ : G),
      (⟨fun z => h z - h (g₀ • z),
        h.continuous.sub (h.continuous.comp (continuous_const_smul g₀))⟩ : C(X, ℂ)) ∈
        OMA.S_mo_184400.OrbitOdd (X := X) μ := by
    intro h g₀ z
    have hc1 : Continuous (fun g : G => h (g • z)) :=
      h.continuous.comp (continuous_id.smul continuous_const)
    have hc2 : Continuous (fun g : G => h ((g * g₀) • z)) :=
      hc1.comp (continuous_mul_const g₀)
    have hi1 : Integrable (fun g : G => h (g • z)) μ :=
      integrableOn_univ.mp (hc1.continuousOn.integrableOn_of_subset_isCompact
        isCompact_univ MeasurableSet.univ subset_rfl (measure_ne_top μ Set.univ))
    have hi2 : Integrable (fun g : G => h ((g * g₀) • z)) μ :=
      integrableOn_univ.mp (hc2.continuousOn.integrableOn_of_subset_isCompact
        isCompact_univ MeasurableSet.univ subset_rfl (measure_ne_top μ Set.univ))
    have hfun : (fun g : G => h (g • z) - h (g₀ • (g • z))) =
        fun g : G => h (g • z) - h ((g * g₀) • z) := by
      funext g
      rw [smul_smul, mul_comm]
    change ∫ g : G, (h (g • z) - h (g₀ • (g • z))) ∂μ = 0
    rw [hfun, integral_sub hi1 hi2, integral_mul_right_eq_self (fun g : G => h (g • z)) g₀,
      sub_self]
  have hnonvan : ∀ x : X, x ∉ Fix →
      ∃ g ∈ OMA.S_mo_184400.OrbitOdd (X := X) μ, g x ≠ 0 := by
    intro x hx
    simp only [Fix, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨g₀, hg₀⟩ := hx
    obtain ⟨h₀, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := g₀ • x)) (isClosed_singleton (x := x))
      (Set.disjoint_singleton.mpr hg₀)
    let h : C(X, ℂ) := ⟨fun z => (h₀ z : ℂ), Complex.continuous_ofReal.comp h₀.continuous⟩
    let g : C(X, ℂ) := ⟨fun z => h z - h (g₀ • z),
      h.continuous.sub (h.continuous.comp (continuous_const_smul g₀))⟩
    refine ⟨g, hdiff_mem h g₀, ?_⟩
    have hx1 : h₀ x = 1 := h1 (Set.mem_singleton x)
    have hx0 : h₀ (g₀ • x) = 0 := h0 (Set.mem_singleton (g₀ • x))
    change (h₀ x : ℂ) - (h₀ (g₀ • x) : ℂ) ≠ 0
    rw [hx1, hx0]
    norm_num
  have hsep : ∀ x y : X, x ≠ y → x ∉ Fix →
      ∃ g ∈ OMA.S_mo_184400.OrbitOdd (X := X) μ, g x ≠ g y := by
    intro x y hxy hx
    simp only [Fix, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨g₀, hg₀⟩ := hx
    let S : Set X := ({g₀ • x, y, g₀ • y} : Set X) \ {x}
    have hS_fin : S.Finite :=
      (((Set.finite_singleton (g₀ • y)).insert y).insert (g₀ • x)).subset Set.sdiff_subset
    have hS_closed : IsClosed S := hS_fin.isClosed
    have hdisj : Disjoint S {x} := Set.disjoint_sdiff_left
    obtain ⟨h₀, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
      hS_closed (isClosed_singleton (x := x)) hdisj
    let h : C(X, ℂ) := ⟨fun z => (h₀ z : ℂ), Complex.continuous_ofReal.comp h₀.continuous⟩
    let g : C(X, ℂ) := ⟨fun z => h z - h (g₀ • z),
      h.continuous.sub (h.continuous.comp (continuous_const_smul g₀))⟩
    refine ⟨g, hdiff_mem h g₀, ?_⟩
    have hx1 : h₀ x = 1 := h1 (Set.mem_singleton x)
    have hgx0 : h₀ (g₀ • x) = 0 := h0 ⟨Set.mem_insert _ _, hg₀⟩
    have hy0 : h₀ y = 0 := h0 ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), hxy.symm⟩
    have hgx_val : g x = 1 := by
      change (h₀ x : ℂ) - (h₀ (g₀ • x) : ℂ) = 1
      rw [hx1, hgx0]
      norm_num
    rw [hgx_val]
    by_cases hgy : g₀ • y = x
    · have hgy_val : g y = -1 := by
        change (h₀ y : ℂ) - (h₀ (g₀ • y) : ℂ) = -1
        rw [hy0, hgy, hx1]
        norm_num
      rw [hgy_val]
      norm_num
    · have hgy0 : h₀ (g₀ • y) = 0 :=
        h0 ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hgy⟩
      have hgy_val : g y = 0 := by
        change (h₀ y : ℂ) - (h₀ (g₀ • y) : ℂ) = 0
        rw [hy0, hgy0]
        norm_num
      rw [hgy_val]
      norm_num
  let B : StarSubalgebra ℂ C(X, ℂ) :=
    { carrier := {g : C(X, ℂ) | ∃ a ∈ A₀, ∃ c : ℂ, g = a + c • (1 : C(X, ℂ))}
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, c₁, rfl⟩ ⟨a₂, ha₂, c₂, rfl⟩
        refine ⟨a₁ * a₂ + c₁ • a₂ + c₂ • a₁,
          add_mem (add_mem (mul_mem ha₁ ha₂) (SMulMemClass.smul_mem c₁ ha₂))
            (SMulMemClass.smul_mem c₂ ha₁),
          c₁ * c₂, ?_⟩
        ext x; simp; ring
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, c₁, rfl⟩ ⟨a₂, ha₂, c₂, rfl⟩
        refine ⟨a₁ + a₂, add_mem ha₁ ha₂, c₁ + c₂, ?_⟩
        ext x; simp; ring
      algebraMap_mem' := fun c => ⟨0, zero_mem _, c, by ext x; simp⟩
      star_mem' := by
        rintro _ ⟨a, ha, c, rfl⟩
        refine ⟨star a, hA₀_star a ha, star c, ?_⟩
        ext x; simp }
  apply Set.Subset.antisymm
  · exact closure_minimal hA₀_sub hI_closed
  · intro f hf
    by_cases hFix : Fix.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hFix
      let r : Setoid X :=
        { r := fun x y => x = y ∨ (x ∈ Fix ∧ y ∈ Fix)
          iseqv := ⟨fun _ => Or.inl rfl,
            fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
            fun h₁ h₂ => h₁.elim (fun h => h ▸ h₂) fun h₁ =>
              h₂.elim (fun h => h ▸ Or.inr h₁) fun h₂ => Or.inr ⟨h₁.1, h₂.2⟩⟩ }
      let Y := Quotient r
      let π : C(X, Y) := ⟨Quotient.mk r, continuous_coinduced_rng⟩
      let B_Y : StarSubalgebra ℂ C(Y, ℂ) :=
        { carrier := {h : C(Y, ℂ) | h.comp π ∈ B}
          mul_mem' := fun {h₁ h₂} hh₁ hh₂ => B.mul_mem hh₁ hh₂
          add_mem' := fun {h₁ h₂} hh₁ hh₂ => B.add_mem hh₁ hh₂
          algebraMap_mem' := fun c => by
            have heq : (algebraMap ℂ C(Y, ℂ) c).comp π = algebraMap ℂ C(X, ℂ) c := by
              ext x; rfl
            rw [Set.mem_ofPred_eq, heq]
            exact B.algebraMap_mem c
          star_mem' := fun {h} hh => by
            show (star h).comp π ∈ B
            rw [show (star h).comp π = star (h.comp π) by ext x; rfl]
            exact star_mem hh }
      have hB_Y_sep : B_Y.SeparatesPoints := by
        intro y₁ y₂ hy
        obtain ⟨x₁, rfl⟩ := Quotient.exists_rep y₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep y₂
        have hnr : ¬ r.r x₁ x₂ := fun hr => hy (Quotient.sound hr)
        have hne : x₁ ≠ x₂ := fun h => hnr (Or.inl h)
        have hnotboth : ¬ (x₁ ∈ Fix ∧ x₂ ∈ Fix) := fun h => hnr (Or.inr h)
        have hlift_sep : ∃ g ∈ OMA.S_mo_184400.OrbitOdd (X := X) μ, g x₁ ≠ g x₂ := by
          by_cases hx1 : x₁ ∈ Fix
          · have hx2 : x₂ ∉ Fix := fun hx2 => hnotboth ⟨hx1, hx2⟩
            obtain ⟨g, hg, hgx⟩ := hsep x₂ x₁ hne.symm hx2
            exact ⟨g, hg, hgx.symm⟩
          · exact hsep x₁ x₂ hne hx1
        obtain ⟨g, hg, hgx⟩ := hlift_sep
        have hg_resp : ∀ a b : X, r.r a b → g a = g b := by
          intro a b hab
          rcases hab with rfl | ⟨ha, hb⟩
          · rfl
          · rw [hOdd_sub hg a ha, hOdd_sub hg b hb]
        let gY : C(Y, ℂ) := ⟨@Quotient.lift _ _ r g hg_resp, continuous_coinduced_dom.mpr g.continuous⟩
        have hgY_mem : gY ∈ B_Y := by
          change gY.comp π ∈ B
          have hcomp : gY.comp π = g := by ext x; rfl
          rw [hcomp]
          exact ⟨g, NonUnitalAlgebra.subset_adjoin ℂ hg, 0, by simp⟩
        exact ⟨gY, ⟨gY, hgY_mem, rfl⟩, hgx⟩
      have hSW := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
        B_Y hB_Y_sep
      have hf_resp : ∀ a b : X, r.r a b → f a = f b := by
        intro a b hab
        rcases hab with rfl | ⟨ha, hb⟩
        · rfl
        · rw [hf a ha, hf b hb]
      let fY : C(Y, ℂ) := ⟨@Quotient.lift _ _ r f hf_resp, continuous_coinduced_dom.mpr f.continuous⟩
      have hfY_cl : fY ∈ closure (B_Y : Set C(Y, ℂ)) := by
        rw [← B_Y.topologicalClosure_coe, hSW]
        trivial
      have hcomp_cont : Continuous (fun h : C(Y, ℂ) => h.comp π) := by
        rw [Metric.continuous_iff]
        intro h₁ ε hε
        refine ⟨ε, hε, fun h₂ hdist => ?_⟩
        rw [dist_eq_norm] at hdist ⊢
        have hle : ‖h₂.comp π - h₁.comp π‖ ≤ ‖h₂ - h₁‖ := by
          rw [ContinuousMap.norm_le _ (norm_nonneg _)]
          intro x
          exact (h₂ - h₁).norm_coe_le_norm (π x)
        exact lt_of_le_of_lt hle hdist
      have hf_cl_B : f ∈ closure (B : Set C(X, ℂ)) := by
        have h1 : fY.comp π ∈ (fun h : C(Y, ℂ) => h.comp π) '' closure (B_Y : Set C(Y, ℂ)) :=
          ⟨fY, hfY_cl, rfl⟩
        have h2 : fY.comp π ∈ closure ((fun h : C(Y, ℂ) => h.comp π) '' (B_Y : Set C(Y, ℂ))) :=
          image_closure_subset_closure_image hcomp_cont h1
        have h3 : (fun h : C(Y, ℂ) => h.comp π) '' (B_Y : Set C(Y, ℂ)) ⊆ (B : Set C(X, ℂ)) := by
          rintro _ ⟨h, hh, rfl⟩; exact hh
        have hcomp : fY.comp π = f := by ext x; rfl
        rw [← hcomp]
        exact closure_mono h3 h2
      rw [Metric.mem_closure_iff] at hf_cl_B ⊢
      intro ε hε
      obtain ⟨g, ⟨a, ha, c, rfl⟩, hdist⟩ := hf_cl_B (ε / 2) (half_pos hε)
      refine ⟨a, ha, ?_⟩
      have hc_le : ‖c‖ ≤ dist f (a + c • (1 : C(X, ℂ))) := by
        rw [dist_eq_norm]
        have heval := (f - (a + c • (1 : C(X, ℂ)))).norm_coe_le_norm x₀
        have hfx₀ : f x₀ = 0 := hf x₀ hx₀
        have hax₀ : a x₀ = 0 := hA₀_sub ha x₀ hx₀
        simpa only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, hfx₀, hax₀, zero_add, zero_sub, norm_neg, smul_eq_mul,
          mul_one] using heval
      have hc1_le : ‖c • (1 : C(X, ℂ))‖ ≤ ‖c‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg c)]
        intro x
        simp
      have htri : dist f a ≤ dist f (a + c • (1 : C(X, ℂ))) + ‖c • (1 : C(X, ℂ))‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : f - a = (f - (a + c • (1 : C(X, ℂ)))) + c • (1 : C(X, ℂ)) := by
          ext x; simp; ring
        rw [heq]
        exact norm_add_le _ _
      linarith
    · have hFix_empty : ∀ x : X, x ∉ Fix := fun x hx => hFix ⟨x, hx⟩
      have hB_sep : B.SeparatesPoints := by
        intro x₁ x₂ hne
        obtain ⟨g, hg, hgx⟩ := hsep x₁ x₂ hne (hFix_empty x₁)
        exact ⟨g, ⟨g, ⟨g, NonUnitalAlgebra.subset_adjoin ℂ hg, 0, by simp⟩, rfl⟩, hgx⟩
      have hSW := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
        B hB_sep
      let gChoice : X → C(X, ℂ) := fun x => Classical.choose (hnonvan x (hFix_empty x))
      have hg_mem : ∀ x : X, gChoice x ∈ OMA.S_mo_184400.OrbitOdd (X := X) μ :=
        fun x => (Classical.choose_spec (hnonvan x (hFix_empty x))).1
      have hg_ne : ∀ x : X, gChoice x x ≠ 0 :=
        fun x => (Classical.choose_spec (hnonvan x (hFix_empty x))).2
      let U : X → Set X := fun x => {z : X | 0 < ((gChoice x * star (gChoice x)) z).re}
      have hU_open : ∀ x : X, IsOpen (U x) := fun x =>
        isOpen_lt continuous_const
          (Complex.continuous_re.comp (gChoice x * star (gChoice x)).continuous)
      have hcover : (Set.univ : Set X) ⊆ ⋃ x : X, U x := by
        intro x _
        refine Set.mem_iUnion.mpr ⟨x, ?_⟩
        change 0 < (gChoice x x * star (gChoice x x)).re
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_pos.mpr (hg_ne x)
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
      let u : C(X, ℂ) := ∑ x ∈ s, gChoice x * star (gChoice x)
      have hu_mem : u ∈ A₀ :=
        sum_mem fun x _ =>
          mul_mem (NonUnitalAlgebra.subset_adjoin ℂ (hg_mem x))
            (hA₀_star _ (NonUnitalAlgebra.subset_adjoin ℂ (hg_mem x)))
      have hu_ne : ∀ z : X, u z ≠ 0 := by
        intro z
        have hz_mem : z ∈ ⋃ x ∈ s, U x := hs (Set.mem_univ z)
        simp only [Set.mem_iUnion] at hz_mem
        obtain ⟨x₀, hx₀s, hx₀z⟩ := hz_mem
        have hpos_term : 0 < ((gChoice x₀ * star (gChoice x₀)) z).re := hx₀z
        have hnonneg : ∀ x ∈ s, 0 ≤ ((gChoice x * star (gChoice x)) z).re := by
          intro x _
          change 0 ≤ (gChoice x z * star (gChoice x z)).re
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg _
        have hre_pos : 0 < (u z).re := by
          have hsum_eq : (u z).re = ∑ x ∈ s, ((gChoice x * star (gChoice x)) z).re := by
            simp only [u, ContinuousMap.coe_sum, Finset.sum_apply, Complex.re_sum]
          rw [hsum_eq]
          exact lt_of_lt_of_le hpos_term (Finset.single_le_sum hnonneg hx₀s)
        intro hzero
        rw [hzero, Complex.zero_re] at hre_pos
        exact lt_irrefl 0 hre_pos
      let q : C(X, ℂ) := ⟨fun z => f z / u z, f.continuous.div u.continuous hu_ne⟩
      have hq_cl : q ∈ closure (B : Set C(X, ℂ)) := by
        rw [← B.topologicalClosure_coe, hSW]
        trivial
      have hmul_sub : (fun h : C(X, ℂ) => u * h) '' (B : Set C(X, ℂ)) ⊆ (A₀ : Set C(X, ℂ)) := by
        rintro _ ⟨_, ⟨a, ha, c, rfl⟩, rfl⟩
        refine SetLike.mem_coe.mpr ?_
        convert add_mem (mul_mem hu_mem ha) (SMulMemClass.smul_mem c hu_mem) using 1
        ext z; simp; ring
      have huf : u * q = f := by
        ext z
        exact mul_div_cancel₀ (f z) (hu_ne z)
      rw [← huf]
      exact closure_mono hmul_sub
        (image_closure_subset_closure_image (continuous_const_mul u) ⟨q, hq_cl, rfl⟩)
