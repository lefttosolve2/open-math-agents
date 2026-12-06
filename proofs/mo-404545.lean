import OMAStatements.S_mo_404545
import Mathlib

open OMA.S_mo_404545

theorem OMA.solution : type_of% @OMA.S_mo_404545.main := by
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [P] <;> fun_prop
  have hleft : Function.LeftInverse P F := by
    intro q
    ext i
    fin_cases i <;> simp [P, F]
  have hzero : (0 : G) ∈ Set.range F := by
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp [F]
  have hnon : ∃ p ∈ Set.range F, p + p ∉ Set.range F := by
    let p : G := F ![0, 0, 1, 0]
    refine ⟨p, ⟨![0, 0, 1, 0], rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have h2 : q 2 = 2 := by
      have h := congrFun hq 2
      simp [p, F] at h
      norm_num at h
      exact h
    have h4 : q 2 ^ 2 = 2 := by
      have h := congrFun hq 4
      simp [p, F] at h
      norm_num at h
      exact h
    rw [h2] at h4
    norm_num at h4
  have rank₁ : ∀ p : G, Module.finrank ℝ (Sigma₁ p) = 2 := by
    intro p
    let v : Fin 2 → G := ![coordVec 0, coordVec 1]
    have hv : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      · simpa [v, Fin.sum_univ_two, coordVec] using congrFun hg 0
      · simpa [v, Fin.sum_univ_two, coordVec] using congrFun hg 1
    have hrange : Set.range v = {coordVec 0, coordVec 1} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [v]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, by simp [v]⟩
        · exact ⟨1, by simp [v]⟩
    change Module.finrank ℝ (Submodule.span ℝ {coordVec 0, coordVec 1}) = 2
    rw [← hrange, finrank_span_eq_card hv]
    simp
  have rank₂ : ∀ p : G, Module.finrank ℝ (Sigma₂ p) = 2 := by
    intro p
    let w : G := coordVec 2 + (2 * p 2) • coordVec 4
    let v : Fin 2 → G := ![w, coordVec 3]
    have hv : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      · simpa [v, w, Fin.sum_univ_two, coordVec] using congrFun hg 2
      · simpa [v, w, Fin.sum_univ_two, coordVec] using congrFun hg 3
    have hrange : Set.range v = {w, coordVec 3} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [v]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, by simp [v]⟩
        · exact ⟨1, by simp [v]⟩
    change Module.finrank ℝ (Submodule.span ℝ {w, coordVec 3}) = 2
    rw [← hrange, finrank_span_eq_card hv]
    simp
  have hdisjoint (q : H) : Sigma₁ (F q) ⊓ Sigma₂ (F q) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx.1
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hx.2
    have heq := hab.trans hcd.symm
    have hc : c = 0 := by
      simpa [coordVec] using (congrFun heq 2).symm
    have hd : d = 0 := by
      simpa [coordVec] using (congrFun heq 3).symm
    subst c
    subst d
    simpa using hcd.symm
  have hrange_eq (q : H) :
      LinearMap.range (fderiv ℝ F q).toLinearMap =
        Sigma₁ (F q) ⊔ Sigma₂ (F q) := by
    let L : H →L[ℝ] G := ContinuousLinearMap.pi ![
      ContinuousLinearMap.proj 0,
      ContinuousLinearMap.proj 1,
      ContinuousLinearMap.proj 2,
      ContinuousLinearMap.proj 3,
      (2 * q 2) • ContinuousLinearMap.proj 2]
    have hL_apply (h : H) :
        L h = ![h 0, h 1, h 2, h 3, (2 * q 2) * h 2] := by
      ext i
      fin_cases i <;> simp [L]
    have hL : HasFDerivAt F L q := by
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · convert (ContinuousLinearMap.proj (0 : Fin 4) : H →L[ℝ] ℝ).hasFDerivAt using 1 <;>
          ext h <;> simp [F, L]
      · convert (ContinuousLinearMap.proj (1 : Fin 4) : H →L[ℝ] ℝ).hasFDerivAt using 1 <;>
          ext h <;> simp [F, L]
      · convert (ContinuousLinearMap.proj (2 : Fin 4) : H →L[ℝ] ℝ).hasFDerivAt using 1 <;>
          ext h <;> simp [F, L]
      · convert (ContinuousLinearMap.proj (3 : Fin 4) : H →L[ℝ] ℝ).hasFDerivAt using 1 <;>
          ext h <;> simp [F, L]
      · have hp : HasFDerivAt (fun x : H => x 2)
            (ContinuousLinearMap.proj 2) q :=
          (ContinuousLinearMap.proj (2 : Fin 4) : H →L[ℝ] ℝ).hasFDerivAt
        convert hp.mul hp using 1 <;> ext h <;> simp [F, L, pow_two] <;> ring
    rw [hL.fderiv]
    apply le_antisymm
    · rintro x ⟨h, rfl⟩
      have he0 : coordVec 0 ∈ Sigma₁ (F q) :=
        Submodule.subset_span (by simp)
      have he1 : coordVec 1 ∈ Sigma₁ (F q) :=
        Submodule.subset_span (by simp)
      have hw : coordVec 2 + (2 * q 2) • coordVec 4 ∈ Sigma₂ (F q) := by
        apply Submodule.subset_span
        simp [F]
      have he3 : coordVec 3 ∈ Sigma₂ (F q) :=
        Submodule.subset_span (by simp)
      have hy : h 0 • coordVec 0 + h 1 • coordVec 1 ∈ Sigma₁ (F q) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
      have hz : h 2 • (coordVec 2 + (2 * q 2) • coordVec 4) +
          h 3 • coordVec 3 ∈ Sigma₂ (F q) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ he3)
      have hdecomp : L h =
          (h 0 • coordVec 0 + h 1 • coordVec 1) +
            (h 2 • (coordVec 2 + (2 * q 2) • coordVec 4) + h 3 • coordVec 3) := by
        rw [hL_apply]
        ext i
        fin_cases i <;> simp [coordVec] <;> ring
      have hmem : L h ∈ Sigma₁ (F q) ⊔ Sigma₂ (F q) := by
        rw [hdecomp]
        exact Submodule.add_mem _
          ((show Sigma₁ (F q) ≤ Sigma₁ (F q) ⊔ Sigma₂ (F q) from le_sup_left) hy)
          ((show Sigma₂ (F q) ≤ Sigma₁ (F q) ⊔ Sigma₂ (F q) from le_sup_right) hz)
      exact hmem
    · refine sup_le ?_ ?_
      · refine Submodule.span_le.mpr ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · refine ⟨![1, 0, 0, 0], ?_⟩
          change L ![1, 0, 0, 0] = coordVec 0
          ext i
          fin_cases i <;> simp [hL_apply, coordVec]
        · refine ⟨![0, 1, 0, 0], ?_⟩
          change L ![0, 1, 0, 0] = coordVec 1
          ext i
          fin_cases i <;> simp [hL_apply, coordVec]
      · refine Submodule.span_le.mpr ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · refine ⟨![0, 0, 1, 0], ?_⟩
          change L ![0, 0, 1, 0] =
            coordVec 2 + (2 * F q 2) • coordVec 4
          ext i
          fin_cases i <;> simp [hL_apply, coordVec, F]
        · refine ⟨![0, 0, 0, 1], ?_⟩
          change L ![0, 0, 0, 1] = coordVec 3
          ext i
          fin_cases i <;> simp [hL_apply, coordVec]
  have hortho (q : H) :
      ∀ u ∈ Sigma₁ (F q), ∀ v ∈ Sigma₂ (F q), dot u v = 0 := by
    intro u hu v hv
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hv
    subst u
    subst v
    simp [dot, Fin.sum_univ_five, coordVec] <;> ring
  refine ⟨hF, hP, hleft, hzero, hnon, ?_, ?_, ?_⟩
  · intro q
    exact ⟨rank₁ _, rank₂ _, hdisjoint q, hrange_eq q, hortho q⟩
  · intro _ _ _ _ _ _ _
    rfl
  · intro γ hγ hγ0 _hrange htan t ht
    have hγdiff : DifferentiableOn ℝ γ (Set.Icc (0 : ℝ) 1) :=
      hγ.differentiableOn (by simp)
    let β : ℝ → ℝ := fun x => γ x 2
    have hβcomp : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivWithinAt β
          ((ContinuousLinearMap.proj (2 : Fin 5) : G →L[ℝ] ℝ).comp
            (fderivWithin ℝ γ (Set.Icc (0 : ℝ) 1) x))
          (Set.Icc (0 : ℝ) 1) x := by
      intro x hx
      simpa [β, Function.comp_def] using
        (ContinuousLinearMap.proj (2 : Fin 5) : G →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
          x (hγdiff x hx).hasFDerivWithinAt
    have hβdiff : DifferentiableOn ℝ β (Set.Icc (0 : ℝ) 1) := by
      intro x hx
      exact (hβcomp x hx).differentiableWithinAt
    have hβfderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        fderivWithin ℝ β (Set.Icc (0 : ℝ) 1) x = 0 := by
      intro x hx
      have hz : (derivWithin γ (Set.Icc (0 : ℝ) 1) x) 2 = 0 := by
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (htan x hx)
        simpa [coordVec] using (congrFun hab 2).symm
      have heq := (hβcomp x hx).fderivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)
      rw [heq]
      apply ContinuousLinearMap.ext
      intro z
      change (fderivWithin ℝ γ (Set.Icc (0 : ℝ) 1) x z) 2 = 0
      have hmap := (fderivWithin ℝ γ (Set.Icc (0 : ℝ) 1) x).map_smul z (1 : ℝ)
      have hmap2 := congrFun hmap 2
      simp only [smul_eq_mul, mul_one, Pi.smul_apply] at hmap2
      rw [hmap2]
      change z * derivWithin γ (Set.Icc (0 : ℝ) 1) x 2 = 0
      rw [hz, mul_zero]
    have hconst : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, β x = β y := by
      intro x hx y hy
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
        hβdiff hβfderiv hx hy
    have hγt2 : γ t 2 = 0 := by
      calc
        γ t 2 = β t := rfl
        _ = β 0 := hconst t ht 0 (by simp)
        _ = γ 0 2 := rfl
        _ = 0 := by simpa using congrFun hγ0 2
    simp [Sigma₂, hγt2]
