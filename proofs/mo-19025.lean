import OMAStatements.S_mo_19025

namespace OMA.X_mo_19025

open Set Function

private abbrev P := ↥(Ici (0 : ℝ))

private theorem not_homeomorphic : ¬ Nonempty (ℝ ≃ₜ P) := by
  rintro ⟨e⟩
  let o : P := ⟨0,by simp⟩
  let b := e.symm o
  let U : Set P := Subtype.val ⁻¹' Ioi (0 : ℝ)
  have hU : IsPreconnected U := by
    have hc : IsPreconnected ((fun x : ℝ => (⟨max x 0, mem_Ici.mpr (le_max_right _ _)⟩ : P)) '' Ioi 0) :=
      isPreconnected_Ioi.image _ ((continuous_id.max continuous_const).subtype_mk _).continuousOn
    convert hc using 1
    ext x
    constructor
    · intro hx
      exact ⟨x.val,hx,Subtype.ext (max_eq_left x.property)⟩
    · rintro ⟨y,hy,rfl⟩
      exact (mem_Ioi.mp hy).trans_le (le_max_left _ _)
  have hI := (hU.image e.symm e.symm.continuous.continuousOn).ordConnected
  have mem (r : ℝ) (hr : r ≠ b) : r ∈ e.symm '' U := by
    refine ⟨e r,?_,e.symm_apply_apply r⟩
    have hh : 0 ≤ (e r).val := (e r).property
    change 0 < (e r).val
    apply lt_of_le_of_ne hh
    intro he
    apply hr
    have he' : e r = o := Subtype.ext he.symm
    simpa [b] using congrArg e.symm he'
  have hb : b ∈ e.symm '' U := hI.out
    (mem (b-1) (by linarith)) (mem (b+1) (by linarith))
    (show b ∈ Icc (b-1) (b+1) from ⟨by linarith,by linarith⟩)
  obtain ⟨y,hy,hyb⟩ := hb
  have he : y = o := e.symm.injective hyb
  rw [he] at hy
  exact (lt_irrefl (0 : ℝ)) hy

theorem result : type_of% @OMA.S_mo_19025.main := by
  haveI : LocallyCompactSpace P := isClosed_Ici.locallyCompactSpace
  haveI : ContractibleSpace P := (convex_Ici (0 : ℝ)).contractibleSpace ⟨0,by simp⟩
  let f : C(ℝ,P) := ⟨fun x => ⟨|x|,mem_Ici.mpr (abs_nonneg _)⟩, continuous_abs.subtype_mk _⟩
  let g : C(P,ℝ) := ⟨fun x => x.val * Real.cos (x.val * Real.pi),
    continuous_subtype_val.mul (Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const))⟩
  have sf : Surjective f := fun x => ⟨x.val,Subtype.ext (abs_of_nonneg x.property)⟩
  have sf' : Surjective (⇑g) := by
    have hP : IsPreconnected (univ : Set P) := isPreconnected_univ
    have hR : (range g).OrdConnected := by
      simpa using (hP.image g g.continuous.continuousOn).ordConnected
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    let p : P := ⟨(2*n : ℕ),by apply mem_Ici.mpr; positivity⟩
    let q : P := ⟨(2*n+1 : ℕ),by apply mem_Ici.mpr; positivity⟩
    have hp : g p = (2*n : ℕ) := by
      change (↑(2*n : ℕ) : ℝ) * Real.cos (↑(2*n : ℕ) * Real.pi) = _
      rw [Real.cos_nat_mul_pi, (even_two.mul_right n).neg_one_pow, mul_one]
    have hq : g q = -(↑(2*n+1 : ℕ) : ℝ) := by
      change (↑(2*n+1 : ℕ) : ℝ) * Real.cos (↑(2*n+1 : ℕ) * Real.pi) = _
      have ho : Odd (2*n+1) := ⟨n,by ring⟩
      rw [Real.cos_nat_mul_pi,ho.neg_one_pow,mul_neg_one]
    apply hR.out (mem_range_self q) (mem_range_self p)
    rw [hq,hp]
    push_cast
    have h₀ := le_abs_self x
    have h₁ : -|x| ≤ x := (abs_le.mp (le_refl |x|)).1
    exact ⟨by linarith,by linarith⟩
  have hom (X : Type) [TopologicalSpace X] [ContractibleSpace X] (u : C(X,X)) :
      u.Homotopic (ContinuousMap.id X) := by
    obtain ⟨a,ha⟩ := id_nullhomotopic X
    exact (show u.Homotopic (ContinuousMap.const X a) by simpa using ContinuousMap.Homotopic.comp ha (ContinuousMap.Homotopic.refl u)).trans ha.symm
  refine ⟨ℝ,P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    f,g,hom _ _,hom _ _,?_,?_⟩
  · rintro ⟨N,N',h,_⟩
    have hh := h 1 ((sf'.comp sf).iterate N (1 : ℝ) : ∃ x, ((⇑g ∘ ⇑f)^[N]) x = 1)
    change |(1 : ℝ)| * Real.cos (|(1 : ℝ)| * Real.pi) = 1 at hh
    norm_num at hh
  · have hL : (⋂ n : ℕ, range ((⇑g ∘ ⇑f)^[n+1])) = univ := by
      simp only [range_eq_univ.2 ((sf'.comp sf).iterate _),iInter_univ]
    have hR : (⋂ n : ℕ, range ((⇑f ∘ ⇑g)^[n+1])) = univ := by
      simp only [range_eq_univ.2 ((sf.comp sf').iterate _),iInter_univ]
    rw [hL,hR]
    rintro ⟨e⟩
    exact not_homeomorphic ⟨(Homeomorph.Set.univ ℝ).symm.trans (e.trans (Homeomorph.Set.univ P))⟩

end OMA.X_mo_19025

theorem OMA.solution : type_of% @OMA.S_mo_19025.main := OMA.X_mo_19025.result
