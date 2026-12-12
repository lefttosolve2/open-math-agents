import OMAStatements.S_mo_475027
open OMA.S_mo_475027 Set
open scoped BoundedContinuousFunction

private lemma step {W I : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (f g : I → ℝ → W) (hc : IsCompact (closure (Values f)))
    (hg : Modulus g) (hd : ∀ i t, t ∈ T → HasDerivWithinAt (f i) (g i t) T t) :
    IsCompact (closure (Values g)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hm⟩ := hg (ε/2) (by positivity)
  let h := min (δ/2) 1
  have hh : 0 < h := lt_min (by linarith) zero_lt_one
  have hl : h ≤ 1 := min_le_right _ _
  have hlt : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let Q : W × W → W := fun z => h⁻¹ • (z.2 - z.1)
  have hq : IsCompact (Q '' (closure (Values f) ×ˢ closure (Values f))) :=
    (hc.prod hc).image (by unfold Q; fun_prop)
  obtain ⟨A,hfin,hnet⟩ := Metric.totallyBounded_iff.mp hq.totallyBounded (ε/2) (by positivity)
  refine ⟨A,hfin,?_⟩
  rintro _ ⟨i,x,hx,rfl⟩
  -- Clamp the interval to [0,1], keeping the step length fixed even at endpoints.
  let a := max 0 (x-h)
  let b := a+h
  have ha : 0 ≤ a := le_max_left _ _
  have ha1 : a ≤ 1-h := max_le (by linarith) (by linarith [hx.2])
  have hb : b ≤ 1 := by unfold b; linarith
  have hab : a ≤ b := by unfold b; linarith
  have hax : a ≤ x := max_le hx.1 (by linarith)
  have hxb : x ≤ b := by unfold b; linarith [show x-h ≤ a from le_max_right _ _]
  have hsub : Icc a b ⊆ T := Icc_subset_Icc ha hb
  let v := g i x
  let G := fun s : ℝ => f i s - s • v
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt G (g i s - v) (Icc a b) s := by
    intro s hs
    have hv : HasDerivAt (fun y : ℝ => y • v) v s := by
      simpa using (hasDerivAt_id' s).smul_const v
    exact ((hd i s (hsub hs)).mono hsub).sub hv.hasDerivWithinAt
  have hbound : ∀ s ∈ Ico a b, ‖g i s - v‖ ≤ ε/2 := by
    intro s hs
    apply le_of_lt
    apply hm i s x (hsub (Ico_subset_Icc_self hs)) hx
    rw [abs_lt]
    constructor <;> linarith [hs.1,hs.2,show b = a+h from rfl]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (right_mem_Icc.mpr hab)
  have eq : G b - G a = h • (Q (f i a, f i b) - v) := by
    change f i b - b • v - (f i a - a • v) = h • (h⁻¹ • (f i b - f i a) - v)
    rw [smul_sub h, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    unfold b
    module
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hh, show b-a = h by unfold b; ring] at hmv
  have hdist : dist (g i x) (Q (f i a, f i b)) ≤ ε/2 := by
    rw [dist_comm, dist_eq_norm]
    apply le_of_mul_le_mul_left _ hh
    change h * ‖Q (f i a, f i b) - v‖ ≤ h * (ε/2)
    linarith
  have hmem : Q (f i a, f i b) ∈ Q '' (closure (Values f) ×ˢ closure (Values f)) :=
    ⟨(f i a,f i b),⟨subset_closure ⟨i,a,⟨ha,hab.trans hb⟩,rfl⟩,
      subset_closure ⟨i,b,⟨ha.trans hab,hb⟩,rfl⟩⟩,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hnet hmem)
  obtain ⟨hA,hball⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hA,?_⟩⟩
  rw [Metric.mem_ball] at hball ⊢
  exact (dist_triangle _ (Q (f i a, f i b)) _).trans_lt (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_475027.main := by
  intro W I _ _ _ m F h₀ hm hd J hJ
  have vals (j : ℕ) (hj : j ≤ m) : IsCompact (closure (Values (F j))) := by
    induction j with
    | zero => exact h₀
    | succ j ih => exact step _ _ (ih (by omega)) (hm _ hj) (hd j hj)
  let K := fun j : Fin (m+1) => closure (range fun i => J i j)
  have hk (j : Fin (m+1)) : IsCompact (K j) := by
    have hj := Nat.le_of_lt_succ j.isLt
    apply BoundedContinuousFunction.arzela_ascoli _ (vals j.val hj)
    · rintro _ x ⟨i,rfl⟩
      exact subset_closure ⟨i,x.val,x.property,(hJ i j x).symm⟩
    · intro x₀
      apply Metric.equicontinuousAt_iff.mpr
      intro ε he
      obtain ⟨δ,hδ,h⟩ := hm j.val hj ε he
      refine ⟨δ,hδ,?_⟩
      rintro x hx ⟨_,i,rfl⟩
      change dist (J i j x₀) (J i j x) < ε
      rw [hJ,hJ,dist_eq_norm]
      apply h i _ _ x₀.property x.property
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hx
  have hc := isCompact_univ_pi hk
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨i,rfl⟩ j _
  exact subset_closure ⟨i,rfl⟩
