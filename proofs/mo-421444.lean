import OMAStatements.S_mo_421444

open Set MeasureTheory

namespace AumannFrankWolfe

section Selection

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

noncomputable section

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem better_info (ℓ : E →L[ℝ] ℝ) (f g : Ω → E) (ω : Ω) :
    (better ℓ f g ω = f ω ∨ better ℓ f g ω = g ω) ∧
      ℓ (better ℓ f g ω) ≤ ℓ (f ω) ∧ ℓ (better ℓ f g ω) ≤ ℓ (g ω) := by
  unfold better
  split
  · rename_i h
    exact ⟨Or.inr rfl,h,le_rfl⟩
  · rename_i h
    exact ⟨Or.inl rfl,le_rfl,le_of_not_ge h⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem selectMin_info (ℓ : E →L[ℝ] ℝ) (root : Ω → E)
    (others : List (Ω → E)) (ω : Ω) :
    selectMin ℓ root others ω ∈ values root others ω ∧
      ∀ v ∈ values root others ω, ℓ (selectMin ℓ root others ω) ≤ ℓ v := by
  induction others generalizing root with
  | nil => simp [selectMin,values]
  | cons next rest ih =>
    let b := better ℓ root next
    have loc := better_info ℓ root next ω
    have previous := ih b
    change selectMin ℓ b rest ω ∈ values root (next :: rest) ω ∧
      ∀ v ∈ values root (next :: rest) ω, ℓ (selectMin ℓ b rest ω) ≤ ℓ v
    constructor
    · obtain ⟨f,hf,eq⟩ := previous.1
      rcases List.mem_cons.mp hf with rfl | inRest
      · rcases loc.1 with r | r
        · exact ⟨root,List.mem_cons_self, r.symm.trans eq⟩
        · exact ⟨next,List.mem_cons_of_mem _ List.mem_cons_self,r.symm.trans eq⟩
      · exact ⟨f,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest),eq⟩
    · intro v hv
      obtain ⟨f,hf,eq⟩ := hv
      subst v
      have current := previous.2 (b ω) ⟨b,List.mem_cons_self,rfl⟩
      rcases List.mem_cons.mp hf with rfl | tail
      · exact current.trans loc.2.1
      rcases List.mem_cons.mp tail with rfl | h
      · exact current.trans loc.2.2
      · exact previous.2 (f ω) ⟨f,List.mem_cons_of_mem _ h,rfl⟩

omit [CompleteSpace E] in
theorem better_integrable (μ : Measure Ω) (ℓ : E →L[ℝ] ℝ) (f g : Ω → E)
    (hf : Measurable f ∧ Integrable f μ) (hg : Measurable g ∧ Integrable g μ) :
    Measurable (better ℓ f g) ∧ Integrable (better ℓ f g) μ := by
  let s := {ω | ℓ (g ω) ≤ ℓ (f ω)}
  have hs : MeasurableSet s :=
    measurableSet_le (ℓ.continuous.measurable.comp hg.1) (ℓ.continuous.measurable.comp hf.1)
  change Measurable (s.piecewise g f) ∧ Integrable (s.piecewise g f) μ
  exact ⟨hg.1.piecewise hs hf.1, Integrable.piecewise hs hg.2.integrableOn hf.2.integrableOn⟩

omit [CompleteSpace E] in
theorem selectMin_integrable (μ : Measure Ω) (ℓ : E →L[ℝ] ℝ)
    (root : Ω → E) (others : List (Ω → E))
    (hroot : Measurable root ∧ Integrable root μ)
    (good : ∀ v ∈ others, Measurable v ∧ Integrable v μ) :
    Measurable (selectMin ℓ root others) ∧ Integrable (selectMin ℓ root others) μ := by
  induction others generalizing root with
  | nil => exact hroot
  | cons next rest ih =>
    exact ih (better ℓ root next)
      (better_integrable μ ℓ root next hroot (good next List.mem_cons_self))
      (fun v hv => good v (List.mem_cons_of_mem _ hv))

theorem oracle_minimizes (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (hroot : Measurable root ∧ Integrable root μ)
    (good : ∀ v ∈ others, Measurable v ∧ Integrable v μ)
    (ℓ : E →L[ℝ] ℝ) :
    let s := ∫ ω, selectMin ℓ root others ω ∂μ
    s ∈ aumann μ root others ∧ ∀ x ∈ aumann μ root others, ℓ s ≤ ℓ x := by
  let chosen := selectMin ℓ root others
  have hchosen := (selectMin_integrable μ ℓ root others hroot good).2
  refine ⟨⟨chosen,hchosen,Filter.Eventually.of_forall fun ω =>
    subset_convexHull ℝ _ (selectMin_info ℓ root others ω).1,rfl⟩,?_⟩
  intro x hx
  obtain ⟨f,hf, hSelection,hx⟩ := hx
  rw [← hx, ← ℓ.integral_comp_comm hf, ← ℓ.integral_comp_comm hchosen]
  apply integral_mono_ae (ℓ.integrable_comp hchosen) (ℓ.integrable_comp hf)
  filter_upwards [hSelection] with ω hω
  have line : Convex ℝ (ℓ ⁻¹' Ici (ℓ (chosen ω))) :=
    (convex_Ici (ℓ (chosen ω))).linear_preimage ℓ.toLinearMap
  exact convexHull_min (selectMin_info ℓ root others ω).2 line hω


end

end Selection

end AumannFrankWolfe

namespace AumannFrankWolfe

noncomputable section

theorem step_range (t : ℕ) : 0 ≤ step t ∧ step t ≤ 1 := by
  have pos : 0 < (t:ℝ)+2 := by positivity
  constructor
  · exact div_nonneg (by norm_num) pos.le
  · unfold step
    exact (div_le_iff₀ pos).2 (by linarith [Nat.cast_nonneg (α:=ℝ) t])

theorem scalar_rate (gap : ℕ → ℝ) (C : ℝ) (C0 : 0 ≤ C)
    (recurrence : ∀ t, gap (t+1) ≤ (1-step t)*gap t+2*C/((t:ℝ)+2)^2) :
    ∀ t, gap (t+1) ≤ 2*C/((t:ℝ)+3) := by
  intro t
  induction t with
  | zero =>
    have first := recurrence 0
    norm_num [step] at first ⊢
    linarith
  | succ k ih =>
    let u : ℝ := (k:ℝ)+3
    have u0 : 0 < u := by positivity
    have next0 : 0 < u+1 := by positivity
    have factor : 0 ≤ 1-2/u := by
      have upper : 2/u ≤ 1 := by
        apply (div_le_iff₀ u0).2
        dsimp [u]
        linarith [Nat.cast_nonneg (α:=ℝ) k]
      linarith
    have first : gap (k+1+1) ≤ (1-2/u)*gap (k+1)+2*C/u^2 := by
      simpa only [step, Nat.cast_succ, u, add_assoc, show (1:ℝ)+2=3 by norm_num] using
        recurrence (k+1)
    have upper : (1-2/u)*(2*C/u)+2*C/u^2 ≤ 2*C/(u+1) := by
      have identity : (1-2/u)*(2*C/u)+2*C/u^2 = (2*C*(u-1))/u^2 := by
        field_simp [u0.ne']
        ring
      rw [identity]
      apply (div_le_div_iff₀ (pow_pos u0 2) next0).2
      nlinarith
    have result : gap (k+1+1) ≤ 2*C/(u+1) :=
      (first.trans (add_le_add (mul_le_mul_of_nonneg_left ih factor) le_rfl)).trans upper
    convert result using 1
    push_cast
    dsimp [u]
    ring

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fw_one_step
    (f : E → ℝ) (gradient : E → E →L[ℝ] ℝ) (x s opt : E) (L D γ ε : ℝ)
    (l0 : 0 ≤ L) (g0 : 0 ≤ γ)
    (diam : ‖s-x‖ ≤ D)
    (support : f x + gradient x (opt-x) ≤ f opt)
    (smooth : f (mix x s γ) ≤ f x + gradient x (mix x s γ-x) + L/2*‖mix x s γ-x‖^2)
    (oracle : gradient x s ≤ gradient x opt + ε) :
    f (mix x s γ) - f opt ≤ (1-γ)*(f x-f opt)+γ*ε+(L*D^2/2)*γ^2 := by
  have line : mix x s γ-x = γ • (s-x) := by
    rw [mix, sub_smul, one_smul, smul_sub]
    abel
  have distance : ‖mix x s γ-x‖ ≤ γ*D := by
    rw [line, norm_smul, Real.norm_of_nonneg g0]
    exact mul_le_mul_of_nonneg_left diam g0
  have sq : ‖mix x s γ-x‖^2 ≤ (γ*D)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) distance _
  have linear : gradient x (s-x) ≤ f opt - f x + ε := by
    rw [map_sub] at support ⊢
    linarith
  have first := mul_le_mul_of_nonneg_left linear g0
  have second := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ L/2)
  have smooth' := smooth
  rw [line, map_smul, smul_eq_mul] at smooth'
  rw [line] at second
  calc
    f (mix x s γ)-f opt ≤ f x+γ*(f opt-f x+ε)+(L/2)*(γ*D)^2-f opt := by linarith
    _ = (1-γ)*(f x-f opt)+γ*ε+(L*D^2/2)*γ^2 := by ring

theorem conditional_gradient_rate (K : Set E) (convex : Convex ℝ K)
    (f : E → ℝ) (gradient : E → E →L[ℝ] ℝ) (L D c : ℝ) (l0 : 0 ≤ L) (c0 : 0 ≤ c)
    (diam : ∀ x ∈ K, ∀ y ∈ K, ‖y-x‖ ≤ D)
    (support : ∀ x ∈ K, ∀ y ∈ K, f x + gradient x (y-x) ≤ f y)
    (smooth : ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + gradient x (y-x) + L/2*‖y-x‖^2)
    (x s : ℕ → E) (initial : x 0 ∈ K) (sOK : ∀ t, s t ∈ K)
    (oracle : ∀ t z, z ∈ K → gradient (x t) (s t) ≤ gradient (x t) z+c/((t:ℝ)+2))
    (update : ∀ t, x (t+1) = mix (x t) (s t) (step t)) :
    (∀ t, x t ∈ K) ∧
    ∀ opt ∈ K, ∀ t, f (x (t+1))-f opt ≤ 2*(L*D^2+c)/((t:ℝ)+3) := by
  have feasible (t : ℕ) : x t ∈ K := by
    induction t with
    | zero => exact initial
    | succ k ih =>
      rw [update]
      exact convex ih (sOK k) (sub_nonneg.mpr (step_range k).2) (step_range k).1
        (sub_add_cancel 1 (step k))
  refine ⟨feasible, ?_⟩
  intro opt optOK
  apply scalar_rate (fun t => f (x t)-f opt) _ (by positivity)
  intro t
  have ht := fw_one_step f gradient (x t) (s t) opt L D (step t) (c/((t:ℝ)+2))
    l0 (step_range t).1
    (diam _ (feasible t) _ (sOK t))
    (support _ (feasible t) _ optOK)
    (by rw [← update]; exact smooth _ (feasible t) _ (feasible (t+1)))
    (oracle t opt optOK)
  rw [← update] at ht
  refine ht.trans_eq ?_
  unfold step
  have denom : (t:ℝ)+2 ≠ 0 := by positivity
  field_simp [denom]
  ring


end Normed

end

end AumannFrankWolfe

open MeasureTheory Set

namespace AumannFrankWolfe

section Integrated

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

noncomputable section

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem aumann_convex (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E)) :
    Convex ℝ (aumann μ root others) := by
  intro x hx y hy a b a0 b0 sum
  obtain ⟨g,hg,mg,gint⟩ := hx
  obtain ⟨h,hh,mh,hint⟩ := hy
  have ai : Integrable (fun ω => a • g ω) μ := hg.smul a
  have bi : Integrable (fun ω => b • h ω) μ := hh.smul b
  refine ⟨fun ω => a • g ω + b • h ω, ai.add bi, ?_,?_⟩
  · filter_upwards [mg,mh] with ω hω gω
    exact (convex_convexHull ℝ (values root others ω)) hω gω a0 b0 sum
  · rw [integral_add ai bi, integral_smul, integral_smul, gint, hint]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem aumann_diameter (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (width : Ω → ℝ) (wi : Integrable width μ)
    (wbound : ∀ᵐ ω ∂μ, ∀ a ∈ convexHull ℝ (values root others ω),
      ∀ b ∈ convexHull ℝ (values root others ω), ‖b-a‖ ≤ width ω) :
    ∀ a ∈ aumann μ root others, ∀ b ∈ aumann μ root others,
      ‖b-a‖ ≤ ∫ ω, width ω ∂μ := by
  intro a ha b hb
  obtain ⟨f,hf,mf,rf⟩ := ha
  obtain ⟨g,hg,mg,rg⟩ := hb
  rw [← rf, ← rg, ← integral_sub hg hf]
  apply norm_integral_le_of_norm_le wi
  filter_upwards [wbound,mf,mg] with ω hω fω gω
  exact hω _ fω _ gω

theorem aumann_exact_rate (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (hroot : Measurable root ∧ Integrable root μ)
    (good : ∀ v ∈ others, Measurable v ∧ Integrable v μ)
    (f : E → ℝ) (gradient : E → E →L[ℝ] ℝ) (L D : ℝ) (l0 : 0 ≤ L)
    (diam : ∀ x ∈ aumann μ root others, ∀ y ∈ aumann μ root others, ‖y-x‖ ≤ D)
    (support : ∀ x ∈ aumann μ root others, ∀ y ∈ aumann μ root others,
      f x + gradient x (y-x) ≤ f y)
    (smooth : ∀ x ∈ aumann μ root others, ∀ y ∈ aumann μ root others,
      f y ≤ f x + gradient x (y-x) + L/2*‖y-x‖^2)
    (x0 : E) (initial : x0 ∈ aumann μ root others) :
    let x := iterate μ root others gradient x0
    (∀ t, x t ∈ aumann μ root others) ∧
    ∀ opt ∈ aumann μ root others, ∀ t, f (x (t+1))-f opt ≤ 2*L*D^2/((t:ℝ)+3) := by
  let x := iterate μ root others gradient x0
  let s (t : ℕ) := ∫ ω, selectMin (gradient (x t)) root others ω ∂μ
  have sProp (t : ℕ) : s t ∈ aumann μ root others ∧
      ∀ z ∈ aumann μ root others, gradient (x t) (s t) ≤ gradient (x t) z :=
    oracle_minimizes μ root others hroot good (gradient (x t))
  have rate := conditional_gradient_rate (aumann μ root others) (aumann_convex μ root others)
    f gradient L D 0 l0 le_rfl diam support smooth x s initial
    (fun t => (sProp t).1)
    (fun t z hz => by simpa only [zero_div, add_zero] using (sProp t).2 z hz)
    (fun _ => rfl)
  refine ⟨rate.1,fun opt hz t => ?_⟩
  simpa only [add_zero, mul_assoc] using rate.2 opt hz t


end

end Integrated

end AumannFrankWolfe

open AumannFrankWolfe in
theorem OMA.solution : type_of% @OMA.S_mo_421444.main :=
  ⟨fun E _ _ => @conditional_gradient_rate E _ _,
    fun Ω E _ _ _ _ _ _ => @oracle_minimizes Ω E _ _ _ _ _ _,
    fun Ω E _ _ _ => @aumann_diameter Ω E _ _ _,
    fun Ω E _ _ _ _ _ _ => @aumann_exact_rate Ω E _ _ _ _ _ _⟩
