import OMAStatements.S_mo_182129
open OMA.S_mo_182129
namespace OMAAux_S_mo_182129
noncomputable def h182 (x : Fin 2 → ℝ) : ℝ := x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)
noncomputable def th182 : Form 2 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord 2) (F := ℝ) (0 : Fin 1)
    (ContinuousLinearMap.proj (0 : Fin 2))
theorem curve182 (g0 g1 : ℝ → ℝ) (t0 : ℝ) (h0 : AnalyticAt ℝ g0 t0) (h1 : AnalyticAt ℝ g1 t0) :
    AnalyticAt ℝ (fun t => g0 t ^ 3 / (g0 t ^ 2 + g1 t ^ 2)) t0 := by
  have pos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a ^ 2 + b ^ 2 ≠ 0 := by
    intro a b hab h
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rcases hab with h' | h'
    · exact h' (pow_eq_zero_iff two_ne_zero |>.1 ha)
    · exact h' (pow_eq_zero_iff two_ne_zero |>.1 hb)
  have main : ∀ (p : ℕ) (a b : ℝ → ℝ), AnalyticAt ℝ a t0 → AnalyticAt ℝ b t0 → (a t0 ≠ 0 ∨ b t0 ≠ 0) →
      (∀ᶠ t in nhds t0, g0 t = (t - t0) ^ p * a t) → (∀ᶠ t in nhds t0, g1 t = (t - t0) ^ p * b t) →
      AnalyticAt ℝ (fun t => g0 t ^ 3 / (g0 t ^ 2 + g1 t ^ 2)) t0 := by
    intro p a b ha hb hab e0 e1
    have hq : AnalyticAt ℝ (fun t => (t - t0) ^ p * (a t ^ 3 / (a t ^ 2 + b t ^ 2))) t0 :=
      ((analyticAt_id.sub analyticAt_const).pow p).mul
        ((ha.pow 3).div ((ha.pow 2).add (hb.pow 2)) (pos _ _ hab))
    refine hq.congr ?_
    filter_upwards [e0, e1] with t et0 et1
    rw [et0, et1]
    by_cases hc : (t - t0) ^ p = 0
    · rw [hc]; simp
    · have e : ((t - t0) ^ p * a t) ^ 2 + ((t - t0) ^ p * b t) ^ 2
          = ((t - t0) ^ p) ^ 2 * (a t ^ 2 + b t ^ 2) := by ring
      have e' : ((t - t0) ^ p * a t) ^ 3 = ((t - t0) ^ p) ^ 2 * ((t - t0) ^ p * a t ^ 3) := by ring
      rw [e, e', mul_div_mul_left _ _ (pow_ne_zero 2 hc), mul_div_assoc]
  have fac : ∀ (g g' : ℝ → ℝ), AnalyticAt ℝ g t0 → AnalyticAt ℝ g' t0 →
      analyticOrderAt g t0 ≤ analyticOrderAt g' t0 → analyticOrderAt g t0 ≠ ⊤ →
      ∃ (p : ℕ) (a b : ℝ → ℝ), AnalyticAt ℝ a t0 ∧ AnalyticAt ℝ b t0 ∧ a t0 ≠ 0 ∧
        (∀ᶠ t in nhds t0, g t = (t - t0) ^ p * a t) ∧ (∀ᶠ t in nhds t0, g' t = (t - t0) ^ p * b t) := by
    intro g g' hg hg' hle hne
    obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 hne
    have hp' : analyticOrderAt g t0 = p := hp.symm
    obtain ⟨a, ha, ha0, hae⟩ := hg.analyticOrderAt_eq_natCast.1 hp'
    obtain ⟨b, hb, hbe⟩ := (natCast_le_analyticOrderAt hg').1 (hp' ▸ hle)
    refine ⟨p, a, b, ha, hb, ha0, ?_, ?_⟩
    · simpa [smul_eq_mul] using hae
    · simpa [smul_eq_mul] using hbe
  by_cases htop : analyticOrderAt g0 t0 = ⊤ ∧ analyticOrderAt g1 t0 = ⊤
  · have e0 := analyticOrderAt_eq_top.1 htop.1
    have e1 := analyticOrderAt_eq_top.1 htop.2
    refine (analyticAt_const (v := (0:ℝ))).congr ?_
    filter_upwards [e0, e1] with t et0 et1
    rw [et0, et1]; simp
  rcases le_total (analyticOrderAt g0 t0) (analyticOrderAt g1 t0) with hle | hle
  · have hne : analyticOrderAt g0 t0 ≠ ⊤ := by
      intro h
      exact htop ⟨h, top_le_iff.1 (h ▸ hle)⟩
    obtain ⟨p, a, b, ha, hb, ha0, e0, e1⟩ := fac g0 g1 h0 h1 hle hne
    exact main p a b ha hb (Or.inl ha0) e0 e1
  · have hne : analyticOrderAt g1 t0 ≠ ⊤ := by
      intro h
      exact htop ⟨top_le_iff.1 (h ▸ hle), h⟩
    obtain ⟨p, a, b, ha, hb, ha0, e1, e0⟩ := fac g1 g0 h1 h0 hle hne
    exact main p b a hb ha (Or.inr ha0) e0 e1
theorem main_aux : ¬ (∀ (n k : ℕ), 1 ≤ k →
      ∀ (V : Set (Coord n)), IsOpen V →
        ∀ (ω : Coord n → Form n k),
          (∀ (m : ℕ), m ≤ k →
            ∀ (U : Set (Coord m)), IsOpen U →
              ∀ (f : Coord m → Coord n), ContDiffOn ℝ ⊤ f U → Set.MapsTo f U V →
                ContDiffOn ℝ ⊤
                  (fun p => (ω (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U) →
          ContDiffOn ℝ ⊤ ω V) := by
  intro H
  let ω : Coord 2 → Form 2 1 := fun x => h182 x • th182
  have hyp : ∀ (m : ℕ), m ≤ 1 → ∀ (U : Set (Coord m)), IsOpen U →
      ∀ (f : Coord m → Coord 2), ContDiffOn ℝ ⊤ f U → Set.MapsTo f U Set.univ →
        ContDiffOn ℝ ⊤ (fun p => (ω (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U := by
    intro m hm U hU f hf _
    have h1 : ContDiffOn ℝ ⊤ (fun p => h182 (f p)) U := by
      intro p hp
      refine ContDiffAt.contDiffWithinAt (AnalyticAt.contDiffAt ?_)
      have hfa : AnalyticAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).analyticAt
      interval_cases m
      · have : (fun p => h182 (f p)) = fun _ => h182 (f p) := by
          funext q
          rw [Subsingleton.elim q p]
        rw [this]
        exact analyticAt_const
      · let e : ℝ →L[ℝ] Coord 1 := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
        let r : Coord 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
        have her : ∀ q : Coord 1, e (r q) = q := by
          intro q
          funext i
          rw [Subsingleton.elim i 0]
          rfl
        have hfe : AnalyticAt ℝ (fun t => f (e t)) (r p) := by
          have : AnalyticAt ℝ f (e (r p)) := by rw [her]; exact hfa
          exact this.comp (e.analyticAt (r p))
        have hc : ∀ i : Fin 2, AnalyticAt ℝ (fun t => f (e t) i) (r p) := fun i =>
          ((ContinuousLinearMap.proj i : Coord 2 →L[ℝ] ℝ).analyticAt _).comp hfe
        have hg := curve182 _ _ _ (hc 0) (hc 1)
        have := hg.comp (r.analyticAt p)
        refine this.congr (Filter.Eventually.of_forall fun q => ?_)
        simp only [Function.comp_apply, her, h182]
    have hD : ContDiffOn ℝ ⊤ (fderivWithin ℝ f U) U :=
      hf.fderivWithin hU.uniqueDiffOn le_top
    let L : (Coord m →L[ℝ] Coord 2) →L[ℝ] (Coord m →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ (Coord m) (Coord 2) ℝ (ContinuousLinearMap.proj (0 : Fin 2))
    let E := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord m) (F := ℝ) (0 : Fin 1)
    have h2 : ContDiffOn ℝ ⊤ (fun p => E (L (fderivWithin ℝ f U p))) U :=
      (E.toContinuousLinearEquiv.toContinuousLinearMap.comp L).contDiff.comp_contDiffOn hD
    refine (h1.smul h2).congr (fun p _ => ?_)
    ext v
    simp [ω, th182, E, L, ContinuousAlternatingMap.ofSubsingletonLIE]
  have h := H 2 1 le_rfl Set.univ isOpen_univ ω hyp
  have hd : DifferentiableAt ℝ ω 0 :=
    (h.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
  let ev : Form 2 1 →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ (Coord 2) ℝ (fun _ => ![1,0])
  have hev : ∀ x, ev (ω x) = h182 x := by
    intro x
    simp [ev, ω, th182, ContinuousAlternatingMap.ofSubsingletonLIE]
  have hd2 : DifferentiableAt ℝ h182 0 := by
    have := ev.differentiableAt.comp (0 : Coord 2) hd
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    exact (hev x).symm
  set D := fderiv ℝ h182 0 with hDdef
  have line : ∀ (w : Coord 2) (c : ℝ), (∀ t : ℝ, h182 (t • w) = t * c) → D w = c := by
    intro w c hw
    have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    have hf0 : HasFDerivAt h182 D ((fun t : ℝ => t • w) 0) := by
      simpa using hd2.hasFDerivAt
    have h1 := hf0.comp_hasDerivAt (0:ℝ) hl
    have h2 : HasDerivAt (h182 ∘ fun t : ℝ => t • w) c 0 := by
      have : (h182 ∘ fun t : ℝ => t • w) = fun t => t * c := funext hw
      rw [this]
      simpa using (hasDerivAt_id (0:ℝ)).mul_const c
    exact h1.unique h2
  have e1 : D ![1,0] = 1 := by
    refine line _ _ (fun t => ?_)
    by_cases ht : t = 0
    · subst ht; simp [h182]
    · simp [h182]
      field_simp
  have e2 : D ![0,1] = 0 := by
    refine line _ _ (fun t => ?_)
    simp [h182]
  have e3 : D ![1,1] = 1/2 := by
    refine line _ _ (fun t => ?_)
    by_cases ht : t = 0
    · subst ht; simp [h182]
    · simp [h182]
      field_simp
      ring
  have hsum : (![1,1] : Coord 2) = ![1,0] + ![0,1] := by
    ext i; fin_cases i <;> simp
  rw [hsum, map_add, e1, e2] at e3
  norm_num at e3
end OMAAux_S_mo_182129

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main) := by exact @OMAAux_S_mo_182129.main_aux
