import OMAStatements.S_mo_154302
open scoped ContDiff
open Complex Metric Filter Topology
noncomputable section
namespace OMA.S_mo_154302
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def joinParts (u w : Space E → ℝ) (z : Space E) : ℂ :=
  ofRealCLM (u z) + I • ofRealCLM (w z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma zeros (u w : Space E → ℝ) (z : Space E) :
    joinParts u w z = 0 ↔ u z = 0 ∧ w z = 0 := by
  simp [joinParts, Complex.ext_iff, smul_eq_mul]

lemma smooth {u w : Space E → ℝ} {z : Space E}
    (h : ContDiffAt ℝ ∞ u z) (k : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (joinParts u w) z :=
  (ofRealCLM.contDiff.contDiffAt.comp z h).add
    ((ofRealCLM.contDiff.contDiffAt.comp z k).const_smul I)

lemma derivParts {u w : Space E → ℝ} {z : Space E}
    {a b : Space E →L[ℝ] ℝ} (h : HasFDerivAt u a z) (k : HasFDerivAt w b z)
    (v : Space E) :
    fderiv ℝ (joinParts u w) z v = (a v : ℂ) + I * (b v : ℂ) := by
  have d := (ofRealCLM.hasFDerivAt.comp z h).add
    ((ofRealCLM.hasFDerivAt.comp z k).const_smul I)
  exact congrArg (fun L : Space E →L[ℝ] ℂ => L v) d.fderiv

variable {J : Space E → Space E →L[ℝ] Space E}

lemma assemble {u w : Space E → ℝ} {z : Space E}
    {a b : Space E →L[ℝ] ℝ} (h : HasFDerivAt u a z) (k : HasFDerivAt w b z)
    (sq : ∀ v, J z (J z v) = -v) (rel : ∀ v, b v = -a (J z v)) :
    CR J (joinParts u w) z := by
  intro v
  rw [derivParts h k, derivParts h k, rel, rel, sq, map_neg]
  apply Complex.ext <;> simp

lemma extract {F : Space E → ℂ} {z : Space E} (hf : ContDiffAt ℝ ∞ F z)
    (hc : CR J F z) :
    HasFDerivAt (imCLM ∘ F) (form J (reCLM ∘ F) z) z := by
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have eq : form J (reCLM ∘ F) z = imCLM.comp (fderiv ℝ F z) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [form, (reCLM.hasFDerivAt.comp z d).fderiv,
      neg_apply, ContinuousLinearMap.comp_apply]
    have e := congrArg Complex.im (hc v)
    simp at e
    exact (eq_neg_of_add_eq_zero_left e).symm
  rw [eq]
  exact imCLM.hasFDerivAt.comp z d

lemma integrate {r : ℝ} (hr : 0 < r) {u w : Space E → ℝ}
    (hw : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ w z ∧
      HasFDerivAt w (form J u z) z) (h0 : w 0 = 0)
    (z : Space E) (hz : z ∈ ball (0 : Space E) r) : radial J u z = w z := by
  have inside : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • z ∈ ball (0 : Space E) r := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    exact ((convex_ball (0 : Space E) r).starConvex (mem_ball_self hr)).smul_mem hz ht.1 ht.2
  have d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => w (s • z)) (form J u (t • z) z) t := by
    intro t ht
    have path : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa using (hasDerivAt_id' t).smul_const z
    exact (hw _ (inside t ht)).2.comp_hasDerivAt t path
  have c : ContinuousOn (fun t : ℝ => form J u (t • z) z) (Set.uIcc 0 1) := by
    apply ContinuousOn.congr (f := fun t : ℝ => fderiv ℝ w (t • z) z)
    · intro t ht
      have a : ContinuousAt (fderiv ℝ w) (t • z) :=
        ((hw _ (inside t ht)).1.fderiv_right (m := 0) (by simp)).continuousAt
      exact ((a.comp (f := fun s : ℝ => s • z) (by fun_prop)).clm_apply
        continuousAt_const).continuousWithinAt
    · intro t ht
      simp [(hw _ (inside t ht)).2.fderiv]
  simpa [radial, h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (c.intervalIntegrable)

def X : Space E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))

def P : Space E →L[ℝ] Space E :=
  (0 : Space E →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))

def e : Space E := (0, 0, 1)

lemma coeff {z : Space E} (sq : ∀ v, J z (J z v) = -v)
    (inv : ∀ v, divisor v → divisor (J z v)) : X (J z e) ≠ 0 := by
  intro bad
  let y := (J z e).2.2
  have h : divisor (J z e - y • e) := by
    change (J z e).2.1 = 0 at bad
    simp [divisor, y, e] at bad ⊢
    exact sub_eq_zero.mpr (Prod.ext bad rfl)
  have m := inv _ h
  rw [map_sub, map_smul, sq] at m
  have k := congrArg Prod.snd m
  change - (1 : ℝ) - y * y = 0 at k
  nlinarith [sq_nonneg y]

def W (J : Space E → Space E →L[ℝ] Space E) (z : Space E) := -X (J z (P z))

lemma cut {z : Space E} (good : X (J z e) ≠ 0) :
    joinParts X (W J) z = 0 ↔ divisor z := by
  rw [zeros]
  constructor
  · rintro ⟨hx, hw⟩
    change z.2.1 = 0 at hx
    have p : P z = z.2.2 • e := by
      change ((0 : E), z.2) = _
      simp [e, Prod.ext_iff, hx]
    rw [W, p, map_smul, map_smul, neg_eq_zero, smul_eq_mul] at hw
    exact Prod.ext hx ((mul_eq_zero.mp hw).resolve_right good)
  · intro h
    have p : P z = 0 := Prod.ext rfl h
    exact ⟨congrArg Prod.fst h, by simp [W, p]⟩

lemma weakD {z : Space E} (hj : ContDiffAt ℝ ∞ J z) (hz : divisor z)
    (inv : ∀ v, divisor v → divisor (J z v)) :
    HasFDerivAt (W J) (-(X.comp (J z))) z := by
  have p : P z = 0 := Prod.ext rfl hz
  have d := (hj.differentiableAt (by simp)).hasFDerivAt.clm_apply P.hasFDerivAt
  have a := (X.hasFDerivAt.comp z d).neg
  have eq : (X : Space E →L[ℝ] ℝ).comp ((J z).comp P) = X.comp (J z) := by
    apply ContinuousLinearMap.ext
    intro v
    have h : divisor (P v - v) := by
      change v.2 - v.2 = 0
      exact sub_self _
    have k := inv _ h
    rw [map_sub] at k
    exact sub_eq_zero.mp (congrArg Prod.fst k)
  simp only [p, map_zero, add_zero, eq] at a
  exact a

end OMA.S_mo_154302

open OMA.S_mo_154302

theorem OMA.solution : type_of% @OMA.S_mo_154302.main := by
  intro E _ _ _ J R hR hJ
  constructor
  · constructor
    · rintro ⟨r, hr, le, F, hF⟩
      let u := reCLM ∘ F
      let w := imCLM ∘ F
      have hw : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ w z ∧
          HasFDerivAt w (form J u z) z := by
        intro z hz
        obtain ⟨hs, _, hc⟩ := hF z hz
        exact ⟨imCLM.contDiff.contDiffAt.comp z hs, extract hs hc⟩
      have origin : F 0 = 0 := (hF 0 (mem_ball_self hr)).2.1.mpr rfl
      have h0 : w 0 = 0 := by simp [w, origin]
      have eq := integrate hr hw h0
      refine ⟨r, hr, le, u, ?_⟩
      intro z hz
      have ev : radial J u =ᶠ[𝓝 z] w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using eq y hy
      refine ⟨reCLM.contDiff.contDiffAt.comp z (hF z hz).1,
        (hw z hz).1.congr_of_eventuallyEq ev, (hw z hz).2.congr_of_eventuallyEq ev, ?_⟩
      rw [eq z hz, ← (hF z hz).2.1, Complex.ext_iff (z := F z)]
      rfl
    · rintro ⟨r, hr, le, u, hu⟩
      refine ⟨r, hr, le, joinParts u (radial J u), ?_⟩
      intro z hz
      obtain ⟨hs, ht, hd, hzero⟩ := hu z hz
      exact ⟨smooth hs ht, (zeros _ _ _).trans hzero,
        assemble (hs.differentiableAt (by simp)).hasFDerivAt hd
          (hJ z (ball_subset_ball le hz)).2.1 (fun _ => rfl)⟩
  · obtain ⟨hs, sq, inv⟩ := hJ 0 (mem_ball_self hR)
    have c : ContinuousAt (fun z => X (J z e)) 0 :=
      X.continuous.continuousAt.comp (f := fun z => J z e)
        (hs.continuousAt.clm_apply continuousAt_const)
    have ev : ∀ᶠ z in 𝓝 (0 : Space E), X (J z e) ≠ 0 :=
      c.eventually_ne (coeff sq (inv rfl))
    obtain ⟨r, hr, good⟩ := Metric.mem_nhds_iff.mp ev
    refine ⟨min r R, lt_min hr hR, min_le_right _ _, joinParts X (W J), ?_⟩
    intro z hz
    obtain ⟨hj, jsq, ji⟩ := hJ z (ball_subset_ball (min_le_right _ _) hz)
    have sw : ContDiffAt ℝ ∞ (W J) z :=
      (X.contDiff.contDiffAt.comp z (hj.clm_apply P.contDiff.contDiffAt)).neg
    refine ⟨smooth (X (E := E)).contDiff.contDiffAt sw, cut (good (ball_subset_ball (min_le_left _ _) hz)), ?_⟩
    intro hd
    have d := weakD hj hd (ji hd)
    refine ⟨assemble (X (E := E)).hasFDerivAt d jsq (fun _ => rfl), ?_⟩
    rw [derivParts (X (E := E)).hasFDerivAt d]
    intro h
    have k := congrArg Complex.re h
    simp [X] at k
