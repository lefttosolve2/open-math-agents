import OMAStatements.S_mo_80373
open OMA.S_mo_80373
namespace OMAAux_S_mo_80373

theorem main_aux :
    (∀ (n k : ℕ) (ε : ℝ), 0 < ε →
      ∀ (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ x, φ 0 x = x) →
        (∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) →
        ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
          (Set.Ioo (-ε) ε ×ˢ Set.univ) →
        ContDiff ℝ (k : WithTop ℕ∞) X) ∧
    (∀ (k : ℕ), ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X)  := by
  constructor
  · intro n k ε hε X φ h0 hd hc
    have hX : X = fun x => fderiv ℝ (Function.uncurry φ) (0, x) (1, 0) := by
      funext x
      have h0mem : (0:ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
      have h1 := hd 0 h0mem x
      rw [h0] at h1
      have hopen : IsOpen (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
        isOpen_Ioo.prod isOpen_univ
      have h2 : DifferentiableAt ℝ (Function.uncurry φ) (0, x) :=
        (hc.contDiffAt (hopen.mem_nhds ⟨h0mem, trivial⟩)).differentiableAt (by simp)
      have h3 : HasDerivAt (fun s => φ s x) (fderiv ℝ (Function.uncurry φ) (0, x) (1, 0)) 0 := by
        have hg : HasDerivAt (fun s : ℝ => (s, x)) ((1:ℝ), (0 : Fin n → ℝ)) 0 :=
          (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
        exact h2.hasFDerivAt.comp_hasDerivAt (0:ℝ) hg
      exact h1.unique h3
    rw [hX]
    rw [contDiff_iff_contDiffAt]
    intro x
    have h0mem : (0:ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hopen : IsOpen (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
      isOpen_Ioo.prod isOpen_univ
    have h1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) (0, x) :=
      hc.contDiffAt (hopen.mem_nhds ⟨h0mem, trivial⟩)
    have h2 : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ (Function.uncurry φ)) (0, x) :=
      h1.fderiv_right (by exact_mod_cast le_refl (k+1))
    have h3 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y : Fin n → ℝ => ((0:ℝ), y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have h4 := h2.comp x h3
    exact h4.clm_apply contDiffAt_const
  · intro k
    let g : ℕ → ℝ → ℝ := fun m x => (max x 0) ^ m
    have gd : ∀ m x, HasDerivAt (g (m+2)) (((m:ℝ)+2) * g (m+1) x) x := by
      intro m x
      rcases lt_trichotomy x 0 with h | h | h
      · have e : g (m+2) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy
          have hy' : y ≤ 0 := le_of_lt (Set.mem_Iio.mp hy)
          simp only [g, max_eq_right hy']
          exact zero_pow (Nat.succ_ne_zero _)
        have : g (m+1) x = 0 := by
          simp only [g, max_eq_right (le_of_lt h)]
          exact zero_pow (Nat.succ_ne_zero _)
        rw [this, mul_zero]
        exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e
      · subst h
        have : g (m+1) 0 = 0 := by
          simp [g]
        rw [this, mul_zero]
        have hl : HasDerivWithinAt (g (m+2)) 0 (Set.Iic 0) 0 := by
          apply (hasDerivWithinAt_const (0:ℝ) (Set.Iic 0) (0:ℝ)).congr
          · intro y hy
            simp only [g, max_eq_right (Set.mem_Iic.mp hy)]
            exact zero_pow (Nat.succ_ne_zero _)
          · simp [g]
        have hr : HasDerivWithinAt (g (m+2)) 0 (Set.Ici 0) 0 := by
          have h1 : HasDerivWithinAt (fun y : ℝ => y ^ (m+2)) 0 (Set.Ici 0) 0 := by
            have := (hasDerivAt_pow (m+2) (0:ℝ)).hasDerivWithinAt (s := Set.Ici 0)
            simpa using this
          apply h1.congr
          · intro y hy
            simp only [g, max_eq_left (Set.mem_Ici.mp hy)]
          · simp [g]
        have := hl.union hr
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
      · have e : g (m+2) =ᶠ[nhds x] fun y => y ^ (m+2) := by
          filter_upwards [Ioi_mem_nhds h] with y hy
          have hy' : 0 ≤ y := le_of_lt (Set.mem_Ioi.mp hy)
          simp only [g, max_eq_left hy']
        have : g (m+1) x = x ^ (m+1) := by simp only [g, max_eq_left h.le]
        rw [this]
        have h1 := hasDerivAt_pow (m+2) x
        have h2 : HasDerivAt (fun y : ℝ => y ^ (m+2)) (((m:ℝ)+2) * x ^ (m+1)) x := by
          simpa using h1
        exact h2.congr_of_eventuallyEq e
    have gderiv : ∀ m, deriv (g (m+2)) = fun x => ((m:ℝ)+2) * g (m+1) x :=
      fun m => funext (fun x => (gd m x).deriv)
    have gC : ∀ m : ℕ, ContDiff ℝ (m : WithTop ℕ∞) (g (m+1)) := by
      intro m
      induction m with
      | zero =>
        rw [Nat.cast_zero, contDiff_zero]
        exact (continuous_id.max continuous_const).pow _
      | succ m ih =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun x => (gd m x).differentiableAt, by simp, ?_⟩
        rw [gderiv]
        exact contDiff_const.mul ih
    have gnC : ∀ m : ℕ, ¬ ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (g (m+1)) := by
      intro m
      induction m with
      | zero =>
        intro h
        have hd : DifferentiableAt ℝ (g 1) 0 := (h.differentiable (by simp)) 0
        have h1 := hd.hasDerivAt
        have hl : HasDerivWithinAt (g 1) 0 (Set.Iic 0) 0 := by
          apply (hasDerivWithinAt_const (0:ℝ) (Set.Iic 0) (0:ℝ)).congr
          · intro y hy
            simp [g, max_eq_right (Set.mem_Iic.mp hy)]
          · simp [g]
        have hr : HasDerivWithinAt (g 1) 1 (Set.Ici 0) 0 := by
          apply (hasDerivWithinAt_id (0:ℝ) (Set.Ici 0)).congr
          · intro y hy
            simp [g, max_eq_left (Set.mem_Ici.mp hy)]
          · simp [g]
        have e1 := (uniqueDiffOn_Iic (0:ℝ) 0 (Set.self_mem_Iic)).eq_deriv _ h1.hasDerivWithinAt hl
        have e2 := (uniqueDiffOn_Ici (0:ℝ) 0 (Set.self_mem_Ici)).eq_deriv _ h1.hasDerivWithinAt hr
        rw [e1] at e2
        exact zero_ne_one e2
      | succ m ih =>
        intro h
        rw [Nat.cast_succ, contDiff_succ_iff_deriv] at h
        have h2 := h.2.2
        rw [gderiv] at h2
        apply ih
        have h3 := h2.const_smul (((m:ℝ)+2)⁻¹)
        have : (fun x => ((m:ℝ)+2)⁻¹ • (((m:ℝ)+2) * g (m+1) x)) = g (m+1) := by
          funext x
          rw [smul_eq_mul, inv_mul_cancel_left₀]
          positivity
        rwa [this] at h3
    let H : ℝ → ℝ := fun x => x + g (k+2) x / ((k:ℝ)+2)
    let w : ℝ → ℝ := fun x => 1 + g (k+1) x
    have hg0 : ∀ m x, 0 ≤ g m x := fun m x => pow_nonneg (le_max_right _ _) _
    have hw0 : ∀ x, 0 < w x := fun x => by
      have := hg0 (k+1) x
      simp only [w]
      linarith
    have Hd : ∀ x, HasDerivAt H (w x) x := by
      intro x
      have := (hasDerivAt_id x).add ((gd k x).div_const ((k:ℝ)+2))
      have e : ((k:ℝ)+2) * g (k+1) x / ((k:ℝ)+2) = g (k+1) x := by
        rw [mul_div_cancel_left₀]
        positivity
      rw [e] at this
      exact this
    have Hc : Continuous H := continuous_iff_continuousAt.mpr (fun x => (Hd x).continuousAt)
    have Hmono : StrictMono H := strictMono_of_hasDerivAt_pos Hd hw0
    have Hsurj : Function.Surjective H := by
      apply Hc.surjective
      · apply Filter.tendsto_atTop_mono (f := fun x => x) _ Filter.tendsto_id
        intro x
        have : 0 ≤ g (k+2) x / ((k:ℝ)+2) := div_nonneg (hg0 _ _) (by positivity)
        simp only [H]
        linarith
      · apply Filter.tendsto_id.congr'
        filter_upwards [Filter.eventually_le_atBot (0:ℝ)] with x hx
        have : g (k+2) x = 0 := by
          simp only [g, max_eq_right hx]
          exact zero_pow (Nat.succ_ne_zero _)
        simp [H, this]
    let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective H Hmono Hsurj).toHomeomorph
    have he : ∀ x, e x = H x := fun x => rfl
    have heH : ∀ y, H (e.symm y) = y := fun y => e.apply_symm_apply y
    have hHe : ∀ x, e.symm (H x) = x := fun x => e.symm_apply_apply x
    have HC : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) H := by
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x => (Hd x).differentiableAt, by simp, ?_⟩
      have : deriv H = w := funext (fun x => (Hd x).deriv)
      rw [this]
      exact contDiff_const.add (gC k)
    have IC : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) e.symm := by
      exact e.contDiff_symm_deriv (f' := w) (fun x => (hw0 x).ne') Hd HC
    have Id : ∀ y, HasDerivAt e.symm (w (e.symm y))⁻¹ y := by
      intro y
      exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (Hd (e.symm y))
        (hw0 _).ne' (Filter.Eventually.of_forall heH)
    let X : ℝ → ℝ := fun x => (w x)⁻¹
    let φ : ℝ → ℝ → ℝ := fun t x => e.symm (H x + t)
    refine ⟨X, φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [φ, add_zero, hHe]
    · intro s t x
      simp only [φ, heH]
      congr 1
      ring
    · intro t x
      have h1 : HasDerivAt (fun s => H x + s) 1 t := (hasDerivAt_id t).const_add _
      have h2 := (Id (H x + t)).comp t h1
      rw [mul_one] at h2
      exact h2
    · have : Function.uncurry φ = e.symm ∘ (fun p : ℝ × ℝ => H p.2 + p.1) := rfl
      rw [this]
      exact IC.comp ((HC.comp contDiff_snd).add contDiff_fst)
    · exact (contDiff_const.add (gC k)).inv (fun x => (hw0 x).ne')
    · intro h
      have h1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => (X x)⁻¹ - 1) :=
        (h.inv (fun x => inv_ne_zero (hw0 x).ne')).sub contDiff_const
      have : (fun x => (X x)⁻¹ - 1) = g (k+1) := by
        funext x
        simp only [X, inv_inv, w, add_sub_cancel_left]
      rw [this] at h1
      exact gnC k h1
end OMAAux_S_mo_80373

theorem OMA.solution : type_of% @OMA.S_mo_80373.main := by exact @OMAAux_S_mo_80373.main_aux
