import OMAStatements.S_mo_80373

/-! Part 2 follows the conjugation idea of Pietro Majer, https://mathoverflow.net/a/80395 -/

open Filter Topology Set

namespace OMA.S_mo_80373_aux

lemma pw_hasDeriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (m + 2)) (((m : ℝ) + 2) * (max x 0) ^ (m + 1)) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have : max x 0 = 0 := max_eq_right hx.le
    rw [this]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [max_eq_right (mem_Iio.1 hy).le]
  · subst hx
    have h1 : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (m + 2)) 0 (Iic 0) 0 := by
      apply (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0:ℝ)).congr
      · intro y hy
        simp [max_eq_right (show y ≤ 0 from hy)]
      · simp
    have h2 : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (m + 2)) 0 (Ici 0) 0 := by
      have := (hasDerivAt_pow (m + 2) (0:ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [show ((m + 2 : ℕ) : ℝ) * (0:ℝ) ^ (m + 2 - 1) = 0 by simp] at this
      apply this.congr
      · intro y hy
        simp [max_eq_left (show 0 ≤ y from hy)]
      · simp
    have := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have : max x 0 = x := max_eq_left hx.le
    rw [this]
    have h := hasDerivAt_pow (m + 2) x
    have e : ((m + 2 : ℕ) : ℝ) * x ^ (m + 2 - 1) = ((m : ℝ) + 2) * x ^ (m + 1) := by
      push_cast; rfl
    rw [e] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [max_eq_left (le_of_lt (show (0:ℝ) < y from hy))]

lemma pw_deriv (m : ℕ) :
    deriv (fun y : ℝ => (max y 0) ^ (m + 2)) = fun x => ((m : ℝ) + 2) * (max x 0) ^ (m + 1) := by
  funext x; exact (pw_hasDeriv m x).deriv

lemma pw_contDiff (m : ℕ) : ContDiff ℝ (m : WithTop ℕ∞) (fun y : ℝ => (max y 0) ^ (m + 1)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_one]
    exact contDiff_zero.2 (continuous_id.max continuous_const)
  | succ m ih =>
    have e : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun x => (pw_hasDeriv m x).differentiableAt, by simp, ?_⟩
    rw [pw_deriv]
    exact contDiff_const.mul ih

lemma max_not_C1 : ¬ ContDiff ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (fun y : ℝ => (max y 0) ^ (0 + 1)) := by
  intro h
  have hc := h.continuous_deriv (by simp)
  have hpos : ∀ y : ℝ, 0 < y → deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) y = 1 := by
    intro y hy
    have : HasDerivAt (fun y : ℝ => (max y 0) ^ (0 + 1)) 1 y := by
      apply (hasDerivAt_id y).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [max_eq_left (le_of_lt (show (0:ℝ) < z from hz))]
    exact this.deriv
  have hneg : ∀ y : ℝ, y < 0 → deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) y = 0 := by
    intro y hy
    have : HasDerivAt (fun y : ℝ => (max y 0) ^ (0 + 1)) 0 y := by
      apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [max_eq_right (le_of_lt (show z < 0 from hz))]
    exact this.deriv
  have c1 : IsClosed {y : ℝ | deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) y = 1} :=
    isClosed_eq hc continuous_const
  have c0 : IsClosed {y : ℝ | deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) y = 0} :=
    isClosed_eq hc continuous_const
  have s1 : Ici (0:ℝ) ⊆ {y : ℝ | deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) y = 1} := by
    rw [← closure_Ioi]; exact c1.closure_subset_iff.2 (fun y hy => hpos y hy)
  have s0 : Iic (0:ℝ) ⊆ {y : ℝ | deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) y = 0} := by
    rw [← closure_Iio]; exact c0.closure_subset_iff.2 (fun y hy => hneg y hy)
  have a : deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) 0 = 1 := s1 (mem_Ici.2 le_rfl)
  have b : deriv (fun y : ℝ => (max y 0) ^ (0 + 1)) 0 = 0 := s0 (mem_Iic.2 le_rfl)
  rw [a] at b; exact one_ne_zero b

lemma pw_not (m : ℕ) : ¬ ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun y : ℝ => (max y 0) ^ (m + 1)) := by
  induction m with
  | zero => exact max_not_C1
  | succ m ih =>
    intro h
    have e : ((m + 1 + 1 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv] at h
    obtain ⟨-, -, h⟩ := h
    rw [pw_deriv] at h
    apply ih
    have := h.mul (contDiff_const (c := ((m : ℝ) + 2)⁻¹))
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have eq : (fun y : ℝ => (max y 0) ^ (m + 1)) =
        fun x => ((m : ℝ) + 2) * (max x 0) ^ (m + 1) * ((m : ℝ) + 2)⁻¹ := by
      funext x; field_simp
    rw [eq]; exact this


/-- The conjugating map `H x = x + (max x 0)^(k+2)`. -/
lemma H_hasDeriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y + (max y 0) ^ (k + 2)) (1 + ((k : ℝ) + 2) * (max x 0) ^ (k + 1)) x :=
  (hasDerivAt_id x).add (pw_hasDeriv k x)

lemma H_pos (k : ℕ) (x : ℝ) : 0 < 1 + ((k : ℝ) + 2) * (max x 0) ^ (k + 1) := by
  have : 0 ≤ ((k : ℝ) + 2) * (max x 0) ^ (k + 1) := by
    have := le_max_right x 0; positivity
  linarith

lemma H_mono (k : ℕ) : StrictMono (fun y : ℝ => y + (max y 0) ^ (k + 2)) := by
  intro a b hab
  have : (max a 0) ^ (k + 2) ≤ (max b 0) ^ (k + 2) :=
    pow_le_pow_left₀ (le_max_right a 0) (max_le_max_right 0 hab.le) _
  simp only
  linarith

lemma H_cont (k : ℕ) : Continuous (fun y : ℝ => y + (max y 0) ^ (k + 2)) :=
  continuous_id.add ((continuous_id.max continuous_const).pow _)

lemma H_surj (k : ℕ) : Function.Surjective (fun y : ℝ => y + (max y 0) ^ (k + 2)) := by
  intro y
  rcases le_or_gt y 0 with hy | hy
  · exact ⟨y, by simp [max_eq_right hy]⟩
  · have h := intermediate_value_Icc (le_of_lt hy) (H_cont k).continuousOn
    have hm : y ∈ Icc ((fun y : ℝ => y + (max y 0) ^ (k + 2)) 0)
        ((fun y : ℝ => y + (max y 0) ^ (k + 2)) y) := by
      simp only [max_self, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        not_false_eq_true, zero_pow, add_zero, mem_Icc]
      refine ⟨hy.le, ?_⟩
      have : 0 ≤ (max y 0) ^ (k + 2) := by have := le_max_right y 0; positivity
      linarith
    obtain ⟨z, -, hz⟩ := h hm
    exact ⟨z, hz⟩

lemma flow_of_homeo (k : ℕ) (e : ℝ ≃ₜ ℝ) (d : ℝ → ℝ) (hd0 : ∀ x, d x ≠ 0)
    (hd : ∀ x, HasDerivAt e (d x) x) (he : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) e) :
    let φ : ℝ → ℝ → ℝ := fun t x => e.symm (e x + t)
    (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) ((fun y => (d y)⁻¹) (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) := by
  intro φ
  have hsymm : ∀ a, HasDerivAt e.symm (d (e.symm a))⁻¹ a := fun a =>
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd _) (hd0 _)
      (Eventually.of_forall fun y => e.apply_symm_apply y)
  refine ⟨fun x => by simp [φ], fun s t x => by simp [φ, add_assoc, add_comm s t], ?_, ?_⟩
  · intro t x
    have := (hsymm (e x + t)).comp t ((hasDerivAt_id t).const_add (e x))
    rw [mul_one] at this
    exact this
  · have hs : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) e.symm :=
      e.contDiff_symm_deriv hd0 hd he
    have : Function.uncurry φ = e.symm ∘ (fun p : ℝ × ℝ => e p.2 + p.1) := by
      funext p; simp [φ, Function.uncurry]
    rw [this]
    exact hs.comp ((he.comp contDiff_snd).add contDiff_fst)

end OMA.S_mo_80373_aux

open OMA.S_mo_80373_aux in
theorem OMA.solution : type_of% @OMA.S_mo_80373.main := by
  refine ⟨?_, ?_⟩
  · intro n k ε hε X φ h0 hd hc
    set U : Set (ℝ × (Fin n → ℝ)) := Ioo (-ε) ε ×ˢ univ with hUdef
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have hfd : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ (Function.uncurry φ)) U :=
      hc.fderiv_of_isOpen hU (by push_cast; exact le_rfl)
    have hmem : ∀ x : Fin n → ℝ, ((0 : ℝ), x) ∈ U := fun x => by
      simp [hUdef, hε]
    have key : ∀ x, X x = fderiv ℝ (Function.uncurry φ) (0, x) (1, 0) := by
      intro x
      have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (0, x) :=
        (hc.differentiableOn (by simp) _ (hmem x)).differentiableAt (hU.mem_nhds (hmem x))
      have h1 : HasDerivAt (fun s => φ s x) (fderiv ℝ (Function.uncurry φ) (0, x) (1, 0)) 0 := by
        have := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
        exact this
      have h2 := hd 0 (by simp [hε]) x
      rw [h0] at h2
      exact h2.unique h1
    have : X = fun x => fderiv ℝ (Function.uncurry φ) (0, x) (1, 0) := funext key
    rw [this]
    have hc2 := hfd.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => hmem x)
    exact hc2.clm_apply contDiff_const
  · intro k
    let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective _ (H_mono k) (H_surj k)).toHomeomorph
    have he : ∀ x, e x = x + (max x 0) ^ (k + 2) := fun x => rfl
    let d : ℝ → ℝ := fun x => 1 + ((k : ℝ) + 2) * (max x 0) ^ (k + 1)
    have hd0 : ∀ x, d x ≠ 0 := fun x => (H_pos k x).ne'
    have hd : ∀ x, HasDerivAt e (d x) x := fun x => H_hasDeriv k x
    have hec : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) e := by
      have : (e : ℝ → ℝ) = fun y => y + (max y 0) ^ (k + 2) := funext he
      rw [this]
      exact contDiff_id.add (pw_contDiff (k + 1))
    obtain ⟨p1, p2, p3, p4⟩ := flow_of_homeo k e d hd0 hd hec
    refine ⟨fun y => (d y)⁻¹, _, p1, p2, p3, p4, ?_, ?_⟩
    · exact (contDiff_const.add (contDiff_const.mul (pw_contDiff k))).inv hd0
    · intro h
      have h' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y => ((d y)⁻¹)⁻¹) :=
        h.inv (fun y => inv_ne_zero (hd0 y))
      have h'' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun y => (((d y)⁻¹)⁻¹ - 1) * ((k : ℝ) + 2)⁻¹) :=
        (h'.sub contDiff_const).mul contDiff_const
      apply pw_not k
      convert h'' using 1
      funext y
      have hm : (k : ℝ) + 2 ≠ 0 := by positivity
      simp only [inv_inv, d]
      field_simp
      ring
