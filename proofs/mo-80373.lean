import OMAStatements.S_mo_80373
open Set Filter

namespace OMA.X_mo_80373

noncomputable def psi : ℕ → ℝ → ℝ
  | 0 => fun y => max y 0
  | j + 1 => fun y => ∫ s in (0:ℝ)..y, psi j s

lemma psi_cont : ∀ j, Continuous (psi j)
  | 0 => by simp only [psi]; fun_prop
  | j + 1 => by
      have h := psi_cont j
      simp only [psi]
      exact continuous_iff_continuousAt.2 fun y =>
        (h.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt

lemma psi_hasDeriv (j : ℕ) (y : ℝ) : HasDerivAt (psi (j + 1)) (psi j y) y := by
  simp only [psi]
  exact ((psi_cont j).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma psi_deriv (j : ℕ) : deriv (psi (j + 1)) = psi j := funext fun y => (psi_hasDeriv j y).deriv

lemma psi_contDiff : ∀ j : ℕ, ContDiff ℝ (j : WithTop ℕ∞) (psi j)
  | 0 => contDiff_zero.2 (psi_cont 0)
  | j + 1 => by
      have e : ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [e, contDiff_succ_iff_deriv]
      refine ⟨fun y => (psi_hasDeriv j y).differentiableAt, fun h => ?_, ?_⟩
      · exact absurd h (by simp)
      · rw [psi_deriv]; exact psi_contDiff j

lemma not_psi_contDiff : ∀ j : ℕ, ¬ ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (psi j)
  | 0 => by
      intro h
      have hd : DifferentiableAt ℝ (psi 0) 0 := (h.differentiable (by simp)) 0
      apply not_differentiableAt_abs_zero
      have e : (abs : ℝ → ℝ) = fun y => 2 * psi 0 y - y := by
        funext y; simp only [psi]
        rcases le_total y 0 with hy | hy
        · rw [max_eq_right hy, abs_of_nonpos hy]; ring
        · rw [max_eq_left hy, abs_of_nonneg hy]; ring
      rw [e]
      exact (hd.const_mul 2).sub differentiableAt_id
  | j + 1 => by
      intro h
      apply not_psi_contDiff j
      have e : ((j + 1 + 1 : ℕ) : WithTop ℕ∞) = ((j + 1 : ℕ) : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [e, contDiff_succ_iff_deriv, psi_deriv] at h
      exact h.2.2

lemma psi_nonneg : ∀ j y, 0 ≤ psi j y
  | 0, y => le_max_right _ _
  | j + 1, y => by
      have hm : Monotone (psi (j + 1)) :=
        monotone_of_deriv_nonneg (fun y => (psi_hasDeriv j y).differentiableAt)
          (fun y => by rw [psi_deriv]; exact psi_nonneg j y)
      rcases le_total y 0 with hy | hy
      · -- psi (j+1) vanishes on nonpositive reals
        have hz : ∀ i z, z ≤ 0 → psi i z = 0 := by
          intro i
          induction i with
          | zero => intro z hz; simp only [psi]; exact max_eq_right hz
          | succ i ih =>
            intro z hz
            simp only [psi]
            rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => ?_)]
            · simp
            · rw [uIcc_of_ge hz] at hu; exact ih u hu.2
        rw [hz (j + 1) y hy]
      · have h0 : psi (j + 1) 0 = 0 := by simp [psi]
        rw [← h0]; exact hm hy

lemma psi_zero_of_nonpos : ∀ i z, z ≤ 0 → psi i z = 0 := by
  intro i
  induction i with
  | zero => intro z hz; simp only [psi]; exact max_eq_right hz
  | succ i ih =>
    intro z hz
    simp only [psi]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => ?_)]
    · simp
    · rw [uIcc_of_ge hz] at hu; exact ih u hu.2


noncomputable def gg (k : ℕ) (y : ℝ) : ℝ := y + psi (k + 1) y

lemma gg_hasDeriv (k : ℕ) (y : ℝ) : HasDerivAt (gg k) (1 + psi k y) y :=
  (hasDerivAt_id y).add (psi_hasDeriv k y)

lemma gg_contDiff (k : ℕ) : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (gg k) :=
  contDiff_id.add (psi_contDiff (k + 1))

lemma gg_strictMono (k : ℕ) : StrictMono (gg k) := by
  intro a b hab
  have hm : Monotone (psi (k + 1)) :=
    monotone_of_deriv_nonneg (fun y => (psi_hasDeriv k y).differentiableAt)
      (fun y => by rw [psi_deriv]; exact psi_nonneg k y)
  unfold gg; linarith [hm hab.le]

lemma gg_cont (k : ℕ) : Continuous (gg k) := (gg_contDiff k).continuous

lemma gg_surj (k : ℕ) : Function.Surjective (gg k) := by
  refine (gg_cont k).surjective ?_ ?_
  · refine tendsto_atTop_mono (fun y => ?_) tendsto_id
    show id y ≤ gg k y
    unfold gg; simp only [id]; linarith [psi_nonneg (k + 1) y]
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    simp [gg, psi_zero_of_nonpos (k + 1) y hy]

noncomputable def G (k : ℕ) : ℝ ≃ₜ ℝ :=
  ((gg_strictMono k).orderIsoOfSurjective (gg k) (gg_surj k)).toHomeomorph

lemma G_apply (k : ℕ) (y : ℝ) : G k y = gg k y := rfl

lemma G_symm_contDiff (k : ℕ) : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (G k).symm :=
  (G k).contDiff_symm_deriv (f' := fun y => 1 + psi k y)
    (fun y => by have := psi_nonneg k y; positivity) (fun y => gg_hasDeriv k y) (gg_contDiff k)

lemma part2 (k : ℕ) : ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X := by
  refine ⟨fun z => 1 + psi k ((G k).symm z), fun t x => gg k ((G k).symm x + t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [add_zero, ← G_apply, Homeomorph.apply_symm_apply]
  · intro s t x
    simp only [← G_apply, Homeomorph.symm_apply_apply]
    ring_nf
  · intro t x
    simp only [← G_apply, Homeomorph.symm_apply_apply]
    have h := gg_hasDeriv k ((G k).symm x + t)
    have h2 := h.comp t ((hasDerivAt_id t).const_add ((G k).symm x))
    rw [mul_one] at h2
    exact h2
  · exact (gg_contDiff k).comp ((G_symm_contDiff k).comp contDiff_snd |>.add contDiff_fst)
  · exact contDiff_const.add ((psi_contDiff k).comp ((G_symm_contDiff k).of_le (by norm_cast; omega)))
  · intro h
    apply not_psi_contDiff k
    have h2 := (h.comp (gg_contDiff k)).sub (contDiff_const (c := (1:ℝ)))
    have e : psi k = fun x => ((fun z => 1 + psi k ((G k).symm z)) ∘ gg k) x - 1 := by
      funext y
      simp only [Function.comp, ← G_apply, Homeomorph.symm_apply_apply]
      ring
    rw [e]; exact h2


lemma part1 (n k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h0 : ∀ x, φ 0 x = x)
    (hd : ∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t)
    (hC : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
          (Set.Ioo (-ε) ε ×ˢ Set.univ)) :
    ContDiff ℝ (k : WithTop ℕ∞) X := by
  have hs : IsOpen (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hmem : ∀ x : Fin n → ℝ, ((0:ℝ), x) ∈ Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
    fun x => ⟨⟨by linarith, hε⟩, trivial⟩
  have hfd := hC.fderiv_of_isOpen hs (m := (k : WithTop ℕ∞)) (by push_cast; exact le_rfl)
  have hX : X = fun x => fderiv ℝ (Function.uncurry φ) ((0:ℝ), x) ((1:ℝ), (0 : Fin n → ℝ)) := by
    funext x
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) ((0:ℝ), x) :=
      (hC.differentiableOn (by first | (norm_cast; omega) | norm_cast | simp)).differentiableAt (hs.mem_nhds (hmem x))
    have h1 := hdiff.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
    have h2 := hd 0 ⟨by linarith, hε⟩ x
    rw [h0] at h2
    exact h2.unique h1
  rw [hX, ← contDiffOn_univ]
  have hc : ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ => ((0:ℝ), x)) := contDiff_const.prodMk contDiff_id
  have h3 := hfd.comp (s := univ) hc.contDiffOn (fun x _ => hmem x)
  exact h3.clm_apply contDiffOn_const

end OMA.X_mo_80373

theorem OMA.solution : type_of% @OMA.S_mo_80373.main :=
  ⟨fun n k ε hε X φ h0 hd hC => OMA.X_mo_80373.part1 n k ε hε X φ h0 hd hC, OMA.X_mo_80373.part2⟩
