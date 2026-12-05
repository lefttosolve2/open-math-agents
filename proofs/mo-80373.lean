import OMAStatements.S_mo_80373
import Mathlib

namespace OMAmo80373

open Filter Topology

noncomputable def P (m : ℕ) (x : ℝ) : ℝ := (max x 0) ^ m

lemma P_cont (m : ℕ) : Continuous (P m) :=
  (continuous_id.max continuous_const).pow m

lemma P_hasDerivAt_ne (m : ℕ) (x : ℝ) (hx0 : x ≠ 0) :
    HasDerivAt (P (m + 2)) ((m + 2 : ℝ) * P (m + 1) x) x := by
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have h1 : P (m + 2) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [P, max_eq_right hy.le]
    have h2 : P (m + 1) x = 0 := by simp [P, max_eq_right hx.le]
    rw [h2, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h1
  · have h1 : P (m + 2) =ᶠ[𝓝 x] fun y => y ^ (m + 2) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [P, max_eq_left hy.le]
    have h2 : P (m + 1) x = x ^ (m + 1) := by simp [P, max_eq_left hx.le]
    rw [h2]
    have h3 : HasDerivAt (fun y : ℝ => y ^ (m + 2)) ((m + 2 : ℝ) * x ^ (m + 1)) x := by
      have := hasDerivAt_pow (m + 2) x
      simpa using this
    exact h3.congr_of_eventuallyEq h1

lemma P_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (P (m + 2)) ((m + 2 : ℝ) * P (m + 1) x) x := by
  by_cases hx : x = 0
  · subst hx
    exact hasDerivAt_of_hasDerivAt_of_ne (g := fun y => (m + 2 : ℝ) * P (m + 1) y)
      (fun y hy => P_hasDerivAt_ne m y hy) (P_cont _).continuousAt
      (continuous_const.mul (P_cont _)).continuousAt
  · exact P_hasDerivAt_ne m x hx

lemma P_deriv (m : ℕ) : deriv (P (m + 2)) = fun x => (m + 2 : ℝ) * P (m + 1) x :=
  funext fun x => (P_hasDerivAt m x).deriv

lemma P_contDiff (m : ℕ) : ContDiff ℝ (m : WithTop ℕ∞) (P (m + 1)) := by
  induction m with
  | zero =>
    have h : ContDiff ℝ 0 (P 1) := contDiff_zero.2 (P_cont 1)
    simpa using h
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (P_hasDerivAt m x).differentiableAt, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    · rw [P_deriv]; exact contDiff_const.mul ih

lemma P_not_contDiff (m : ℕ) : ¬ ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (P (m + 1)) := by
  induction m with
  | zero =>
    intro h
    have hd : DifferentiableAt ℝ (P 1) 0 :=
      (h.differentiable (by norm_num)).differentiableAt
    apply not_differentiableAt_abs_zero
    have he : (abs : ℝ → ℝ) = fun x => 2 * P 1 x - x := by
      funext x
      rcases le_total 0 x with hx | hx
      · simp [P, max_eq_left hx, abs_of_nonneg hx]; ring
      · simp [P, max_eq_right hx, abs_of_nonpos hx]
    rw [he]
    exact (hd.const_mul 2).sub differentiableAt_id
  | succ m ih =>
    intro h
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at h
    apply ih
    have h2 := h.2.2
    rw [P_deriv] at h2
    have h3 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (fun x => (m + 2 : ℝ)⁻¹ * ((m + 2 : ℝ) * P (m + 1) x)) := contDiff_const.mul h2
    have h4 : P (m + 1) = fun x => (m + 2 : ℝ)⁻¹ * ((m + 2 : ℝ) * P (m + 1) x) := by
      funext x
      have : (m + 2 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h4]; exact h3

lemma P_nonneg (m : ℕ) (x : ℝ) : 0 ≤ P m x := pow_nonneg (le_max_right _ _) _

lemma P_mono (m : ℕ) : Monotone (P m) := fun _ _ hxy =>
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hxy) m

noncomputable def H (k : ℕ) (x : ℝ) : ℝ := x + P (k + 2) x

lemma H_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (H k) (1 + (k + 2 : ℝ) * P (k + 1) x) x :=
  (hasDerivAt_id x).add (P_hasDerivAt k x)

lemma H_contDiff (k : ℕ) : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (H k) :=
  contDiff_id.add (P_contDiff (k + 1))

lemma H_strictMono (k : ℕ) : StrictMono (H k) := fun _ _ hxy =>
  add_lt_add_of_lt_of_le hxy (P_mono _ hxy.le)

lemma H_surj (k : ℕ) : Function.Surjective (H k) := by
  apply Continuous.surjective
  · exact continuous_id.add (P_cont _)
  · exact tendsto_atTop_mono (fun x => le_add_of_nonneg_right (P_nonneg _ x)) tendsto_id
  · refine Filter.Tendsto.congr' ?_ tendsto_id
    filter_upwards [Filter.eventually_le_atBot (0:ℝ)] with x hx
    simp [H, P, max_eq_right hx]

noncomputable def e (k : ℕ) : ℝ ≃ₜ ℝ :=
  ((H_strictMono k).orderIsoOfSurjective (H k) (H_surj k)).toHomeomorph

lemma e_apply (k : ℕ) (x : ℝ) : e k x = H k x := rfl

lemma e_coe (k : ℕ) : (e k : ℝ → ℝ) = H k := rfl

lemma D_pos (k : ℕ) (x : ℝ) : 0 < 1 + (k + 2 : ℝ) * P (k + 1) x := by
  have := P_nonneg (k + 1) x
  positivity

noncomputable def X (k : ℕ) (y : ℝ) : ℝ := (1 + (k + 2 : ℝ) * P (k + 1) y)⁻¹

noncomputable def G (k : ℕ) (u : ℝ) : ℝ := (e k).symm u

lemma H_G (k : ℕ) (u : ℝ) : H k (G k u) = u := (e k).apply_symm_apply u

lemma G_H (k : ℕ) (x : ℝ) : G k (H k x) = x := (e k).symm_apply_apply x

lemma G_contDiff (k : ℕ) : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (G k) :=
  (e k).contDiff_symm_deriv (fun x => (D_pos k x).ne') (fun x => H_hasDerivAt k x) (H_contDiff k)

lemma G_hasDerivAt (k : ℕ) (u : ℝ) : HasDerivAt (G k) (X k (G k u)) u :=
  HasDerivAt.of_local_left_inverse (e k).symm.continuous.continuousAt
    (H_hasDerivAt k (G k u)) (D_pos k _).ne' (Filter.Eventually.of_forall (H_G k))

noncomputable def φ (k : ℕ) (t x : ℝ) : ℝ := G k (H k x + t)

lemma X_contDiff (k : ℕ) : ContDiff ℝ (k : WithTop ℕ∞) (X k) :=
  (contDiff_const.add (contDiff_const.mul (P_contDiff k))).inv (fun x => (D_pos k x).ne')

lemma X_not_contDiff (k : ℕ) : ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (X k) := by
  intro h
  apply P_not_contDiff k
  have h1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y => (X k y)⁻¹) :=
    h.inv (fun x => (inv_pos.2 (D_pos k x)).ne')
  have h2 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun y => (k + 2 : ℝ)⁻¹ * ((X k y)⁻¹ - 1)) :=
    contDiff_const.mul (h1.sub contDiff_const)
  have h3 : P (k + 1) = fun y => (k + 2 : ℝ)⁻¹ * ((X k y)⁻¹ - 1) := by
    funext y
    have : (k + 2 : ℝ) ≠ 0 := by positivity
    simp only [X, inv_inv]
    field_simp
    ring
  rw [h3]; exact h2

theorem part2 (k : ℕ) : ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X := by
  refine ⟨X k, φ k, ?_, ?_, ?_, ?_, X_contDiff k, X_not_contDiff k⟩
  · intro x
    simp [φ, G_H]
  · intro s t x
    simp only [φ, H_G]
    congr 1
    ring
  · intro t x
    have h1 : HasDerivAt (fun s : ℝ => H k x + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (H k x)
    have h2 := (G_hasDerivAt k (H k x + t)).comp t h1
    simpa [φ, Function.comp_def] using h2
  · have h1 : Function.uncurry (φ k) = fun p : ℝ × ℝ => G k (H k p.2 + p.1) := by
      funext p
      rfl
    rw [h1]
    exact (G_contDiff k).comp (((H_contDiff k).comp contDiff_snd).add contDiff_fst)

theorem part1 (n k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h0 : ∀ x, φ 0 x = x)
    (hd : ∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t)
    (hc : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
      (Set.Ioo (-ε) ε ×ˢ Set.univ)) :
    ContDiff ℝ (k : WithTop ℕ∞) X := by
  have hopen : IsOpen (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have h1 : ContDiffOn ℝ (k : WithTop ℕ∞) (fun p => fderiv ℝ (Function.uncurry φ) p)
      (Set.Ioo (-ε) ε ×ˢ Set.univ) :=
    hc.fderiv_of_isOpen hopen (by norm_cast)
  have hmem : ∀ x : Fin n → ℝ,
      ((0:ℝ), x) ∈ Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ)) := by
    intro x; simp [hε]
  have h2 : ContDiff ℝ (k : WithTop ℕ∞)
      (fun x : Fin n → ℝ => fderiv ℝ (Function.uncurry φ) ((0:ℝ), x)) := by
    rw [← contDiffOn_univ]
    exact h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => hmem x)
  have h3 : ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ =>
      fderiv ℝ (Function.uncurry φ) ((0:ℝ), x) ((1:ℝ), (0 : Fin n → ℝ))) :=
    h2.clm_apply contDiff_const
  have h4 : X = fun x : Fin n → ℝ =>
      fderiv ℝ (Function.uncurry φ) ((0:ℝ), x) ((1:ℝ), (0 : Fin n → ℝ)) := by
    funext x
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) ((0:ℝ), x) :=
      (hc.contDiffAt (hopen.mem_nhds (hmem x))).differentiableAt (by norm_cast)
    have hcomp : HasDerivAt (fun s : ℝ => Function.uncurry φ (s, x))
        (fderiv ℝ (Function.uncurry φ) ((0:ℝ), x) ((1:ℝ), (0 : Fin n → ℝ))) 0 := by
      have := hdiff.hasFDerivAt.comp_hasDerivAt (0:ℝ)
        ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
      simpa [Function.comp_def] using this
    have hX := hd 0 (by simp [hε]) x
    rw [h0] at hX
    exact hX.unique hcomp
  rw [h4]; exact h3

end OMAmo80373

theorem OMA.solution : type_of% @OMA.S_mo_80373.main := by
  exact ⟨fun n k ε hε X φ h0 hd hc => OMAmo80373.part1 n k ε hε X φ h0 hd hc,
    OMAmo80373.part2⟩
