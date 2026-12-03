import OMAStatements.S_mo_80373
import Mathlib

namespace OMA_mo_80373_Proof

open Filter Topology Set

private def pk (k : ℕ) (s : ℝ) : ℝ := s ^ k * |s|

private lemma hasDerivAt_pk_succ (k : ℕ) (s : ℝ) :
    HasDerivAt (pk (k + 1)) (((k : ℝ) + 2) * pk k s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hEq : pk (k + 1) =ᶠ[𝓝 s] fun x : ℝ => -(x ^ (k + 2)) := by
      filter_upwards [gt_mem_nhds hs] with x hx
      simp [pk, abs_of_neg hx, pow_succ]
    have hd : HasDerivAt (fun x : ℝ => -(x ^ (k + 2))) (-(((k + 2 : ℕ) : ℝ) * s ^ (k + 1))) s :=
      (hasDerivAt_pow (k + 2) s).neg
    have hval : -(((k + 2 : ℕ) : ℝ) * s ^ (k + 1)) = ((k : ℝ) + 2) * pk k s := by
      simp [pk, abs_of_neg hs, pow_succ]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [pk, zero_pow (Nat.succ_ne_zero k), abs_zero, mul_zero, sub_zero, smul_eq_mul]
    have h0 : Tendsto (fun t : ℝ => t ^ k * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ k * |t|) := (continuous_pow k).mul continuous_abs
      have ht : Tendsto (fun t : ℝ => t ^ k * |t|) (𝓝 0) (𝓝 ((0 : ℝ) ^ k * |(0 : ℝ)|)) :=
        hc.tendsto 0
      simpa using ht.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [pow_succ]
    field_simp [ht0]
    simp [zero_add]
    ring
  · have hEq : pk (k + 1) =ᶠ[𝓝 s] fun x : ℝ => x ^ (k + 2) := by
      filter_upwards [lt_mem_nhds hs] with x hx
      simp [pk, abs_of_pos hx, pow_succ]
    have hd : HasDerivAt (fun x : ℝ => x ^ (k + 2)) (((k + 2 : ℕ) : ℝ) * s ^ (k + 1)) s :=
      hasDerivAt_pow (k + 2) s
    have hval : ((k + 2 : ℕ) : ℝ) * s ^ (k + 1) = ((k : ℝ) + 2) * pk k s := by
      simp [pk, abs_of_pos hs, pow_succ]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hEq

private lemma contDiff_pk (k : ℕ) : ContDiff ℝ (k : WithTop ℕ∞) (pk k) := by
  induction k with
  | zero =>
    have h : pk 0 = fun s : ℝ => |s| := by
      ext s; simp [pk]
    rw [h]
    exact contDiff_zero.mpr continuous_abs
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_pk_succ k s).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hderiv : deriv (pk (k + 1)) = fun s => ((k : ℝ) + 2) * pk k s := by
      ext s
      exact (hasDerivAt_pk_succ k s).deriv
    rw [hderiv]
    exact contDiff_const.mul ih

private lemma not_contDiff_pk_succ (k : ℕ) :
    ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (pk k) := by
  induction k with
  | zero =>
    intro h
    have h1 : ContDiff ℝ 1 (fun s : ℝ => |s|) := by
      have heq : pk 0 = fun s : ℝ => |s| := by ext s; simp [pk]
      simpa [heq] using h
    have hd : DifferentiableAt ℝ (fun s : ℝ => |s|) 0 :=
      (h1.differentiable (by norm_num)) 0
    exact not_differentiableAt_abs_zero hd
  | succ k ih =>
    intro h
    have h' : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) (pk (k + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    rw [contDiff_succ_iff_deriv] at h'
    have hderiv : deriv (pk (k + 1)) = fun s => ((k : ℝ) + 2) * pk k s := by
      ext s
      exact (hasDerivAt_pk_succ k s).deriv
    have hc : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s => ((k : ℝ) + 2) * pk k s) := by
      simpa [hderiv] using h'.2.2
    have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hpk : pk k = fun s => ((k : ℝ) + 2)⁻¹ * (((k : ℝ) + 2) * pk k s) := by
      ext s; field_simp [hne]
    rw [hpk] at ih
    exact ih (contDiff_const.mul hc)

private noncomputable def Xk (k : ℕ) (s : ℝ) : ℝ := 2 + pk k s / (1 + s ^ (2 * k + 2))

private lemma denom_pos (k : ℕ) (s : ℝ) : 0 < 1 + s ^ (2 * k + 2) := by
  have heven : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  have hnn : 0 ≤ s ^ (2 * k + 2) := heven.pow_nonneg s
  linarith

private lemma Xk_bounds (k : ℕ) (s : ℝ) : (3 : ℝ) / 2 ≤ Xk k s ∧ Xk k s ≤ 5 / 2 := by
  have hden : 0 < 1 + s ^ (2 * k + 2) := denom_pos k s
  have hsq : |s| ^ (2 * k + 2) = s ^ (2 * k + 2) := by
    have heven : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    exact heven.pow_abs s
  have habs_pk : |pk k s| = |s| ^ (k + 1) := by
    simp [pk, abs_mul, abs_pow, pow_succ]
  have h2 : 2 * |s| ^ (k + 1) ≤ 1 + s ^ (2 * k + 2) := by
    have h0 : 0 ≤ (|s| ^ (k + 1) - 1) ^ 2 := sq_nonneg _
    have hpow : (|s| ^ (k + 1)) ^ 2 = s ^ (2 * k + 2) := by
      rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, hsq]
    nlinarith
  have hdiv : |pk k s / (1 + s ^ (2 * k + 2))| ≤ 1 / 2 := by
    rw [abs_div, habs_pk, abs_of_pos hden, div_le_iff₀ hden]
    linarith
  have ⟨h1, h2'⟩ := abs_le.mp hdiv
  constructor <;> simp only [Xk] <;> linarith

private lemma contDiff_Xk (k : ℕ) : ContDiff ℝ (k : WithTop ℕ∞) (Xk k) := by
  unfold Xk
  refine contDiff_const.add ?_
  refine (contDiff_pk k).div ?_ (fun s => (denom_pos k s).ne')
  exact contDiff_const.add (contDiff_id.pow (2 * k + 2))

private lemma not_contDiff_Xk_succ (k : ℕ) :
    ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Xk k) := by
  intro h
  have hpk : pk k = fun s => (Xk k s - 2) * (1 + s ^ (2 * k + 2)) := by
    ext s
    have hne : (1 + s ^ (2 * k + 2)) ≠ 0 := (denom_pos k s).ne'
    simp only [Xk]
    field_simp [hne]
    ring
  have hsmooth : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ => 1 + s ^ (2 * k + 2)) :=
    contDiff_const.add (contDiff_id.pow (2 * k + 2))
  have hcontra : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (pk k) := by
    rw [hpk]
    exact (h.sub contDiff_const).mul hsmooth
  exact not_contDiff_pk_succ k hcontra

private noncomputable def hk (k : ℕ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (Xk k s)⁻¹

private lemma continuous_inv_Xk (k : ℕ) : Continuous (fun s => (Xk k s)⁻¹) := by
  have hc : Continuous (Xk k) := (contDiff_Xk k).continuous
  exact hc.inv₀ (fun s => by linarith [(Xk_bounds k s).1])

private lemma hasDerivAt_hk (k : ℕ) (x : ℝ) : HasDerivAt (hk k) (Xk k x)⁻¹ x := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_inv_Xk k).intervalIntegrable 0 x)
    ((continuous_inv_Xk k).stronglyMeasurableAtFilter _ _)
    (continuous_inv_Xk k).continuousAt

private lemma contDiff_hk (k : ℕ) :
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hk k) := by
  rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_hk k x).differentiableAt, fun h => absurd h (by simp), ?_⟩
  have hderiv : deriv (hk k) = fun x => (Xk k x)⁻¹ := by
    ext x
    exact (hasDerivAt_hk k x).deriv
  rw [hderiv]
  exact (contDiff_Xk k).inv (fun x => by linarith [(Xk_bounds k x).1])

private lemma strictMono_hk (k : ℕ) : StrictMono (hk k) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_hk k x).deriv]
  have hpos : 0 < Xk k x := by linarith [(Xk_bounds k x).1]
  exact inv_pos.mpr hpos

private lemma hk_ge_of_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ) / 5 * x ≤ hk k x := by
  unfold hk
  have h1 : (2 : ℝ) / 5 * x = ∫ _ in (0 : ℝ)..x, ((2 : ℝ) / 5) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1]
  apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
    ((continuous_inv_Xk k).intervalIntegrable 0 x)
  intro s _
  have hle : Xk k s ≤ 5 / 2 := (Xk_bounds k s).2
  have hpos : 0 < Xk k s := by linarith [(Xk_bounds k s).1]
  rw [le_inv_comm₀ (by norm_num) hpos]
  linarith

private lemma hk_le_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    hk k x ≤ (2 : ℝ) / 5 * x := by
  unfold hk
  rw [intervalIntegral.integral_symm]
  have h1 : (2 : ℝ) / 5 * (-x) = ∫ _ in x..(0 : ℝ), ((2 : ℝ) / 5) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 : ∫ _ in x..(0 : ℝ), ((2 : ℝ) / 5) ≤ ∫ s in x..(0 : ℝ), (Xk k s)⁻¹ := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      ((continuous_inv_Xk k).intervalIntegrable x 0)
    intro s _
    have hle : Xk k s ≤ 5 / 2 := (Xk_bounds k s).2
    have hpos : 0 < Xk k s := by linarith [(Xk_bounds k s).1]
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  linarith

private lemma bijective_hk (k : ℕ) : Function.Bijective (hk k) := by
  refine ⟨(strictMono_hk k).injective, ?_⟩
  intro y
  have hcont : Continuous (hk k) := (contDiff_hk k).continuous
  let M : ℝ := max (|y| * 5 / 2 + 1) 1
  have hM : 0 ≤ M := by positivity
  have htop : y ≤ hk k M := by
    have h1 := hk_ge_of_nonneg k hM
    have h2 : |y| * 5 / 2 + 1 ≤ M := le_max_left _ _
    have h3 : y ≤ |y| := le_abs_self y
    linarith
  have hbot : hk k (-M) ≤ y := by
    have h1 := hk_le_of_nonpos k (neg_nonpos.mpr hM)
    have h2 : |y| * 5 / 2 + 1 ≤ M := le_max_left _ _
    have h3 : -|y| ≤ y := neg_abs_le y
    linarith
  have hmem : y ∈ Icc (hk k (-M)) (hk k M) := ⟨hbot, htop⟩
  have hivt := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
  rcases hivt with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma part1 :
    ∀ (n k : ℕ) (ε : ℝ), 0 < ε →
      ∀ (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ x, φ 0 x = x) →
        (∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) →
        ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
          (Set.Ioo (-ε) ε ×ˢ Set.univ) →
        ContDiff ℝ (k : WithTop ℕ∞) X := by
  intro n k ε hε X φ hφ0 hflow hsmooth
  have hopen : IsOpen (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hXeq : X = fun x => fderiv ℝ (Function.uncurry φ) (0, x) (1, 0) := by
    funext x
    have hmem : ((0 : ℝ), x) ∈ Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
      ⟨h0mem, trivial⟩
    have hdiffAt : DifferentiableAt ℝ (Function.uncurry φ) (0, x) := by
      have hdiffOn : DifferentiableOn ℝ (Function.uncurry φ)
          (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
        hsmooth.differentiableOn (by simp)
      exact hdiffOn.differentiableAt (hopen.mem_nhds hmem)
    have hfderiv : HasFDerivAt (Function.uncurry φ)
        (fderiv ℝ (Function.uncurry φ) (0, x)) (0, x) :=
      hdiffAt.hasFDerivAt
    have hpair : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : Fin n → ℝ)) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
    have hcomp : HasDerivAt (fun s : ℝ => φ s x)
        (fderiv ℝ (Function.uncurry φ) (0, x) (1, 0)) 0 := by
      exact hfderiv.comp_hasDerivAt 0 hpair
    have hflow0 : HasDerivAt (fun s : ℝ => φ s x) (X x) 0 := by
      simpa [hφ0 x] using hflow 0 h0mem x
    exact hflow0.unique hcomp
  rw [hXeq]
  have hfderiv_cd : ContDiffOn ℝ (k : WithTop ℕ∞)
      (fderiv ℝ (Function.uncurry φ))
      (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
    have hs' : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry φ)
        (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
      simpa [Nat.cast_add, Nat.cast_one] using hsmooth
    exact hs'.fderiv_of_isOpen hopen le_rfl
  have hinj : ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ => ((0 : ℝ), x)) :=
    contDiff_const.prodMk contDiff_id
  have hcomp_cd : ContDiff ℝ (k : WithTop ℕ∞)
      (fun x : Fin n → ℝ => fderiv ℝ (Function.uncurry φ) (0, x)) := by
    rw [← contDiffOn_univ]
    exact hfderiv_cd.comp hinj.contDiffOn (fun x _ => ⟨h0mem, trivial⟩)
  exact hcomp_cd.clm_apply contDiff_const

private lemma part2 (k : ℕ) :
    ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X := by
  let e : ℝ ≃ ℝ := Equiv.ofBijective (hk k) (bijective_hk k)
  let g : ℝ → ℝ := e.symm
  have hgh : ∀ x, g (hk k x) = x := e.symm_apply_apply
  have hhg : ∀ y, hk k (g y) = y := e.apply_symm_apply
  have hk_ne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hg_cd_at : ∀ y, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g y ∧
      HasDerivAt g (Xk k (g y)) y := by
    intro y
    let a := g y
    have ha : hk k a = y := hhg y
    have hcd_a : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hk k) a :=
      (contDiff_hk k).contDiffAt
    have hd_a : HasDerivAt (hk k) (Xk k a)⁻¹ a := hasDerivAt_hk k a
    have hne : (Xk k a)⁻¹ ≠ 0 := inv_ne_zero (by linarith [(Xk_bounds k a).1])
    have hstrict : HasStrictDerivAt (hk k) (Xk k a)⁻¹ a :=
      hcd_a.hasStrictDerivAt' hd_a hk_ne
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (Xk k a)⁻¹ hne)
    have hf' : HasFDerivAt (hk k) (f' : ℝ →L[ℝ] ℝ) a := by
      have h1 : HasFDerivAt (hk k) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xk k a)⁻¹) a :=
        hd_a.hasFDerivAt
      convert h1 using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut]
    have hstrictF : HasStrictFDerivAt (hk k) (f' : ℝ →L[ℝ] ℝ) a :=
      hcd_a.hasStrictFDerivAt' hf' hk_ne
    have heq : g =ᶠ[𝓝 y] hcd_a.localInverse hf' hk_ne := by
      have huniq := hstrictF.localInverse_unique (g := g)
        (Filter.Eventually.of_forall hgh)
      rw [ha] at huniq
      exact huniq
    have hcd_loc : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (hcd_a.localInverse hf' hk_ne) y := by
      have h := hcd_a.to_localInverse hf' hk_ne
      rw [ha] at h
      exact h
    have hcd_g : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g y :=
      hcd_loc.congr_of_eventuallyEq heq
    have hd_loc : HasStrictDerivAt (hstrict.localInverse (hk k) (Xk k a)⁻¹ a hne)
        ((Xk k a)⁻¹)⁻¹ y := by
      have h := hstrict.to_localInverse hne
      rw [ha] at h
      exact h
    have heq2 : g =ᶠ[𝓝 y] hstrict.localInverse (hk k) (Xk k a)⁻¹ a hne := by
      have huniq2 := (hstrict.hasStrictFDerivAt_equiv hne).localInverse_unique (g := g)
        (Filter.Eventually.of_forall hgh)
      rw [ha] at huniq2
      exact huniq2
    have hd_g : HasDerivAt g (Xk k a) y := by
      have h := (hd_loc.hasDerivAt).congr_of_eventuallyEq heq2
      rw [inv_inv] at h
      exact h
    exact ⟨hcd_g, hd_g⟩
  have hg_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g :=
    contDiff_iff_contDiffAt.mpr (fun y => (hg_cd_at y).1)
  have hg_deriv : ∀ y, HasDerivAt g (Xk k (g y)) y := fun y => (hg_cd_at y).2
  refine ⟨Xk k, fun t x => g (hk k x + t), ?_, ?_, ?_, ?_, contDiff_Xk k, not_contDiff_Xk_succ k⟩
  · intro x
    simp [hgh]
  · intro s t x
    simp [hhg, add_assoc, add_comm]
  · intro t x
    have h1 : HasDerivAt (fun s : ℝ => hk k x + s) 1 t :=
      (hasDerivAt_id t).const_add (hk k x)
    have h2 : HasDerivAt g (Xk k (g (hk k x + t))) (hk k x + t) := hg_deriv (hk k x + t)
    have hcomp : HasDerivAt (fun s : ℝ => g (hk k x + s)) (Xk k (g (hk k x + t)) * 1) t :=
      h2.comp t h1
    rw [mul_one] at hcomp
    exact hcomp
  · have hunc : Function.uncurry (fun t x => g (hk k x + t)) =
        fun p : ℝ × ℝ => g (hk k p.2 + p.1) := rfl
    rw [hunc]
    exact hg_cd.comp (((contDiff_hk k).comp contDiff_snd).add contDiff_fst)

end OMA_mo_80373_Proof

theorem OMA.solution : type_of% @OMA.S_mo_80373.main :=
  ⟨OMA_mo_80373_Proof.part1, OMA_mo_80373_Proof.part2⟩
