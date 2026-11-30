import OMAStatements.S_mo_248871
import Mathlib

namespace OMA.S_mo_248871.Aux

open Matrix Filter Topology

lemma ker2 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} {v : Fin n → ℂ}
    (hs : M.charpoly.rootMultiplicity l = 1) (hv : v ≠ 0) (hMv : M *ᵥ v = l • v)
    (y : Fin n → ℂ) (hy : M *ᵥ (M *ᵥ y - l • y) - l • (M *ᵥ y - l • y) = 0) :
    ∃ c : ℂ, y = c • v := by
  have hfin : Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLin' M) l) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hs]
  have key : ∀ z : Fin n → ℂ, ((Matrix.toLin' M) - l • 1) z = M *ᵥ z - l • z := by
    intro z
    simp
  have hvm : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' M) l := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by rw [pow_one, key, hMv, sub_self]⟩
  have hym : y ∈ Module.End.maxGenEigenspace (Matrix.toLin' M) l := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    rw [pow_two, Module.End.mul_apply, key, key]
    exact hy
  have hv' : (⟨v, hvm⟩ : Module.End.maxGenEigenspace (Matrix.toLin' M) l) ≠ 0 := by
    intro h
    exact hv (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv').1 hfin ⟨y, hym⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

lemma la {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} {v w : Fin n → ℂ}
    (hs : M.charpoly.rootMultiplicity l = 1) (hv : v ≠ 0) (hw : w ≠ 0)
    (hMv : M *ᵥ v = l • v) (hwM : w ᵥ* M = l • w) :
    (∀ y, M *ᵥ y - l • y = 0 → ∃ c : ℂ, y = c • v) ∧ w ⬝ᵥ v ≠ 0 ∧
      (∀ y, w ⬝ᵥ y = 0 → ∃ z, M *ᵥ z - l • z = y) ∧
      (∀ z, w ⬝ᵥ (M *ᵥ z - l • z) = 0) := by
  have hk2 := ker2 hs hv hMv
  have hwT : ∀ z, w ⬝ᵥ (M *ᵥ z - l • z) = 0 := by
    intro z
    rw [dotProduct_sub, dotProduct_mulVec, hwM, smul_dotProduct, dotProduct_smul, sub_self]
  have hk1 : ∀ y, M *ᵥ y - l • y = 0 → ∃ c : ℂ, y = c • v := fun y hy =>
    hk2 y (by rw [hy]; simp)
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.mulVecLin M - l • LinearMap.id
  have hT : ∀ z, T z = M *ᵥ z - l • z := fun z => rfl
  have hTv : ∀ c : ℂ, M *ᵥ (c • v) - l • (c • v) = 0 := by
    intro c
    rw [Matrix.mulVec_smul, hMv, smul_comm, sub_self]
  have hker : LinearMap.ker T = Submodule.span ℂ {v} := by
    ext y
    rw [LinearMap.mem_ker, hT, Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨c, rfl⟩ := hk1 y h
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact hTv c
  have hdisj : LinearMap.range T ⊓ Submodule.span ℂ {v} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    obtain ⟨⟨z, hz⟩, hy2⟩ := hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy2
    have h2 : M *ᵥ (M *ᵥ z - l • z) - l • (M *ᵥ z - l • z) = 0 := by
      rw [← hT z, hz, ← hc]
      exact hTv c
    obtain ⟨d, hd⟩ := hk2 z h2
    rw [← hz, hT, hd]
    exact hTv d
  have hfin : Module.finrank ℂ ↥(LinearMap.range T ⊔ Submodule.span ℂ {v}) = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T)
      (Submodule.span ℂ {v})
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    rw [hdisj, finrank_bot, add_zero] at h1
    rw [hker, finrank_span_singleton hv, Module.finrank_fin_fun] at h2
    rw [h1, finrank_span_singleton hv]
    exact h2
  have htop : LinearMap.range T ⊔ Submodule.span ℂ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_fin_fun])
  have hdec : ∀ y, ∃ z, ∃ c : ℂ, y = (M *ᵥ z - l • z) + c • v := by
    intro y
    have hy : y ∈ LinearMap.range T ⊔ Submodule.span ℂ {v} := by
      rw [htop]
      trivial
    obtain ⟨a, ⟨z, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨z, c, by rw [← hab, hT]⟩
  have hwv : w ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hw
    funext i
    obtain ⟨z, c, hzc⟩ := hdec (Pi.single i 1)
    have h3 := congrArg (fun y => w ⬝ᵥ y) hzc
    simp only [dotProduct_add, hwT, dotProduct_smul, h0, smul_zero, add_zero,
      dotProduct_single, mul_one] at h3
    simpa using h3
  refine ⟨hk1, hwv, ?_, hwT⟩
  intro y hy
  obtain ⟨z, c, hzc⟩ := hdec y
  have h3 := congrArg (fun y => w ⬝ᵥ y) hzc
  simp only [dotProduct_add, hwT, dotProduct_smul, hy, smul_eq_mul, zero_add] at h3
  have hc : c = 0 := (mul_eq_zero.1 h3.symm).resolve_right hwv
  exact ⟨z, by rw [hzc, hc, zero_smul, add_zero]⟩

lemma sys_iff {n : ℕ} (M A' : Matrix (Fin n) (Fin n) ℂ) (l K : ℂ) (v v' : Fin n → ℂ) :
    (M - l • 1) *ᵥ v' = (K • 1 - A') *ᵥ v ↔ M *ᵥ v' - l • v' = K • v - A' *ᵥ v := by
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]

lemma hasDerivAt_mulVec {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' : Matrix (Fin n) (Fin n) ℂ} {f : ℝ → Fin n → ℂ} {f' : Fin n → ℂ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun y => A y i j) (A' i j) x) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => A y *ᵥ f y) (A' *ᵥ f x + A x *ᵥ f') x := by
  rw [hasDerivAt_pi]
  intro i
  have hfj : ∀ j, HasDerivAt (fun y => f y j) (f' j) x := hasDerivAt_pi.1 hf
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hfj j))
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using h

lemma hasDerivAt_dot {n : ℕ} (w : Fin n → ℂ) {f : ℝ → Fin n → ℂ} {f' : Fin n → ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y => w ⬝ᵥ f y) (w ⬝ᵥ f') x := by
  have hfj : ∀ j, HasDerivAt (fun y => f y j) (f' j) x := hasDerivAt_pi.1 hf
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => HasDerivAt.const_mul (w j) (hfj j))
  simpa [dotProduct] using h

lemma core {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' : Matrix (Fin n) (Fin n) ℂ}
    {x₀ : ℝ} {vt : ℝ → Fin n → ℂ} {vt' : Fin n → ℂ} {lt : ℝ → ℂ} {l' : ℂ}
    (hA : ∀ i j, HasDerivAt (fun y => A y i j) (A' i j) x₀) (hvt : HasDerivAt vt vt' x₀)
    (hlt : HasDerivAt lt l' x₀) (heq : ∀ᶠ x in 𝓝 x₀, A x *ᵥ vt x = lt x • vt x) :
    A x₀ *ᵥ vt' - lt x₀ • vt' = l' • vt x₀ - A' *ᵥ vt x₀ := by
  have h1 := hasDerivAt_mulVec hA hvt
  have h2 : HasDerivAt (fun y => lt y • vt y) (lt x₀ • vt' + l' • vt x₀) x₀ := hlt.fun_smul hvt
  have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
  calc A x₀ *ᵥ vt' - lt x₀ • vt'
      = (A' *ᵥ vt x₀ + A x₀ *ᵥ vt') - A' *ᵥ vt x₀ - lt x₀ • vt' := by abel
    _ = (lt x₀ • vt' + l' • vt x₀) - A' *ᵥ vt x₀ - lt x₀ • vt' := by rw [h3]
    _ = l' • vt x₀ - A' *ᵥ vt x₀ := by abel

lemma eig_unique {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {x₀ : ℝ} {l₀ : ℂ}
    (hAd : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) x₀)
    (hs : (A x₀).charpoly.rootMultiplicity l₀ = 1) :
    ∃ cb : ℂ, ∀ lt : ℝ → ℂ, (∀ᶠ x in 𝓝 x₀, ∃ y : Fin n → ℂ, y ≠ 0 ∧ A x *ᵥ y = lt x • y) →
      lt x₀ = l₀ → DifferentiableAt ℝ lt x₀ → deriv lt x₀ = cb := by
  let P : ℝ × ℂ → ℂ := fun q => (Matrix.scalar (Fin n) q.2 - A q.1).det
  have hent : ∀ i j : Fin n, DifferentiableAt ℝ
      (fun q : ℝ × ℂ => (Matrix.scalar (Fin n) q.2 - A q.1) i j) (x₀, l₀) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    have hAq : DifferentiableAt ℝ (fun q : ℝ × ℂ => A q.1 i j) (x₀, l₀) :=
      DifferentiableAt.comp (𝕜 := ℝ) (g := fun x => A x i j) (f := fun q : ℝ × ℂ => q.1)
        (x₀, l₀) (hAd i j) differentiableAt_fst
    refine DifferentiableAt.sub ?_ hAq
    split_ifs
    · exact differentiableAt_snd
    · exact differentiableAt_const _
  have hP : DifferentiableAt ℝ P (x₀, l₀) := by
    simp only [P, Matrix.det_apply']
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.mul (differentiableAt_const _) ?_
    have hprod : DifferentiableAt ℝ
        (∏ i, fun q : ℝ × ℂ => (Matrix.scalar (Fin n) q.2 - A q.1) (σ i) i) (x₀, l₀) :=
      Finset.prod_induction _ (fun f => DifferentiableAt ℝ f (x₀, l₀))
        (fun f g hf hg => hf.mul hg) (differentiableAt_const (1 : ℂ))
        (fun i _ => hent (σ i) i)
    rw [Finset.prod_fn] at hprod
    exact hprod
  have hne : (A x₀).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hD : (A x₀).charpoly.derivative.eval l₀ ≠ 0 := by
    intro h0
    have hroot : (A x₀).charpoly.IsRoot l₀ :=
      (Polynomial.rootMultiplicity_pos hne).1 (by rw [hs]; norm_num)
    have h1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hne).2 ⟨hroot, h0⟩
    rw [hs] at h1
    exact lt_irrefl _ h1
  have hz : ∀ c : ℂ, fderiv ℝ P (x₀, l₀) ((0 : ℝ), c) =
      (A x₀).charpoly.derivative.eval l₀ * c := by
    intro c
    have hlin : HasDerivAt (fun t : ℝ => l₀ + (t : ℂ) * c) c 0 := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      simpa using (h0.mul_const c).const_add l₀
    have hγ : HasDerivAt (fun t : ℝ => ((x₀, l₀ + (t : ℂ) * c) : ℝ × ℂ)) ((0 : ℝ), c) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).prodMk hlin
    have h1 := hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    have h2 := ((A x₀).charpoly.hasDerivAt (l₀ + ((0 : ℝ) : ℂ) * c)).comp (0 : ℝ) hlin
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    have hfun : (P ∘ fun t : ℝ => ((x₀, l₀ + (t : ℂ) * c) : ℝ × ℂ)) =
        ((fun z => (A x₀).charpoly.eval z) ∘ fun t : ℝ => l₀ + (t : ℂ) * c) := by
      funext t
      simp [P, Matrix.eval_charpoly]
    rw [hfun] at h1
    exact h1.unique h2
  refine ⟨-(fderiv ℝ P (x₀, l₀) ((1 : ℝ), (0 : ℂ))) / (A x₀).charpoly.derivative.eval l₀, ?_⟩
  intro lt hev h0 hlt
  have hγ : HasDerivAt (fun x => ((x, lt x) : ℝ × ℂ)) ((1 : ℝ), deriv lt x₀) x₀ :=
    (hasDerivAt_id x₀).prodMk hlt.hasDerivAt
  have h1 := hP.hasFDerivAt.comp_hasDerivAt_of_eq x₀ hγ (by simp [h0])
  have h2 : HasDerivAt (fun x => P (x, lt x)) 0 x₀ := by
    apply (hasDerivAt_const x₀ (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hev] with x hx
    obtain ⟨y, hy, hAy⟩ := hx
    show (Matrix.scalar (Fin n) (lt x) - A x).det = 0
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨y, hy, ?_⟩
    rw [Matrix.sub_mulVec, hAy]
    ext i
    simp [Matrix.scalar_apply]
  have h3 := h1.unique h2
  have hsplit : ((1 : ℝ), deriv lt x₀) = ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), deriv lt x₀) := by
    simp
  rw [hsplit, map_add, hz] at h3
  rw [eq_div_iff hD]
  linear_combination h3

lemma local_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × E → E} {k : WithTop ℕ∞} (pn : k ≠ 0) {ψ : ℝ → E} {x1 : ℝ} {c : E}
    (hF : ContDiffAt ℝ k F (x1, ψ x1))
    (hinv : (fderiv ℝ F (x1, ψ x1) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (hc : ContinuousAt ψ x1) (heq : ∀ᶠ x in 𝓝 x1, F (x, ψ x) = c) :
    ContDiffAt ℝ k ψ x1 := by
  have h1 := hF.eventually_apply_eq_iff_implicitFunction pn hinv
  have ht : Tendsto (fun x => (x, ψ x)) (𝓝 x1) (𝓝 (x1, ψ x1)) :=
    tendsto_id.prodMk_nhds hc.tendsto
  have hc1 : F (x1, ψ x1) = c := heq.self_of_nhds
  have h2 : ψ =ᶠ[𝓝 x1] hF.implicitFunction pn hinv := by
    filter_upwards [ht.eventually h1, heq] with x hx hx'
    exact (hx.1 (hx'.trans hc1.symm)).symm
  exact (hF.contDiffAt_implicitFunction pn hinv).congr_of_eventuallyEq h2

lemma ift_branch {n : ℕ} {a b x₀ : ℝ} {k : ℕ∞} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {l₀ : ℂ}
    {v w : Fin n → ℂ} (hx : x₀ ∈ Set.Ioo a b) (hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞))
    (hA : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) (Set.Ioo a b))
    (hker : ∀ y, A x₀ *ᵥ y - l₀ • y = 0 → ∃ c : ℂ, y = c • v) (hwv : w ⬝ᵥ v ≠ 0)
    (hAv : A x₀ *ᵥ v = l₀ • v) (hwA : w ᵥ* A x₀ = l₀ • w) :
    ∃ ε > 0, ∃ (lam : ℝ → ℂ) (u : ℝ → Fin n → ℂ),
      Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ Set.Ioo a b ∧
      ContDiffOn ℝ k lam (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
      ContDiffOn ℝ k u (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
      lam x₀ = l₀ ∧ u x₀ = v ∧
      (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), A x *ᵥ u x = lam x • u x ∧ u x ≠ 0) := by
  have pn : (k : WithTop ℕ∞) ≠ 0 := (lt_of_lt_of_le zero_lt_one hk1).ne'
  let F : ℝ × ((Fin n → ℂ) × ℂ) → (Fin n → ℂ) × ℂ :=
    fun p => (A p.1 *ᵥ p.2.1 - p.2.2 • p.2.1, w ⬝ᵥ p.2.1)
  let p0 : ℝ × ((Fin n → ℂ) × ℂ) := (x₀, (v, l₀))
  have hSo : IsOpen (Set.Ioo a b ×ˢ (Set.univ : Set ((Fin n → ℂ) × ℂ))) :=
    isOpen_Ioo.prod isOpen_univ
  have hFcd : ContDiffOn ℝ k F (Set.Ioo a b ×ˢ Set.univ) := by
    refine ContDiffOn.prodMk ?_ ?_
    · rw [contDiffOn_pi]
      intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine ContDiffOn.sub ?_ ?_
      · refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
        · exact (hA i j).comp contDiffOn_fst (fun p hp => (Set.mem_prod.1 hp).1)
        · exact ((contDiff_apply ℝ ℂ j).comp (contDiff_fst.comp contDiff_snd)).contDiffOn
      · exact ((contDiff_snd.comp contDiff_snd).mul
          ((contDiff_apply ℝ ℂ i).comp (contDiff_fst.comp contDiff_snd))).contDiffOn
    · simp only [dotProduct]
      exact (ContDiff.sum fun i _ => contDiff_const.mul
        ((contDiff_apply ℝ ℂ i).comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  have hp0S : p0 ∈ Set.Ioo a b ×ˢ (Set.univ : Set ((Fin n → ℂ) × ℂ)) := ⟨hx, trivial⟩
  have cdf : ContDiffAt ℝ k F p0 := hFcd.contDiffAt (hSo.mem_nhds hp0S)
  have hdir : ∀ h : (Fin n → ℂ) × ℂ, fderiv ℝ F p0 ((0 : ℝ), h) =
      (A x₀ *ᵥ h.1 - (l₀ • h.1 + h.2 • v), w ⬝ᵥ h.1) := by
    intro h
    have h1' : HasDerivAt (fun t : ℝ => v + t • h.1) h.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h.1).const_add v
    have h2' : HasDerivAt (fun t : ℝ => l₀ + t • h.2) h.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h.2).const_add l₀
    have hγ : HasDerivAt (fun t : ℝ => ((x₀, (v + t • h.1, l₀ + t • h.2)) :
        ℝ × ((Fin n → ℂ) × ℂ))) ((0 : ℝ), h) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).prodMk (h1'.prodMk h2')
    have hA0 : ∀ i j, HasDerivAt (fun _ : ℝ => A x₀ i j)
        ((0 : Matrix (Fin n) (Fin n) ℂ) i j) 0 := fun i j => hasDerivAt_const _ _
    have hF1 : HasDerivAt (fun t : ℝ => F (x₀, (v + t • h.1, l₀ + t • h.2)))
        (A x₀ *ᵥ h.1 - (l₀ • h.1 + h.2 • v), w ⬝ᵥ h.1) 0 := by
      have e1 := hasDerivAt_mulVec (A := fun _ => A x₀) hA0 h1'
      have e2 := h2'.fun_smul h1'
      have e3 := hasDerivAt_dot w h1'
      have e4 := (e1.sub e2).prodMk e3
      simpa [F] using e4
    have hF2 := (cdf.differentiableAt pn).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ
      (by simp [p0])
    exact hF2.unique hF1
  have hinj : Function.Injective
      (fderiv ℝ F p0 ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hdir] at hh
    have e1 : A x₀ *ᵥ h.1 - (l₀ • h.1 + h.2 • v) = 0 := congrArg Prod.fst hh
    have e2 : w ⬝ᵥ h.1 = 0 := congrArg Prod.snd hh
    have hw1 : w ⬝ᵥ (A x₀ *ᵥ h.1) = l₀ * (w ⬝ᵥ h.1) := by
      rw [dotProduct_mulVec, hwA, smul_dotProduct, smul_eq_mul]
    have e3 : h.2 * (w ⬝ᵥ v) = 0 := by
      have h4 := congrArg (fun y => w ⬝ᵥ y) e1
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hw1,
        dotProduct_zero] at h4
      rw [e2] at h4
      linear_combination -h4
    have hh2 : h.2 = 0 := (mul_eq_zero.1 e3).resolve_right hwv
    rw [hh2, zero_smul, add_zero] at e1
    obtain ⟨c, hc⟩ := hker h.1 e1
    have hc0 : c = 0 := by
      rw [hc, dotProduct_smul, smul_eq_mul] at e2
      exact (mul_eq_zero.1 e2).resolve_right hwv
    exact Prod.ext (by simp [hc, hc0]) (by simp [hh2])
  have hinv : (fderiv ℝ F p0 ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)).IsInvertible := by
    have hsurj : Function.Surjective ((fderiv ℝ F p0 ∘L
        ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)) :
          ((Fin n → ℂ) × ℂ) →ₗ[ℝ] ((Fin n → ℂ) × ℂ)) :=
      LinearMap.injective_iff_surjective.1 hinj
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x => rfl⟩
  have hψ0 : cdf.implicitFunction pn hinv x₀ = (v, l₀) := cdf.implicitFunction_apply_self pn hinv
  have hψeq : ∀ᶠ x in 𝓝 x₀, F (x, cdf.implicitFunction pn hinv x) = F p0 :=
    cdf.eventually_apply_implicitFunction pn hinv
  have hψcd : ContDiffAt ℝ k (cdf.implicitFunction pn hinv) x₀ :=
    cdf.contDiffAt_implicitFunction pn hinv
  set ψ := cdf.implicitFunction pn hinv with hψdef
  have hFc : ContinuousAt
      (fun p => fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)) p0 :=
    ((hFcd.continuousOn_fderiv_of_isOpen hSo hk1).continuousAt
      (hSo.mem_nhds hp0S)).clm_comp continuousAt_const
  have hinvN : ∀ᶠ p in 𝓝 p0,
      (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)).IsInvertible :=
    hFc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  have ht : Tendsto (fun x => (x, ψ x)) (𝓝 x₀) (𝓝 p0) := by
    have h := tendsto_id.prodMk_nhds hψcd.continuousAt.tendsto
    rw [hψ0] at h
    exact h
  have hone : (1 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hgood : ∀ᶠ x1 in 𝓝 x₀, x1 ∈ Set.Ioo a b ∧ ContinuousAt ψ x1 ∧
      (∀ᶠ x in 𝓝 x1, F (x, ψ x) = F p0) ∧
      (fderiv ℝ F (x1, ψ x1) ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)).IsInvertible := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, (hψcd.of_le hk1).eventually hone,
      hψeq.eventually_nhds, ht.eventually hinvN] with x1 h1 h2 h3 h4
    exact ⟨h1, h2.continuousAt, h3, h4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  have hJ : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), dist x x₀ < ε := by
    intro x hx'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx'.1, hx'.2]
  have hcdJ : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), ContDiffAt ℝ k ψ x := by
    intro x1 hx1
    obtain ⟨h1, h2, h3, h4⟩ := hball (hJ x1 hx1)
    exact local_cd pn (hFcd.contDiffAt (hSo.mem_nhds ⟨h1, trivial⟩)) h4 h2 h3
  have hF0 : F p0 = (0, w ⬝ᵥ v) := by
    simp [F, p0, hAv]
  have hEq : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε),
      A x *ᵥ (ψ x).1 = (ψ x).2 • (ψ x).1 ∧ (ψ x).1 ≠ 0 := by
    intro x1 hx1
    obtain ⟨-, -, h3, -⟩ := hball (hJ x1 hx1)
    have h := h3.self_of_nhds
    rw [hF0] at h
    have h5 : A x1 *ᵥ (ψ x1).1 - (ψ x1).2 • (ψ x1).1 = 0 := congrArg Prod.fst h
    have h6 : w ⬝ᵥ (ψ x1).1 = w ⬝ᵥ v := congrArg Prod.snd h
    refine ⟨sub_eq_zero.1 h5, fun h0 => hwv ?_⟩
    rw [← h6, h0, dotProduct_zero]
  refine ⟨ε, hε, fun x => (ψ x).2, fun x => (ψ x).1, ?_, ?_, ?_, by simp [hψ0],
    by simp [hψ0], hEq⟩
  · intro x1 hx1
    exact (hball (hJ x1 hx1)).1
  · intro x1 hx1
    exact (hcdJ x1 hx1).snd.contDiffWithinAt
  · intro x1 hx1
    exact (hcdJ x1 hx1).fst.contDiffWithinAt

end OMA.S_mo_248871.Aux

open Matrix Filter Topology OMA.S_mo_248871.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_248871.main := by
  intro n a b x₀ k A l₀ v w hx hk hA hs hv hw hAv hwA A' K₀ Sys Branch
  obtain ⟨hker, hwv, hrange, hwT⟩ := la hs hv hw hAv hwA
  have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have pn : (k : WithTop ℕ∞) ≠ 0 := (lt_of_lt_of_le zero_lt_one hk1).ne'
  have hAcd : ∀ i j, ContDiffAt ℝ k (fun x => A x i j) x₀ := fun i j =>
    (hA i j).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
  have hAd : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) x₀ := fun i j => by
    simpa [A'] using ((hAcd i j).differentiableAt pn).hasDerivAt
  have hSys : ∀ K v', Sys K v' ↔ A x₀ *ᵥ v' - l₀ • v' = K • v - A' *ᵥ v := fun K v' =>
    sys_iff (A x₀) A' l₀ K v v'
  have hS1 : ∀ K v', Sys K v' → K = K₀ := by
    intro K v' h
    rw [hSys] at h
    have h2 : w ⬝ᵥ (K • v - A' *ᵥ v) = 0 := by
      rw [← h]
      exact hwT v'
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
    show K = (w ⬝ᵥ (A' *ᵥ v)) / (w ⬝ᵥ v)
    rw [eq_div_iff hwv]
    linear_combination h2
  have hS2 : ∃ v', Sys K₀ v' := by
    obtain ⟨z, hz⟩ := hrange (K₀ • v - A' *ᵥ v) (by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      show (w ⬝ᵥ (A' *ᵥ v)) / (w ⬝ᵥ v) * (w ⬝ᵥ v) - _ = 0
      rw [div_mul_cancel₀ _ hwv, sub_self])
    exact ⟨z, (hSys _ _).2 hz⟩
  have hS3 : ∀ v' v'', Sys K₀ v' → Sys K₀ v'' → ∃ c : ℂ, v' = v'' + c • v := by
    intro v' v'' h1 h2
    rw [hSys] at h1 h2
    obtain ⟨c, hc⟩ := hker (v' - v'') (by
      rw [Matrix.mulVec_sub, smul_sub]
      rw [show A x₀ *ᵥ v' - A x₀ *ᵥ v'' - (l₀ • v' - l₀ • v'') =
        (A x₀ *ᵥ v' - l₀ • v') - (A x₀ *ᵥ v'' - l₀ • v'') by abel, h1, h2, sub_self])
    exact ⟨c, by rw [← hc]; abel⟩
  have hS4 : ∀ v' (c : ℂ), Sys K₀ v' → Sys K₀ (v' + c • v) := by
    intro v' c h
    rw [hSys] at h ⊢
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, smul_add, smul_comm l₀ c v, ← h]
    abel
  have hbranch : ∀ vt, Branch vt → Sys K₀ (deriv vt x₀) := by
    rintro vt ⟨hev, hv0, hd⟩
    have hvt := hd.hasDerivAt
    have hdot := hasDerivAt_dot w hvt
    have hne : ∀ᶠ x in 𝓝 x₀, w ⬝ᵥ vt x ≠ 0 :=
      hdot.continuousAt.eventually_ne (by rw [hv0]; exact hwv)
    have hnum := hasDerivAt_dot w (hasDerivAt_mulVec hAd hvt)
    have hμd := hnum.fun_div hdot (by rw [hv0]; exact hwv)
    have heq : ∀ᶠ x in 𝓝 x₀, A x *ᵥ vt x =
        ((w ⬝ᵥ (A x *ᵥ vt x)) / (w ⬝ᵥ vt x)) • vt x := by
      filter_upwards [hev, hne] with x hx1 hx2
      obtain ⟨_, m, hm⟩ := hx1
      have hmx : (w ⬝ᵥ (A x *ᵥ vt x)) / (w ⬝ᵥ vt x) = m := by
        rw [hm, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hx2, mul_one]
      rw [hmx, hm]
    have hc := core hAd hvt hμd heq
    have hμ0 : (w ⬝ᵥ (A x₀ *ᵥ vt x₀)) / (w ⬝ᵥ vt x₀) = l₀ := by
      rw [hv0, hAv, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hwv, mul_one]
    rw [hμ0, hv0] at hc
    have h' := (hSys _ _).2 hc
    rwa [hS1 _ _ h'] at h'
  obtain ⟨cb, hcb⟩ := eig_unique (fun i j => (hAd i j).differentiableAt) hs
  obtain ⟨ε, hε, lam, u, hsub, hlamcd, hucd, hlam0, hu0, hJ⟩ :=
    ift_branch hx hk1 hA hker hwv hAv hwA
  have hJn : Set.Ioo (x₀ - ε) (x₀ + ε) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hud : HasDerivAt u (deriv u x₀) x₀ :=
    ((hucd.contDiffAt hJn).differentiableAt pn).hasDerivAt
  have hlamd : HasDerivAt lam (deriv lam x₀) x₀ :=
    ((hlamcd.contDiffAt hJn).differentiableAt pn).hasDerivAt
  have hevJ : ∀ᶠ x in 𝓝 x₀, A x *ᵥ u x = lam x • u x ∧ u x ≠ 0 :=
    Filter.mem_of_superset hJn fun x hx' => hJ x hx'
  have hcu := core hAd hud hlamd (hevJ.mono fun x hx' => hx'.1)
  rw [hlam0, hu0] at hcu
  have husys0 := (hSys _ _).2 hcu
  have hlamK : deriv lam x₀ = K₀ := hS1 _ _ husys0
  have husys : Sys K₀ (deriv u x₀) := by rw [← hlamK]; exact husys0
  have hcbK : cb = K₀ := by
    rw [← hlamK]
    refine (hcb lam (hevJ.mono fun x hx' => ⟨u x, hx'.2, hx'.1⟩) hlam0
      hlamd.differentiableAt).symm
  refine ⟨⟨hwv, ε, hε, lam, u, hsub, hlamcd, hucd, hlam0, hu0, hJ, ?_⟩, ?_, ?_, ?_, hbranch, ?_⟩
  · intro v'
    constructor
    · intro h
      exact hS3 _ _ h husys
    · rintro ⟨c, hc⟩
      rw [hc]
      exact hS4 _ _ husys
  · intro lt hev h0 hd
    rw [hcb lt hev h0 hd, hcbK]
  · intro K
    constructor
    · rintro ⟨v', h⟩
      exact hS1 K v' h
    · intro h
      rw [h]
      exact hS2
  · intro v' hv'
    obtain ⟨c, hc⟩ := hS3 _ _ hv' husys
    have hs1 : HasDerivAt (fun x : ℝ => ((x - x₀ : ℝ) : ℂ)) 1 x₀ := by
      simpa using ((hasDerivAt_id x₀).sub_const x₀).ofReal_comp
    have hsc : HasDerivAt (fun x : ℝ => 1 + ((x - x₀ : ℝ) : ℂ) * c) c x₀ := by
      simpa using (hs1.mul_const c).const_add 1
    have hvtd : HasDerivAt (fun x => (1 + ((x - x₀ : ℝ) : ℂ) * c) • u x)
        (deriv u x₀ + c • v) x₀ := by
      have h1 := hsc.fun_smul hud
      simpa [hu0] using h1
    have hne : ∀ᶠ x in 𝓝 x₀, (1 + ((x - x₀ : ℝ) : ℂ) * c) ≠ 0 :=
      hsc.continuousAt.eventually_ne (by simp)
    refine ⟨fun x => (1 + ((x - x₀ : ℝ) : ℂ) * c) • u x, ⟨?_, by simp [hu0],
      hvtd.differentiableAt⟩, by rw [hvtd.deriv, hc]⟩
    filter_upwards [hevJ, hne] with x hx1 hx2
    refine ⟨smul_ne_zero hx2 hx1.2, lam x, ?_⟩
    rw [Matrix.mulVec_smul, hx1.1, smul_comm]
  · rintro vt hb v' hv' i j hvj
    have hsol := hbranch vt hb
    obtain ⟨-, hv0, hd⟩ := hb
    obtain ⟨c, hc⟩ := hS3 _ _ hsol hv'
    have hi := hasDerivAt_pi.1 hd.hasDerivAt i
    have hj := hasDerivAt_pi.1 hd.hasDerivAt j
    have h1 := hi.fun_div hj (by rw [hv0]; exact hvj)
    refine h1.congr_deriv ?_
    rw [hc, hv0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
