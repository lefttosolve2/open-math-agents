-- Credit: @longvvy
import OMAStatements.S_mo_248871

open Matrix Filter Topology

namespace MO248871

variable {n : ℕ}

lemma la_ker (M : Matrix (Fin n) (Fin n) ℂ) (l₀ : ℂ) (v : Fin n → ℂ)
    (hmult : M.charpoly.rootMultiplicity l₀ = 1) (hv : v ≠ 0) (hMv : M *ᵥ v = l₀ • v) :
    ∀ y, ((M - l₀ • 1) * (M - l₀ • 1)) *ᵥ y = 0 → ∃ c : ℂ, y = c • v := by
  let φ : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  have hfin : Module.finrank ℂ (Module.End.genEigenspace φ l₀ (2 : ℕ)) ≤ 1 := by
    have := LinearMap.finrank_genEigenspace_le φ l₀ 2
    rwa [Matrix.charpoly_toLin', hmult] at this
  have key : ∀ y, y ∈ Module.End.genEigenspace φ l₀ (2:ℕ) ↔
      ((M - l₀ • 1) * (M - l₀ • 1)) *ᵥ y = 0 := by
    intro y
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    have : (φ - l₀ • 1) ^ 2 = Matrix.toLin' ((M - l₀ • 1) * (M - l₀ • 1)) := by
      rw [sq, Matrix.toLin'_mul, map_sub, map_smul, Matrix.toLin'_one]; rfl
    rw [this, Matrix.toLin'_apply]
  have hBv : (M - l₀ • 1) *ᵥ v = 0 := by
    rw [sub_mulVec, hMv, smul_mulVec, one_mulVec, sub_self]
  have hvmem : v ∈ Module.End.genEigenspace φ l₀ (2:ℕ) := by
    rw [key, ← mulVec_mulVec, hBv, mulVec_zero]
  intro y hy
  have hymem := (key y).2 hy
  have hv' : (⟨v, hvmem⟩ : Module.End.genEigenspace φ l₀ (2:ℕ)) ≠ 0 := by
    intro h; apply hv; simpa using congrArg Subtype.val h
  have h1 : Module.finrank ℂ (Module.End.genEigenspace φ l₀ (2 : ℕ)) = 1 := by
    apply le_antisymm hfin
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hv'⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv').1 h1 ⟨y, hymem⟩
  exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩

lemma la_main (M : Matrix (Fin n) (Fin n) ℂ) (l₀ : ℂ) (v w : Fin n → ℂ)
    (hmult : M.charpoly.rootMultiplicity l₀ = 1) (hv : v ≠ 0) (hw : w ≠ 0)
    (hMv : M *ᵥ v = l₀ • v) (hwM : w ᵥ* M = l₀ • w) :
    (∀ y, (M - l₀ • 1) *ᵥ y = 0 → ∃ c : ℂ, y = c • v) ∧ w ⬝ᵥ v ≠ 0 := by
  have h2 := la_ker M l₀ v hmult hv hMv
  have hBv : (M - l₀ • 1) *ᵥ v = 0 := by
    rw [sub_mulVec, hMv, smul_mulVec, one_mulVec, sub_self]
  have hker : ∀ y, (M - l₀ • 1) *ᵥ y = 0 → ∃ c : ℂ, y = c • v := fun y hy =>
    h2 y (by rw [← mulVec_mulVec, hy, mulVec_zero])
  refine ⟨hker, ?_⟩
  intro hwv
  have hwB : ∀ z, w ⬝ᵥ ((M - l₀ • 1) *ᵥ z) = 0 := by
    intro z
    rw [dotProduct_mulVec, vecMul_sub, hwM, vecMul_smul, vecMul_one, sub_self, zero_dotProduct]
  let ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => w ⬝ᵥ y
      map_add' := fun a b => dotProduct_add w a b
      map_smul' := fun c y => dotProduct_smul c w y }
  have hℓsurj : Function.Surjective ℓ := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    intro c; refine ⟨Pi.single i (c / w i), ?_⟩
    simp [ℓ, dotProduct_single, mul_div_cancel₀ _ hi]
  have hkerB : LinearMap.ker (Matrix.toLin' (M - l₀ • 1)) = Submodule.span ℂ {v} := by
    ext y; simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
    constructor
    · intro hy; obtain ⟨c, rfl⟩ := hker y hy; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; rw [mulVec_smul, hBv, smul_zero]
  have hrange : LinearMap.range (Matrix.toLin' (M - l₀ • 1)) = LinearMap.ker ℓ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z, rfl⟩
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
      exact hwB z
    · have e1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M - l₀ • 1))
      have e2 := LinearMap.finrank_range_add_finrank_ker ℓ
      rw [hkerB, finrank_span_singleton hv] at e1
      rw [LinearMap.range_eq_top.2 hℓsurj, finrank_top, Module.finrank_self] at e2
      omega
  have hvr : v ∈ LinearMap.range (Matrix.toLin' (M - l₀ • 1)) := by
    rw [hrange]; exact hwv
  obtain ⟨z, hz⟩ := hvr
  rw [Matrix.toLin'_apply] at hz
  obtain ⟨c, hc⟩ := h2 z (by rw [← mulVec_mulVec, hz, hBv])
  apply hv
  rw [← hz, hc, mulVec_smul, hBv, smul_zero]

lemma hasDerivAt_mulVec {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' : Matrix (Fin n) (Fin n) ℂ}
    {y : ℝ → Fin n → ℂ} {y' : Fin n → ℂ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) x) (hy : HasDerivAt y y' x) :
    HasDerivAt (fun x => A x *ᵥ y x) (A' *ᵥ y x + A x *ᵥ y') x := by
  rw [hasDerivAt_pi]
  intro i
  simp only [mulVec, dotProduct, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA i j).mul (hasDerivAt_pi.1 hy j)

lemma key_deriv {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' : Matrix (Fin n) (Fin n) ℂ}
    {y : ℝ → Fin n → ℂ} {y' : Fin n → ℂ} {m : ℝ → ℂ} {m' : ℂ} {x₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) x₀) (hy : HasDerivAt y y' x₀)
    (hm : HasDerivAt m m' x₀) (heq : ∀ᶠ x in 𝓝 x₀, A x *ᵥ y x = m x • y x) :
    (A x₀ - m x₀ • 1) *ᵥ y' = (m' • 1 - A') *ᵥ y x₀ := by
  have h1 := hasDerivAt_mulVec hA hy
  have h2 : HasDerivAt (fun x => m x • y x) (m x₀ • y' + m' • y x₀) x₀ := hm.smul hy
  have h3 := h2.congr_of_eventuallyEq heq
  have := h1.unique h3
  rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
    sub_eq_sub_iff_add_eq_add, add_comm (A x₀ *ᵥ y'), this, add_comm]

lemma sys_K {B A' : Matrix (Fin n) (Fin n) ℂ} {v w v' : Fin n → ℂ} {K : ℂ}
    (hwB : w ᵥ* B = 0) (hwv : w ⬝ᵥ v ≠ 0)
    (h : B *ᵥ v' = (K • 1 - A') *ᵥ v) : K = (w ⬝ᵥ (A' *ᵥ v)) / (w ⬝ᵥ v) := by
  have := congrArg (w ⬝ᵥ ·) h
  simp only [dotProduct_mulVec w B, hwB, zero_dotProduct, sub_mulVec, smul_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  rw [eq_div_iff hwv]
  linear_combination -this

/-! ### Implicit function with `C^k` regularity on a neighbourhood -/

lemma implicit_eventually {E₂ F : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E₂ → F} {u₀ : ℝ × E₂} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hf : ∀ᶠ p in 𝓝 u₀, ContDiffAt ℝ k f p)
    (hinv : (fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ ℝ E₂).IsInvertible) :
    ∃ ψ : ℝ → E₂, ψ u₀.1 = u₀.2 ∧ ∀ᶠ x in 𝓝 u₀.1, ContDiffAt ℝ k ψ x ∧ f (x, ψ x) = f u₀ := by
  have pn : k ≠ 0 := by
    intro h; rw [h] at hk; exact absurd hk (by simp)
  have cdf : ContDiffAt ℝ k f u₀ := hf.self_of_nhds
  refine ⟨cdf.implicitFunction pn hinv, cdf.implicitFunction_apply_self pn hinv, ?_⟩
  have hcont : ContinuousAt (fun p => fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℝ E₂) u₀ :=
    ((cdf.fderiv_right (m := 0) (by simpa using hk)).clm_comp contDiffAt_const).continuousAt
  have hinvev : ∀ᶠ p in 𝓝 u₀,
      (fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℝ E₂).IsInvertible := by
    obtain ⟨e, he⟩ := hinv
    have hmem : (fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ ℝ E₂) ∈
        Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
          (E₂ ≃L[ℝ] F) → (E₂ →L[ℝ] F)) := ⟨e, he⟩
    filter_upwards [hcont.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)]
      with p hp
    obtain ⟨e', he'⟩ := hp
    exact ⟨e', he'⟩
  have hS := (hf.and (hinvev.and (cdf.eventually_apply_eq_iff_implicitFunction pn hinv)))
  have hS2 := hS.eventually_nhds
  have hψc : ContinuousAt (cdf.implicitFunction pn hinv) u₀.1 :=
    (cdf.contDiffAt_implicitFunction pn hinv).continuousAt
  have htend : Tendsto (fun x => (x, cdf.implicitFunction pn hinv x)) (𝓝 u₀.1) (𝓝 u₀) := by
    have := (continuousAt_id.prodMk hψc).tendsto
    rwa [id, cdf.implicitFunction_apply_self pn hinv] at this
  filter_upwards [htend.eventually hS2, cdf.eventually_apply_implicitFunction pn hinv]
    with x₁ hx₁ hfx₁
  refine ⟨?_, hfx₁⟩
  obtain ⟨hc1, hi1, -⟩ := hx₁.self_of_nhds
  have hψ₁ := hc1.contDiffAt_implicitFunction pn hi1
  have h0 := hc1.implicitFunction_apply_self pn hi1
  have htend1 : Tendsto (fun x => (x, hc1.implicitFunction pn hi1 x)) (𝓝 x₁)
      (𝓝 (x₁, cdf.implicitFunction pn hinv x₁)) := by
    have := (continuousAt_id.prodMk hψ₁.continuousAt).tendsto
    rwa [id, h0] at this
  apply hψ₁.congr_of_eventuallyEq
  filter_upwards [htend1.eventually hx₁, hc1.eventually_apply_implicitFunction pn hi1]
    with x hx3 hx4
  exact hx3.2.2.1 (hx4.trans hfx₁)

/-! ### The eigen-equation map -/

noncomputable def Fm (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (p : ℝ × ((Fin n → ℂ) × ℂ)) : (Fin n → ℂ) × ℂ :=
  ((A p.1 - p.2.2 • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ p.2.1, w ⬝ᵥ p.2.1)

lemma Fm_contDiffAt {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {w : Fin n → ℂ} {k : WithTop ℕ∞}
    {p : ℝ × ((Fin n → ℂ) × ℂ)} (hA : ∀ i j, ContDiffAt ℝ k (fun x => A x i j) p.1) :
    ContDiffAt ℝ k (Fm A w) p := by
  unfold Fm
  apply ContDiffAt.prodMk
  · rw [contDiffAt_pi]; intro i
    simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    apply ContDiffAt.sum; intro j _
    apply ContDiffAt.mul
    · apply ContDiffAt.sub
      · exact (hA i j).comp p contDiffAt_fst
      · exact contDiffAt_snd.snd.mul contDiffAt_const
    · exact (contDiffAt_pi.1 contDiffAt_snd.fst) j
  · simp only [dotProduct]
    apply ContDiffAt.sum; intro j _
    exact contDiffAt_const.mul ((contDiffAt_pi.1 contDiffAt_snd.fst) j)

lemma Fm_fderiv_inr {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {w v : Fin n → ℂ} {x₀ : ℝ} {l₀ : ℂ}
    (hd : DifferentiableAt ℝ (Fm A w) (x₀, (v, l₀))) (q : (Fin n → ℂ) × ℂ) :
    fderiv ℝ (Fm A w) (x₀, (v, l₀)) (0, q) =
      ((A x₀ - l₀ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ q.1 - q.2 • v, w ⬝ᵥ q.1) := by
  let γ : ℝ → ℝ × ((Fin n → ℂ) × ℂ) := fun t => (x₀, (v + t • q.1, l₀ + t • q.2))
  have hγ : HasDerivAt γ ((0:ℝ), q) 0 := by
    apply HasDerivAt.prodMk (hasDerivAt_const _ _)
    apply HasDerivAt.prodMk
    · simpa using ((hasDerivAt_id (0:ℝ)).smul_const q.1).const_add v
    · simpa using ((hasDerivAt_id (0:ℝ)).smul_const q.2).const_add l₀
  have h1 : HasDerivAt (Fm A w ∘ γ) (fderiv ℝ (Fm A w) (x₀, (v, l₀)) (0, q)) 0 := by
    apply HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hγ
    simp [γ]
  have hA : ∀ i j, HasDerivAt
      (fun t : ℝ => (A x₀ - (l₀ + t • q.2) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j)
      ((-(q.2 • (1 : Matrix (Fin n) (Fin n) ℂ))) i j) 0 := by
    intro i j
    have := ((((hasDerivAt_id (0:ℝ)).smul_const q.2).const_add l₀).mul_const
      ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).const_sub (A x₀ i j)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have hy : HasDerivAt (fun t : ℝ => v + t • q.1) q.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const q.1).const_add v
  have h2 : HasDerivAt (Fm A w ∘ γ)
      ((A x₀ - l₀ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ q.1 - q.2 • v, w ⬝ᵥ q.1) 0 := by
    have e : Fm A w ∘ γ = fun t : ℝ =>
        ((A x₀ - (l₀ + t • q.2) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (v + t • q.1),
          w ⬝ᵥ (v + t • q.1)) := by
      funext t; simp [Fm, γ]
    rw [e]
    apply HasDerivAt.prodMk
    · refine (hasDerivAt_mulVec hA hy).congr_deriv ?_
      simp only [zero_smul, add_zero, neg_mulVec, smul_mulVec, one_mulVec]
      abel
    · have h := ((hasDerivAt_id (0:ℝ)).smul_const (w ⬝ᵥ q.1)).const_add (w ⬝ᵥ v)
      refine (h.congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      simp [dotProduct_add, dotProduct_smul]
  exact h1.unique h2

lemma Fm_inr_invertible {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {w v : Fin n → ℂ} {x₀ : ℝ} {l₀ : ℂ}
    (hd : DifferentiableAt ℝ (Fm A w) (x₀, (v, l₀)))
    (hker : ∀ y, (A x₀ - l₀ • 1) *ᵥ y = 0 → ∃ c : ℂ, y = c • v) (hwv : w ⬝ᵥ v ≠ 0)
    (hwB : w ᵥ* (A x₀ - l₀ • 1) = 0) :
    (fderiv ℝ (Fm A w) (x₀, (v, l₀)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)).IsInvertible := by
  set T := fderiv ℝ (Fm A w) (x₀, (v, l₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin n → ℂ) × ℂ)
  have hT : ∀ q, T q = ((A x₀ - l₀ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ q.1 - q.2 • v,
      w ⬝ᵥ q.1) := fun q => by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact Fm_fderiv_inr hd q
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [hT, Prod.mk_eq_zero] at hq
    obtain ⟨h1, h2⟩ := hq
    have h3 := congrArg (w ⬝ᵥ ·) h1
    simp only [dotProduct_sub, dotProduct_mulVec w, hwB, zero_dotProduct, dotProduct_smul,
      smul_eq_mul, zero_sub, dotProduct_zero, neg_eq_zero, mul_eq_zero, hwv, or_false] at h3
    rw [h3, zero_smul, sub_zero] at h1
    obtain ⟨c, hc⟩ := hker _ h1
    rw [hc, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h2
    have hc0 : c = 0 := h2.resolve_right hwv
    ext1
    · simp [hc, hc0]
    · simp [h3]
  have hsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective (f := T.toLinearMap).1 hinj
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

lemma branch_exists {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b x₀ : ℝ} {k : ℕ∞} {l₀ : ℂ}
    {v w : Fin n → ℂ} (hx₀ : x₀ ∈ Set.Ioo a b) (hk : 1 ≤ k)
    (hA : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) (Set.Ioo a b))
    (hker : ∀ y, (A x₀ - l₀ • 1) *ᵥ y = 0 → ∃ c : ℂ, y = c • v) (hwv : w ⬝ᵥ v ≠ 0)
    (hwB : w ᵥ* (A x₀ - l₀ • 1) = 0) (hBv : (A x₀ - l₀ • 1) *ᵥ v = 0) :
    ∃ ε > 0, ∃ (lam : ℝ → ℂ) (u : ℝ → Fin n → ℂ),
      Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ Set.Ioo a b ∧
      ContDiffOn ℝ k lam (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
      ContDiffOn ℝ k u (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
      lam x₀ = l₀ ∧ u x₀ = v ∧
      (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), A x *ᵥ u x = lam x • u x ∧ u x ≠ 0) := by
  have hk' : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    intro h; rw [h] at hk'; exact absurd hk' (by simp)
  have hAat : ∀ x ∈ Set.Ioo a b, ∀ i j, ContDiffAt ℝ k (fun x => A x i j) x :=
    fun x hx i j => (hA i j).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hf : ∀ᶠ p in 𝓝 ((x₀, (v, l₀)) : ℝ × ((Fin n → ℂ) × ℂ)),
      ContDiffAt ℝ k (Fm A w) p := by
    have : ∀ᶠ p in 𝓝 ((x₀, (v, l₀)) : ℝ × ((Fin n → ℂ) × ℂ)), p.1 ∈ Set.Ioo a b :=
      continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx₀)
    filter_upwards [this] with p hp
    exact Fm_contDiffAt (hAat p.1 hp)
  have hd : DifferentiableAt ℝ (Fm A w) (x₀, (v, l₀)) := hf.self_of_nhds.differentiableAt hk0
  obtain ⟨ψ, hψ0, hψ⟩ := implicit_eventually hk' hf (Fm_inr_invertible hd hker hwv hwB)
  have hψ0' : ψ x₀ = (v, l₀) := hψ0
  have hψ' : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ k ψ x ∧ Fm A w (x, ψ x) = Fm A w (x₀, (v, l₀)) := hψ
  have hev := hψ'.and (isOpen_Ioo.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hIoo : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), dist x x₀ < ε := by
    intro x hx; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hFu₀ : Fm A w (x₀, (v, l₀)) = (0, w ⬝ᵥ v) := by simp [Fm, hBv]
  refine ⟨ε, hε, fun x => (ψ x).2, fun x => (ψ x).1, fun x hx => (hball (hIoo x hx)).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact (hball (hIoo x hx)).1.1.snd.contDiffWithinAt
  · intro x hx; exact (hball (hIoo x hx)).1.1.fst.contDiffWithinAt
  · simp [hψ0']
  · simp [hψ0']
  · intro x hx
    have h := (hball (hIoo x hx)).1.2
    rw [hFu₀] at h
    simp only [Fm, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h1; exact h1
    · intro h0
      apply hwv
      rw [← h2]
      simp only at h0
      rw [h0, dotProduct_zero]

/-! ### Uniqueness of the derivative of an eigenvalue -/

noncomputable def Dm (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (p : ℝ × ℂ) : ℂ :=
  (Matrix.scalar (Fin n) p.2 - A p.1).det

lemma Dm_differentiableAt {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {x₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) x₀) (μ : ℂ) :
    DifferentiableAt ℝ (Dm A) (x₀, μ) := by
  unfold Dm
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum; intro σ _
  apply DifferentiableAt.mul (differentiableAt_const _)
  have hentry : ∀ i, DifferentiableAt ℝ
      (fun y : ℝ × ℂ => (Matrix.scalar (Fin n) y.2 - A y.1) (σ i) i) (x₀, μ) := by
    intro i
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    apply DifferentiableAt.sub
    · split_ifs
      · exact differentiableAt_snd
      · exact differentiableAt_const _
    · have hfst : DifferentiableAt ℝ (Prod.fst : ℝ × ℂ → ℝ) (x₀, μ) := differentiableAt_fst
      exact (hA _ _).comp (x₀, μ) hfst
  exact (HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun i (y : ℝ × ℂ) => (Matrix.scalar (Fin n) y.2 - A y.1) (σ i) i)
    (fun i _ => (hentry i).hasFDerivAt)).differentiableAt

lemma Dm_zero {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (x : ℝ) (μ : ℂ) (y : Fin n → ℂ)
    (hy : y ≠ 0) (hxy : A x *ᵥ y = μ • y) : Dm A (x, μ) = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨y, hy, ?_⟩
  rw [sub_mulVec, hxy]
  ext i
  simp [Matrix.scalar_apply]

lemma deriv_root_unique {D : ℝ × ℂ → ℂ} {x₀ : ℝ} {l₀ g' : ℂ}
    (hD : DifferentiableAt ℝ D (x₀, l₀)) (hg : HasDerivAt (fun μ : ℂ => D (x₀, μ)) g' l₀)
    (hg0 : g' ≠ 0) {f₁ f₂ : ℝ → ℂ} {d₁ d₂ : ℂ} (h1 : HasDerivAt f₁ d₁ x₀)
    (h2 : HasDerivAt f₂ d₂ x₀) (e1 : f₁ x₀ = l₀) (e2 : f₂ x₀ = l₀)
    (z1 : ∀ᶠ x in 𝓝 x₀, D (x, f₁ x) = 0) (z2 : ∀ᶠ x in 𝓝 x₀, D (x, f₂ x) = 0) :
    d₁ = d₂ := by
  have key : ∀ (f : ℝ → ℂ) (d : ℂ), HasDerivAt f d x₀ → f x₀ = l₀ →
      (∀ᶠ x in 𝓝 x₀, D (x, f x) = 0) → fderiv ℝ D (x₀, l₀) ((1:ℝ), d) = 0 := by
    intro f d hfd hf0 hz
    have hc : HasDerivAt (fun x => (x, f x)) ((1:ℝ), d) x₀ := (hasDerivAt_id x₀).prodMk hfd
    have hA : HasDerivAt (D ∘ fun x => (x, f x)) (fderiv ℝ D (x₀, l₀) ((1:ℝ), d)) x₀ :=
      hD.hasFDerivAt.comp_hasDerivAt_of_eq x₀ hc (by simp [hf0])
    have hB : HasDerivAt (D ∘ fun x => (x, f x)) 0 x₀ :=
      (hasDerivAt_const x₀ (0:ℂ)).congr_of_eventuallyEq
        (by filter_upwards [hz] with x hx; simpa using hx)
    exact hA.unique hB
  have hL0 : ∀ c : ℂ, fderiv ℝ D (x₀, l₀) ((0:ℝ), c) = c * g' := by
    intro c
    have hline : HasDerivAt (fun t : ℝ => l₀ + t • c) c 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const c).const_add l₀
    have hA : HasDerivAt (D ∘ fun t : ℝ => (x₀, l₀ + t • c)) (fderiv ℝ D (x₀, l₀) ((0:ℝ), c)) 0 :=
      hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ _).prodMk hline) (by simp)
    have hB : HasDerivAt ((fun μ : ℂ => D (x₀, μ)) ∘ fun t : ℝ => l₀ + t • c) (c • g') 0 := by
      have := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hline (by simp)
      simpa using this
    rw [hA.unique hB, smul_eq_mul]
  have k1 := key f₁ d₁ h1 e1 z1
  have k2 := key f₂ d₂ h2 e2 z2
  have h3 : fderiv ℝ D (x₀, l₀) ((0:ℝ), d₁ - d₂) = 0 := by
    have : ((0:ℝ), d₁ - d₂) = ((1:ℝ), d₁) - ((1:ℝ), d₂) := by simp
    rw [this, map_sub, k1, k2, sub_self]
  rw [hL0, mul_eq_zero] at h3
  exact sub_eq_zero.1 (h3.resolve_right hg0)

lemma hasDerivAt_dot {y : ℝ → Fin n → ℂ} {y' : Fin n → ℂ} {x : ℝ} (w : Fin n → ℂ)
    (hy : HasDerivAt y y' x) : HasDerivAt (fun x => w ⬝ᵥ y x) (w ⬝ᵥ y') x := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hy j).const_mul (w j)

theorem main_thm :
    ∀ (n : ℕ) (a b x₀ : ℝ) (k : ℕ∞) (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (l₀ : ℂ)
      (v w : Fin n → ℂ),
      x₀ ∈ Set.Ioo a b → 1 ≤ k →
      (∀ i j, ContDiffOn ℝ k (fun x => A x i j) (Set.Ioo a b)) →
      (A x₀).charpoly.rootMultiplicity l₀ = 1 →
      v ≠ 0 → w ≠ 0 → A x₀ *ᵥ v = l₀ • v → w ᵥ* A x₀ = l₀ • w →
      let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => deriv (fun x => A x i j) x₀
      let K₀ : ℂ := (w ⬝ᵥ (A' *ᵥ v)) / (w ⬝ᵥ v)
      let Sys : ℂ → (Fin n → ℂ) → Prop := fun K v' =>
        (A x₀ - l₀ • 1) *ᵥ v' = (K • 1 - A') *ᵥ v
      let Branch : (ℝ → Fin n → ℂ) → Prop := fun vt =>
        (∀ᶠ x in 𝓝 x₀, vt x ≠ 0 ∧ ∃ μ : ℂ, A x *ᵥ vt x = μ • vt x) ∧ vt x₀ = v ∧
          DifferentiableAt ℝ vt x₀
      (w ⬝ᵥ v ≠ 0 ∧
        ∃ ε > 0, ∃ (lam : ℝ → ℂ) (u : ℝ → Fin n → ℂ),
          Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ Set.Ioo a b ∧
          ContDiffOn ℝ k lam (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
          ContDiffOn ℝ k u (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
          lam x₀ = l₀ ∧ u x₀ = v ∧
          (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), A x *ᵥ u x = lam x • u x ∧ u x ≠ 0) ∧
          ∀ v' : Fin n → ℂ, Sys K₀ v' ↔ ∃ c : ℂ, v' = deriv u x₀ + c • v) ∧
      (∀ lt : ℝ → ℂ, (∀ᶠ x in 𝓝 x₀, ∃ y : Fin n → ℂ, y ≠ 0 ∧ A x *ᵥ y = lt x • y) →
        lt x₀ = l₀ → DifferentiableAt ℝ lt x₀ → deriv lt x₀ = K₀) ∧
      (∀ K : ℂ, (∃ v' : Fin n → ℂ, Sys K v') ↔ K = K₀) ∧
      (∀ v' : Fin n → ℂ, Sys K₀ v' → ∃ vt : ℝ → Fin n → ℂ, Branch vt ∧ deriv vt x₀ = v') ∧
      (∀ vt : ℝ → Fin n → ℂ, Branch vt → Sys K₀ (deriv vt x₀)) ∧
      (∀ vt : ℝ → Fin n → ℂ, Branch vt → ∀ v' : Fin n → ℂ, Sys K₀ v' → ∀ i j : Fin n,
        v j ≠ 0 →
        HasDerivAt (fun x => vt x i / vt x j) ((v' i * v j - v i * v' j) / v j ^ 2) x₀) := by
  intro n a b x₀ k A l₀ v w hx₀ hk hA hmult hv hw hAv hwA A' K₀ Sys Branch
  obtain ⟨hker, hwv⟩ := la_main (A x₀) l₀ v w hmult hv hw hAv hwA
  have hBv : (A x₀ - l₀ • 1) *ᵥ v = 0 := by
    rw [sub_mulVec, hAv, smul_mulVec, one_mulVec, sub_self]
  have hwB : w ᵥ* (A x₀ - l₀ • 1) = 0 := by
    rw [vecMul_sub, hwA, vecMul_smul, vecMul_one, sub_self]
  have hk' : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    intro h; rw [h] at hk'; exact absurd hk' (by simp)
  have hAd : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) x₀ := by
    intro i j
    have := ((hA i j).contDiffAt (isOpen_Ioo.mem_nhds hx₀)).differentiableAt hk0
    simpa [A'] using this.hasDerivAt
  obtain ⟨ε, hε, lam, u, hsub, hlam, hu, hlam0, hu0, heig⟩ :=
    branch_exists hx₀ hk hA hker hwv hwB hBv
  have hIε : Set.Ioo (x₀ - ε) (x₀ + ε) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hlamd : HasDerivAt lam (deriv lam x₀) x₀ :=
    ((hlam.contDiffAt hIε).differentiableAt hk0).hasDerivAt
  have hud : HasDerivAt u (deriv u x₀) x₀ :=
    ((hu.contDiffAt hIε).differentiableAt hk0).hasDerivAt
  have hsysK : ∀ K v', Sys K v' → K = K₀ := fun K v' h => sys_K hwB hwv h
  have hsys_u : Sys (deriv lam x₀) (deriv u x₀) := by
    have := key_deriv hAd hud hlamd (by filter_upwards [hIε] with x hx; exact (heig x hx).1)
    rw [hlam0, hu0] at this
    exact this
  have hlamK : deriv lam x₀ = K₀ := hsysK _ _ hsys_u
  have hsysu : (A x₀ - l₀ • 1) *ᵥ deriv u x₀ = (K₀ • 1 - A') *ᵥ v := by
    rw [← hlamK]; exact hsys_u
  have hsol : ∀ v', Sys K₀ v' ↔ ∃ c : ℂ, v' = deriv u x₀ + c • v := by
    intro v'
    constructor
    · intro h
      have h' : (A x₀ - l₀ • 1) *ᵥ v' = (K₀ • 1 - A') *ᵥ v := h
      obtain ⟨c, hc⟩ := hker (v' - deriv u x₀) (by rw [mulVec_sub, h', hsysu, sub_self])
      exact ⟨c, by rw [← hc]; abel⟩
    · rintro ⟨c, rfl⟩
      show (A x₀ - l₀ • 1) *ᵥ (deriv u x₀ + c • v) = (K₀ • 1 - A') *ᵥ v
      rw [mulVec_add, mulVec_smul, hBv, smul_zero, add_zero]
      exact hsysu
  have hbranch : ∀ vt, Branch vt → Sys K₀ (deriv vt x₀) := by
    rintro vt ⟨hev, hvt0, hvtd⟩
    have hvt := hvtd.hasDerivAt
    have hden := hasDerivAt_dot w hvt
    have hnum := hasDerivAt_dot w (hasDerivAt_mulVec hAd hvt)
    have hwvt0 : w ⬝ᵥ vt x₀ ≠ 0 := by rwa [hvt0]
    have hwvt : ∀ᶠ x in 𝓝 x₀, w ⬝ᵥ vt x ≠ 0 := hden.continuousAt.eventually_ne hwvt0
    have hm : HasDerivAt (fun x => (w ⬝ᵥ (A x *ᵥ vt x)) / (w ⬝ᵥ vt x)) _ x₀ :=
      hnum.div hden hwvt0
    have heq : ∀ᶠ x in 𝓝 x₀,
        A x *ᵥ vt x = ((w ⬝ᵥ (A x *ᵥ vt x)) / (w ⬝ᵥ vt x)) • vt x := by
      filter_upwards [hev, hwvt] with x hx hw'
      obtain ⟨-, μ, hμ⟩ := hx
      have : (w ⬝ᵥ (A x *ᵥ vt x)) / (w ⬝ᵥ vt x) = μ := by
        rw [hμ, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hw', mul_one]
      rw [this, hμ]
    have := key_deriv hAd hvt hm heq
    beta_reduce at this
    have hm0 : (w ⬝ᵥ (A x₀ *ᵥ vt x₀)) / (w ⬝ᵥ vt x₀) = l₀ := by
      rw [hvt0, hAv, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hwv, mul_one]
    rw [hm0, hvt0] at this
    have hK := hsysK _ _ this
    rw [hK] at this
    exact this
  have hpart_b : ∀ lt : ℝ → ℂ, (∀ᶠ x in 𝓝 x₀, ∃ y : Fin n → ℂ, y ≠ 0 ∧ A x *ᵥ y = lt x • y) →
      lt x₀ = l₀ → DifferentiableAt ℝ lt x₀ → deriv lt x₀ = K₀ := by
    intro lt hev hlt0 hltd
    have hD := Dm_differentiableAt (fun i j => (hAd i j).differentiableAt) l₀
    have hg : HasDerivAt (fun μ : ℂ => Dm A (x₀, μ))
        ((A x₀).charpoly.derivative.eval l₀) l₀ := by
      have : (fun μ : ℂ => Dm A (x₀, μ)) = fun μ => (A x₀).charpoly.eval μ := by
        funext μ; simp [Dm, Matrix.eval_charpoly]
      rw [this]; exact Polynomial.hasDerivAt _ _
    have hg0 : (A x₀).charpoly.derivative.eval l₀ ≠ 0 := by
      have hne : (A x₀).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have hroot : (A x₀).charpoly.IsRoot l₀ :=
        (Polynomial.rootMultiplicity_pos hne).1 (by rw [hmult]; norm_num)
      have h1 : ¬ (1 < (A x₀).charpoly.rootMultiplicity l₀) := by rw [hmult]; norm_num
      rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hne] at h1
      exact fun h => h1 ⟨hroot, h⟩
    have := deriv_root_unique hD hg hg0 hltd.hasDerivAt hlamd hlt0 hlam0
      (by filter_upwards [hev] with x hx; obtain ⟨y, hy, hxy⟩ := hx; exact Dm_zero x _ y hy hxy)
      (by filter_upwards [hIε] with x hx; exact Dm_zero x _ _ (heig x hx).2 (heig x hx).1)
    rw [this, hlamK]
  refine ⟨⟨hwv, ε, hε, lam, u, hsub, hlam, hu, hlam0, hu0, heig, hsol⟩, hpart_b, ?_, ?_,
    hbranch, ?_⟩
  · intro K
    constructor
    · rintro ⟨v', h⟩; exact hsysK K v' h
    · intro h; exact ⟨deriv u x₀, by rw [h]; exact hsysu⟩
  · intro v' hv'
    obtain ⟨c, rfl⟩ := (hsol v').1 hv'
    have hs : HasDerivAt (fun x : ℝ => 1 + c * ((x - x₀ : ℝ) : ℂ)) c x₀ := by
      have h := ((((hasDerivAt_id x₀).sub_const x₀).ofReal_comp).const_mul c).const_add 1
      simpa using h
    have hs0 : (fun x : ℝ => 1 + c * ((x - x₀ : ℝ) : ℂ)) x₀ = 1 := by simp
    have hsne : ∀ᶠ x in 𝓝 x₀, (1 + c * ((x - x₀ : ℝ) : ℂ)) ≠ 0 :=
      hs.continuousAt.eventually_ne (by simp)
    have hsu : HasDerivAt (fun x => (1 + c * ((x - x₀ : ℝ) : ℂ)) • u x)
        ((1 + c * ((x₀ - x₀ : ℝ) : ℂ)) • deriv u x₀ + c • u x₀) x₀ := hs.smul hud
    refine ⟨fun x => (1 + c * ((x - x₀ : ℝ) : ℂ)) • u x, ⟨?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [hsne, hIε] with x hx1 hx2
      refine ⟨smul_ne_zero hx1 (heig x hx2).2, lam x, ?_⟩
      rw [mulVec_smul, (heig x hx2).1, smul_comm]
    · simp [hu0]
    · exact hsu.differentiableAt
    · rw [hsu.deriv]
      simp [hu0]
  · intro vt hvt v' hv' i j hvj
    have hs : (A x₀ - l₀ • 1) *ᵥ deriv vt x₀ = (K₀ • 1 - A') *ᵥ v := hbranch vt hvt
    have hv'' : (A x₀ - l₀ • 1) *ᵥ v' = (K₀ • 1 - A') *ᵥ v := hv'
    obtain ⟨c, hc⟩ := hker (deriv vt x₀ - v') (by rw [mulVec_sub, hs, hv'', sub_self])
    obtain ⟨-, hvt0, hvtd⟩ := hvt
    have hd := hvtd.hasDerivAt
    have hvtj : vt x₀ j ≠ 0 := by rw [hvt0]; exact hvj
    have hdiv := (hasDerivAt_pi.1 hd i).div (hasDerivAt_pi.1 hd j) hvtj
    have hd' : deriv vt x₀ = v' + c • v := by rw [← hc]; abel
    refine hdiv.congr_deriv ?_
    rw [hd', hvt0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

end MO248871

theorem OMA.solution : type_of% @OMA.S_mo_248871.main := MO248871.main_thm
