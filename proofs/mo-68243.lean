import OMAStatements.S_mo_68243
import Mathlib

/-!
# Proof of MathOverflow 68243: Negative Paneitz Constant on `S^n` (`n > 4`)

For every `n > 4`, we construct an explicit smooth one-parameter family of Riemannian metrics
`g_ω` (`ω ≥ 1`) on `S^n` whose Paneitz functional satisfies `Π(g_ω) → -∞` as `ω → +∞` (in
particular `Π(g_ω) < 0` for large `ω`, independent of the positive ratio between the `R_g²` and
`|Ric_g|²` coefficients).

In the north-pole stereographic chart `S^n \ {N} ≃ ℝ^n`:
* On `{|x|² ≥ 2}`, `g_ω` coincides identically with the standard round unit-sphere metric
  `(4 / (1 + |x|²)²) I_n`, so `g_ω` extends smoothly across the north pole `N` via the south-pole
  stereographic chart (`τ(x) = |x|⁻² x`).
* On `{1/2 < |x|² < 2}`, `g_ω` is a fixed `ω`-independent smooth positive conformal metric
  `confFactor(x) · I_n` interpolating smoothly between the round metric and the flat metric `I_n`.
* On `{|x|² < 1}`, `g_ω` is the unimodular diagonal shear metric
  `diag(e^{2 f_ω(x)}, e^{-2 f_ω(x)}, 1, ..., 1)` with `det(g_ω(x)) = 1`, where
  `f_ω(x) = ω⁻¹ B(x) sin(ω x₂)` and `B` is a smooth radial bump with `B = 1` on `{|x|² ≤ 1/4}`
  and `B = 0` on `{|x|² ≥ 1/2}`.

For every smooth `f : ℝ^n → ℝ`, the unimodular diagonal metric `G(f) = diag(e^{2f}, e^{-2f}, 1..1)`
has exact scalar curvature and `(0, 0)`-Ricci component:
* `R_{G(f)} = 2 e^{-2f}(f_{00} - 2 f_0²) - 2 e^{2f}(f_{11} + 2 f_1²) - 2 ∑_{k ≥ 2} f_k²`,
  which contains NO second derivatives in `x₂` and is therefore uniformly `O(1)` as `ω → ∞`!
* `e^{-2f} Ric_{00} = e^{-2f}(f_{00} - 2 f_0²) - e^{2f}(f_{11} + 2 f_1²) - ∑_{k ≥ 2} f_{kk}`,
  which equals `+ω sin(ω x₂)` on the inner cube `Q = (-a, a)^n ⊆ {|x|² < 1/4}` (`a = 1 / (2√n)`),
  giving `|Ric_{g_ω}|² ≥ ω² sin²(ω x₂)` and `∫_{S^n} |Ric_{g_ω}|² dv_{g_ω} ≥ c₀ ω² → +∞`!
Hence `Π(g_ω) ≤ I_out + C₁ - c₂(n) c₀ ω² < 0` for `ω` sufficiently large.
-/

namespace Mo68243Proof

open scoped Topology
open MeasureTheory OMA.S_mo_68243

/-! ## Section 1: Elementary partial derivative rules on `ℝ^n` -/

lemma pderiv_eq {n : ℕ} (k : Fin n) {f : (Fin n → ℝ) → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
    {x : Fin n → ℝ} (hf : HasFDerivAt f L x) :
    partialDeriv k f x = L (Pi.single k 1) := by
  simp [partialDeriv, hf.fderiv]

lemma pderiv_congr {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) : partialDeriv k f x = partialDeriv k g x := by
  simp [partialDeriv, h.fderiv_eq]

lemma pderiv_const {n : ℕ} (k : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv k (fun _ => c) x = 0 :=
  pderiv_eq k (hasFDerivAt_const c x)

lemma pderiv_coord {n : ℕ} (k m : Fin n) (x : Fin n → ℝ) :
    partialDeriv k (fun w => w m) x = if m = k then 1 else 0 := by
  rw [pderiv_eq k (hasFDerivAt_apply m x)]; simp [Pi.single_apply]

lemma pderiv_add {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun w => f w + g w) x = partialDeriv k f x + partialDeriv k g x := by
  rw [pderiv_eq k (hf.hasFDerivAt.fun_add hg.hasFDerivAt),
    pderiv_eq k hf.hasFDerivAt, pderiv_eq k hg.hasFDerivAt]; rfl

lemma pderiv_sub {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun w => f w - g w) x = partialDeriv k f x - partialDeriv k g x := by
  rw [pderiv_eq k (hf.hasFDerivAt.fun_sub hg.hasFDerivAt),
    pderiv_eq k hf.hasFDerivAt, pderiv_eq k hg.hasFDerivAt]; rfl

lemma pderiv_mul {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun w => f w * g w) x =
      partialDeriv k f x * g x + f x * partialDeriv k g x := by
  rw [pderiv_eq k (hf.hasFDerivAt.fun_mul hg.hasFDerivAt),
    pderiv_eq k hf.hasFDerivAt, pderiv_eq k hg.hasFDerivAt]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

lemma pderiv_const_mul {n : ℕ} (k : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun w => c * f w) x = c * partialDeriv k f x := by
  rw [pderiv_mul k (differentiableAt_const c) hf, pderiv_const, zero_mul, zero_add]

lemma pderiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (k : Fin n)
    (f : ι → (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    partialDeriv k (fun w => ∑ a ∈ s, f a w) x = ∑ a ∈ s, partialDeriv k (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      rw [pderiv_add k (hf a (Finset.mem_insert_self a s))
          (DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

lemma pderiv_exp {n : ℕ} (k : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun w => Real.exp (f w)) x = Real.exp (f x) * partialDeriv k f x := by
  have hc := (Real.hasDerivAt_exp (f x)).hasFDerivAt.comp x hf.hasFDerivAt
  change partialDeriv k (Real.exp ∘ f) x = _
  rw [pderiv_eq k hc, pderiv_eq k hf.hasFDerivAt]
  change (fderiv ℝ f x (Pi.single k 1)) • Real.exp (f x) = _
  rw [smul_eq_mul, mul_comm]

lemma pderiv_inv {n : ℕ} (k : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    partialDeriv k (fun w => (f w)⁻¹) x = -partialDeriv k f x / f x ^ 2 := by
  have hc := (hasDerivAt_inv hx).hasFDerivAt.comp x hf.hasFDerivAt
  change partialDeriv k (Inv.inv ∘ f) x = _
  rw [pderiv_eq k hc, pderiv_eq k hf.hasFDerivAt]
  change (fderiv ℝ f x (Pi.single k 1)) • (-(f x ^ 2)⁻¹) = _
  simp only [smul_eq_mul, div_eq_mul_inv]; ring

lemma pderiv_sin_coord {n : ℕ} (k m : Fin n) (ω : ℝ) (x : Fin n → ℝ) :
    partialDeriv k (fun w => Real.sin (ω * w m)) x =
      if m = k then ω * Real.cos (ω * x m) else 0 := by
  have hlin : DifferentiableAt ℝ (fun w : Fin n → ℝ => ω * w m) x :=
    (differentiableAt_const ω).fun_mul (differentiableAt_apply m x)
  have hc := (Real.hasDerivAt_sin (ω * x m)).hasFDerivAt.comp x hlin.hasFDerivAt
  change partialDeriv k (Real.sin ∘ fun w => ω * w m) x = _
  rw [pderiv_eq k hc, ContinuousLinearMap.comp_apply, ← pderiv_eq k hlin.hasFDerivAt,
    pderiv_const_mul k ω (differentiableAt_apply m x), pderiv_coord]
  change (ω * if m = k then 1 else 0) • Real.cos (ω * x m) = _
  by_cases h : m = k <;> simp [h]

lemma pderiv_cos_coord {n : ℕ} (k m : Fin n) (ω : ℝ) (x : Fin n → ℝ) :
    partialDeriv k (fun w => Real.cos (ω * w m)) x =
      if m = k then -ω * Real.sin (ω * x m) else 0 := by
  have hlin : DifferentiableAt ℝ (fun w : Fin n → ℝ => ω * w m) x :=
    (differentiableAt_const ω).fun_mul (differentiableAt_apply m x)
  have hc := (Real.hasDerivAt_cos (ω * x m)).hasFDerivAt.comp x hlin.hasFDerivAt
  change partialDeriv k (Real.cos ∘ fun w => ω * w m) x = _
  rw [pderiv_eq k hc, ContinuousLinearMap.comp_apply, ← pderiv_eq k hlin.hasFDerivAt,
    pderiv_const_mul k ω (differentiableAt_apply m x), pderiv_coord]
  change (ω * if m = k then 1 else 0) • (-Real.sin (ω * x m)) = _
  by_cases h : m = k
  · subst h; simp
  · simp [h]

lemma contDiff_pderiv {n : ℕ} (k : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv k f) :=
  by
  have h : ContDiff ℝ (⊤ : ℕ∞) ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))) ∘ fderiv ℝ f) :=
    (ContinuousLinearMap.contDiff _).comp (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  exact h

lemma curvature_congr {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (h : g₁ =ᶠ[𝓝 x] g₂) :
    ricciTensor g₁ x = ricciTensor g₂ x ∧
      scalarCurvature g₁ x = scalarCurvature g₂ x ∧
      ricciNormSq g₁ x = ricciNormSq g₂ x ∧
      paneitzDensity n g₁ x = paneitzDensity n g₂ x := by
  have hchr : ∀ k i j, (fun w => christoffel g₁ w k i j) =ᶠ[𝓝 x]
      fun w => christoffel g₂ w k i j := fun k i j => by
    filter_upwards [h.eventually_nhds] with w hw
    simp only [christoffel, hw.self_of_nhds]
    refine congrArg ((2 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ => ?_)
    have h1 : partialDeriv i (fun y => g₁ y j m) w = partialDeriv i (fun y => g₂ y j m) w :=
      pderiv_congr i (Filter.EventuallyEq.fun_comp hw fun M => M j m)
    have h2 : partialDeriv j (fun y => g₁ y i m) w = partialDeriv j (fun y => g₂ y i m) w :=
      pderiv_congr j (Filter.EventuallyEq.fun_comp hw fun M => M i m)
    have h3 : partialDeriv m (fun y => g₁ y i j) w = partialDeriv m (fun y => g₂ y i j) w :=
      pderiv_congr m (Filter.EventuallyEq.fun_comp hw fun M => M i j)
    rw [h1, h2, h3]
  have hric : ricciTensor g₁ x = ricciTensor g₂ x := by
    ext i j; simp only [ricciTensor]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_congr k (hchr k i j), pderiv_congr j (hchr k i k)]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : christoffel g₁ x k k l = christoffel g₂ x k k l := (hchr k k l).self_of_nhds
    have e2 : christoffel g₁ x l i j = christoffel g₂ x l i j := (hchr l i j).self_of_nhds
    have e3 : christoffel g₁ x k j l = christoffel g₂ x k j l := (hchr k j l).self_of_nhds
    have e4 : christoffel g₁ x l i k = christoffel g₂ x l i k := (hchr l i k).self_of_nhds
    rw [e1, e2, e3, e4]
  have hgx : g₁ x = g₂ x := h.self_of_nhds
  have hsc : scalarCurvature g₁ x = scalarCurvature g₂ x := by
    simp only [scalarCurvature, hgx, hric]
  have hrn : ricciNormSq g₁ x = ricciNormSq g₂ x := by
    simp only [ricciNormSq, hgx, hric]
  exact ⟨hric, hsc, hrn, by simp only [paneitzDensity, hsc, hrn]⟩

lemma contDiff_curvature {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hsm : ∀ i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => g x i j))
    (hpd : ∀ x : Fin n → ℝ, (g x).PosDef) :
    Continuous (fun x => paneitzDensity n g x * Real.sqrt (g x).det) := by
  have hdet_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x).det) := by
    simp only [Matrix.det_apply]
    have hfp : ∀ (s : Finset (Fin n)) (F : Fin n → (Fin n → ℝ) → ℝ),
        (∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) → ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, F i x) := by
      intro s F; refine Finset.induction_on s (fun _ => by simpa using contDiff_const) ?_
      intro a t hat ih hF
      have : (fun x => ∏ i ∈ insert a t, F i x) = fun x => F a x * ∏ i ∈ t, F i x := by
        ext x; exact Finset.prod_insert hat
      rw [this]
      exact (hF a (Finset.mem_insert_self a t)).mul
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hunit : ∀ (u : ℤˣ) {φ : (Fin n → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
        ContDiff ℝ (⊤ : ℕ∞) (fun x => u • φ x) := fun u {φ} hφ => by
      have : (fun x => u • φ x) = fun x => ((u : ℤ) : ℝ) * φ x := by
        ext x; simp [Units.smul_def, zsmul_eq_mul]
      rw [this]; exact contDiff_const.mul hφ
    exact ContDiff.sum fun σ _ => hunit (Equiv.Perm.sign σ) (hfp Finset.univ _ fun i _ => hsm (σ i) i)
  have hdet_ne : ∀ x, (g x).det ≠ 0 := fun x => (hpd x).det_pos.ne'
  have hinv_cd : ∀ k m : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ k m) := by
    intro k m
    have hadj : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x).adjugate k m) := by
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      have hfp : ∀ (s : Finset (Fin n)) (F : Fin n → (Fin n → ℝ) → ℝ),
          (∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) → ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, F i x) := by
        intro s F; refine Finset.induction_on s (fun _ => by simpa using contDiff_const) ?_
        intro a t hat ih hF
        have : (fun x => ∏ i ∈ insert a t, F i x) = fun x => F a x * ∏ i ∈ t, F i x := by
          ext x; exact Finset.prod_insert hat
        rw [this]
        exact (hF a (Finset.mem_insert_self a t)).mul
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      refine ContDiff.sum fun σ _ => ?_
      have hsc : (fun x => Equiv.Perm.sign σ • ∏ i : Fin n,
          (g x).updateRow m (Pi.single k 1) (σ i) i) =
          fun x => (((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ i : Fin n,
            (g x).updateRow m (Pi.single k 1) (σ i) i := by
        ext x; simp [Units.smul_def, zsmul_eq_mul]
      rw [hsc]; refine contDiff_const.mul (hfp Finset.univ _ fun i _ => ?_)
      by_cases h : σ i = m
      · have hfn : (fun x => (g x).updateRow m (Pi.single k (1 : ℝ)) (σ i) i) =
            fun _ => (Pi.single k (1 : ℝ) : Fin n → ℝ) i := by
          ext x; simp [Matrix.updateRow_apply, h]
        exact hfn ▸ contDiff_const
      · have hfn : (fun x => (g x).updateRow m (Pi.single k (1 : ℝ)) (σ i) i) =
            fun x => g x (σ i) i := by
          ext x; simp [Matrix.updateRow_apply, h]
        exact hfn ▸ hsm (σ i) i
    have heq : (fun x => (g x)⁻¹ k m) = fun x => ((g x).det)⁻¹ * (g x).adjugate k m := by
      ext x; simp [Matrix.inv_def]
    rw [heq]; exact (hdet_cd.inv hdet_ne).mul hadj
  have hchr_cd : ∀ k i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => christoffel g x k i j) := fun k i j =>
    contDiff_const.mul (ContDiff.sum fun m _ => (hinv_cd k m).mul
      (((contDiff_pderiv i (hsm j m)).add (contDiff_pderiv j (hsm i m))).sub
        (contDiff_pderiv m (hsm i j))))
  have hric_cd : ∀ i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => ricciTensor g x i j) := fun i j =>
    ContDiff.sum fun k _ =>
      ((contDiff_pderiv k (hchr_cd k i j)).sub (contDiff_pderiv j (hchr_cd k i k))).add
        (ContDiff.sum fun l _ =>
          ((hchr_cd k k l).mul (hchr_cd l i j)).sub ((hchr_cd k j l).mul (hchr_cd l i k)))
  have hsc : Continuous (scalarCurvature g) :=
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (hinv_cd i j).mul (hric_cd i j)).continuous
  have hrn : Continuous (ricciNormSq g) :=
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun p _ =>
      ContDiff.sum fun q _ =>
        (((hinv_cd i p).mul (hinv_cd j q)).mul (hric_cd i j)).mul (hric_cd p q)).continuous
  have hpdens : Continuous (paneitzDensity n g) :=
    (continuous_const.mul (hsc.pow 2)).sub (continuous_const.mul hrn)
  exact hpdens.mul (Real.continuous_sqrt.comp hdet_cd.continuous)

/-! ## Section 2: Exact curvature of the unimodular diagonal metric `diag(e^{2f}, e^{-2f}, 1..1)` -/

noncomputable def sig (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0

lemma sum_sig {n : ℕ} (hn : 4 < n) : ∑ i : Fin n, sig n i = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, sig n i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_erase] at hi
      have h0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h => hi.1 (Fin.ext h)
      simp [sig, h0, h1]
  rw [hrest]; simp [sig, i0, i1]

lemma sum_sig_sq {n : ℕ} (hn : 4 < n) : ∑ i : Fin n, (sig n i) ^ 2 = 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (sig n i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_erase] at hi
      have h0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h => hi.1 (Fin.ext h)
      simp [sig, h0, h1]
  rw [hrest]; norm_num [sig, i0, i1]

noncomputable def unimodDiag {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => Real.exp (2 * sig n i * f x)

lemma unimodDiag_inv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (unimodDiag f x)⁻¹ = Matrix.diagonal fun i => Real.exp (-2 * sig n i * f x) := by
  unfold unimodDiag
  rw [Matrix.inv_diagonal]
  congr 1; ext i
  have hne : IsUnit (fun i : Fin n => Real.exp (2 * sig n i * f x)) :=
    Pi.isUnit_iff.mpr fun j => (Real.exp_ne_zero _).isUnit
  rw [Ring.inverse_of_isUnit hne]; simp [← Real.exp_neg]

lemma unimodDiag_det {n : ℕ} (hn : 4 < n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (unimodDiag f x).det = 1 := by
  rw [unimodDiag, Matrix.det_diagonal, ← Real.exp_sum]
  have hs : ∑ i : Fin n, 2 * sig n i * f x = 2 * (∑ i : Fin n, sig n i) * f x := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hs, sum_sig hn]; simp

lemma christoffel_unimodDiag {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Fin n → ℝ) (k i j : Fin n) :
    christoffel (unimodDiag f) x k i j =
      sig n k * ((if j = k then partialDeriv i f x else 0) +
          (if i = k then partialDeriv j f x else 0)) -
        (if i = j then
          sig n i * Real.exp (2 * (sig n i - sig n k) * f x) * partialDeriv k f x
        else 0) := by
  have hfd : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  have hpd : ∀ a b c : Fin n,
      partialDeriv a (fun w => unimodDiag f w b c) x =
        if b = c then 2 * sig n b * Real.exp (2 * sig n b * f x) * partialDeriv a f x else 0 := by
    intro a b c; by_cases hbc : b = c
    · subst hbc; simp only [unimodDiag, Matrix.diagonal_apply_eq, ↓reduceIte]
      rw [pderiv_exp a ((differentiableAt_const _).fun_mul hfd),
        pderiv_const_mul a _ hfd]; ring
    · simp [unimodDiag, hbc, pderiv_const]
  simp only [christoffel, unimodDiag_inv, hpd]
  rw [Finset.sum_eq_single k _ (fun hk => (hk (Finset.mem_univ k)).elim)]
  · simp only [Matrix.diagonal_apply_eq]
    have hexp : ∀ s₁ s₂ : ℝ, Real.exp s₁ * Real.exp s₂ = Real.exp (s₁ + s₂) :=
      fun s₁ s₂ => (Real.exp_add s₁ s₂).symm
    have hcan : ∀ a : Fin n, Real.exp (-2 * sig n a * f x) * Real.exp (2 * sig n a * f x) = 1 :=
      fun a => by rw [hexp]; ring_nf; exact Real.exp_zero
    have hdif : ∀ a b : Fin n, Real.exp (-2 * sig n a * f x) * Real.exp (2 * sig n b * f x) =
        Real.exp (2 * (sig n b - sig n a) * f x) := fun a b => by rw [hexp]; congr 1; ring
    by_cases hjk : j = k
    · subst hjk; by_cases hik : i = j
      · subst hik; simp only [↓reduceIte, sub_self, mul_zero, zero_mul, Real.exp_zero]
        linear_combination (sig n i * partialDeriv i f x) * hcan i
      · simp only [hik, ↓reduceIte]; linear_combination (sig n j * partialDeriv i f x) * hcan j
    · by_cases hik : i = k
      · subst hik; have hij : i ≠ j := fun h => hjk h.symm
        simp only [hjk, hij, ↓reduceIte]; linear_combination (sig n i * partialDeriv j f x) * hcan i
      · by_cases hij : i = j
        · subst hij; simp only [hik, ↓reduceIte]; linear_combination -(sig n i * partialDeriv k f x) * hdif k i
        · simp only [hjk, hik, hij, ↓reduceIte]; ring
  · intro m _ hmk; simp [Matrix.diagonal_apply_ne _ (Ne.symm hmk)]

lemma christoffel_unimodDiag_trace {n : ℕ} (hn : 4 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n, christoffel (unimodDiag f) x k i k = 0 := by
  simp_rw [christoffel_unimodDiag hf]
  have h1 : ∀ k : Fin n,
      sig n k * (partialDeriv i f x + if i = k then partialDeriv k f x else 0) -
        (if i = k then sig n i * Real.exp (2 * (sig n i - sig n k) * f x) * partialDeriv k f x
         else 0) =
      sig n k * partialDeriv i f x := by
    intro k; by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik]
  simp only [↓reduceIte, h1, ← Finset.sum_mul, sum_sig hn, zero_mul]

lemma ricci_diag_unimodDiag {n : ℕ} (hn : 4 < n) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Fin n → ℝ) (i : Fin n) :
    Real.exp (-2 * sig n i * f x) * ricciTensor (unimodDiag f) x i i =
      if i.1 = 0 then
        Real.exp (-2 * f x) * (partialDeriv i (partialDeriv i f) x - 2 * partialDeriv i f x ^ 2) -
          Real.exp (2 * f x) *
            (partialDeriv ⟨1, by omega⟩ (partialDeriv ⟨1, by omega⟩ f) x +
              2 * partialDeriv ⟨1, by omega⟩ f x ^ 2) -
          ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            partialDeriv k (partialDeriv k f) x
      else if i.1 = 1 then
        Real.exp (-2 * f x) *
            (partialDeriv ⟨0, by omega⟩ (partialDeriv ⟨0, by omega⟩ f) x -
              2 * partialDeriv ⟨0, by omega⟩ f x ^ 2) -
          Real.exp (2 * f x) * (partialDeriv i (partialDeriv i f) x + 2 * partialDeriv i f x ^ 2) +
          ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            partialDeriv k (partialDeriv k f) x
      else -2 * partialDeriv i f x ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [Fin.ext_iff]
  have hfd : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  have hpfd : ∀ k : Fin n, DifferentiableAt ℝ (partialDeriv k f) x :=
    fun k => ((contDiff_pderiv k hf).differentiable (by simp)) x
  have hchr_d : ∀ k a b : Fin n,
      DifferentiableAt ℝ (fun w => christoffel (unimodDiag f) w k a b) x := by
    intro k a b; simp_rw [christoffel_unimodDiag hf]
    refine ((differentiableAt_const _).fun_mul (DifferentiableAt.fun_add
      (by by_cases h : b = k <;> simp [h, hpfd])
      (by by_cases h : a = k <;> simp [h, hpfd]))).fun_sub ?_
    by_cases h : a = b
    · simp only [h, ↓reduceIte]
      exact ((differentiableAt_const _).fun_mul
        (Real.differentiable_exp.differentiableAt.comp x
          ((differentiableAt_const _).fun_mul hfd))).fun_mul (hpfd k)
    · simp [h]
  -- Eliminate trace terms in ricciTensor
  have htr_der : ∑ k : Fin n, partialDeriv i (fun w => christoffel (unimodDiag f) w k i k) x = 0 := by
    rw [← pderiv_sum Finset.univ i _ (fun k _ => hchr_d k i k)]
    simp_rw [christoffel_unimodDiag_trace hn hf]
    exact pderiv_const i 0 x
  have htr_quad : ∀ l : Fin n, ∑ k : Fin n, christoffel (unimodDiag f) x k k l = 0 := by
    intro l
    have hsym : ∀ k : Fin n, christoffel (unimodDiag f) x k k l =
        christoffel (unimodDiag f) x k l k := fun k => by
      simp only [christoffel_unimodDiag hf]
      by_cases hkl : k = l
      · subst hkl; simp
      · have hlk : l ≠ k := Ne.symm hkl; simp [hkl, hlk]
    simp_rw [hsym]; exact christoffel_unimodDiag_trace hn hf x l
  have hric_simp : ricciTensor (unimodDiag f) x i i =
      (∑ k : Fin n, partialDeriv k (fun w => christoffel (unimodDiag f) w k i i) x) -
        ∑ k : Fin n, ∑ l : Fin n,
          christoffel (unimodDiag f) x k i l * christoffel (unimodDiag f) x l i k := by
    simp only [ricciTensor, Finset.sum_add_distrib, Finset.sum_sub_distrib, htr_der, sub_zero]
    have hq0 : ∑ k : Fin n, ∑ l : Fin n,
        christoffel (unimodDiag f) x k k l * christoffel (unimodDiag f) x l i i = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, htr_quad l, zero_mul]
    rw [hq0, zero_sub, ← sub_eq_add_neg]
  -- Compute ∂_k Γ^k_{i i}
  have hder_k : ∀ k : Fin n,
      partialDeriv k (fun w => christoffel (unimodDiag f) w k i i) x =
        (if i = k then 2 * sig n i * partialDeriv i (partialDeriv i f) x else 0) -
          sig n i * Real.exp (2 * (sig n i - sig n k) * f x) *
            (partialDeriv k (partialDeriv k f) x +
              2 * (sig n i - sig n k) * partialDeriv k f x ^ 2) := by
    intro k; simp only [christoffel_unimodDiag hf, ↓reduceIte]
    have hexp_d : DifferentiableAt ℝ
        (fun w => Real.exp (2 * (sig n i - sig n k) * f w)) x :=
      Real.differentiable_exp.differentiableAt.comp x ((differentiableAt_const _).fun_mul hfd)
    have hR : partialDeriv k
        (fun w => sig n i * Real.exp (2 * (sig n i - sig n k) * f w) * partialDeriv k f w) x =
        sig n i * Real.exp (2 * (sig n i - sig n k) * f x) *
          (partialDeriv k (partialDeriv k f) x +
            2 * (sig n i - sig n k) * partialDeriv k f x ^ 2) := by
      have hassoc : (fun w =>
          sig n i * Real.exp (2 * (sig n i - sig n k) * f w) * partialDeriv k f w) =
          fun w => sig n i * (Real.exp (2 * (sig n i - sig n k) * f w) * partialDeriv k f w) := by
        ext w; ring
      rw [hassoc, pderiv_const_mul k _ (hexp_d.fun_mul (hpfd k)),
        pderiv_mul k hexp_d (hpfd k),
        pderiv_exp k ((differentiableAt_const _).fun_mul hfd),
        pderiv_const_mul k _ hfd]
      ring
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      have hL : partialDeriv i (fun w => sig n i * (partialDeriv i f w + partialDeriv i f w)) x =
          2 * sig n i * partialDeriv i (partialDeriv i f) x := by
        rw [pderiv_const_mul i _ ((hpfd i).fun_add (hpfd i)), pderiv_add i (hpfd i) (hpfd i)]; ring
      rw [pderiv_sub i ((differentiableAt_const _).fun_mul ((hpfd i).fun_add (hpfd i)))
        (((differentiableAt_const _).fun_mul hexp_d).fun_mul (hpfd i)), hL, hR]
    · simp only [hik, ↓reduceIte, add_zero, mul_zero]
      rw [pderiv_sub k (differentiableAt_const 0)
        (((differentiableAt_const _).fun_mul hexp_d).fun_mul (hpfd k)), pderiv_const, hR]
  let Srest : Finset (Fin n) := (Finset.univ.erase i0).erase i1
  have hsig_rest : ∀ k ∈ Srest, sig n k = 0 := fun k hk => by
    simp only [Srest, Finset.mem_erase] at hk
    have h0 : k.1 ≠ 0 := fun h => hk.2.1 (Fin.ext h)
    have h1 : k.1 ≠ 1 := fun h => hk.1 (Fin.ext h)
    simp [sig, h0, h1]
  have hsplit : ∀ g : Fin n → ℝ,
      ∑ k : Fin n, g k = g i0 + g i1 + ∑ k ∈ Srest, g k := fun g => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
      add_assoc]
  have hexp_mul : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) :=
    fun a b => (Real.exp_add a b).symm
  rw [hric_simp]
  simp_rw [hder_k]
  by_cases hi0 : i.1 = 0
  · have hie : i = i0 := Fin.ext hi0
    subst hie
    simp only [sig]
    -- Evaluate first sum and quadratic sum via hsplit
    rw [hsplit, hsplit (fun k => ∑ l : Fin n, _)]
    have hrow0 : ∑ l : Fin n,
        christoffel (unimodDiag f) x i0 i0 l * christoffel (unimodDiag f) x l i0 i0 =
        partialDeriv i0 f x ^ 2 - Real.exp (4 * f x) * partialDeriv i1 f x ^ 2 -
          ∑ l ∈ Srest, Real.exp (2 * f x) * partialDeriv l f x ^ 2 := by
      rw [hsplit]
      have ht0 : christoffel (unimodDiag f) x i0 i0 i0 * christoffel (unimodDiag f) x i0 i0 i0 =
          partialDeriv i0 f x ^ 2 := by
        simp only [christoffel_unimodDiag hf, ↓reduceIte, sig, i0]
        rw [show Real.exp (2 * (1 - 1) * f x) = 1 by ring_nf; exact Real.exp_zero]; ring
      have ht1 : christoffel (unimodDiag f) x i0 i0 i1 * christoffel (unimodDiag f) x i1 i0 i0 =
          -Real.exp (4 * f x) * partialDeriv i1 f x ^ 2 := by
        simp only [christoffel_unimodDiag hf, hne01, hne01.symm, ↓reduceIte, sig, i0, i1, one_ne_zero]
        rw [show Real.exp (2 * (1 - -1) * f x) = Real.exp (4 * f x) by congr 1; ring]; ring
      have htr' : ∑ k ∈ Srest,
          christoffel (unimodDiag f) x i0 i0 k * christoffel (unimodDiag f) x k i0 i0 =
          -∑ k ∈ Srest, Real.exp (2 * f x) * partialDeriv k f x ^ 2 := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [christoffel_unimodDiag hf, christoffel_unimodDiag hf, hsig_rest k hk]
        simp only [hk0, hk0.symm, ↓reduceIte, sig, i0, sub_zero, mul_one]; ring
      rw [ht0, ht1, htr']; ring
    have hrow1 : ∑ l : Fin n,
        christoffel (unimodDiag f) x i1 i0 l * christoffel (unimodDiag f) x l i0 i1 =
        -Real.exp (4 * f x) * partialDeriv i1 f x ^ 2 + partialDeriv i0 f x ^ 2 := by
      rw [hsplit]
      have hr : ∑ k ∈ Srest,
          christoffel (unimodDiag f) x i1 i0 k * christoffel (unimodDiag f) x k i0 i1 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [christoffel_unimodDiag hf, hk1, hk1.symm, hk0.symm, hne01]
      rw [hr]; simp only [christoffel_unimodDiag hf, hne01, hne01.symm, ↓reduceIte,
        sig, i0, i1, one_ne_zero]
      have he4 : Real.exp (2 * (1 - -1) * f x) = Real.exp (4 * f x) := by congr 1; ring
      rw [he4]; ring
    have hrowR : ∑ k ∈ Srest, ∑ l : Fin n,
        christoffel (unimodDiag f) x k i0 l * christoffel (unimodDiag f) x l i0 k =
        -∑ k ∈ Srest, Real.exp (2 * f x) * partialDeriv k f x ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Finset.sum_eq_single i0]
      · rw [christoffel_unimodDiag hf, christoffel_unimodDiag hf, hsig_rest k hk]
        simp only [hk0, hk0.symm, ↓reduceIte, sig, i0, sub_zero, mul_one]; ring
      · intro l _ hl0; have hk0' : i0 ≠ k := hk0.symm
        by_cases hkl : k = l
        · subst hkl; simp [christoffel_unimodDiag hf, hsig_rest k hk, hl0.symm]
        · simp [christoffel_unimodDiag hf, hsig_rest k hk, hl0.symm, hk0', hkl, Ne.symm hkl]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    rw [hrow0, hrow1, hrowR]
    have hdR : ∑ k ∈ Srest,
        ((if i0 = k then 2 * 1 * partialDeriv i0 (partialDeriv i0 f) x else 0) -
          1 * Real.exp (2 * (1 - sig n k) * f x) *
            (partialDeriv k (partialDeriv k f) x + 2 * (1 - sig n k) * partialDeriv k f x ^ 2)) =
        -(Real.exp (2 * f x) * ∑ k ∈ Srest, partialDeriv k (partialDeriv k f) x) -
          2 * ∑ k ∈ Srest, Real.exp (2 * f x) * partialDeriv k f x ^ 2 := by
      have heq : ∀ k ∈ Srest,
          ((if i0 = k then 2 * (1 : ℝ) * partialDeriv i0 (partialDeriv i0 f) x else 0) -
            1 * Real.exp (2 * (1 - sig n k) * f x) *
              (partialDeriv k (partialDeriv k f) x + 2 * (1 - sig n k) * partialDeriv k f x ^ 2)) =
          -(Real.exp (2 * f x) * partialDeriv k (partialDeriv k f) x) -
            2 * (Real.exp (2 * f x) * partialDeriv k f x ^ 2) := fun k hk => by
        have hk0 : i0 ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        simp only [hk0, hsig_rest k hk, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [hne01, ↓reduceIte, sig, i0, i1, one_ne_zero] at hdR ⊢
    rw [hdR]
    have he0 : Real.exp (2 * (1 - 1) * f x) = 1 := by ring_nf; exact Real.exp_zero
    have he4 : Real.exp (2 * (1 - -1) * f x) = Real.exp (4 * f x) := by congr 1; ring
    have hm1 : Real.exp (-2 * 1 * f x) = Real.exp (-2 * f x) := by congr 1; ring
    have hm2 : Real.exp (-2 * f x) * Real.exp (2 * f x) = 1 := by
      rw [hexp_mul]; ring_nf; exact Real.exp_zero
    have hm4 : Real.exp (-2 * f x) * Real.exp (4 * f x) = Real.exp (2 * f x) := by
      rw [hexp_mul]; congr 1; ring
    rw [he0, he4, hm1]
    linear_combination
      -(partialDeriv i1 (partialDeriv i1 f) x + 2 * partialDeriv i1 f x ^ 2) * hm4 -
      (∑ k ∈ Srest, partialDeriv k (partialDeriv k f) x) * hm2
  · simp only [hi0, ↓reduceIte]
    by_cases hi1 : i.1 = 1
    · have hie : i = i1 := Fin.ext hi1
      subst hie
      simp only [↓reduceIte, sig, i1, one_ne_zero]
      rw [hsplit, hsplit (fun k => ∑ l : Fin n, _)]
      have hrow0 : ∑ l : Fin n,
          christoffel (unimodDiag f) x i0 i1 l * christoffel (unimodDiag f) x l i1 i0 =
          partialDeriv i1 f x ^ 2 - Real.exp (-4 * f x) * partialDeriv i0 f x ^ 2 := by
        rw [hsplit]
        have hr : ∑ k ∈ Srest,
            christoffel (unimodDiag f) x i0 i1 k * christoffel (unimodDiag f) x k i1 i0 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [christoffel_unimodDiag hf, hk0, hk0.symm, hk1.symm, hne01.symm]
        rw [hr]; simp only [christoffel_unimodDiag hf, hne01, hne01.symm, ↓reduceIte,
          sig, i0, i1, one_ne_zero]
        have he4 : Real.exp (2 * (-1 - 1) * f x) = Real.exp (-4 * f x) := by congr 1; ring
        rw [he4]; ring
      have hrow1 : ∑ l : Fin n,
          christoffel (unimodDiag f) x i1 i1 l * christoffel (unimodDiag f) x l i1 i1 =
          -Real.exp (-4 * f x) * partialDeriv i0 f x ^ 2 + partialDeriv i1 f x ^ 2 -
            ∑ k ∈ Srest, Real.exp (-2 * f x) * partialDeriv k f x ^ 2 := by
        rw [hsplit]
        have ht0 : christoffel (unimodDiag f) x i1 i1 i0 * christoffel (unimodDiag f) x i0 i1 i1 =
            -Real.exp (-4 * f x) * partialDeriv i0 f x ^ 2 := by
          simp only [christoffel_unimodDiag hf, hne01, hne01.symm, ↓reduceIte, sig, i0, i1, one_ne_zero]
          rw [show Real.exp (2 * (-1 - 1) * f x) = Real.exp (-4 * f x) by congr 1; ring]; ring
        have ht1 : christoffel (unimodDiag f) x i1 i1 i1 * christoffel (unimodDiag f) x i1 i1 i1 =
            partialDeriv i1 f x ^ 2 := by
          simp only [christoffel_unimodDiag hf, ↓reduceIte, sig, i1, one_ne_zero]
          rw [show Real.exp (2 * (-1 - -1) * f x) = 1 by ring_nf; exact Real.exp_zero]; ring
        have htr' : ∑ k ∈ Srest,
            christoffel (unimodDiag f) x i1 i1 k * christoffel (unimodDiag f) x k i1 i1 =
            -∑ k ∈ Srest, Real.exp (-2 * f x) * partialDeriv k f x ^ 2 := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          rw [christoffel_unimodDiag hf, christoffel_unimodDiag hf, hsig_rest k hk]
          simp only [hk1, hk1.symm, ↓reduceIte, sig, i1, one_ne_zero, sub_zero]
          rw [show Real.exp (2 * -1 * f x) = Real.exp (-2 * f x) by congr 1; ring]; ring
        rw [ht0, ht1, htr']; ring
      have hrowR : ∑ k ∈ Srest, ∑ l : Fin n,
          christoffel (unimodDiag f) x k i1 l * christoffel (unimodDiag f) x l i1 k =
          -∑ k ∈ Srest, Real.exp (-2 * f x) * partialDeriv k f x ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
        rw [Finset.sum_eq_single i1]
        · rw [christoffel_unimodDiag hf, christoffel_unimodDiag hf, hsig_rest k hk]
          simp only [hk1, hk1.symm, ↓reduceIte, sig, i1, one_ne_zero, sub_zero]
          rw [show Real.exp (2 * -1 * f x) = Real.exp (-2 * f x) by congr 1; ring]; ring
        · intro l _ hl1; by_cases hkl : k = l
          · subst hkl; simp [christoffel_unimodDiag hf, hsig_rest k hk, hl1.symm]
          · simp [christoffel_unimodDiag hf, hsig_rest k hk, hl1.symm, hk1.symm, hkl, Ne.symm hkl]
        · intro h; exact (h (Finset.mem_univ i1)).elim
      have hdR : ∑ k ∈ Srest,
          ((if i1 = k then 2 * (-1 : ℝ) * partialDeriv i1 (partialDeriv i1 f) x else 0) -
            (-1) * Real.exp (2 * (-1 - sig n k) * f x) *
              (partialDeriv k (partialDeriv k f) x + 2 * (-1 - sig n k) * partialDeriv k f x ^ 2)) =
          Real.exp (-2 * f x) * (∑ k ∈ Srest, partialDeriv k (partialDeriv k f) x) -
            2 * ∑ k ∈ Srest, Real.exp (-2 * f x) * partialDeriv k f x ^ 2 := by
        have heq : ∀ k ∈ Srest,
            ((if i1 = k then 2 * (-1 : ℝ) * partialDeriv i1 (partialDeriv i1 f) x else 0) -
              (-1) * Real.exp (2 * (-1 - sig n k) * f x) *
                (partialDeriv k (partialDeriv k f) x +
                  2 * (-1 - sig n k) * partialDeriv k f x ^ 2)) =
            Real.exp (-2 * f x) * partialDeriv k (partialDeriv k f) x -
              2 * (Real.exp (-2 * f x) * partialDeriv k f x ^ 2) := fun k hk => by
          have hk1 : i1 ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp only [hk1, hsig_rest k hk, ↓reduceIte]
          have : Real.exp (2 * (-1 - 0) * f x) = Real.exp (-2 * f x) := by congr 1; ring
          rw [this]; ring
        rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hrow0, hrow1, hrowR]
      simp only [hne01.symm, ↓reduceIte, sig, i0, i1, one_ne_zero] at hdR ⊢
      rw [hdR]
      have he0 : Real.exp (2 * (-1 - -1) * f x) = 1 := by ring_nf; exact Real.exp_zero
      have he4 : Real.exp (2 * (-1 - 1) * f x) = Real.exp (-4 * f x) := by congr 1; ring
      have hm1 : Real.exp (-2 * -1 * f x) = Real.exp (2 * f x) := by congr 1; ring
      have hm2 : Real.exp (2 * f x) * Real.exp (-2 * f x) = 1 := by
        rw [hexp_mul]; ring_nf; exact Real.exp_zero
      have hm4 : Real.exp (2 * f x) * Real.exp (-4 * f x) = Real.exp (-2 * f x) := by
        rw [hexp_mul]; congr 1; ring
      rw [he0, he4, hm1]
      linear_combination
        (partialDeriv i0 (partialDeriv i0 f) x - 2 * partialDeriv i0 f x ^ 2) * hm4 +
        (∑ k ∈ Srest, partialDeriv k (partialDeriv k f) x) * hm2
    · have hsi : sig n i = 0 := by simp [sig, hi0, hi1]
      simp only [hi1, hsi, ↓reduceIte, mul_zero, zero_mul, sub_zero, Real.exp_zero,
        one_mul, zero_sub]
      have hchr_rest : ∀ k l : Fin n,
          christoffel (unimodDiag f) x k i l =
            if l = k then sig n k * partialDeriv i f x else 0 := by
        intro k l; simp only [christoffel_unimodDiag hf, hsi, zero_mul]
        by_cases hik : i = k
        · subst hik; simp [hsi]
        · by_cases hlk : l = k <;> simp [hik, hlk]
      simp_rw [hchr_rest]
      have hquad : ∑ k : Fin n, ∑ l : Fin n,
          (if l = k then sig n k * partialDeriv i f x else 0) *
            (if k = l then sig n l * partialDeriv i f x else 0) =
          (∑ k : Fin n, sig n k ^ 2) * partialDeriv i f x ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k (fun l _ hlk => by simp [hlk])
          (fun h => (h (Finset.mem_univ k)).elim)]
        simp; ring
      rw [hquad, sum_sig_sq hn]; simp only [ite_self, Finset.sum_const_zero]; ring

/-- Closed-form scalar curvature of `G(f) = diag(e^{2f}, e^{-2f}, 1, ..., 1)`: contains NO second
derivatives `∂²_{k k} f` for `k ≥ 2`! -/
lemma scalarCurvature_unimodDiag {n : ℕ} (hn : 4 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin n → ℝ) :
    scalarCurvature (unimodDiag f) x =
      2 * Real.exp (-2 * f x) *
          (partialDeriv ⟨0, by omega⟩ (partialDeriv ⟨0, by omega⟩ f) x -
            2 * partialDeriv ⟨0, by omega⟩ f x ^ 2) -
        2 * Real.exp (2 * f x) *
          (partialDeriv ⟨1, by omega⟩ (partialDeriv ⟨1, by omega⟩ f) x +
            2 * partialDeriv ⟨1, by omega⟩ f x ^ 2) -
        2 * ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          partialDeriv k f x ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [Fin.ext_iff]
  simp only [scalarCurvature, unimodDiag_inv]
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n,
        Matrix.diagonal (fun m => Real.exp (-2 * sig n m * f x)) i j *
          ricciTensor (unimodDiag f) x i j =
      Real.exp (-2 * sig n i * f x) * ricciTensor (unimodDiag f) x i i := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Matrix.diagonal_apply_ne _ hji.symm])
      (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  simp_rw [hdiag, ricci_diag_unimodDiag hn hf]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
  have h0v : i0.1 = 0 := rfl
  have h1v0 : i1.1 ≠ 0 := one_ne_zero
  have h1v1 : i1.1 = 1 := rfl
  simp only [h0v, h1v1, ↓reduceIte]
  have hsr : ∀ k ∈ (Finset.univ.erase i0).erase i1,
      (if k.1 = 0 then
        Real.exp (-2 * f x) * (partialDeriv k (partialDeriv k f) x - 2 * partialDeriv k f x ^ 2) -
          Real.exp (2 * f x) * (partialDeriv ⟨1, by omega⟩ (partialDeriv ⟨1, by omega⟩ f) x +
            2 * partialDeriv ⟨1, by omega⟩ f x ^ 2) -
          ∑ m ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            partialDeriv m (partialDeriv m f) x
      else if k.1 = 1 then
        Real.exp (-2 * f x) * (partialDeriv ⟨0, by omega⟩ (partialDeriv ⟨0, by omega⟩ f) x -
            2 * partialDeriv ⟨0, by omega⟩ f x ^ 2) -
          Real.exp (2 * f x) * (partialDeriv k (partialDeriv k f) x +
            2 * partialDeriv k f x ^ 2) +
          ∑ m ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            partialDeriv m (partialDeriv m f) x
      else -2 * partialDeriv k f x ^ 2) = -2 * partialDeriv k f x ^ 2 := fun k hk => by
    simp only [Finset.mem_erase] at hk
    have hk0 : k.1 ≠ 0 := fun h => hk.2.1 (Fin.ext h)
    have hk1 : k.1 ≠ 1 := fun h => hk.1 (Fin.ext h)
    simp only [hk0, hk1, ↓reduceIte]
  rw [Finset.sum_congr rfl hsr, ← Finset.mul_sum]
  change (Real.exp (-2 * f x) * (partialDeriv i0 (partialDeriv i0 f) x - 2 * partialDeriv i0 f x ^ 2) -
      Real.exp (2 * f x) * (partialDeriv i1 (partialDeriv i1 f) x + 2 * partialDeriv i1 f x ^ 2) -
      ∑ m ∈ (Finset.univ.erase i0).erase i1, partialDeriv m (partialDeriv m f) x) +
    ((Real.exp (-2 * f x) * (partialDeriv i0 (partialDeriv i0 f) x - 2 * partialDeriv i0 f x ^ 2) -
      Real.exp (2 * f x) * (partialDeriv i1 (partialDeriv i1 f) x + 2 * partialDeriv i1 f x ^ 2) +
      ∑ m ∈ (Finset.univ.erase i0).erase i1, partialDeriv m (partialDeriv m f) x) +
      (-2 * ∑ k ∈ (Finset.univ.erase i0).erase i1, partialDeriv k f x ^ 2)) = _
  ring

/-- Non-negativity and `(0, 0)`-component lower bound on `|Ric_{G(f)}|²`. -/
lemma ricciNormSq_unimodDiag_bounds {n : ℕ} (hn : 4 < n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    0 ≤ ricciNormSq (unimodDiag f) x ∧
      (Real.exp (-2 * f x) * ricciTensor (unimodDiag f) x ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 ≤
        ricciNormSq (unimodDiag f) x := by
  have heq : ricciNormSq (unimodDiag f) x =
      ∑ i : Fin n, ∑ j : Fin n,
        Real.exp (-2 * sig n i * f x) * Real.exp (-2 * sig n j * f x) *
          ricciTensor (unimodDiag f) x i j ^ 2 := by
    simp only [ricciNormSq, unimodDiag_inv]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i
        (fun p _ hpi => Finset.sum_eq_zero fun q _ => by
          simp [Matrix.diagonal_apply_ne _ hpi.symm])
        (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j
        (fun q _ hqj => by simp [Matrix.diagonal_apply_ne _ hqj.symm])
        (fun h => (h (Finset.mem_univ j)).elim)]
    simp; ring
  rw [heq]
  have hterm_nn : ∀ i j : Fin n,
      0 ≤ Real.exp (-2 * sig n i * f x) * Real.exp (-2 * sig n j * f x) *
        ricciTensor (unimodDiag f) x i j ^ 2 := fun i j => by positivity
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j, ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have h1 : Real.exp (-2 * sig n i0 * f x) * Real.exp (-2 * sig n i0 * f x) *
      ricciTensor (unimodDiag f) x i0 i0 ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n,
        Real.exp (-2 * sig n i * f x) * Real.exp (-2 * sig n j * f x) *
          ricciTensor (unimodDiag f) x i j ^ 2 :=
    (Finset.single_le_sum (fun j _ => hterm_nn i0 j) (Finset.mem_univ i0)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
        (Finset.mem_univ i0))
  refine le_trans ?_ h1
  simp only [sig, i0, ↓reduceIte]; ring_nf; exact le_rfl

/-! ## Section 3: Global smooth metric family `g_ω` on `S^n` via stereographic charts -/

def rSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ m : Fin n, x m ^ 2

lemma rSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ rSq x :=
  Finset.sum_nonneg fun m _ => sq_nonneg (x m)

lemma rSq_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < rSq x := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hm)
    (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ m))

lemma contDiff_rSq {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (rSq (n := n)) :=
  ContDiff.sum fun m _ => (contDiff_apply ℝ ℝ m).pow 2

lemma sphereInversion_rSq {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    rSq (sphereInversion x) = (rSq x)⁻¹ := by
  have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
  simp only [rSq, sphereInversion, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  change (rSq x)⁻¹ ^ 2 * rSq x = (rSq x)⁻¹
  field_simp

lemma sphereInversion_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    sphereInversion x ≠ 0 := fun h0 => by
  have h1 := sphereInversion_rSq hx
  rw [h0] at h1; simp [rSq] at h1; exact (rSq_pos hx).ne' h1.symm

lemma sphereInversion_involutive {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    sphereInversion (sphereInversion x) = x := by
  have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
  ext i; change (rSq (sphereInversion x))⁻¹ * ((rSq x)⁻¹ * x i) = x i
  rw [sphereInversion_rSq hx, inv_inv, mul_inv_cancel_left₀ hr]

lemma inversionJacobian_entry {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i j : Fin n) :
    inversionJacobian x i j =
      (rSq x)⁻¹ * ((if i = j then 1 else 0) - 2 * x i * x j * (rSq x)⁻¹) := by
  have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
  have hdr : partialDeriv j rSq x = 2 * x j := by
    unfold rSq
    rw [pderiv_sum Finset.univ j (fun m (w : Fin n → ℝ) => w m ^ 2) fun m _ => (differentiableAt_apply m x).pow 2]
    have hsq : ∀ m : Fin n, partialDeriv j (fun w : Fin n → ℝ => w m ^ 2) x =
        if m = j then 2 * x j else 0 := fun m => by
      have : (fun w : Fin n → ℝ => w m ^ 2) = fun w => w m * w m := by ext w; ring
      rw [this, pderiv_mul j (differentiableAt_apply m x) (differentiableAt_apply m x),
        pderiv_coord]
      by_cases h : m = j <;> simp [h]; ring
    simp [hsq]
  simp only [inversionJacobian, Matrix.of_apply]
  change partialDeriv j (fun w => (rSq w)⁻¹ * w i) x = _
  rw [pderiv_mul j ((contDiff_rSq.differentiable (by simp) x).fun_inv hr)
      (differentiableAt_apply i x),
    pderiv_inv j (contDiff_rSq.differentiable (by simp) x) hr, hdr, pderiv_coord]
  field_simp; ring

/-- Orthogonality up to conformal factor `rSq(x)⁻²`: `J(x)ᵀ J(x) = rSq(x)⁻² · I_n`! -/
lemma inversionJacobian_transpose_mul {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (inversionJacobian x).transpose * inversionJacobian x =
      ((rSq x)⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, inversionJacobian_entry hx,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : ∑ k : Fin n,
      ((if k = a then (1 : ℝ) else 0) - 2 * x k * x a * (rSq x)⁻¹) *
        ((if k = b then (1 : ℝ) else 0) - 2 * x k * x b * (rSq x)⁻¹) =
      if a = b then 1 else 0 := by
    have hexp : ∀ k : Fin n,
        ((if k = a then (1 : ℝ) else 0) - 2 * x k * x a * (rSq x)⁻¹) *
          ((if k = b then (1 : ℝ) else 0) - 2 * x k * x b * (rSq x)⁻¹) =
        (if k = a then if k = b then (1 : ℝ) else 0 else 0) -
          (if k = a then 2 * x k * x b * (rSq x)⁻¹ else 0) -
          (if k = b then 2 * x k * x a * (rSq x)⁻¹ else 0) +
          (4 * x a * x b * (rSq x)⁻¹ ^ 2) * x k ^ 2 := fun k => by
      by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hab : a = b <;> simp [hka, hkb, hab, eq_comm (a := b) (b := a)] <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    change (if a = b then (1 : ℝ) else 0) - 2 * x a * x b * (rSq x)⁻¹ -
      2 * x b * x a * (rSq x)⁻¹ + 4 * x a * x b * (rSq x)⁻¹ ^ 2 * rSq x =
      if a = b then 1 else 0
    field_simp; ring
  calc ∑ k : Fin n, _
      = (rSq x)⁻¹ ^ 2 * ∑ k : Fin n,
          ((if k = a then (1 : ℝ) else 0) - 2 * x k * x a * (rSq x)⁻¹) *
            ((if k = b then (1 : ℝ) else 0) - 2 * x k * x b * (rSq x)⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = (rSq x)⁻¹ ^ 2 * if a = b then 1 else 0 := by rw [hsum]
    _ = _ := by by_cases hab : a = b <;> simp [hab]

lemma inversionJacobian_inv_mul {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    inversionJacobian (sphereInversion x) * inversionJacobian x = 1 := by
  have hsym : ∀ {y : Fin n → ℝ}, y ≠ 0 → (inversionJacobian y).transpose = inversionJacobian y := by
    intro y hy; ext i j
    simp only [Matrix.transpose_apply, inversionJacobian_entry hy, eq_comm (a := j) (b := i)]
    ring
  have hscale : inversionJacobian (sphereInversion x) = (rSq x) ^ 2 • inversionJacobian x := by
    have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
    ext i j
    have e1 := inversionJacobian_entry (sphereInversion_ne_zero hx) i j
    have e2 := inversionJacobian_entry hx i j
    simp only [Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
    rw [e1, e2, sphereInversion_rSq hx, inv_inv]
    simp only [smul_eq_mul, sphereInversion, Pi.smul_apply]
    change (rSq x) * ((if i = j then 1 else 0) - 2 * ((rSq x)⁻¹ * x i) * ((rSq x)⁻¹ * x j) * rSq x) =
      (rSq x) ^ 2 * ((rSq x)⁻¹ * ((if i = j then 1 else 0) - 2 * x i * x j * (rSq x)⁻¹))
    field_simp
  rw [hscale, Matrix.smul_mul]
  have hmul : inversionJacobian x * inversionJacobian x = (rSq x)⁻¹ ^ 2 • 1 := by
    have h1 := inversionJacobian_transpose_mul hx; rwa [hsym hx] at h1
  try rw [hsym hx]
  rw [hmul, smul_smul]
  have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
  simp [inv_pow, hr]

/-- Standard round unit-sphere metric `(4 / (1 + |x|²)²) I_n` in stereographic coordinates. -/
noncomputable def gRound {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (4 / (1 + rSq x) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma gRound_inversion {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (inversionJacobian x).transpose * gRound (sphereInversion x) * inversionJacobian x =
      gRound x := by
  have hr : rSq x ≠ 0 := (rSq_pos hx).ne'
  simp only [gRound, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    inversionJacobian_transpose_mul hx, sphereInversion_rSq hx, smul_smul]
  congr 1; field_simp; ring

/-- Standard smooth bump `β₀ : ℝ → [0, 1]` with `β₀ = 1` on `[-1, 1]` and `β₀ = 0` outside
`(-2, 2)`. -/
def bumpParams : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

noncomputable def beta0 (t : ℝ) : ℝ := bumpParams t

lemma contDiff_beta0 : ContDiff ℝ (⊤ : ℕ∞) beta0 := bumpParams.contDiff
lemma beta0_nonneg (t : ℝ) : 0 ≤ beta0 t := bumpParams.nonneg' t
lemma beta0_le_one (t : ℝ) : beta0 t ≤ 1 := bumpParams.le_one
lemma beta0_eq_one {t : ℝ} (ht : |t| ≤ 1) : beta0 t = 1 :=
  bumpParams.one_of_mem_closedBall (by simpa [bumpParams, Real.dist_eq] using ht)
lemma beta0_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : beta0 t = 0 :=
  bumpParams.zero_of_le_dist (by simpa [bumpParams, Real.dist_eq] using ht)

/-- Smooth positive radial conformal factor: `= 1` on `{rSq ≤ 1}`, `= 4/(1 + rSq)²` on
`{rSq ≥ 2}`. -/
noncomputable def confFactor {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  beta0 (rSq x) + (1 - beta0 (rSq x)) * (4 / (1 + rSq x) ^ 2)

lemma contDiff_confFactor {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (confFactor (n := n)) :=
  (contDiff_beta0.comp contDiff_rSq).add
    ((contDiff_const.sub (contDiff_beta0.comp contDiff_rSq)).mul
      (by
        have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => 4 * ((1 + rSq x) ^ 2)⁻¹) :=
          contDiff_const.mul (((contDiff_const.add contDiff_rSq).pow 2).inv
            fun x => pow_ne_zero 2 (by linarith [rSq_nonneg x]))
        simpa only [div_eq_mul_inv] using h))

lemma confFactor_pos {n : ℕ} (x : Fin n → ℝ) : 0 < confFactor x := by
  have hb0 : 0 ≤ beta0 (rSq x) := beta0_nonneg _
  have hb1 : 0 ≤ 1 - beta0 (rSq x) := sub_nonneg.mpr (beta0_le_one _)
  have hq : 0 < 4 / (1 + rSq x) ^ 2 := by have := rSq_nonneg x; positivity
  unfold confFactor
  by_cases h : beta0 (rSq x) = 0
  · rw [h, zero_add, sub_zero, one_mul]; exact hq
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hb0 (Ne.symm h)) (mul_nonneg hb1 hq.le)

lemma confFactor_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : rSq x ≤ 1) : confFactor x = 1 := by
  rw [confFactor, beta0_eq_one (by rw [abs_of_nonneg (rSq_nonneg x)]; exact hx)]; ring

lemma confFactor_eq_round {n : ℕ} {x : Fin n → ℝ} (hx : 2 ≤ rSq x) :
    confFactor x = 4 / (1 + rSq x) ^ 2 := by
  rw [confFactor, beta0_eq_zero (by rw [abs_of_nonneg (rSq_nonneg x)]; exact hx)]; ring

/-- Inner cutoff `bumpB(x) = β₀(4 |x|²)`: `= 1` on `{|x|² ≤ 1/4}`, `= 0` on `{|x|² ≥ 1/2}`. -/
noncomputable def bumpB {n : ℕ} (x : Fin n → ℝ) : ℝ := beta0 (4 * rSq x)

lemma contDiff_bumpB {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (bumpB (n := n)) :=
  contDiff_beta0.comp (contDiff_const.mul contDiff_rSq)

lemma bumpB_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : rSq x ≤ 1 / 4) : bumpB x = 1 :=
  beta0_eq_one (by rw [abs_of_nonneg (by linarith [rSq_nonneg x])]; linarith)

lemma bumpB_eq_zero {n : ℕ} {x : Fin n → ℝ} (hx : 1 / 2 ≤ rSq x) : bumpB x = 0 :=
  beta0_eq_zero (by rw [abs_of_nonneg (by linarith [rSq_nonneg x])]; linarith)

/-- High-frequency shear potential `f_ω(x) = ω⁻¹ B(x) sin(ω x₂)`. -/
noncomputable def shearPot {n : ℕ} (hn : 4 < n) (ω : ℝ) (x : Fin n → ℝ) : ℝ :=
  ω⁻¹ * bumpB x * Real.sin (ω * x ⟨2, by omega⟩)

lemma contDiff_shearPot {n : ℕ} (hn : 4 < n) (ω : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shearPot hn ω) :=
  (contDiff_const.mul contDiff_bumpB).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ (⟨2, by omega⟩ : Fin n))))

/-- Fixed `ω`-independent base metric `confFactor(x) · I_n`. -/
noncomputable def gBase {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  confFactor x • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- North-chart coordinate matrix of `g_ω`. -/
noncomputable def gNorth {n : ℕ} (hn : 4 < n) (ω : ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  confFactor x • unimodDiag (shearPot hn ω) x

/-- South-chart coordinate matrix of `g_ω` (smooth across `y = 0`, the north pole of `S^n`). -/
noncomputable def gSouth {n : ℕ} (hn : 4 < n) (ω : ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  open scoped Classical in
  if y = 0 then gRound 0
  else (inversionJacobian y).transpose * gNorth hn ω (sphereInversion y) * inversionJacobian y

lemma gNorth_eq_unimod {n : ℕ} (hn : 4 < n) (ω : ℝ) {x : Fin n → ℝ} (hx : rSq x ≤ 1) :
    gNorth hn ω x = unimodDiag (shearPot hn ω) x := by
  rw [gNorth, confFactor_eq_one hx, one_smul]

lemma gNorth_eq_base {n : ℕ} (hn : 4 < n) (ω : ℝ) {x : Fin n → ℝ} (hx : 1 / 2 ≤ rSq x) :
    gNorth hn ω x = gBase x := by
  have hf0 : shearPot hn ω x = 0 := by simp [shearPot, bumpB_eq_zero hx]
  have hu : unimodDiag (shearPot hn ω) x = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [unimodDiag, hf0]
    · simp [unimodDiag, hij]
  rw [gNorth, hu, gBase]

lemma gNorth_eq_round {n : ℕ} (hn : 4 < n) (ω : ℝ) {x : Fin n → ℝ} (hx : 2 ≤ rSq x) :
    gNorth hn ω x = gRound x := by
  rw [gNorth_eq_base hn ω (by linarith), gBase, confFactor_eq_round hx, gRound]

lemma gSouth_eq_round {n : ℕ} (hn : 4 < n) (ω : ℝ) {y : Fin n → ℝ} (hy : rSq y < 1 / 2) :
    gSouth hn ω y = gRound y := by
  unfold gSouth
  by_cases hy0 : y = 0
  · simp [hy0]
  · simp only [hy0, ↓reduceIte]
    have hinv : 2 ≤ rSq (sphereInversion y) := by
      rw [sphereInversion_rSq hy0]
      have hp : 0 < rSq y := rSq_pos hy0
      rw [le_inv_comm₀ (by norm_num) hp]; linarith
    rw [gNorth_eq_round hn ω hinv, gRound_inversion hy0]

lemma gNorth_smooth {n : ℕ} (hn : 4 < n) (ω : ℝ) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => gNorth hn ω x i j) := by
  refine contDiff_confFactor.mul ?_
  by_cases hij : i = j
  · subst hij; simp only [unimodDiag, Matrix.diagonal_apply_eq]
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_shearPot hn ω))
  · simp only [unimodDiag, Matrix.diagonal_apply_ne _ hij]; exact contDiff_const

lemma gNorth_posDef {n : ℕ} (hn : 4 < n) (ω : ℝ) (x : Fin n → ℝ) :
    (gNorth hn ω x).PosDef := by
  have heq : gNorth hn ω x =
      Matrix.diagonal fun i => confFactor x * Real.exp (2 * sig n i * shearPot hn ω x) := by
    ext i j; by_cases hij : i = j <;> simp [gNorth, unimodDiag, hij]
  rw [heq, Matrix.posDef_diagonal_iff]
  exact fun i => mul_pos (confFactor_pos x) (Real.exp_pos _)

/-- The smooth Riemannian metric `g_ω` on `S^n`. -/
noncomputable def sphereMetric {n : ℕ} (hn : 4 < n) (ω : ℝ) : SmoothMetricOnSphere n where
  north := gNorth hn ω
  south := gSouth hn ω
  smooth_north := gNorth_smooth hn ω
  smooth_south i j := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy0 : y = 0
    · have ho : IsOpen {w : Fin n → ℝ | rSq w < 1 / 2} :=
        isOpen_lt contDiff_rSq.continuous continuous_const
      have hmem : y ∈ {w : Fin n → ℝ | rSq w < 1 / 2} := by subst hy0; simp [rSq]
      have hev : (fun w => gSouth hn ω w i j) =ᶠ[𝓝 y] fun w => gRound w i j := by
        filter_upwards [ho.mem_nhds hmem] with w hw using by rw [gSouth_eq_round hn ω hw]
      have hrcd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin n → ℝ => gRound w i j) := by
        simp only [gRound, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
        exact (contDiff_const.mul (((contDiff_const.add contDiff_rSq).pow 2).inv
          fun w => by have := rSq_nonneg w; positivity)).mul contDiff_const
      exact (hrcd.contDiffAt).congr_of_eventuallyEq hev
    · have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (sphereInversion (n := n)) y := by
        refine contDiffAt_pi.mpr fun m => ?_
        exact ((contDiff_rSq.contDiffAt.inv (rSq_pos hy0).ne').mul
          (contDiff_apply ℝ ℝ m).contDiffAt)
      have hJ_cd : ∀ a b : Fin n, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => inversionJacobian w a b) y := by
        intro a b
        have hev : (fun w => inversionJacobian w a b) =ᶠ[𝓝 y]
            fun w => (rSq w)⁻¹ * ((if a = b then 1 else 0) - 2 * w a * w b * (rSq w)⁻¹) := by
          filter_upwards [isOpen_ne.mem_nhds hy0] with w hw using inversionJacobian_entry hw a b
        have hri : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Fin n → ℝ => (rSq w)⁻¹) y :=
          contDiff_rSq.contDiffAt.inv (rSq_pos hy0).ne'
        exact (hri.mul (contDiffAt_const.sub
          (((contDiffAt_const.mul (contDiff_apply ℝ ℝ a).contDiffAt).mul
            (contDiff_apply ℝ ℝ b).contDiffAt).mul hri))).congr_of_eventuallyEq hev
      have hprod : ContDiffAt ℝ (⊤ : ℕ∞) (fun w =>
          ((inversionJacobian w).transpose * gNorth hn ω (sphereInversion w) *
            inversionJacobian w) i j) y := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact ContDiffAt.sum fun p _ => (ContDiffAt.sum fun q _ =>
          (hJ_cd q i).mul ((gNorth_smooth hn ω q p).contDiffAt.comp y hinv_cd)).mul (hJ_cd p j)
      have hev : (fun w => gSouth hn ω w i j) =ᶠ[𝓝 y] fun w =>
          ((inversionJacobian w).transpose * gNorth hn ω (sphereInversion w) *
            inversionJacobian w) i j := by
        filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
        simp [gSouth, hw]
      exact hprod.congr_of_eventuallyEq hev
  posDef_north := gNorth_posDef hn ω
  posDef_south y := by
    by_cases hy0 : y = 0
    · subst hy0; simp only [gSouth, ↓reduceIte, gRound, rSq]
      have h0 : (4 / (1 + ∑ m : Fin n, ((0 : Fin n → ℝ) m) ^ 2) ^ 2 : ℝ) = 4 := by norm_num
      have h4 : (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => (4 : ℝ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [h0, h4, Matrix.posDef_diagonal_iff]; intro _; norm_num
    · simp only [gSouth, hy0, ↓reduceIte]
      refine (gNorth_posDef hn ω (sphereInversion y)).conjTranspose_mul_mul_same ?_
      intro v₁ v₂ hv
      have h1 := congrArg (inversionJacobian (sphereInversion y)).mulVec hv
      change (inversionJacobian (sphereInversion y)).mulVec ((inversionJacobian y).mulVec v₁) =
        (inversionJacobian (sphereInversion y)).mulVec ((inversionJacobian y).mulVec v₂) at h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, inversionJacobian_inv_mul hy0, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
  compat x hx := by
    have hnx : sphereInversion x ≠ 0 := sphereInversion_ne_zero hx
    dsimp only
    simp only [gSouth, hnx, ↓reduceIte, sphereInversion_involutive hx]
    have hmul : inversionJacobian (sphereInversion x) * inversionJacobian x = 1 :=
      inversionJacobian_inv_mul hx
    have htr : (inversionJacobian x).transpose *
        (inversionJacobian (sphereInversion x)).transpose = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc gNorth hn ω x = 1 * gNorth hn ω x * 1 := by simp
      _ = ((inversionJacobian x).transpose *
            (inversionJacobian (sphereInversion x)).transpose) *
            gNorth hn ω x *
            (inversionJacobian (sphereInversion x) * inversionJacobian x) := by rw [htr, hmul]
      _ = _ := by simp only [Matrix.mul_assoc]

/-! ## Section 4: Tail integrability of the round sphere metric `gRound` -/

lemma paneitz_gRound_const {n : ℕ} (x : Fin n → ℝ) :
    ∃ C : ℝ, ∀ y : Fin n → ℝ, |paneitzDensity n gRound y| ≤ C := by
  let _ := x
  -- Exact Christoffel and Ricci tensor of gRound y = (4 / (1 + rSq y)^2) • 1
  have h1p : ∀ y : Fin n → ℝ, 0 < 1 + rSq y := fun y => by linarith [rSq_nonneg y]
  have hdr : ∀ (j : Fin n) (y : Fin n → ℝ), partialDeriv j rSq y = 2 * y j := fun j y => by
    unfold rSq
    rw [pderiv_sum Finset.univ j (fun m (w : Fin n → ℝ) => w m ^ 2) fun m _ => (differentiableAt_apply m y).pow 2]
    have hsq : ∀ m : Fin n, partialDeriv j (fun w : Fin n → ℝ => w m ^ 2) y =
        if m = j then 2 * y j else 0 := fun m => by
      have : (fun w : Fin n → ℝ => w m ^ 2) = fun w => w m * w m := by ext w; ring
      rw [this, pderiv_mul j (differentiableAt_apply m y) (differentiableAt_apply m y),
        pderiv_coord]
      by_cases h : m = j <;> simp [h]; ring
    simp [hsq]
  have hinv : ∀ y : Fin n → ℝ, (gRound y)⁻¹ = ((1 + rSq y) ^ 2 / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro y; have hp := (h1p y).ne'
    have h1 : gRound y = Matrix.diagonal fun _ : Fin n => 4 / (1 + rSq y) ^ 2 := by
      ext a b; by_cases h : a = b <;> simp [gRound, h]
    rw [h1, Matrix.inv_diagonal]
    ext a b; by_cases h : a = b
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      have hne : IsUnit (fun _ : Fin n => (4 : ℝ) / (1 + rSq y) ^ 2) :=
        Pi.isUnit_iff.mpr fun _ => (div_ne_zero (by norm_num) (pow_ne_zero 2 (h1p y).ne')).isUnit
      change Ring.inverse (fun _ : Fin n => (4 : ℝ) / (1 + rSq y) ^ 2) a = _
      rw [Ring.inverse_of_isUnit hne]; simp [inv_div]
    · simp [h]
  have hchr : ∀ (y : Fin n → ℝ) (k i j : Fin n),
      christoffel gRound y k i j =
        (-2 / (1 + rSq y)) *
          ((if j = k then y i else 0) + (if i = k then y j else 0) -
            (if i = j then y k else 0)) := by
    intro y k i j; have hp := (h1p y).ne'
    have hdg : ∀ a b c : Fin n, partialDeriv a (fun w => gRound w b c) y =
        if b = c then -16 * y a / (1 + rSq y) ^ 3 else 0 := by
      intro a b c; by_cases h : b = c
      · subst h
        have hfn : (fun w : Fin n → ℝ => gRound w b b) =
            fun w => 4 * ((1 + rSq w) ^ 2)⁻¹ := by
          ext w; simp [gRound, div_eq_mul_inv]
        have hd1 : DifferentiableAt ℝ (fun w : Fin n → ℝ => 1 + rSq w) y :=
          (differentiableAt_const 1).fun_add (contDiff_rSq.differentiable (by simp) y)
        have hdsq : partialDeriv a (fun w : Fin n → ℝ => (1 + rSq w) ^ 2) y =
            4 * (1 + rSq y) * y a := by
          have : (fun w : Fin n → ℝ => (1 + rSq w) ^ 2) =
              fun w => (1 + rSq w) * (1 + rSq w) := by ext w; ring
          rw [this, pderiv_mul a hd1 hd1, pderiv_add a (differentiableAt_const 1)
            (contDiff_rSq.differentiable (by simp) y), pderiv_const, hdr]; ring
        have hd1sq : DifferentiableAt ℝ (fun w => (1 + rSq w) ^ 2) y := hd1.pow 2
        rw [hfn, pderiv_const_mul a 4 (hd1sq.fun_inv (pow_ne_zero 2 hp)),
          pderiv_inv a hd1sq (pow_ne_zero 2 hp), hdsq]
        simp only [↓reduceIte]; field_simp; ring
      · simp [gRound, h, pderiv_const]
    simp only [christoffel, hinv, hdg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun m _ hmk => by simp [hmk.symm])
      (fun h => (h (Finset.mem_univ k)).elim)]
    by_cases hjk : j = k
    · subst hjk; by_cases hik : i = j
      · subst hik; simp only [↓reduceIte, mul_one]; field_simp; ring
      · simp only [hik, ↓reduceIte, mul_one]; field_simp; ring
    · by_cases hik : i = k
      · subst hik; have hij : i ≠ j := fun h => hjk h.symm
        simp only [hjk, Ne.symm hjk, ↓reduceIte, mul_one]; field_simp; ring
      · by_cases hij : i = j
        · subst hij; simp only [hik, ↓reduceIte, mul_one]; field_simp; ring
        · simp only [hjk, hik, hij, ↓reduceIte, mul_one]; field_simp; ring
  have hd_uv : ∀ (a b : Fin n) (y : Fin n → ℝ),
      partialDeriv a (fun w : Fin n → ℝ => (-2 / (1 + rSq w)) * w b) y =
        (-2 / (1 + rSq y)) * (if b = a then 1 else 0) +
          4 * y a * y b / (1 + rSq y) ^ 2 := by
    intro a b y; have hp := (h1p y).ne'
    have hd1 : DifferentiableAt ℝ (fun w : Fin n → ℝ => 1 + rSq w) y :=
      (differentiableAt_const 1).fun_add (contDiff_rSq.differentiable (by simp) y)
    have hfn : (fun w : Fin n → ℝ => (-2 / (1 + rSq w)) * w b) =
        fun w => (-2 * (1 + rSq w)⁻¹) * w b := by ext w; ring
    rw [hfn, pderiv_mul a ((differentiableAt_const (-2)).fun_mul (hd1.fun_inv hp))
        (differentiableAt_apply b y),
      pderiv_const_mul a (-2) (hd1.fun_inv hp), pderiv_inv a hd1 hp,
      pderiv_add a (differentiableAt_const 1) (contDiff_rSq.differentiable (by simp) y),
      pderiv_const, hdr, pderiv_coord]
    field_simp; ring
  have hric : ∀ (y : Fin n → ℝ) (i j : Fin n),
      ricciTensor gRound y i j =
        if i = j then 4 * ((n : ℝ) - 1) / (1 + rSq y) ^ 2 else 0 := by
    intro y i j; have hp := (h1p y).ne'
    have htr : ∀ (w : Fin n → ℝ) (k : Fin n),
        christoffel gRound w k i k = (-2 / (1 + rSq w)) * w i := fun w k => by
      rw [hchr]; by_cases hik : i = k <;> simp [hik]
    have hdk : ∀ k : Fin n,
        partialDeriv k (fun w => christoffel gRound w k i j) y =
          (if j = k then (-2 / (1 + rSq y)) * (if i = k then 1 else 0) +
              4 * y k * y i / (1 + rSq y) ^ 2 else 0) +
          (if i = k then (-2 / (1 + rSq y)) * (if j = k then 1 else 0) +
              4 * y k * y j / (1 + rSq y) ^ 2 else 0) -
          (if i = j then -2 / (1 + rSq y) + 4 * y k ^ 2 / (1 + rSq y) ^ 2 else 0) := by
      intro k; simp_rw [hchr, mul_sub, mul_add]
      have hd_if : ∀ (cond : Prop) [Decidable cond] (b : Fin n),
          DifferentiableAt ℝ (fun w : Fin n → ℝ =>
            (-2 / (1 + rSq w)) * if cond then w b else 0) y := fun cond _ b => by
        by_cases hc : cond
        · simp only [hc, ↓reduceIte, div_eq_mul_inv]
          exact ((differentiableAt_const (-2)).fun_mul
            (((differentiableAt_const 1).fun_add
              (contDiff_rSq.differentiable (by simp) y)).fun_inv hp)).fun_mul
            (differentiableAt_apply b y)
        · simp [hc]
      have hp_if : ∀ (cond : Prop) [Decidable cond] (b : Fin n),
          partialDeriv k (fun w : Fin n → ℝ =>
            (-2 / (1 + rSq w)) * if cond then w b else 0) y =
          if cond then (-2 / (1 + rSq y)) * (if b = k then 1 else 0) +
            4 * y k * y b / (1 + rSq y) ^ 2 else 0 := fun cond _ b => by
        by_cases hc : cond
        · simp only [hc, ↓reduceIte]; exact hd_uv k b y
        · simp [hc, pderiv_const]
      rw [pderiv_sub k ((hd_if (j = k) i).fun_add (hd_if (i = k) j)) (hd_if (i = j) k),
        pderiv_add k (hd_if (j = k) i) (hd_if (i = k) j), hp_if, hp_if, hp_if]
      by_cases hjk : j = k <;> by_cases hik : i = k <;> by_cases hij : i = j <;> simp only [hjk, hik, hij, ↓reduceIte, sq] <;> ring
    simp only [ricciTensor]
    simp_rw [htr, hd_uv j i y, hdk]
    have hq2 : ∀ k : Fin n,
        ∑ l : Fin n,
          (christoffel gRound y k k l * christoffel gRound y l i j -
            christoffel gRound y k j l * christoffel gRound y l i k) =
        (4 / (1 + rSq y) ^ 2) *
          (y i * y j - (if i = j then rSq y else 0) -
            (if j = k then y k * y i else 0) - (if i = k then y j * y k else 0) +
            (if j = k then if i = k then rSq y else 0 else 0) +
            (if i = j then y k ^ 2 else 0)) := by
      intro k
      have hkl : ∀ l : Fin n, christoffel gRound y k k l = (-2 / (1 + rSq y)) * y l := fun l => by
        rw [hchr]; by_cases hlk : l = k
        · subst hlk; simp
        · simp [hlk, Ne.symm hlk]
      simp_rw [hkl]; simp only [hchr]
      have hterm : ∀ l : Fin n,
          (-2 / (1 + rSq y)) * y l *
              ((-2 / (1 + rSq y)) *
                ((if j = l then y i else 0) + (if i = l then y j else 0) -
                  (if i = j then y l else 0))) -
            (-2 / (1 + rSq y)) *
              ((if l = k then y j else 0) + (if j = k then y l else 0) -
                (if j = l then y k else 0)) *
              ((-2 / (1 + rSq y)) *
                ((if k = l then y i else 0) + (if i = l then y k else 0) -
                  (if i = k then y l else 0))) =
          (4 / (1 + rSq y) ^ 2) *
            ((if l = j then y j * y i else 0) + (if l = i then y i * y j else 0) -
              (if i = j then y l ^ 2 else 0) - (if l = k then y j * y i else 0) -
              (if l = i then if i = k then y j * y k else 0 else 0) +
              (if l = k then if i = k then y j * y k else 0 else 0) -
              (if l = k then if j = k then y k * y i else 0 else 0) -
              (if l = i then if j = k then y i * y k else 0 else 0) +
              (if j = k then if i = k then y l ^ 2 else 0 else 0) +
              (if l = j then if j = k then y k * y i else 0 else 0) +
              (if l = j then if i = j then y k ^ 2 else 0 else 0) -
              (if l = j then if i = k then y k * y j else 0 else 0)) := by
        intro l
        have hfeq : (-2 / (1 + rSq y)) = -2 * (1 + rSq y)⁻¹ := div_eq_mul_inv _ _
        have hfeq2 : (4 / (1 + rSq y) ^ 2) = 4 * ((1 + rSq y)⁻¹) ^ 2 := by
          rw [div_eq_mul_inv, inv_pow]
        rw [hfeq, hfeq2]
        by_cases hlj : l = j <;> by_cases hli : l = i <;> by_cases hlk : l = k <;>
          by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;>
          (try (exfalso; exact hij (hli.symm.trans hlj))) <;>
          (try (exfalso; exact hjk (hlj.symm.trans hlk))) <;>
          (try (exfalso; exact hik (hli.symm.trans hlk))) <;>
          (try (exfalso; exact hli (hlj.trans hij.symm))) <;>
          (try (exfalso; exact hlj (hli.trans hij))) <;>
          (try (exfalso; exact hlk (hlj.trans hjk))) <;>
          (try (exfalso; exact hlj (hlk.trans hjk.symm))) <;>
          (try (exfalso; exact hlk (hli.trans hik))) <;>
          (try (exfalso; exact hli (hlk.trans hik.symm))) <;>
          simp only [hlj, hli, hlk, hij, hjk, hik,
            eq_comm (a := j) (b := l), eq_comm (a := i) (b := l), eq_comm (a := k) (b := l),
            ↓reduceIte] <;>
          (try rw [hlj]) <;> (try rw [hli]) <;> (try rw [hlk]) <;>
          (try rw [hij]) <;> (try rw [hjk]) <;> (try rw [hik]) <;>
          (try simp only [eq_comm (a := k) (b := j), hjk, ↓reduceIte]) <;>
          (try simp only [eq_comm (a := k) (b := i), hik, ↓reduceIte]) <;>
          (try simp only [eq_comm (a := j) (b := i), hij, ↓reduceIte]) <;>
          (try simp only [div_eq_mul_inv, ← inv_pow]) <;> ring
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hrs : ∀ c : Prop, [Decidable c] →
          (∑ l : Fin n, if c then y l ^ 2 else 0) = if c then rSq y else 0 := fun c _ => by
        by_cases hc : c <;> simp [hc, rSq]
      simp only [hrs]
      by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;>
        simp only [hij, hjk, hik, ↓reduceIte, Finset.sum_const_zero, rSq] <;>
        (try (exfalso; exact hij (hik.trans hjk.symm))) <;>
        (try (exfalso; exact hik (hij.trans hjk))) <;>
        (try (exfalso; exact hjk (hij.symm.trans hik))) <;>
        ring
    simp_rw [hq2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = 4 * ((n : ℝ) - 1) / (1 + rSq y) ^ 2
      have hrsq : ∑ k : Fin n, 4 * y k ^ 2 / (1 + rSq y) ^ 2 =
          4 * rSq y / (1 + rSq y) ^ 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      rw [hrsq]; change _ + _ - (_ + _) - _ + _ = _
      unfold rSq; field_simp; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp; ring
  have hsc : ∀ y : Fin n → ℝ, scalarCurvature gRound y = (n : ℝ) * ((n : ℝ) - 1) := fun y => by
    have hp := (h1p y).ne'
    simp only [scalarCurvature, hinv, hric, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hrn : ∀ y : Fin n → ℝ, ricciNormSq gRound y = (n : ℝ) * ((n : ℝ) - 1) ^ 2 := fun y => by
    have hp := (h1p y).ne'
    simp only [ricciNormSq, hinv, hric, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 : ∀ i : Fin n,
        ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          ((1 + rSq y) ^ 2 / 4 * if i = p then 1 else 0) *
            ((1 + rSq y) ^ 2 / 4 * if j = q then 1 else 0) *
            (if i = j then 4 * ((n : ℝ) - 1) / (1 + rSq y) ^ 2 else 0) *
            (if p = q then 4 * ((n : ℝ) - 1) / (1 + rSq y) ^ 2 else 0) =
        ((n : ℝ) - 1) ^ 2 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji.symm])
          (fun h => (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single i (fun p _ hpi => by simp [hpi.symm])
          (fun h => (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single i (fun q _ hqi => by simp [hqi.symm])
          (fun h => (h (Finset.mem_univ i)).elim)]
      simp only [↓reduceIte, mul_one]; field_simp
    rw [Finset.sum_congr rfl fun i _ => h1 i]; simp
  let c0 : ℝ := paneitzDensity n gRound 0
  refine ⟨|c0|, fun y => le_of_eq ?_⟩
  congr 1; simp only [c0, paneitzDensity, hsc, hrn]

lemma integrable_prod_inv_one_add_sq (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ m : Fin n, (1 + x m ^ 2)⁻¹) volume := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hprod : Integrable (fun p : ℝ × (Fin k → ℝ) =>
          (1 + p.1 ^ 2)⁻¹ * ∏ m : Fin k, (1 + p.2 m ^ 2)⁻¹) (volume.prod volume) :=
        integrable_inv_one_add_sq.mul_prod ih
      have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
          volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      refine (hmp.integrable_comp_of_integrable hprod).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl

lemma isCompact_rSq_le {n : ℕ} (R : ℝ) (_ : 0 ≤ R) :
    IsCompact {x : Fin n → ℝ | rSq x ≤ R} := by
  refine (isCompact_closedBall (0 : Fin n → ℝ) (Real.sqrt R)).of_isClosed_subset
    (isClosed_le contDiff_rSq.continuous continuous_const) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
  intro m
  have hm : x m ^ 2 ≤ R :=
    le_trans (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ m)) hx
  exact Real.abs_le_sqrt hm

lemma integrableOn_tail {n : ℕ} :
    IntegrableOn (fun x : Fin n → ℝ => paneitzDensity n gBase x * Real.sqrt (gBase x).det)
      {x : Fin n → ℝ | 3 / 4 < rSq x} volume := by
  have hbase_sm : ∀ i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => gBase x i j) := fun i j => by
    simp only [gBase, Matrix.smul_apply, smul_eq_mul]; exact contDiff_confFactor.mul contDiff_const
  have hbase_pd : ∀ x : Fin n → ℝ, (gBase x).PosDef := fun x => by
    have : gBase x = Matrix.diagonal fun _ : Fin n => confFactor x := by
      ext i j; by_cases h : i = j <;> simp [gBase, h]
    rw [this, Matrix.posDef_diagonal_iff]; exact fun _ => confFactor_pos x
  have hcont : Continuous (fun x => paneitzDensity n gBase x * Real.sqrt (gBase x).det) :=
    contDiff_curvature hbase_sm hbase_pd
  have hsub : {x : Fin n → ℝ | 3 / 4 < rSq x} ⊆
      {x : Fin n → ℝ | rSq x ≤ 3} ∪ {x : Fin n → ℝ | 5 / 2 < rSq x} := fun x _ => by
    simp only [Set.mem_union, Set.mem_ofPred]
    by_cases h : rSq x ≤ 3
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · exact hcont.continuousOn.integrableOn_compact (isCompact_rSq_le 3 (by norm_num))
  · obtain ⟨C, hC⟩ := paneitz_gRound_const (0 : Fin n → ℝ)
    let M : ℝ := max C 0 * (2 : ℝ) ^ n
    have hdom : Integrable (fun x : Fin n → ℝ => M * ∏ m : Fin n, (1 + x m ^ 2)⁻¹) volume :=
      (integrable_prod_inv_one_add_sq n).const_mul M
    have ho : IsOpen {x : Fin n → ℝ | 5 / 2 < rSq x} :=
      isOpen_lt continuous_const contDiff_rSq.continuous
    refine hdom.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' ho.measurableSet]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hev : (gBase (n := n)) =ᶠ[𝓝 x] gRound := by
      filter_upwards [(isOpen_lt continuous_const contDiff_rSq.continuous).mem_nhds
        (show (2 : ℝ) < rSq x by simp only [Set.mem_ofPred] at hx; linarith)] with w hw
      rw [gBase, confFactor_eq_round (le_of_lt hw), gRound]
    rw [(curvature_congr hev).2.2.2, hev.self_of_nhds, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hdet : Real.sqrt (gRound x).det = (2 : ℝ) ^ n * ((1 + rSq x)⁻¹) ^ n := by
      have hp : 0 < 1 + rSq x := by linarith [rSq_nonneg x]
      have hsq : (4 / (1 + rSq x) ^ 2) ^ n = (2 ^ n * (1 + rSq x)⁻¹ ^ n) ^ 2 := by
        rw [div_eq_mul_inv, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← inv_pow, ← pow_mul]
        congr 1; · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
        · ring_nf
      rw [gRound, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, hsq,
        Real.sqrt_sq (by positivity)]
    have hprod_le : ((1 + rSq x)⁻¹) ^ n ≤ ∏ m : Fin n, (1 + x m ^ 2)⁻¹ := by
      have : ((1 + rSq x)⁻¹) ^ n = ∏ _m : Fin n, (1 + rSq x)⁻¹ := by simp
      rw [this]
      refine Finset.prod_le_prod (fun _ _ => by have := rSq_nonneg x; positivity) fun m _ =>
        inv_anti₀ (by positivity) ?_
      have : x m ^ 2 ≤ rSq x :=
        Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ m)
      linarith
    rw [hdet]
    calc |paneitzDensity n gRound x| * ((2 : ℝ) ^ n * (1 + rSq x)⁻¹ ^ n)
        ≤ max C 0 * ((2 : ℝ) ^ n * ∏ m : Fin n, (1 + x m ^ 2)⁻¹) :=
          mul_le_mul ((hC x).trans (le_max_left C 0))
            (mul_le_mul_of_nonneg_left hprod_le (by positivity))
            (by have := rSq_nonneg x; positivity) (le_max_right C 0)
      _ = M * ∏ m : Fin n, (1 + x m ^ 2)⁻¹ := by simp only [M]; ring

/-! ## Section 5: Uniform `O(1)` scalar curvature bound, `Ω(ω²)` Ricci growth, and `Π(g_ω) < 0` -/

lemma uniform_scalarCurvature_bound {n : ℕ} (hn : 4 < n) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ ω : ℝ, 1 ≤ ω → ∀ x : Fin n → ℝ, rSq x ≤ 3 / 4 →
      |scalarCurvature (gNorth hn ω) x| ≤ CR := by
  let K : Set (Fin n → ℝ) := {x | rSq x ≤ 3 / 4}
  have hKc : IsCompact K := isCompact_rSq_le (3 / 4) (by norm_num)
  obtain ⟨M0, hM0⟩ := hKc.exists_bound_of_continuousOn contDiff_bumpB.continuous.continuousOn
  have hex1 : ∀ i : Fin n, ∃ M : ℝ, ∀ x ∈ K, |partialDeriv i bumpB x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
      (contDiff_pderiv i contDiff_bumpB).continuous.continuousOn
    exact ⟨M, fun x hx => by simpa using hM x hx⟩
  choose M1 hM1 using hex1
  have hex2 : ∀ i : Fin n, ∃ M : ℝ, ∀ x ∈ K,
      |partialDeriv i (partialDeriv i bumpB) x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
      (contDiff_pderiv i (contDiff_pderiv i contDiff_bumpB)).continuous.continuousOn
    exact ⟨M, fun x hx => by simpa using hM x hx⟩
  choose M2 hM2 using hex2
  let M : ℝ := max 1 (max M0 (max (∑ i : Fin n, max (M1 i) 0) (∑ i : Fin n, max (M2 i) 0)))
  have hM_pos : 1 ≤ M := le_max_left _ _
  have hB0 : ∀ x ∈ K, |bumpB x| ≤ M := fun x hx =>
    (hM0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB1 : ∀ (i : Fin n) (x : Fin n → ℝ), x ∈ K → |partialDeriv i bumpB x| ≤ M := fun i x hx =>
    ((hM1 i x hx).trans (le_max_left _ 0)).trans
      ((Finset.single_le_sum (fun j _ => le_max_right (M1 j) 0) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hB2 : ∀ (i : Fin n) (x : Fin n → ℝ), x ∈ K →
      |partialDeriv i (partialDeriv i bumpB) x| ≤ M := fun i x hx =>
    ((hM2 i x hx).trans (le_max_left _ 0)).trans
      ((Finset.single_le_sum (fun j _ => le_max_right (M2 j) 0) (Finset.mem_univ i)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let i2 : Fin n := ⟨2, by omega⟩
  let CR : ℝ := 4 * Real.exp (2 * M) * (M + 2 * M ^ 2) + 2 * (n : ℝ) * (2 * M) ^ 2
  refine ⟨CR, by positivity, fun ω hω x hx => ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  have hω_inv : ω⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hω
  have hev : gNorth hn ω =ᶠ[𝓝 x] unimodDiag (shearPot hn ω) := by
    filter_upwards [(isOpen_lt contDiff_rSq.continuous continuous_const).mem_nhds
      (show rSq x < 1 by have hx' : rSq x ≤ 3 / 4 := hx; linarith)] with w hw
    exact gNorth_eq_unimod hn ω (le_of_lt hw)
  rw [(curvature_congr hev).2.1, scalarCurvature_unimodDiag hn (contDiff_shearPot hn ω)]
  -- Derivative bounds on f = shearPot hn ω
  have hf_abs : |shearPot hn ω x| ≤ M := by
    simp only [shearPot, abs_mul, abs_of_pos (inv_pos.mpr hω_pos)]
    calc ω⁻¹ * |bumpB x| * |Real.sin (ω * x i2)|
        ≤ 1 * M * 1 := by
          gcongr
          · exact hB0 x hx
          · exact Real.abs_sin_le_one _
      _ = M := by ring
  have hexp_n : Real.exp (-2 * shearPot hn ω x) ≤ Real.exp (2 * M) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hf_abs).1])
  have hexp_p : Real.exp (2 * shearPot hn ω x) ≤ Real.exp (2 * M) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hf_abs).2])
  have hpf_eq : ∀ (k : Fin n) (w : Fin n → ℝ),
      partialDeriv k (shearPot hn ω) w =
        ω⁻¹ * partialDeriv k bumpB w * Real.sin (ω * w i2) +
          if i2 = k then bumpB w * Real.cos (ω * w i2) else 0 := fun k w => by
    unfold shearPot
    have hdsin : DifferentiableAt ℝ (fun z : Fin n → ℝ => Real.sin (ω * z i2)) w :=
      Real.differentiable_sin.differentiableAt.comp w
        ((differentiableAt_const ω).fun_mul (differentiableAt_apply i2 w))
    rw [pderiv_mul k ((differentiableAt_const ω⁻¹).fun_mul
          (contDiff_bumpB.differentiable (by simp) w)) hdsin,
      pderiv_const_mul k ω⁻¹ (contDiff_bumpB.differentiable (by simp) w),
      pderiv_sin_coord]
    by_cases h : i2 = k
    · simp only [h, ↓reduceIte]; field_simp [hω_pos.ne']
    · simp [h]
  have hpf_ne2 : ∀ k : Fin n, i2 ≠ k → |partialDeriv k (shearPot hn ω) x| ≤ M := fun k hk => by
    rw [hpf_eq, if_neg hk, add_zero, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hω_pos)]
    calc ω⁻¹ * |partialDeriv k bumpB x| * |Real.sin _| ≤ 1 * M * 1 := by
          gcongr; exact hB1 k x hx; exact Real.abs_sin_le_one _
      _ = M := by ring
  have hpf_all : ∀ k : Fin n, |partialDeriv k (shearPot hn ω) x| ≤ 2 * M := fun k => by
    rw [hpf_eq]
    refine (abs_add_le _ _).trans ?_
    have h1 : |ω⁻¹ * partialDeriv k bumpB x * Real.sin (ω * x i2)| ≤ M := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hω_pos)]
      calc ω⁻¹ * |partialDeriv k bumpB x| * |Real.sin _| ≤ 1 * M * 1 := by
            gcongr; exact hB1 k x hx; exact Real.abs_sin_le_one _
        _ = M := by ring
    have h2 : |if i2 = k then bumpB x * Real.cos (ω * x i2) else 0| ≤ M := by
      by_cases h : i2 = k
      · rw [if_pos h, abs_mul]
        calc |bumpB x| * |Real.cos _| ≤ M * 1 := by
              gcongr; exact hB0 x hx; exact Real.abs_cos_le_one _
          _ = M := mul_one M
      · rw [if_neg h, abs_zero]; linarith
    linarith
  have hp2f_ne2 : ∀ k : Fin n, i2 ≠ k →
      |partialDeriv k (partialDeriv k (shearPot hn ω)) x| ≤ M := fun k hk => by
    have hfn : partialDeriv k (shearPot hn ω) =
        fun w => (ω⁻¹ * partialDeriv k bumpB w) * Real.sin (ω * w i2) := by
      ext w; rw [hpf_eq, if_neg hk, add_zero]
    have hdsin : DifferentiableAt ℝ (fun z : Fin n → ℝ => Real.sin (ω * z i2)) x :=
      Real.differentiable_sin.differentiableAt.comp x
        ((differentiableAt_const ω).fun_mul (differentiableAt_apply i2 x))
    rw [hfn, pderiv_mul k ((differentiableAt_const ω⁻¹).fun_mul
          ((contDiff_pderiv k contDiff_bumpB).differentiable (by simp) x)) hdsin,
      pderiv_const_mul k ω⁻¹ ((contDiff_pderiv k contDiff_bumpB).differentiable (by simp) x),
      pderiv_sin_coord, if_neg hk, mul_zero, add_zero, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hω_pos)]
    calc ω⁻¹ * |partialDeriv k (partialDeriv k bumpB) x| * |Real.sin _| ≤ 1 * M * 1 := by
          gcongr; exact hB2 k x hx; exact Real.abs_sin_le_one _
      _ = M := by ring
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h20 : i2 ≠ i0 := fun h => by have : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have h21 : i2 ≠ i1 := fun h => by have : (2 : ℕ) = 1 := congrArg Fin.val h; omega
  have hsq_le : ∀ {u B : ℝ}, 0 ≤ B → |u| ≤ B → u ^ 2 ≤ B ^ 2 := fun hB hu => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have ht0 : |2 * Real.exp (-2 * shearPot hn ω x) *
      (partialDeriv i0 (partialDeriv i0 (shearPot hn ω)) x -
        2 * partialDeriv i0 (shearPot hn ω) x ^ 2)| ≤
      2 * Real.exp (2 * M) * (M + 2 * M ^ 2) := by
    rw [abs_mul, abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _))]
    refine mul_le_mul (by gcongr) ?_ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    have h1 := hp2f_ne2 i0 h20
    have h2 := hsq_le (by linarith) (hpf_ne2 i0 h20)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * partialDeriv i0 (shearPot hn ω) x ^ 2)]
    linarith
  have ht1 : |2 * Real.exp (2 * shearPot hn ω x) *
      (partialDeriv i1 (partialDeriv i1 (shearPot hn ω)) x +
        2 * partialDeriv i1 (shearPot hn ω) x ^ 2)| ≤
      2 * Real.exp (2 * M) * (M + 2 * M ^ 2) := by
    rw [abs_mul, abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _))]
    refine mul_le_mul (by gcongr) ?_ (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    have h1 := hp2f_ne2 i1 h21
    have h2 := hsq_le (by linarith) (hpf_ne2 i1 h21)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * partialDeriv i1 (shearPot hn ω) x ^ 2)]
    linarith
  have ht2 : |2 * ∑ k ∈ (Finset.univ.erase i0).erase i1,
      partialDeriv k (shearPot hn ω) x ^ 2| ≤ 2 * (n : ℝ) * (2 * M) ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => sq_nonneg _))]
    have hs : ∑ k ∈ (Finset.univ.erase i0).erase i1, partialDeriv k (shearPot hn ω) x ^ 2 ≤
        ∑ _k : Fin n, (2 * M) ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _).trans
        (Finset.sum_le_sum fun k _ => hsq_le (by linarith) (hpf_all k))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  dsimp only [CR]; linarith

lemma integral_sin_sq_period {a : ℝ} (ha : 0 < a) (N : ℕ) (hN : 1 ≤ N) :
    ∫ t in Set.Ioo (-a) a, Real.sin ((2 * Real.pi * (N : ℝ) / a) * t) ^ 2 ∂volume = a := by
  let ω : ℝ := 2 * Real.pi * (N : ℝ) / a
  have hω : 0 < ω := div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos)
    (Nat.cast_pos.mpr (by omega))) ha
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  let F : ℝ → ℝ := fun t => t / 2 - Real.sin (2 * ω * t) / (4 * ω)
  have hderiv : ∀ t ∈ Set.uIcc (-a) a, HasDerivAt F (Real.sin (ω * t) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s => Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) / 2) t := by
      have hc := ((Real.hasDerivAt_sin (2 * ω * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * ω))).div_const (4 * ω)
      have heq : Real.cos (2 * ω * t) * (2 * ω * 1) / (4 * ω) = Real.cos (2 * ω * t) / 2 := by
        field_simp [hω.ne']; ring
      simpa only [Function.comp_def, heq] using hc
    have heq2 : (1 : ℝ) / 2 - Real.cos (2 * ω * t) / 2 = Real.sin (ω * t) ^ 2 := by
      rw [Real.sin_sq, show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]; ring
    exact heq2 ▸ (h1.sub h2)
  have hint : IntervalIntegrable (fun t => Real.sin (ω * t) ^ 2) volume (-a) a :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg : 2 * ω * a = ((4 * N : ℕ) : ℝ) * Real.pi := by
    dsimp [ω]; push_cast; field_simp [ha.ne']; ring
  have harg_n : 2 * ω * (-a) = -(((4 * N : ℕ) : ℝ) * Real.pi) := by linarith [harg]
  have hs1 : Real.sin (2 * ω * a) = 0 := by
    rw [harg, show ((4 * N : ℕ) : ℝ) = ((4 * N : ℤ) : ℝ) by push_cast; rfl, Real.sin_int_mul_pi]
  have hs2 : Real.sin (2 * ω * (-a)) = 0 := by rw [show 2 * ω * (-a) = -(2 * ω * a) by ring, Real.sin_neg, hs1, neg_zero]
  simp only [F, hs1, hs2, zero_div, sub_zero]; ring

lemma cube_sin_sq_integral {n : ℕ} (hn : 4 < n) {a : ℝ} (ha : 0 < a) (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-a) a),
      Real.sin ((2 * Real.pi * (N : ℝ) / a) * x ⟨2, by omega⟩) ^ 2 ∂volume =
      (2 : ℝ) ^ (n - 1) * a ^ n := by
  let i2 : Fin n := ⟨2, by omega⟩
  let ω : ℝ := 2 * Real.pi * (N : ℝ) / a
  cases n with
  | zero => omega
  | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i2
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i2
      let S1 : Set ℝ := Set.Ioo (-a) a
      let S2 : Set (Fin k → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (-a) a
      have hpre : e ⁻¹' (S1 ×ˢ S2) =
          Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Ioo (-a) a) := by
        ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, S1, S2]
        exact ⟨fun h m => by
          by_cases hm : m = i2
          · subst hm; exact h.1
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; exact h.2 j,
          fun h => ⟨h i2, fun j => h (i2.succAbove j)⟩⟩
      let g : ℝ × (Fin k → ℝ) → ℝ := fun p => Real.sin (ω * p.1) ^ 2 * 1
      have hcomp : ∫ x in e ⁻¹' (S1 ×ˢ S2), g (e x) ∂volume =
          ∫ p in S1 ×ˢ S2, g p ∂(volume.prod volume) :=
        hmp.setIntegral_preimage_emb e.measurableEmbedding g (S1 ×ˢ S2)
      rw [← hpre]
      have hfn : (fun x : Fin (k + 1) → ℝ => Real.sin (ω * x i2) ^ 2) = fun x => g (e x) := by
        ext x; simp [g, e]
      rw [hfn, hcomp, ← Measure.prod_restrict]
      dsimp only [g]
      rw [integral_prod_mul (f := fun t : ℝ => Real.sin (ω * t) ^ 2) (g := fun _ : Fin k → ℝ => (1 : ℝ)),
        integral_sin_sq_period ha N hN, MeasureTheory.integral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply_univ, volume_pi, Measure.pi_pi]
      simp only [Real.volume_Ioo, show a - -a = 2 * a by ring, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a), Nat.add_sub_cancel]
      rw [mul_pow, pow_succ']; ring

lemma ricciNormSq_lower_bound_on_cube {n : ℕ} (hn : 4 < n) {a ω : ℝ}
    (ha : a = (2 * Real.sqrt (n : ℝ))⁻¹) (hω : 0 < ω)
    {x : Fin n → ℝ} (hx : x ∈ Set.pi Set.univ fun _ : Fin n => Set.Ioo (-a) a) :
    ω ^ 2 * Real.sin (ω * x ⟨2, by omega⟩) ^ 2 ≤ ricciNormSq (gNorth hn ω) x := by
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n => Set.Ioo (-a) a
  have hQ_open : IsOpen Q := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hQ_rSq : ∀ w ∈ Q, rSq w < 1 / 4 := fun w hw => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt : ∀ m : Fin n, w m ^ 2 < (4 * (n : ℝ))⁻¹ := fun m => by
      have hm := hw m (Set.mem_univ m)
      have habs : |w m| < a := abs_lt.mpr hm
      have hsq : w m ^ 2 < a ^ 2 := by
        simpa only [sq_abs] using pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      have ha2 : a ^ 2 = (4 * (n : ℝ))⁻¹ := by
        rw [ha, inv_pow, mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
      rwa [ha2] at hsq
    calc rSq w = ∑ m : Fin n, w m ^ 2 := rfl
      _ < ∑ _m : Fin n, (4 * (n : ℝ))⁻¹ :=
          Finset.sum_lt_sum_of_nonempty (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) fun m _ => hlt m
      _ = 1 / 4 := by simp; field_simp [hn_pos.ne']
  let f1 : (Fin n → ℝ) → ℝ := fun w => ω⁻¹ * Real.sin (ω * w ⟨2, by omega⟩)
  have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) f1 :=
    contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ (⟨2, by omega⟩ : Fin n))))
  have hev : gNorth hn ω =ᶠ[𝓝 x] unimodDiag f1 := by
    filter_upwards [hQ_open.mem_nhds hx] with w hw
    have hr := hQ_rSq w hw
    rw [gNorth_eq_unimod hn ω (by linarith)]
    simp [unimodDiag, shearPot, bumpB_eq_one (le_of_lt hr), f1]
  rw [(curvature_congr hev).2.2.1]
  refine le_trans ?_ (ricciNormSq_unimodDiag_bounds hn f1 x).2
  have hric0 := ricci_diag_unimodDiag hn hf1_cd x ⟨0, by omega⟩
  have hs0 : sig n ⟨0, by omega⟩ = 1 := rfl
  rw [hs0, mul_one] at hric0
  rw [hric0]
  let i2 : Fin n := ⟨2, by omega⟩
  have hpf1 : ∀ (k : Fin n) (w : Fin n → ℝ),
      partialDeriv k f1 w = if i2 = k then Real.cos (ω * w i2) else 0 := fun k w => by
    dsimp [f1]
    have hds : DifferentiableAt ℝ (fun z : Fin n → ℝ => Real.sin (ω * z i2)) w :=
      Real.differentiable_sin.differentiableAt.comp w
        ((differentiableAt_const ω).fun_mul (differentiableAt_apply i2 w))
    rw [pderiv_const_mul k ω⁻¹ hds, pderiv_sin_coord]
    by_cases h : i2 = k
    · simp only [h, ↓reduceIte]; field_simp [hω.ne']
    · simp [h]
  have hp2f1 : ∀ k : Fin n,
      partialDeriv k (partialDeriv k f1) x =
        if i2 = k then -ω * Real.sin (ω * x i2) else 0 := fun k => by
    rw [show partialDeriv k f1 = fun w => if i2 = k then Real.cos (ω * w i2) else 0 from funext (hpf1 k)]
    by_cases h : i2 = k
    · have hfn : (fun w : Fin n → ℝ => if i2 = k then Real.cos (ω * w i2) else 0) = fun w => Real.cos (ω * w i2) := by
        ext w; exact if_pos h
      rw [hfn, pderiv_cos_coord, if_pos h]
    · simp [h, pderiv_const]
  simp only [hpf1, hp2f1]
  have h20 : i2 ≠ ⟨0, by omega⟩ := fun h => by have : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have h21 : i2 ≠ ⟨1, by omega⟩ := fun h => by have : (2 : ℕ) = 1 := congrArg Fin.val h; omega
  have hi2_mem : i2 ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨1, by omega⟩ := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨h21, h20⟩
  rw [Finset.sum_eq_single i2 (fun k _ hki => if_neg hki.symm)
    (fun h => (h hi2_mem).elim)]
  simp only [h20, h21, ↓reduceIte]; exact le_of_eq (by ring)

theorem main_proof :
    ∀ n : ℕ, 4 < n → ∃ g : SmoothMetricOnSphere n, paneitzFunctional n g < 0 := by
  intro n hn
  let rn : ℝ := (n : ℝ)
  let c1 : ℝ := (rn - 4) * (rn ^ 3 - 4 * rn ^ 2 + 16 * rn - 16) /
    (16 * (rn - 1) ^ 2 * (rn - 2) ^ 2)
  let c2 : ℝ := 2 * (rn - 4) / (rn - 2) ^ 2
  have hrn5 : (5 : ℝ) ≤ rn := by change (5 : ℝ) ≤ (n : ℝ); exact_mod_cast (show 5 ≤ n by omega)
  have hc1_pos : 0 < c1 := by
    have hnum : 0 < rn ^ 3 - 4 * rn ^ 2 + 16 * rn - 16 := by nlinarith [sq_nonneg (rn - 5)]
    have h4 : 0 < rn - 4 := by linarith
    have h1 : 0 < rn - 1 := by linarith
    have h2 : 0 < rn - 2 := by linarith
    exact div_pos (mul_pos h4 hnum) (by positivity)
  have hc2_pos : 0 < c2 := div_pos (by linarith) (sq_pos_of_pos (by linarith))
  let K : Set (Fin n → ℝ) := {x | rSq x ≤ 3 / 4}
  have hKc : IsCompact K := isCompact_rSq_le (3 / 4) (by norm_num)
  have hKm : MeasurableSet K := (isClosed_le contDiff_rSq.continuous continuous_const).measurableSet
  have hKc_eq : Kᶜ = {x : Fin n → ℝ | 3 / 4 < rSq x} := by ext x; simp [K, not_le]
  let Iout : ℝ := ∫ x in Kᶜ, paneitzDensity n gBase x * Real.sqrt (gBase x).det ∂volume
  obtain ⟨CR, hCR_nn, hCR⟩ := uniform_scalarCurvature_bound hn
  let C1 : ℝ := c1 * CR ^ 2 * (volume K).toReal
  let a : ℝ := (2 * Real.sqrt rn)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith)))
  let c0 : ℝ := (2 : ℝ) ^ (n - 1) * a ^ n
  have hc0_pos : 0 < c0 := by positivity
  -- Choose integer N ≥ 1 large enough that ω = 2π N / a ≥ 1 and Iout + C1 - c2 * c0 * ω² < 0!
  let target : ℝ := max 1 (Real.sqrt ((|Iout| + |C1| + 1) / (c2 * c0)))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (target * a / (2 * Real.pi) + 1)
  have hN1 : 1 ≤ N := by
    have hpos_t : 0 ≤ target * a / (2 * Real.pi) := div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_of_lt ha_pos)) (mul_pos zero_lt_two Real.pi_pos).le
    have h1N : (1 : ℝ) < (N : ℝ) := by linarith
    have h0N : (0 : ℕ) < N := by exact_mod_cast (lt_trans zero_lt_one h1N)
    omega
  let ω : ℝ := 2 * Real.pi * (N : ℝ) / a
  have hω_gt : target < ω := by
    dsimp [ω]
    have hpi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    have h1 : target * a < 2 * Real.pi * (N : ℝ) := by
      have := mul_lt_mul_of_pos_left hN_gt hpi
      have heq : 2 * Real.pi * (target * a / (2 * Real.pi) + 1) = target * a + 2 * Real.pi := by
        field_simp [hpi.ne']
      linarith
    rwa [lt_div_iff₀ ha_pos]
  have hω1 : 1 ≤ ω := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hω_gt)
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
  refine ⟨sphereMetric hn ω, ?_⟩
  let Fω : (Fin n → ℝ) → ℝ :=
    fun x => paneitzDensity n (gNorth hn ω) x * Real.sqrt (gNorth hn ω x).det
  have hFω_cont : Continuous Fω := contDiff_curvature (gNorth_smooth hn ω) (gNorth_posDef hn ω)
  have hFω_K : IntegrableOn Fω K volume := hFω_cont.continuousOn.integrableOn_compact hKc
  have htail_eq : ∀ x ∈ Kᶜ, Fω x = paneitzDensity n gBase x * Real.sqrt (gBase x).det := by
    intro x hx; rw [hKc_eq, Set.mem_ofPred] at hx
    have hev : gNorth hn ω =ᶠ[𝓝 x] gBase := by
      filter_upwards [(isOpen_lt continuous_const contDiff_rSq.continuous).mem_nhds
        (show (1 / 2 : ℝ) < rSq x by linarith)] with w hw
      exact gNorth_eq_base hn ω (le_of_lt hw)
    dsimp only [Fω]; rw [(curvature_congr hev).2.2.2, hev.self_of_nhds]
  have hFω_Kc : IntegrableOn Fω Kᶜ volume :=
    (hKc_eq ▸ integrableOn_tail).congr_fun (fun x hx => (htail_eq x hx).symm) hKm.compl
  change ∫ x : Fin n → ℝ, Fω x ∂volume < 0
  have hFω_all : Integrable Fω volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self K]
    exact hFω_K.union hFω_Kc
  rw [← integral_add_compl hKm hFω_all,
    setIntegral_congr_fun hKm.compl htail_eq]
  -- On K, √(det g_ω) = 1, c1 R_g² ≤ c1 CR², and ∫_K |Ric_g|² ≥ ∫_Q ω² sin²(ω x₂) = c0 ω²!
  have hdet_K : ∀ x ∈ K, Real.sqrt (gNorth hn ω x).det = 1 := fun x hx => by
    rw [gNorth_eq_unimod hn ω (le_trans hx (by norm_num)), unimodDiag_det hn, Real.sqrt_one]
  have hK_eq : ∫ x in K, Fω x ∂volume =
      ∫ x in K, (c1 * scalarCurvature (gNorth hn ω) x ^ 2 -
        c2 * ricciNormSq (gNorth hn ω) x) ∂volume :=
    setIntegral_congr_fun hKm fun x hx => by
      dsimp only [Fω, paneitzDensity, c1, c2, rn]; rw [hdet_K x hx, mul_one]
  have hsc_int : IntegrableOn (fun x => c1 * scalarCurvature (gNorth hn ω) x ^ 2) K volume := by
    have hsc_c : ContinuousOn (fun x => c1 * scalarCurvature (gNorth hn ω) x ^ 2) K := by
      have hsc_u : Continuous (scalarCurvature (unimodDiag (shearPot hn ω))) := by
        have hf := contDiff_shearPot hn ω
        have hp : ∀ k, Continuous (partialDeriv k (shearPot hn ω)) :=
          fun k => (contDiff_pderiv k hf).continuous
        have hp2 : ∀ k, Continuous (partialDeriv k (partialDeriv k (shearPot hn ω))) :=
          fun k => (contDiff_pderiv k (contDiff_pderiv k hf)).continuous
        have h0 : Continuous (fun x =>
            2 * Real.exp (-2 * shearPot hn ω x) *
              (partialDeriv ⟨0, by omega⟩ (partialDeriv ⟨0, by omega⟩ (shearPot hn ω)) x -
                2 * partialDeriv ⟨0, by omega⟩ (shearPot hn ω) x ^ 2) -
            2 * Real.exp (2 * shearPot hn ω x) *
              (partialDeriv ⟨1, by omega⟩ (partialDeriv ⟨1, by omega⟩ (shearPot hn ω)) x +
                2 * partialDeriv ⟨1, by omega⟩ (shearPot hn ω) x ^ 2) -
            2 * ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
              partialDeriv k (shearPot hn ω) x ^ 2) :=
          (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hf.continuous))).mul
            ((hp2 _).sub (continuous_const.mul ((hp _).pow 2)))).sub
            ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hf.continuous))).mul
              ((hp2 _).add (continuous_const.mul ((hp _).pow 2))))).sub
            (continuous_const.mul (continuous_finsetSum _ fun k _ => (hp k).pow 2))
        have hfeq := funext (scalarCurvature_unimodDiag hn hf)
        rw [hfeq]; exact h0
      refine ((continuous_const : Continuous fun _ : Fin n → ℝ => c1).mul (hsc_u.pow 2)).continuousOn.congr fun x hx => ?_
      have hev : gNorth hn ω =ᶠ[𝓝 x] unimodDiag (shearPot hn ω) := by
        filter_upwards [(isOpen_lt contDiff_rSq.continuous continuous_const).mem_nhds
          (show rSq x < 1 by change rSq x ≤ 3 / 4 at hx; linarith)] with w hw
        exact gNorth_eq_unimod hn ω (le_of_lt hw)
      simp [(curvature_congr hev).2.1]
    exact hsc_c.integrableOn_compact hKc
  have hric_int : IntegrableOn (fun x => ricciNormSq (gNorth hn ω) x) K volume := by
    have hsub : IntegrableOn (fun x => c2 * ricciNormSq (gNorth hn ω) x) K volume := by
      have h1 : IntegrableOn (fun x => c1 * scalarCurvature (gNorth hn ω) x ^ 2 -
          (c1 * scalarCurvature (gNorth hn ω) x ^ 2 - c2 * ricciNormSq (gNorth hn ω) x)) K volume :=
        hsc_int.sub (hFω_K.congr_fun (fun x hx => by
          dsimp only [Fω, paneitzDensity, c1, c2, rn]; rw [hdet_K x hx, mul_one]) hKm)
      exact h1.congr_fun (fun _ _ => by ring) hKm
    exact IntegrableOn.congr_fun (hsub.const_mul c2⁻¹)
      (fun _ _ => by rw [← mul_assoc, inv_mul_cancel₀ hc2_pos.ne', one_mul]) hKm
  rw [hK_eq, integral_sub hsc_int (hric_int.const_mul c2), integral_const_mul c2]
  -- Upper bound on ∫_K c1 R_g² ≤ C1
  have hR_bound : ∫ x in K, c1 * scalarCurvature (gNorth hn ω) x ^ 2 ∂volume ≤ C1 := by
    have hfinK : volume K < ⊤ := hKc.measure_lt_top
    have hconstK : IntegrableOn (fun _ : Fin n → ℝ => c1 * CR ^ 2) K volume :=
      integrableOn_const hfinK.ne
    calc ∫ x in K, c1 * scalarCurvature (gNorth hn ω) x ^ 2 ∂volume
        ≤ ∫ _x in K, c1 * CR ^ 2 ∂volume :=
          setIntegral_mono_on hsc_int hconstK hKm fun x hx =>
            mul_le_mul_of_nonneg_left
              (by simpa only [sq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (hCR ω hω1 x hx) 2) hc1_pos.le
      _ = C1 := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  -- Lower bound on ∫_K |Ric_g|² ≥ c0 * ω²
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n => Set.Ioo (-a) a
  have hQ_sub_K : Q ⊆ K := fun x hx => by
    change ∑ m : Fin n, x m ^ 2 ≤ 3 / 4
    have hlt : ∀ m : Fin n, x m ^ 2 ≤ (4 * rn)⁻¹ := fun m => by
      have habs : |x m| ≤ a := abs_le.mpr ⟨(hx m (Set.mem_univ m)).1.le, (hx m (Set.mem_univ m)).2.le⟩
      have hsq : x m ^ 2 ≤ a ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have ha2 : a ^ 2 = (4 * rn)⁻¹ := by
        dsimp [a]; rw [inv_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ rn)]; norm_num
      rwa [ha2] at hsq
    calc ∑ m : Fin n, x m ^ 2 ≤ ∑ _m : Fin n, (4 * rn)⁻¹ := Finset.sum_le_sum fun m _ => hlt m
      _ = 1 / 4 := by simp [rn]; field_simp [(show (0 : ℝ) < rn by linarith).ne']
      _ ≤ 3 / 4 := by norm_num
  have hQm : MeasurableSet Q := (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).measurableSet
  have hric_nn : ∀ x ∈ K, 0 ≤ ricciNormSq (gNorth hn ω) x := fun x hx => by
    have hev : gNorth hn ω =ᶠ[𝓝 x] unimodDiag (shearPot hn ω) := by
      filter_upwards [(isOpen_lt contDiff_rSq.continuous continuous_const).mem_nhds
        (show rSq x < 1 by change rSq x ≤ 3 / 4 at hx; linarith)] with w hw
      exact gNorth_eq_unimod hn ω (le_of_lt hw)
    rw [(curvature_congr hev).2.2.1]
    exact (ricciNormSq_unimodDiag_bounds hn (shearPot hn ω) x).1
  have hsin_int : IntegrableOn (fun x : Fin n → ℝ =>
      ω ^ 2 * Real.sin (ω * x ⟨2, by omega⟩) ^ 2) Q volume :=
    ((continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul (continuous_apply _))).pow 2)).continuousOn.integrableOn_compact
      hKc).mono_set hQ_sub_K
  have hRic_bound : c0 * ω ^ 2 ≤ ∫ x in K, ricciNormSq (gNorth hn ω) x ∂volume := by
    calc c0 * ω ^ 2
        = ω ^ 2 * ∫ x in Q, Real.sin (ω * x ⟨2, by omega⟩) ^ 2 ∂volume := by
            rw [cube_sin_sq_integral hn ha_pos N hN1]; ring
      _ = ∫ x in Q, ω ^ 2 * Real.sin (ω * x ⟨2, by omega⟩) ^ 2 ∂volume :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ x in Q, ricciNormSq (gNorth hn ω) x ∂volume :=
            setIntegral_mono_on hsin_int (hric_int.mono_set hQ_sub_K) hQm
              fun x hx => ricciNormSq_lower_bound_on_cube hn rfl hω_pos hx
      _ ≤ ∫ x in K, ricciNormSq (gNorth hn ω) x ∂volume :=
            setIntegral_mono_set hric_int
              ((ae_restrict_iff' hKm).mpr (Filter.Eventually.of_forall hric_nn))
              hQ_sub_K.eventuallyLE
  have hω2_gt : (|Iout| + |C1| + 1) / (c2 * c0) < ω ^ 2 := by
    have h1 : Real.sqrt ((|Iout| + |C1| + 1) / (c2 * c0)) < ω :=
      lt_of_le_of_lt (le_max_right _ _) hω_gt
    have hnn : 0 ≤ (|Iout| + |C1| + 1) / (c2 * c0) := by positivity
    calc (|Iout| + |C1| + 1) / (c2 * c0)
        = (Real.sqrt ((|Iout| + |C1| + 1) / (c2 * c0))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < ω ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
  have hprod_gt : |Iout| + |C1| + 1 < c2 * (c0 * ω ^ 2) := by
    have := (div_lt_iff₀ (mul_pos hc2_pos hc0_pos)).mp hω2_gt; linarith
  have hI_le : Iout ≤ |Iout| := le_abs_self Iout
  have hC_le : C1 ≤ |C1| := le_abs_self C1
  have hc2_mul : c2 * (c0 * ω ^ 2) ≤ c2 * ∫ x in K, ricciNormSq (gNorth hn ω) x ∂volume :=
    mul_le_mul_of_nonneg_left hRic_bound hc2_pos.le
  have hsum_le : (∫ x in K, c1 * scalarCurvature (gNorth hn ω) x ^ 2 ∂volume) -
      c2 * (∫ x in K, ricciNormSq (gNorth hn ω) x ∂volume) + Iout ≤ C1 - c2 * (c0 * ω ^ 2) + Iout := by
    linarith [hR_bound, hc2_mul]
  change (∫ x in K, c1 * scalarCurvature (gNorth hn ω) x ^ 2 ∂volume) -
      c2 * (∫ x in K, ricciNormSq (gNorth hn ω) x ∂volume) + Iout < 0
  linarith [hsum_le, hI_le, hC_le, hprod_gt]

end Mo68243Proof

theorem OMA.solution : type_of% @OMA.S_mo_68243.main :=
  Mo68243Proof.main_proof
