-- Upstream: statements/mo-484449.lean (declaration OMA.S_mo_484449.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_484449
import Mathlib

namespace OMA.S_mo_484449

open MeasureTheory
open scoped ENNReal ContDiff

variable {n : ℕ}

lemma sb_d2 {k : WithTop ℕ∞} (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) :
    Differentiable ℝ g ∧ Differentiable ℝ (fderiv ℝ g) ∧ Continuous (fderiv ℝ (fderiv ℝ g)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by rw [one_add_one_eq_two]; exact hk)
  refine ⟨hg.differentiable ?_, h1.differentiable one_ne_zero, h1.continuous_fderiv one_ne_zero⟩
  rintro rfl
  simp at hk

lemma sb_hess_add {k : WithTop ℕ∞} (hk : 2 ≤ k) {g h : E n → ℝ} (hg : ContDiff ℝ k g)
    (hh : ContDiff ℝ k h) : hess (g + h) = hess g + hess h := by
  obtain ⟨a1, a2, -⟩ := sb_d2 hk hg
  obtain ⟨b1, b2, -⟩ := sb_d2 hk hh
  have e : fderiv ℝ (g + h) = fderiv ℝ g + fderiv ℝ h := by
    funext x
    exact fderiv_add (a1 x) (b1 x)
  funext x
  apply PiLp.ext
  intro ij
  simp [hess, e, fderiv_add (a2 x) (b2 x)]

lemma sb_hess_smul {k : WithTop ℕ∞} (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) (c : ℝ) :
    hess (c • g) = c • hess g := by
  obtain ⟨a1, a2, -⟩ := sb_d2 hk hg
  have e : fderiv ℝ (c • g) = c • fderiv ℝ g := by
    funext x
    exact fderiv_const_smul (a1 x) c
  funext x
  apply PiLp.ext
  intro ij
  simp [hess, e, fderiv_const_smul (a2 x) c]

lemma sb_hess_cont {k : WithTop ℕ∞} (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) :
    Continuous (hess g) := by
  obtain ⟨-, -, a3⟩ := sb_d2 hk hg
  unfold hess
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij => ?_)
  exact (a3.clm_apply continuous_const).clm_apply continuous_const

/-- The square root of the energy, as an L2 norm. -/
noncomputable def sb_S (μ : Measure (E n)) (g : E n → ℝ) : ℝ≥0∞ := eLpNorm (hess g) 2 μ

lemma sb_energy (μ : Measure (E n)) (g : E n → ℝ) : energy μ g = sb_S μ g ^ 2 := by
  unfold sb_S energy
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  have hpt : ∀ x, ENNReal.ofReal (∑ ij : Fin n × Fin n, (hess g x ij) ^ 2) =
      ‖hess g x‖ₑ ^ ((2 : ℝ≥0∞).toReal) := by
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    congr 1
    rw [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.real_norm_sq_eq]
  simp_rw [hpt]
  rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma sb_S_add {k : WithTop ℕ∞} (hk : 2 ≤ k) (μ : Measure (E n)) {g h : E n → ℝ}
    (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h) : sb_S μ (g + h) ≤ sb_S μ g + sb_S μ h := by
  unfold sb_S
  rw [sb_hess_add hk hg hh]
  exact eLpNorm_add_le (sb_hess_cont hk hg).aestronglyMeasurable
    (sb_hess_cont hk hh).aestronglyMeasurable (by norm_num)

lemma sb_S_smul {k : WithTop ℕ∞} (hk : 2 ≤ k) (μ : Measure (E n)) {g : E n → ℝ}
    (hg : ContDiff ℝ k g) (c : ℝ) : sb_S μ (c • g) = ‖c‖ₑ * sb_S μ g := by
  unfold sb_S
  rw [sb_hess_smul hk hg c]
  exact eLpNorm_const_smul c (hess g) 2 μ

/-- Least L2 norm of a Hessian of an extension. -/
noncomputable def sb_R (M : Set (E n)) (μ : Measure (E n)) (k : WithTop ℕ∞) (h : M → ℝ) : ℝ≥0∞ :=
  ⨅ g : E n → ℝ, ⨅ _ : ContDiff ℝ k g, ⨅ _ : (fun x : M => g x) = h, sb_S μ g

variable {M : Set (E n)} {μ : Measure (E n)} {k : WithTop ℕ∞}

lemma sb_R_le {h : M → ℝ} {g : E n → ℝ} (hg : ContDiff ℝ k g) (hr : (fun x : M => g x) = h) :
    sb_R M μ k h ≤ sb_S μ g :=
  (iInf_le _ g).trans ((iInf_le _ hg).trans (iInf_le _ hr))

lemma sb_R_add (hk : 2 ≤ k) (h1 h2 : M → ℝ) :
    sb_R M μ k (h1 + h2) ≤ sb_R M μ k h1 + sb_R M μ k h2 := by
  simp only [sb_R, ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro a ha hra b hb hrb
  refine (sb_R_le (M := M) (g := b + a) (hb.add ha) ?_).trans (sb_S_add hk μ hb ha)
  rw [← hra, ← hrb]
  rfl

lemma sb_R_smul_le (hk : 2 ≤ k) (c : ℝ) (h : M → ℝ) :
    sb_R M μ k (c • h) ≤ ‖c‖ₑ * sb_R M μ k h := by
  rcases eq_or_ne c 0 with rfl | hc
  · let g0 : E n → ℝ := 0
    have hg0 : ContDiff ℝ k g0 := contDiff_const
    have h0 := sb_R_le (M := M) (μ := μ) (h := (0 : ℝ) • h) (g := (0 : ℝ) • g0)
      (hg0.const_smul (0 : ℝ)) (by funext x; simp [g0])
    rw [sb_S_smul hk μ hg0] at h0
    simpa using h0
  · have ha0 : ‖c‖ₑ ≠ 0 := by simpa using hc
    simp only [sb_R, ENNReal.mul_iInf_of_ne ha0 enorm_ne_top, le_iInf_iff]
    intro g hg hr
    refine (sb_R_le (M := M) (hg.const_smul c) ?_).trans (sb_S_smul hk μ hg c).le
    rw [← hr]
    rfl

lemma sb_R_zero (hk : 2 ≤ k) : sb_R M μ k 0 = 0 := by
  have := sb_R_smul_le (M := M) (μ := μ) hk (0 : ℝ) 0
  simpa using this

lemma sb_R_smul (hk : 2 ≤ k) {c : ℝ} (hc : c ≠ 0) (h : M → ℝ) :
    sb_R M μ k (c • h) = ‖c‖ₑ * sb_R M μ k h := by
  refine le_antisymm (sb_R_smul_le hk c h) ?_
  have h1 := sb_R_smul_le (M := M) (μ := μ) hk c⁻¹ (c • h)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  calc ‖c‖ₑ * sb_R M μ k h ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * sb_R M μ k (c • h)) := by gcongr
    _ = sb_R M μ k (c • h) := by
      rw [← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hc, enorm_one, one_mul]

/-- Traces with an extension of finite energy. -/
def sb_D (hk : 2 ≤ k) : Submodule ℝ (M → ℝ) where
  carrier := {h | sb_R M μ k h < ⊤}
  add_mem' := fun {a b} ha hb =>
    lt_of_le_of_lt (sb_R_add hk a b) (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
  zero_mem' := by
    show sb_R M μ k 0 < ⊤
    rw [sb_R_zero hk]
    exact ENNReal.zero_lt_top
  smul_mem' := fun c h ha =>
    lt_of_le_of_lt (sb_R_smul_le hk c h) (ENNReal.mul_lt_top enorm_lt_top ha)

theorem sb_main :
    ∀ {n : ℕ} (M : Set (E n)) (μ : Measure (E n)) (k : WithTop ℕ∞) (_hk : 2 ≤ k)
    (f : M → ℝ),
    (⨅ g : E n → ℝ, ⨅ _ : ContDiff ℝ k g, ⨅ _ : (fun x : M => g x) = f, energy μ g) =
    ⨆ L : (M → ℝ) →ₗ[ℝ] ℝ, ⨆ _ : test M μ k L, ENNReal.ofReal ((L f) ^ 2) := by
  intro n M μ k hk f
  apply le_antisymm
  swap
  · refine iSup_le fun L => iSup_le fun hL => le_iInf fun g => le_iInf fun hg => le_iInf fun hr => ?_
    subst hr
    exact hL g hg
  have hlhs : (⨅ g : E n → ℝ, ⨅ _ : ContDiff ℝ k g, ⨅ _ : (fun x : M => g x) = f, energy μ g) =
      sb_R M μ k f ^ 2 := by
    have e2 : ∀ x : ℝ≥0∞, x ^ 2 = ENNReal.orderIsoRpow 2 two_pos x := by
      intro x
      rw [← ENNReal.rpow_two]
      rfl
    simp only [sb_R, sb_energy, e2, OrderIso.map_iInf]
  rw [hlhs]
  let D : Submodule ℝ (M → ℝ) := sb_D (μ := μ) hk
  have memD : ∀ g : E n → ℝ, ContDiff ℝ k g → energy μ g ≠ ⊤ → (fun x : M => g x) ∈ D := by
    intro g hg hE
    show sb_R M μ k _ < ⊤
    refine lt_of_le_of_lt (sb_R_le hg rfl) ?_
    rw [sb_energy] at hE
    exact lt_top_iff_ne_top.2 fun h => hE (by rw [h]; rfl)
  by_cases hf : sb_R M μ k f < ⊤
  · let N : D → ℝ := fun x => (sb_R M μ k x).toReal
    have hN0 : N 0 = 0 := by simp [N, sb_R_zero hk]
    have hNs : ∀ c : ℝ, c ≠ 0 → ∀ x : D, N (c • x) = |c| * N x := by
      intro c hc x
      simp only [N, Submodule.coe_smul, sb_R_smul hk hc, ENNReal.toReal_mul, toReal_enorm,
        Real.norm_eq_abs]
    have hNadd : ∀ x y : D, N (x + y) ≤ N x + N y := by
      intro x y
      simp only [N, Submodule.coe_add]
      rw [← ENNReal.toReal_add x.2.ne y.2.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨x.2, y.2⟩).ne (sb_R_add hk _ _)
    have hNnn : ∀ x : D, 0 ≤ N x := fun x => ENNReal.toReal_nonneg
    let x0 : D := ⟨f, hf⟩
    have H : ∀ c : ℝ, c • x0 = 0 → (RingHom.id ℝ) c • N x0 = 0 := by
      intro c hc
      rcases eq_or_ne c 0 with rfl | h
      · simp
      · rw [smul_eq_zero] at hc
        rcases hc with hc | hc
        · exact absurd hc h
        · simp [hc, hN0]
    obtain ⟨φ, hφ1, hφ2⟩ := exists_extension_of_le_sublinear
      (LinearPMap.mkSpanSingleton' x0 (N x0) H) N
      (fun c hc x => by rw [hNs c hc.ne' x, abs_of_pos hc]) hNadd (by
        rintro ⟨z, hz⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [LinearPMap.mkSpanSingleton'_apply]
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases lt_trichotomy c 0 with h | rfl | h
        · nlinarith [hNnn x0, hNnn (c • x0)]
        · simp [hN0]
        · rw [hNs c h.ne', abs_of_pos h])
    have hφx0 : φ x0 = N x0 := by
      have := hφ1 ⟨x0, Submodule.mem_span_singleton_self x0⟩
      rw [this]
      exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
    have hφabs : ∀ x : D, φ x ≤ N x ∧ -φ x ≤ N x := by
      intro x
      refine ⟨hφ2 x, ?_⟩
      have h1 := hφ2 (-x)
      rw [map_neg] at h1
      have h2 : N (-x) = N x := by
        rw [← neg_one_smul ℝ x, hNs (-1) (by norm_num) x]
        simp
      linarith
    obtain ⟨G, hG⟩ := LinearMap.exists_extend φ
    have hGD : ∀ x : D, G x = φ x := fun x => LinearMap.congr_fun hG x
    have htest : test M μ k G := by
      intro g hg
      by_cases hE : energy μ g = ⊤
      · rw [hE]
        exact le_top
      have hm := memD g hg hE
      have hb := hφabs ⟨_, hm⟩
      have hG' : G (fun x : M => g x) = φ ⟨_, hm⟩ := hGD ⟨_, hm⟩
      have hNg : N ⟨_, hm⟩ ≤ (energy μ g).toReal ^ (1 / 2 : ℝ) := by
        have hS : sb_S μ g ≠ ⊤ := by
          intro h
          rw [sb_energy, h] at hE
          exact hE rfl
        have e1 : (energy μ g).toReal ^ (1 / 2 : ℝ) = (sb_S μ g).toReal := by
          rw [sb_energy, ENNReal.toReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
          norm_num
        rw [e1]
        exact ENNReal.toReal_mono hS (sb_R_le hg rfl)
      apply ENNReal.ofReal_le_of_le_toReal
      rw [hG']
      have hsq : ((energy μ g).toReal ^ (1 / 2 : ℝ)) ^ 2 = (energy μ g).toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
      nlinarith [hb.1, hb.2, hNnn ⟨_, hm⟩]
    have hGf : G f = N x0 := (hGD x0).trans hφx0
    calc sb_R M μ k f ^ 2 = ENNReal.ofReal ((G f) ^ 2) := by
          rw [hGf]
          show sb_R M μ k f ^ 2 = ENNReal.ofReal ((sb_R M μ k f).toReal ^ 2)
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.ne]
      _ ≤ _ := le_iSup₂_of_le G htest le_rfl
  · have hfD : f ∉ D := hf
    obtain ⟨ψ, hψ, hDψ⟩ := Submodule.exists_le_ker_of_notMem hfD
    have htop : (⨆ L : (M → ℝ) →ₗ[ℝ] ℝ, ⨆ _ : test M μ k L, ENNReal.ofReal ((L f) ^ 2)) = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      let L : (M → ℝ) →ₗ[ℝ] ℝ := (Real.sqrt r / ψ f) • ψ
      have hL : test M μ k L := by
        intro g hg
        by_cases hE : energy μ g = ⊤
        · rw [hE]
          exact le_top
        have h0 : ψ (fun x : M => g x) = 0 := hDψ (memD g hg hE)
        simp [L, h0]
      refine le_iSup₂_of_le L hL ?_
      have : L f = Real.sqrt r := by
        simp only [L, LinearMap.smul_apply, smul_eq_mul]
        field_simp
      rw [this, Real.sq_sqrt (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]
    rw [htop]
    exact le_top

end OMA.S_mo_484449

theorem OMA.solution : type_of% @OMA.S_mo_484449.main := OMA.S_mo_484449.sb_main
