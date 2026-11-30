import OMAStatements.S_mo_350207
import Mathlib

namespace OMA.P350207

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma symm_inner {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (x y : H) :
    inner ℂ (S x) y = inner ℂ x (S y) := by
  have h := ContinuousLinearMap.adjoint_inner_left S y x
  rwa [hS.adjoint_eq] at h

lemma pow_nonneg' {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hp : ∀ z, 0 ≤ (inner ℂ (S z) z).re) (k : ℕ) (z : H) :
    0 ≤ (inner ℂ ((S ^ k) z) z).re := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h : inner ℂ ((S ^ (2 * j)) z) z = inner ℂ ((S ^ j) z) ((S ^ j) z) := by
      rw [two_mul, pow_add]
      exact symm_inner (hS.pow j) _ _
    rw [h]
    exact inner_self_nonneg (𝕜 := ℂ)
  · have h : inner ℂ ((S ^ (2 * j + 1)) z) z = inner ℂ (S ((S ^ j) z)) ((S ^ j) z) := by
      rw [two_mul, add_assoc, pow_add, pow_succ']
      exact symm_inner (hS.pow j) _ _
    rw [h]
    exact hp _

lemma stepB {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hp : ∀ z, 0 ≤ (inner ℂ (S z) z).re) (x : H) (k : ℕ) :
    (inner ℂ ((S ^ (k + 1)) x) x).re - (inner ℂ ((S ^ (k + 2)) x) x).re ≤
      (inner ℂ ((S ^ k) x) x).re - (inner ℂ ((S ^ (k + 1)) x) x).re := by
  have h := pow_nonneg' hS hp k (x - S x)
  have e1 : inner ℂ ((S ^ k) x) (S x) = inner ℂ ((S ^ (k + 1)) x) x := by
    rw [← symm_inner hS, pow_succ']
    rfl
  have e2 : (S ^ k) (S x) = (S ^ (k + 1)) x := by
    rw [pow_succ]
    rfl
  have e3 : inner ℂ ((S ^ (k + 1)) x) (S x) = inner ℂ ((S ^ (k + 2)) x) x := by
    rw [← symm_inner hS, pow_succ' S (k + 1)]
    rfl
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, e2, e1, e3] at h
  simp only [Complex.sub_re] at h
  linarith

lemma sumB {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hp : ∀ z, 0 ≤ (inner ℂ (S z) z).re) (x : H) (n : ℕ) :
    ((n : ℝ) + 1) * ((inner ℂ ((S ^ n) x) x).re - (inner ℂ ((S ^ (n + 1)) x) x).re) ≤
      (inner ℂ ((S ^ 0) x) x).re - (inner ℂ ((S ^ (n + 1)) x) x).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := stepB hS hp x n
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

lemma decay {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (i : H →L[ℂ] K) (M : ℝ) (hM : ‖i‖ ^ 2 ≤ M) (hM0 : 0 < M) (S : H →L[ℂ] H)
    (hSdef : S = 1 - ((M⁻¹ : ℝ) : ℂ) • (adjoint i ∘L i)) (hS : IsSelfAdjoint S)
    (n : ℕ) (x : H) :
    ‖i ((S ^ n) x)‖ ^ 2 * (2 * (n : ℝ) + 1) ≤ M * ‖x‖ ^ 2 := by
  have qf : ∀ y : H, (inner ℂ (S y) y).re = ‖y‖ ^ 2 - M⁻¹ * ‖i y‖ ^ 2 := by
    intro y
    have h1 : inner ℂ ((adjoint i) (i y)) y = inner ℂ (i y) (i y) :=
      adjoint_inner_left i y (i y)
    have h2 : (inner ℂ (i y) (i y)).re = ‖i y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (i y)
    have h3 : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [hSdef]
    simp only [sub_apply, one_apply_eq_self, smul_apply, coe_comp, Function.comp_apply,
      inner_sub_left, inner_smul_left, Complex.conj_ofReal, h1, Complex.sub_re,
      Complex.re_ofReal_mul, h2, h3]
  have hp : ∀ z, 0 ≤ (inner ℂ (S z) z).re := by
    intro z
    rw [qf]
    have h1 : ‖i z‖ ≤ ‖i‖ * ‖z‖ := i.le_opNorm z
    have h2 : ‖i z‖ ^ 2 ≤ M * ‖z‖ ^ 2 := by
      calc ‖i z‖ ^ 2 ≤ (‖i‖ * ‖z‖) ^ 2 := by gcongr
        _ = ‖i‖ ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ M * ‖z‖ ^ 2 := by gcongr
    have h3 : M⁻¹ * ‖i z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [inv_mul_le_iff₀ hM0]
      exact h2
    linarith
  have hb := sumB hS hp x (2 * n)
  have hpos := pow_nonneg' hS hp (2 * n + 1) x
  have h0 : (inner ℂ ((S ^ 0) x) x).re = ‖x‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
  have e1 : (inner ℂ ((S ^ (2 * n)) x) x).re = ‖(S ^ n) x‖ ^ 2 := by
    have h : inner ℂ ((S ^ (2 * n)) x) x = inner ℂ ((S ^ n) x) ((S ^ n) x) := by
      rw [two_mul, pow_add]
      exact symm_inner (hS.pow n) _ _
    rw [h]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have e2 : (inner ℂ ((S ^ (2 * n + 1)) x) x).re =
      (inner ℂ (S ((S ^ n) x)) ((S ^ n) x)).re := by
    have h : inner ℂ ((S ^ (2 * n + 1)) x) x = inner ℂ (S ((S ^ n) x)) ((S ^ n) x) := by
      rw [two_mul, add_assoc, pow_add, pow_succ']
      exact symm_inner (hS.pow n) _ _
    rw [h]
  have q := qf ((S ^ n) x)
  rw [e1, e2, h0, q] at hb
  rw [e2, q] at hpos
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hb
  have h5 : (2 * (n : ℝ) + 1) * (M⁻¹ * ‖i ((S ^ n) x)‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    linarith
  calc ‖i ((S ^ n) x)‖ ^ 2 * (2 * (n : ℝ) + 1)
      = M * ((2 * (n : ℝ) + 1) * (M⁻¹ * ‖i ((S ^ n) x)‖ ^ 2)) := by
        field_simp
    _ ≤ M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h5 hM0.le

lemma final {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V I : Submodule ℂ (H →L[ℂ] K)) (hI : I ≤ V)
    (hR : ∀ i ∈ I, ∀ x ∈ V, ∀ y ∈ V,
      i.comp ((ContinuousLinearMap.adjoint x).comp y) ∈ I)
    (hL : ∀ x ∈ V, ∀ y ∈ V, ∀ i ∈ I,
      x.comp ((ContinuousLinearMap.adjoint y).comp i) ∈ I)
    (D : NonUnitalStarSubalgebra ℂ (K →L[ℂ] K))
    (hD : IsClosed (D : Set (K →L[ℂ] K)))
    (hII : ∀ a ∈ I, ∀ b ∈ I, a.comp (ContinuousLinearMap.adjoint b) ∈ D)
    (v : H →L[ℂ] K) (hv : v ∈ V) (i : H →L[ℂ] K) (hi : i ∈ I) :
    v.comp (ContinuousLinearMap.adjoint i) ∈ D := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖i‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hM : ‖i‖ ^ 2 ≤ M := by rw [hMdef]; linarith
  obtain ⟨S, hSdef⟩ : ∃ S : H →L[ℂ] H, S = 1 - ((M⁻¹ : ℝ) : ℂ) • (adjoint i ∘L i) := ⟨_, rfl⟩
  have hTsa : IsSelfAdjoint (adjoint i ∘L i) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
  have hSsa : IsSelfAdjoint S := by
    rw [hSdef]
    exact (IsSelfAdjoint.one _).sub
      (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) hTsa)
  have hwS : ∀ w ∈ I, w ∘L S ∈ I := by
    intro w hw
    have h : w ∘L S = w - ((M⁻¹ : ℝ) : ℂ) • (w.comp ((adjoint i).comp i)) := by
      rw [hSdef]
      ext y
      simp
    rw [h]
    exact I.sub_mem hw (I.smul_mem _ (hR w hw i (hI hi) i (hI hi)))
  have hv1 : v ∘L (1 - S) ∈ I := by
    have h : v ∘L (1 - S) = ((M⁻¹ : ℝ) : ℂ) • (v.comp ((adjoint i).comp i)) := by
      rw [hSdef]
      ext y
      simp
    rw [h]
    exact I.smul_mem _ (hL v hv i (hI hi) i hi)
  have hmem : ∀ n : ℕ, v ∘L (1 - S ^ n) ∈ I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : v ∘L (1 - S ^ (n + 1)) = (v ∘L (1 - S ^ n)) ∘L S + v ∘L (1 - S) := by
        ext y
        simp [pow_succ]
      rw [h]
      exact I.add_mem (hwS _ ih) hv1
  have hDn : ∀ n : ℕ, (v ∘L (1 - S ^ n)) ∘L adjoint i ∈ D := fun n => hII _ (hmem n) i hi
  have hnorm : ∀ n : ℕ, ‖v ∘L adjoint i - (v ∘L (1 - S ^ n)) ∘L adjoint i‖ ≤
      ‖v‖ * Real.sqrt (M / (2 * (n : ℝ) + 1)) := by
    intro n
    have e : v ∘L adjoint i - (v ∘L (1 - S ^ n)) ∘L adjoint i =
        v ∘L (adjoint (i ∘L S ^ n)) := by
      rw [adjoint_comp, (hSsa.pow n).adjoint_eq]
      ext y
      simp
    rw [e]
    refine (opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map]
    apply opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have hd := decay i M hM hM0 S hSdef hSsa n x
    have hn : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have h1 : ‖i ((S ^ n) x)‖ ^ 2 ≤ M / (2 * (n : ℝ) + 1) * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      exact hd
    have h2 : ‖i ((S ^ n) x)‖ ≤ Real.sqrt (M / (2 * (n : ℝ) + 1) * ‖x‖ ^ 2) :=
      Real.le_sqrt_of_sq_le h1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2
  have hgoal : v.comp (adjoint i) ∈ closure (D : Set (K →L[ℂ] K)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (‖v‖ + 1) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (M / δ ^ 2)
    refine ⟨_, hDn n, ?_⟩
    rw [dist_eq_norm]
    have hn0 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have h1 : M / (2 * (n : ℝ) + 1) < δ ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hn
      rw [div_lt_iff₀ hn0]
      nlinarith [sq_nonneg δ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : Real.sqrt (M / (2 * (n : ℝ) + 1)) < δ := by
      rw [Real.sqrt_lt' hδ]
      exact h1
    calc ‖v ∘L adjoint i - (v ∘L (1 - S ^ n)) ∘L adjoint i‖
        ≤ ‖v‖ * Real.sqrt (M / (2 * (n : ℝ) + 1)) := hnorm n
      _ ≤ ‖v‖ * δ := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      _ < (‖v‖ + 1) * δ := by nlinarith
      _ = ε := by rw [hδdef]; field_simp
  rw [hD.closure_eq] at hgoal
  exact hgoal

end OMA.P350207

theorem OMA.solution : type_of% @OMA.S_mo_350207.main := by
  intro H K _ _ _ _ _ _ V I hV hT hI hR hL D hD hII v hv i hi
  exact OMA.P350207.final V I hI hR hL D hD hII v hv i hi
