import OMAStatements.S_arxiv_1902_03772

/-!
# Proof of arXiv:1902.03772 (Discrete residual minimization in mixed form)

Via the Riesz linear isometry `R = InnerProductSpace.toDual ℝ W : W ≃ₗᵢ[ℝ] StrongDual ℝ W`,
the mixed system `mixed B load u φ` is equivalent to `φ = R.symm (load - B u)` together with
`R.symm (load - B u) ∈ (LinearMap.range (R.symm ∘ B))ᗮ`. Since `W` is finite-dimensional,
this subspace has a unique orthogonal projection of `R.symm load`; injectivity of `B` yields
uniqueness of `u`, and the Pythagorean identity equates orthogonality to residual minimization.
-/

namespace Arxiv190203772Proof

open OMA.S_arxiv_1902_03772

private lemma inner_eq_zero_iff_norm_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (K : Submodule ℝ W) (g y : W) (hy : y ∈ K) :
    (∀ z ∈ K, inner ℝ z (g - y) = 0) ↔ ∀ w ∈ K, ‖g - y‖ ≤ ‖g - w‖ := by
  constructor
  · intro horth w hw
    have hdiff : y - w ∈ K := K.sub_mem hy hw
    have hperp : inner ℝ (y - w) (g - y) = 0 := horth (y - w) hdiff
    have hsplit : g - w = (g - y) + (y - w) := by abel
    have hsq : ‖g - w‖ ^ 2 = ‖g - y‖ ^ 2 + ‖y - w‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, real_inner_comm (y - w) (g - y), hperp]
      ring
    have hle : ‖g - y‖ ^ 2 ≤ ‖g - w‖ ^ 2 := by nlinarith [sq_nonneg ‖y - w‖]
    nlinarith [norm_nonneg (g - y), norm_nonneg (g - w)]
  · intro hmin z hz
    by_contra hne
    set c : ℝ := inner ℝ z (g - y)
    have hz_ne : z ≠ 0 := by
      intro h0
      subst h0
      simp [c] at hne
    have hznorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    set t : ℝ := c / ‖z‖ ^ 2
    have hw : y + t • z ∈ K := K.add_mem hy (K.smul_mem t hz)
    have hle := hmin (y + t • z) hw
    have hsq_le : ‖g - y‖ ^ 2 ≤ ‖g - (y + t • z)‖ ^ 2 := by
      nlinarith [norm_nonneg (g - y), norm_nonneg (g - (y + t • z))]
    have hsub : g - (y + t • z) = (g - y) - t • z := by abel
    have hexp : ‖g - (y + t • z)‖ ^ 2 = ‖g - y‖ ^ 2 - c ^ 2 / ‖z‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm z (g - y)]
      dsimp only [t, c]
      field_simp [hznorm.ne']
      ring
    have hpos : 0 < c ^ 2 / ‖z‖ ^ 2 := div_pos (sq_pos_of_ne_zero hne) hznorm
    linarith

end Arxiv190203772Proof

open OMA.S_arxiv_1902_03772 Arxiv190203772Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_03772.main := by
  intro V W _ _ _ _ _ _ B load hB
  let R := InnerProductSpace.toDual ℝ W
  let T : V →ₗ[ℝ] W := R.symm.toLinearEquiv.toLinearMap.comp B
  let g : W := R.symm load
  let K : Submodule ℝ W := LinearMap.range T
  have hT_inj : Function.Injective T := R.symm.injective.comp hB
  have hB_eq : ∀ (v : V) (w : W), B v w = inner ℝ (T v) w := fun v w => by
    have h1 : R (T v) = B v := R.apply_symm_apply (B v)
    rw [← h1]
    rfl
  have hload_eq : ∀ w : W, load w = inner ℝ g w := fun w => by
    have h1 : R g = load := R.apply_symm_apply load
    rw [← h1]
    rfl
  have hnorm_eq : ∀ v : V, ‖load - B v‖ = ‖g - T v‖ := fun v => by
    have h1 : R (g - T v) = load - B v := by
      rw [map_sub]
      exact congrArg₂ (· - ·) (R.apply_symm_apply load) (R.apply_symm_apply (B v))
    rw [← h1, R.norm_map]
  have hmixed_char : ∀ (u : V) (φ : W),
      mixed B load u φ ↔ (∀ z ∈ K, inner ℝ z (g - T u) = 0) ∧ φ = R.symm (load - B u) := by
    intro u φ
    have hphi_iff : (∀ w : W, inner ℝ φ w + B u w = load w) ↔ φ = R.symm (load - B u) := by
      constructor
      · intro h
        apply R.injective
        rw [R.apply_symm_apply]
        ext w
        have hw := h w
        change inner ℝ φ w = load w - B u w
        linarith
      · intro h w
        subst h
        have h1 : R (R.symm (load - B u)) w = (load - B u) w := by
          rw [R.apply_symm_apply]
        change R (R.symm (load - B u)) w + B u w = load w
        rw [h1]
        change (load w - B u w) + B u w = load w
        ring
    have hphi_val : R.symm (load - B u) = g - T u := by
      rw [map_sub]; rfl
    constructor
    · rintro ⟨h1, h2⟩
      have hphi := hphi_iff.mp h1
      refine ⟨?_, hphi⟩
      rintro z ⟨v, rfl⟩
      have hv := h2 v
      rw [hB_eq, hphi, hphi_val] at hv
      exact hv
    · rintro ⟨horth, hphi⟩
      refine ⟨hphi_iff.mpr hphi, fun v => ?_⟩
      rw [hB_eq, hphi, hphi_val]
      exact horth (T v) ⟨v, rfl⟩
  have hiff : ∀ (u : V) (φ : W),
      mixed B load u φ ↔
        (∀ v : V, ‖load - B u‖ ≤ ‖load - B v‖) ∧ φ = R.symm (load - B u) := by
    intro u φ
    rw [hmixed_char, inner_eq_zero_iff_norm_le K g (T u) ⟨u, rfl⟩]
    constructor
    · rintro ⟨hmin, hphi⟩
      refine ⟨fun v => ?_, hphi⟩
      rw [hnorm_eq, hnorm_eq]
      exact hmin (T v) ⟨v, rfl⟩
    · rintro ⟨hmin, hphi⟩
      refine ⟨?_, hphi⟩
      rintro _ ⟨v, rfl⟩
      rw [← hnorm_eq, ← hnorm_eq]
      exact hmin v
  refine ⟨?_, hiff⟩
  -- Existence and uniqueness via orthogonal decomposition `K ⊔ Kᗮ = ⊤`.
  have hsup : K ⊔ Kᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hg_mem : g ∈ K ⊔ Kᗮ := by rw [hsup]; trivial
  obtain ⟨y₀, hy₀, r₀, hr₀, hadd⟩ := Submodule.mem_sup.mp hg_mem
  obtain ⟨u₀, hu₀⟩ := hy₀
  have hres0 : g - T u₀ = r₀ := by
    rw [hu₀, ← hadd]; abel
  let φ₀ : W := R.symm (load - B u₀)
  refine ⟨(u₀, φ₀), ?_, ?_⟩
  · dsimp only
    rw [hmixed_char]
    refine ⟨?_, rfl⟩
    intro z hz
    rw [hres0]
    exact hr₀ z hz
  · rintro ⟨u, φ⟩ hmix
    dsimp only at hmix
    rw [hmixed_char] at hmix
    rcases hmix with ⟨horth, hphi⟩
    have hdiff_K : T u - T u₀ ∈ K := K.sub_mem ⟨u, rfl⟩ ⟨u₀, rfl⟩
    have h0 : inner ℝ (T u - T u₀) (g - T u₀) = 0 := by
      rw [hres0]
      exact hr₀ (T u - T u₀) hdiff_K
    have h1 : inner ℝ (T u - T u₀) (g - T u) = 0 := horth (T u - T u₀) hdiff_K
    have hself : inner ℝ (T u - T u₀) (T u - T u₀) = 0 := by
      have hsub : T u - T u₀ = (g - T u₀) - (g - T u) := by abel
      rw [hsub, inner_sub_right, ← hsub, h0, h1, sub_self]
    have hTu : T u = T u₀ := sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    have hu : u = u₀ := hT_inj hTu
    subst hu
    exact Prod.ext rfl hphi
