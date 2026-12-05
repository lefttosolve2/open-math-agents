import OMAStatements.S_mo_295822

/-!
# Proof of the cyclic-cubic conjugate bilinear equation (`mo-295822`)

Given any Galois cubic extension `K / ℚ`, pick `σ ≠ 1` in `Gal(K / ℚ)` (so `σ^3 = 1`) and
`u ∈ K` with `σ u ≠ u` (hence `u ∉ ℚ`). The `ℚ`-linear map `L v = σ u * v + σ v * u`
combined with `T v = σ (L v) - L v` lands in the kernel of `S w = w + σ w + σ^2 w`
(strictly smaller than `K` since `S 1 = 3 ≠ 0`). By rank-nullity, there exists `v ≠ 0`
with `σ (L v) = L v`, so `L v = q ∈ ℚ`. Since `σ (v / u) = -(v / u)` is impossible in odd
order `3`, we have `q ≠ 0`. Rescaling `y = (u / (2 * q), 1, v)` and `x = σ ∘ y` yields a
non-rational-proportional solution to `2 x₂ y₀ - x₁ y₁ + 2 x₀ y₂ = 0`.
-/

namespace OMA.P_mo_295822

open OMA.S_mo_295822

private lemma fixed_by_top_eq_rat {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1)
    (hcard : Fintype.card (K ≃ₐ[ℚ] K) = 3) (w : K) (hw : σ w = w) :
    ∃ q : ℚ, w = algebraMap ℚ K q := by
  have hord_dvd : orderOf σ ∣ 3 := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hord_ne1 : orderOf σ ≠ 1 := by
    intro h1
    exact hσ (orderOf_eq_one_iff.mp h1)
  have hord : orderOf σ = 3 := (Nat.dvd_prime Nat.prime_three).mp hord_dvd |>.resolve_left hord_ne1
  have hsub_top : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, hcard]
  have hfixed : ∀ τ : K ≃ₐ[ℚ] K, τ w = w := by
    intro τ
    have hτ : τ ∈ Subgroup.zpowers σ := hsub_top ▸ Subgroup.mem_top τ
    rcases Subgroup.mem_zpowers_iff.mp hτ with ⟨k, rfl⟩
    have hzpow : ∀ m : ℤ, (σ ^ m) w = w := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, hw, ih]
      | pred n ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have hinv : σ⁻¹ w = w := (σ.symm_apply_eq).mpr hw.symm
        simpa [hinv] using ih
    exact hzpow k
  have hw_bot : w ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hfixed τ
  rw [IsGalois.fixedField_top] at hw_bot
  rcases IntermediateField.mem_bot.mp hw_bot with ⟨q, rfl⟩
  exact ⟨q, rfl⟩

private lemma not_prop_of_coords {K : Type*} [Field K] [Algebra ℚ K]
    (z : Fin 3 → K) (w : K) (q : ℚ) (hq : q ≠ 0)
    (hz1 : z 1 = 1) (hz0 : z 0 = w / (2 * algebraMap ℚ K q))
    (hw : ∀ t : ℚ, w ≠ algebraMap ℚ K t) :
    ¬ ProportionalToRational z := by
  rintro ⟨c, r, hr⟩
  have h1 := hr 1
  rw [hz1] at h1
  have hc_eq : c = algebraMap ℚ K (r 1)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left h1.symm
  have h0 := hr 0
  rw [hz0, hc_eq, ← map_mul] at h0
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hqK : algebraMap ℚ K q ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hq
  have h0' : w = algebraMap ℚ K ((r 1)⁻¹ * r 0) * (2 * algebraMap ℚ K q) :=
    (div_eq_iff (mul_ne_zero h2K hqK)).mp h0
  exact hw (((r 1)⁻¹ * r 0) * (2 * q)) (by rw [h0']; simp only [map_mul, map_ofNat])

private lemma solve_main :
    ∀ (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K],
      Module.finrank ℚ K = 3 →
        ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ ∃ x y : Fin 3 → K,
          (∀ i, x i = σ (y i)) ∧
          2 * x 2 * y 0 - x 1 * y 1 + 2 * x 0 * y 2 = 0 ∧
          ¬ ProportionalToRational x ∧ ¬ ProportionalToRational y := by
  intro K _ _ _ _ hdim
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 3 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdim]
  have hnt : Nontrivial (K ≃ₐ[ℚ] K) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ_ne⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hσ3 : σ ^ 3 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hσ3_apply : ∀ z : K, σ (σ (σ z)) = z := by
    intro z
    have h := AlgEquiv.ext_iff.mp hσ3 z
    simpa [pow_three, AlgEquiv.mul_apply] using h
  have hu_ex : ∃ u : K, σ u ≠ u := by
    by_contra h
    push Not at h
    exact hσ_ne (AlgEquiv.ext h)
  rcases hu_ex with ⟨u, hu_ne⟩
  have hu_nrat : ∀ q : ℚ, u ≠ algebraMap ℚ K q := by
    intro q hq
    apply hu_ne
    rw [hq, AlgEquiv.commutes]
  have hu_ne0 : u ≠ 0 := by
    intro h0
    exact hu_nrat 0 (by simpa using h0)
  let L : K →ₗ[ℚ] K :=
    { toFun := fun v => σ u * v + σ v * u
      map_add' := fun v₁ v₂ => by
        rw [map_add]
        ring
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        ring }
  let T : K →ₗ[ℚ] K :=
    { toFun := fun v => σ (L v) - L v
      map_add' := fun v₁ v₂ => by
        rw [L.map_add, map_add]
        ring
      map_smul' := fun c v => by
        rw [RingHom.id_apply, L.map_smul]
        simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes]
        ring }
  let S : K →ₗ[ℚ] K :=
    { toFun := fun w => w + σ w + σ (σ w)
      map_add' := fun w₁ w₂ => by
        simp only [map_add]
        ring
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        ring }
  have hST : LinearMap.range T ≤ LinearMap.ker S := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    dsimp [S, T]
    have h3 := hσ3_apply (L v)
    simp only [map_sub, h3]
    ring
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h3K : (3 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 3]
    exact (map_ne_zero _).mpr (by norm_num)
  have hS_ne_top : LinearMap.ker S ≠ ⊤ := by
    intro htop
    have h1 : (1 : K) ∈ LinearMap.ker S := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h1
    dsimp [S] at h1
    simp only [map_one] at h1
    have h3 : (3 : K) = 0 := by
      calc (3 : K) = 1 + 1 + 1 := by norm_num
        _ = 0 := h1
    exact h3K h3
  have hkerS_lt : Module.finrank ℚ (LinearMap.ker S) < Module.finrank ℚ K :=
    Submodule.finrank_lt hS_ne_top
  have hrngT_lt : Module.finrank ℚ (LinearMap.range T) < Module.finrank ℚ K :=
    lt_of_le_of_lt (Submodule.finrank_mono hST) hkerS_lt
  have hkerT_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hrank := LinearMap.finrank_range_add_finrank_ker T
    have hker0 : Module.finrank ℚ (LinearMap.ker T) = 0 := by
      rw [hbot, finrank_bot]
    omega
  obtain ⟨v, hv_mem, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerT_ne_bot
  rw [LinearMap.mem_ker] at hv_mem
  have hLv_fix : σ (L v) = L v := sub_eq_zero.mp hv_mem
  obtain ⟨q, hq⟩ := fixed_by_top_eq_rat σ hσ_ne hcard (L v) hLv_fix
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    rw [hq0, map_zero] at hq
    have hLv0 : σ u * v + σ v * u = 0 := hq
    let w : K := v / u
    have hw_ne0 : w ≠ 0 := div_ne_zero hv_ne0 hu_ne0
    have hσu_ne0 : σ u ≠ 0 := fun h => hu_ne0 (σ.injective (by simpa using h))
    have hneg : σ w = -w := by
      dsimp [w]
      rw [map_div₀, eq_neg_iff_add_eq_zero, div_add_div _ _ hσu_ne0 hu_ne0, div_eq_zero_iff]
      left
      linear_combination hLv0
    have hσ2w : σ (σ w) = w := by
      rw [hneg, map_neg, hneg, neg_neg]
    have hσ3w : σ (σ (σ w)) = -w := by
      rw [hσ2w, hneg]
    rw [hσ3_apply w] at hσ3w
    have hw0 : w = 0 := by
      have h2w : (2 : K) * w = 0 := by
        calc (2 : K) * w = w + w := by ring
          _ = w + (-w) := by nth_rw 2 [hσ3w]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2w).resolve_left h2K
    exact hw_ne0 hw0
  let y : Fin 3 → K := fun i =>
    match i with
    | 0 => u / (2 * algebraMap ℚ K q)
    | 1 => 1
    | 2 => v
  let x : Fin 3 → K := fun i => σ (y i)
  have hxy : ∀ i, x i = σ (y i) := fun _ => rfl
  have heq : 2 * x 2 * y 0 - x 1 * y 1 + 2 * x 0 * y 2 = 0 := by
    dsimp [x, y]
    simp only [map_one, map_div₀, map_mul, map_ofNat, AlgEquiv.commutes]
    have hqK : algebraMap ℚ K q ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hq_ne0
    have h2q : 2 * algebraMap ℚ K q ≠ 0 := mul_ne_zero h2K hqK
    have hLv' : σ u * v + σ v * u = algebraMap ℚ K q := hq
    field_simp [h2q, hqK]
    linear_combination hLv'
  have hy_nrat : ¬ ProportionalToRational y :=
    not_prop_of_coords y u q hq_ne0 rfl rfl hu_nrat
  have hσu_nrat : ∀ t : ℚ, σ u ≠ algebraMap ℚ K t := by
    intro t ht
    apply hu_nrat t
    apply σ.injective
    rw [AlgEquiv.commutes]
    exact ht
  have hx_nrat : ¬ ProportionalToRational x :=
    not_prop_of_coords x (σ u) q hq_ne0
      (by dsimp [x, y]; exact map_one σ)
      (by dsimp [x, y]; simp only [map_div₀, map_mul, map_ofNat, AlgEquiv.commutes])
      hσu_nrat
  exact ⟨σ, hσ_ne, x, y, hxy, heq, hx_nrat, hy_nrat⟩

end OMA.P_mo_295822

theorem OMA.solution : type_of% @OMA.S_mo_295822.main :=
  OMA.P_mo_295822.solve_main
