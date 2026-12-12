import OMAStatements.S_mo_52628

namespace OMA.R_mo_52628_R1

open Module OMA.S_mo_52628

private def sumCoords (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, LinearMap.proj i

private abbrev Aug (n : ℕ) := LinearMap.ker (sumCoords n)

private def augment {G : Type} [Group G] {n : ℕ}
    (σ : G →* Equiv.Perm (Fin n)) : Representation ℂ G (Aug n) where
  toFun g :=
    { toFun := fun v => ⟨fun i => v.1 (σ g⁻¹ i), by
        change (∑ i, LinearMap.proj i) (fun i => v.1 (σ g⁻¹ i)) = 0
        have hv : (∑ i, v.1 i) = 0 := by
          have hz : sumCoords n v.1 = 0 := v.property
          simpa only [sumCoords, LinearMap.sum_apply, LinearMap.proj_apply] using hz
        simpa only [LinearMap.sum_apply, LinearMap.proj_apply, Equiv.sum_comp] using hv⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    change v.1 (σ ((1 : G)⁻¹) i) = v.1 i
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    change v.1 (σ ((g * h)⁻¹) i) = v.1 (σ h⁻¹ (σ g⁻¹ i))
    rw [mul_inv_rev, map_mul]
    rfl

private theorem augment_apply {G : Type} [Group G] {n : ℕ}
    (σ : G →* Equiv.Perm (Fin n)) (g : G) (v : Aug n) (i : Fin n) :
    ((augment σ g v : Aug n) : Fin n → ℂ) i = v.1 (σ g⁻¹ i) := rfl

/-- A small doubly transitive permutation group with a sparse signed combination
    of permutation matrices factoring through two distinct coordinates. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (n : ℕ) (σ : G →* Equiv.Perm (Fin n)),
    N < n - 1 ∧ Real.log (Fintype.card G) < c * Real.log (n - 1 : ℕ) ∧
    (∀ i j k l : Fin n, i ≠ j → k ≠ l → ∃ g : G, σ g i = k ∧ σ g j = l) ∧
    ∃ (x y : Fin n) (u : Aug n) (a : Fin 100 → ℂ) (g : Fin 100 → G),
      x ≠ y ∧ u ≠ 0 ∧ ∀ (v : Fin n → ℂ) (i : Fin n),
        (∑ j, a j * v (σ (g j)⁻¹ i)) = (v x - v y) * u.1 i

/-- The complex augmentation representation of a doubly transitive action is irreducible. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) (σ : G →* Equiv.Perm (Fin n)),
    2 ≤ n →
    (∀ i j k l : Fin n, i ≠ j → k ≠ l → ∃ g : G, σ g i = k ∧ σ g j = l) →
    IsIrred (augment σ)

section

private theorem sparseKernel {G : Type} [Group G] {n : ℕ}
    (σ : G →* Equiv.Perm (Fin n)) (x y : Fin n) (u : Aug n)
    (a : Fin 100 → ℂ) (g : Fin 100 → G) (hxy : x ≠ y) (hu : u ≠ 0)
    (h : ∀ (v : Fin n → ℂ) (i : Fin n),
      (∑ j, a j * v (σ (g j)⁻¹ i)) = (v x - v y) * u.1 i) :
    finrank ℂ (LinearMap.ker (∑ j, a j • augment σ (g j))) = finrank ℂ (Aug n) - 1 := by
  classical
  let px : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj x
  let py : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj y
  let d : Aug n →ₗ[ℂ] ℂ := (px - py).comp (sumCoords n).ker.subtype
  let w : Aug n := ⟨Pi.single x (1 : ℂ) - Pi.single y (1 : ℂ), by
    simp [sumCoords, Finset.sum_sub_distrib, LinearMap.sum_apply]⟩
  have hdw : d w = 2 := by
    norm_num [d, w, px, py, hxy, Ne.symm hxy]
  have hs : Function.Surjective d := by
    intro z
    refine ⟨(z / 2) • w, ?_⟩
    simp [map_smul, hdw]
  have hr : finrank ℂ d.range = 1 := by rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self]
  have hk : LinearMap.ker (∑ j, a j • augment σ (g j)) = d.ker := by
    ext v
    simp only [LinearMap.mem_ker]
    have hv : (∑ j, a j • augment σ (g j)) v = d v • u := by
      apply Subtype.ext
      funext i
      simpa only [d, px, py, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply,
        Submodule.subtype_apply, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
        Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, augment_apply] using h v.1 i
    rw [hv, smul_eq_zero]
    simp [hu]
  rw [hk]
  have hsum := d.finrank_range_add_finrank_ker
  omega

end

set_option maxRecDepth 1024 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_52628.main := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  intro N
  obtain ⟨G, gG, fG, n, σ, hn, hlog, htrans, x, y, u, a, g, hxy, hu, h⟩ := hc N
  letI := gG
  letI := fG
  have hsurj : Function.Surjective (sumCoords n) := by
    classical
    intro z
    have hn' : 0 < n := by omega
    refine ⟨Pi.single (⟨0, hn'⟩ : Fin n) z, ?_⟩
    simp [sumCoords, LinearMap.sum_apply]
  have hdim : finrank ℂ (Aug n) = n - 1 := by
    have hh := (sumCoords n).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self] at hh
    simp only [Module.finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hh
    change 1 + finrank ℂ (Aug n) = n at hh
    omega
  have hker := @sparseKernel G gG n σ x y u a g hxy hu h
  refine ⟨G, gG, fG, Aug n, inferInstance, inferInstance, inferInstance, augment σ,
    h2 G n σ (by omega) htrans, by rwa [hdim], ?_, by rwa [hdim]⟩
  refine ⟨a, g, ?_⟩
  exact hker

end OMA.R_mo_52628_R1
