import OMAStatements.S_mo_114156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114156.main := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp hσ _ hρ _ h Z _ _ r hr hiso
  have hisoN : ∀ g : OMA.S_mo_114156.odd 𝕜 σ,
      ‖r (OMA.S_mo_114156.pullback 𝕜 p σ ρ h g)‖ = ‖g‖ := by
    intro g
    have h1 := hiso.dist_eq g 0
    simpa [dist_eq_norm] using h1
  have hle : ∀ f : OMA.S_mo_114156.odd 𝕜 ρ, ‖r f‖ ≤ ‖f‖ := by
    intro f
    have h1 := r.le_of_opNorm_le hr f
    simpa using h1
  refine AddMonoidHomClass.isometry_of_norm r (fun f => le_antisymm (hle f) ?_)
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖(f : C(X, 𝕜))‖ := ⟨_, rfl⟩
  have hfM : ‖f‖ = M := by rw [hM]; rfl
  rw [hfM] at hlt
  have hMpos : 0 < M := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨ε, hε0, hεM, hεlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ M ∧ ‖r f‖ + ε < M :=
    ⟨(M - ‖r f‖) / 2, by linarith, by linarith [norm_nonneg (r f)], by linarith⟩
  have hfx : ∀ x, ‖(f : C(X, 𝕜)) x‖ ≤ M := fun x => hM ▸ (f : C(X, 𝕜)).norm_coe_le_norm x
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, M ≤ ‖(f : C(X, 𝕜)) x₀‖ := by
    by_contra hcon
    push Not at hcon
    have h1 := (ContinuousMap.norm_lt_iff _ hMpos).2 hcon
    rw [← hM] at h1
    exact lt_irrefl M h1
  have hodd : ∀ x, (f : C(X, 𝕜)) (ρ x) = -(f : C(X, 𝕜)) x := f.2
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, c = (f : C(X, 𝕜)) x₀ := ⟨_, rfl⟩
  have hcM : ‖c‖ = M := by rw [hc]; exact le_antisymm (hfx x₀) hx₀
  obtain ⟨F, hF⟩ : ∃ F : Set X, F = {x | ε ≤ ‖(f : C(X, 𝕜)) x - c‖} := ⟨_, rfl⟩
  have hFc : IsClosed F := by
    rw [hF]
    exact isClosed_le continuous_const (by fun_prop)
  have hx₀F : x₀ ∉ F := by
    rw [hF]
    show ¬ (ε ≤ ‖(f : C(X, 𝕜)) x₀ - c‖)
    rw [hc, sub_self, norm_zero]
    exact not_le.2 hε0
  have hpF : p '' F ≠ Set.univ := fun hu => hx₀F (by rw [hp.2.2 F hFc hu]; trivial)
  obtain ⟨k, hk⟩ : ∃ k, k ∉ p '' F := by
    by_contra hcon
    push Not at hcon
    exact hpF (Set.eq_univ_of_forall hcon)
  have hpFc : IsClosed (p '' F) := (hFc.isCompact.image p.continuous).isClosed
  obtain ⟨g₀, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hpFc
    (isClosed_singleton (x := k)) (Set.disjoint_singleton_right.2 hk)
  have hgk : g₀ k = 1 := hg1 (Set.mem_singleton k)
  have hA : ∀ x, g₀ (p x) ≠ 0 → ‖(f : C(X, 𝕜)) x - c‖ < ε := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∈ F := by rw [hF]; exact hcon
    exact hx (hg0 (Set.mem_image_of_mem p hxF))
  have hB : ∀ x, g₀ (p x) ≠ 0 → g₀ (σ (p x)) = 0 := by
    intro x hx
    by_contra hcon
    have h1 := hA x hx
    have h2 := hA (ρ x) (by rw [h x]; exact hcon)
    rw [hodd x] at h2
    have h3 : ‖c + c‖ ≤ ‖(f : C(X, 𝕜)) x - c‖ + ‖-(f : C(X, 𝕜)) x - c‖ := by
      have e : c + c = -(((f : C(X, 𝕜)) x - c) + (-(f : C(X, 𝕜)) x - c)) := by ring
      rw [e, norm_neg]
      exact norm_add_le _ _
    have h4 : ‖c + c‖ = 2 * M := by
      rw [← two_mul, norm_mul, hcM]; simp
    linarith
  let G0 : C(K, 𝕜) := ⟨fun y => c * (((g₀ y - g₀ (σ y) : ℝ)) : 𝕜), by fun_prop⟩
  have hG0 : G0 ∈ OMA.S_mo_114156.odd 𝕜 σ := by
    show ∀ y, c * (((g₀ (σ y) - g₀ (σ (σ y)) : ℝ)) : 𝕜) = -(c * (((g₀ y - g₀ (σ y) : ℝ)) : 𝕜))
    intro y
    rw [hσ y]; push_cast; ring
  have hGk : G0 k = c := by
    obtain ⟨x, hx⟩ := hp.2.1 k
    have h1 : g₀ (σ k) = 0 := by rw [← hx]; exact hB x (by rw [hx, hgk]; exact one_ne_zero)
    show c * (((g₀ k - g₀ (σ k) : ℝ)) : 𝕜) = c
    rw [h1, hgk]; simp
  obtain ⟨G, hG⟩ : ∃ G : OMA.S_mo_114156.odd 𝕜 σ, (G : C(K, 𝕜)) = G0 := ⟨⟨G0, hG0⟩, rfl⟩
  have hGn : M ≤ ‖G‖ := by
    have h1 := G0.norm_coe_le_norm k
    rw [hGk, hcM, ← hG] at h1
    exact h1
  obtain ⟨D, hD0⟩ : ∃ D : OMA.S_mo_114156.odd 𝕜 ρ,
      D = (2 : 𝕜) • OMA.S_mo_114156.pullback 𝕜 p σ ρ h G - f := ⟨_, rfl⟩
  have hD : ‖D‖ ≤ M + ε := by
    show ‖(D : C(X, 𝕜))‖ ≤ M + ε
    rw [ContinuousMap.norm_le _ (by linarith)]
    intro x
    have hval : (D : C(X, 𝕜)) x =
        2 * (c * (((g₀ (p x) - g₀ (σ (p x)) : ℝ)) : 𝕜)) - (f : C(X, 𝕜)) x := by
      rw [hD0]
      show (2 : 𝕜) * (G : C(K, 𝕜)) (p x) - (f : C(X, 𝕜)) x = _
      rw [hG]
      rfl
    rw [hval]
    have ha := hg01 (p x)
    have hb := hg01 (σ (p x))
    by_cases ha0 : g₀ (p x) = 0
    · by_cases hb0 : g₀ (σ (p x)) = 0
      · rw [ha0, hb0]
        simp only [sub_self, RCLike.ofReal_zero, mul_zero, zero_sub, norm_neg]
        linarith [hfx x]
      · have h2 := hA (ρ x) (by rw [h x]; exact hb0)
        rw [hodd x] at h2
        have e : 2 * (c * (((g₀ (p x) - g₀ (σ (p x)) : ℝ)) : 𝕜)) - (f : C(X, 𝕜)) x =
            c * (((1 - 2 * g₀ (σ (p x)) : ℝ)) : 𝕜) + (-(f : C(X, 𝕜)) x - c) := by
          rw [ha0]; push_cast; ring
        rw [e]
        have h3 : |1 - 2 * g₀ (σ (p x))| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
        have h4 : ‖c * (((1 - 2 * g₀ (σ (p x)) : ℝ)) : 𝕜)‖ ≤ M := by
          rw [norm_mul, hcM, RCLike.norm_ofReal]; nlinarith
        linarith [norm_add_le (c * (((1 - 2 * g₀ (σ (p x)) : ℝ)) : 𝕜)) (-(f : C(X, 𝕜)) x - c)]
    · have hb0 := hB x ha0
      have h1 := hA x ha0
      have e : 2 * (c * (((g₀ (p x) - g₀ (σ (p x)) : ℝ)) : 𝕜)) - (f : C(X, 𝕜)) x =
          c * (((2 * g₀ (p x) - 1 : ℝ)) : 𝕜) - ((f : C(X, 𝕜)) x - c) := by
        rw [hb0]; push_cast; ring
      rw [e]
      have h3 : |2 * g₀ (p x) - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
      have h4 : ‖c * (((2 * g₀ (p x) - 1 : ℝ)) : 𝕜)‖ ≤ M := by
        rw [norm_mul, hcM, RCLike.norm_ofReal]; nlinarith
      linarith [norm_sub_le (c * (((2 * g₀ (p x) - 1 : ℝ)) : 𝕜)) ((f : C(X, 𝕜)) x - c)]
  have hfin : (2 : 𝕜) • r (OMA.S_mo_114156.pullback 𝕜 p σ ρ h G) = r D + r f := by
    rw [hD0]; simp only [map_sub, map_smul]; abel
  have h5 : ‖(2 : 𝕜) • r (OMA.S_mo_114156.pullback 𝕜 p σ ρ h G)‖ = 2 * ‖G‖ := by
    rw [norm_smul, hisoN G]; simp
  have h6 := norm_add_le (r D) (r f)
  rw [← hfin, h5] at h6
  linarith [hle D]
