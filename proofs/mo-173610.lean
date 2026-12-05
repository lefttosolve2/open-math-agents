import OMAStatements.S_mo_173610
import Mathlib

/-!
(→) Schur: an endomorphism commuting with the generators commutes with all of G, so its kernel
is G-invariant, hence trivial or everything; so a nonzero one has nonzero determinant.
(←) If U is a proper nonzero G-invariant subspace, average a projection onto U over G: the result
commutes with G, is nonzero (it acts as card G on U) and has range inside U, so it is singular.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  have hinv1 : ∀ g : V ≃ₗᵢ[K] V, ρ g * ρ g⁻¹ = 1 := fun g => by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hinv2 : ∀ g : V ≃ₗᵢ[K] V, ρ g⁻¹ * ρ g = 1 := fun g => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hinvx : ∀ (g : V ≃ₗᵢ[K] V) (x : W), ρ g (ρ g⁻¹ x) = x := fun g x =>
    LinearMap.congr_fun (hinv1 g) x
  constructor
  · intro hirr A hAS hA0
    have hAG : ∀ g : G, Commute A (ρ g.val) := by
      intro g
      have hg : g ∈ Subgroup.closure (↑S : Set G) := by
        rw [hS]
        exact Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact hAS x (Finset.mem_coe.mp hx)
      | one =>
        rw [Subgroup.coe_one, map_one]
        exact Commute.one_right A
      | mul x y _ _ hx hy =>
        rw [Subgroup.coe_mul, map_mul]
        exact hx.mul_right hy
      | inv x _ hx =>
        rw [Subgroup.coe_inv]
        show A * ρ (x.val)⁻¹ = ρ (x.val)⁻¹ * A
        calc A * ρ (x.val)⁻¹ = ρ (x.val)⁻¹ * (ρ x.val * A) * ρ (x.val)⁻¹ := by
              rw [← mul_assoc, hinv2, one_mul]
          _ = ρ (x.val)⁻¹ * (A * ρ x.val) * ρ (x.val)⁻¹ := by rw [← hx.eq]
          _ = ρ (x.val)⁻¹ * A := by rw [mul_assoc, mul_assoc, hinv1, mul_one]
    have hker : LinearMap.ker A = ⊥ ∨ LinearMap.ker A = ⊤ := by
      apply hirr
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      calc A (ρ g.val x) = (A * ρ g.val) x := rfl
        _ = (ρ g.val * A) x := by rw [(hAG g).eq]
        _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
    rcases hker with h | h
    · intro hdet
      exact (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne' h
    · exact absurd (LinearMap.ker_eq_top.mp h) hA0
  · intro hdet U hU
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hbot, htop⟩ := hcon
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
    obtain ⟨π, hπmem, hπfix⟩ : ∃ π : W →ₗ[K] W, (∀ x, π x ∈ U) ∧ ∀ u ∈ U, π u = u :=
      ⟨U.projection Q hQ, fun x => Submodule.projection_apply_mem hQ x,
        fun u hu => Submodule.projection_apply_of_mem_left hQ hu⟩
    obtain ⟨F, hFdef⟩ : ∃ F : G → Module.End K W,
        F = fun g => ρ g.val * π * ρ (g⁻¹ : G).val := ⟨_, rfl⟩
    have hFapp : ∀ (g : G) (x : W), F g x = ρ g.val (π (ρ (g⁻¹ : G).val x)) := by
      intro g x
      rw [hFdef]
      rfl
    have hF : ∀ h g : G, ρ h.val * F g = F (h * g) * ρ h.val := by
      intro h g
      rw [hFdef]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, map_mul, mul_assoc, hinv2,
        mul_one]
    have hPc : ∀ h : G, Commute (∑ g : G, F g) (ρ h.val) := by
      intro h
      show (∑ g : G, F g) * ρ h.val = ρ h.val * ∑ g : G, F g
      calc (∑ g : G, F g) * ρ h.val = ∑ g : G, F g * ρ h.val := by rw [Finset.sum_mul]
        _ = ∑ g : G, F (h * g) * ρ h.val :=
            (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)).symm
        _ = ∑ g : G, ρ h.val * F g := Finset.sum_congr rfl (fun g _ => (hF h g).symm)
        _ = ρ h.val * ∑ g : G, F g := by rw [Finset.mul_sum]
    have hPu : ∀ u ∈ U, (∑ g : G, F g) u = Fintype.card G • u := by
      intro u hu
      have hfix : ∀ g : G, F g u = u := by
        intro g
        rw [hFapp, hπfix _ (hU g⁻¹ u hu), Subgroup.coe_inv, hinvx]
      rw [LinearMap.sum_apply]
      simp only [hfix, Finset.sum_const, Finset.card_univ]
    have hP0 : (∑ g : G, F g) ≠ 0 := by
      intro hP
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hbot
      have h1 := hPu u hu
      rw [hP, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul K, eq_comm, smul_eq_zero,
        Nat.cast_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact Fintype.card_ne_zero h1
      · exact hu0 h1
    have hrange : LinearMap.range (∑ g : G, F g) ≤ U := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem U (fun g _ => ?_)
      rw [hFapp]
      exact hU g _ (hπmem _)
    apply hdet (∑ g : G, F g) (fun s _ => hPc s) hP0
    by_contra hd
    have hker : LinearMap.ker (∑ g : G, F g) = ⊥ := by
      by_contra hk
      exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    have hsurj :=
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
    exact htop (top_le_iff.mp ((LinearMap.range_eq_top.mpr hsurj).symm.le.trans hrange))
