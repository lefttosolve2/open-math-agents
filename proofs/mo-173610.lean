import OMAStatements.S_mo_173610

namespace OMA.X_mo_173610

lemma commute_inv {W : Type*} {K : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A X Y : W →ₗ[K] W) (h1 : Y * X = 1) (h2 : X * Y = 1) (h : Commute A X) : Commute A Y := by
  have h' : A * X = X * A := h
  show A * Y = Y * A
  calc A * Y = (Y * X) * (A * Y) := by rw [h1, one_mul]
    _ = Y * (X * A) * Y := by simp only [mul_assoc]
    _ = Y * (A * X) * Y := by rw [h']
    _ = Y * A * (X * Y) := by simp only [mul_assoc]
    _ = Y * A := by rw [h2, mul_one]

end OMA.X_mo_173610

open OMA.X_mo_173610 in
theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  classical
  -- commuting with generators implies commuting with the whole group
  have hgen : ∀ A : W →ₗ[K] W, (∀ s ∈ S, Commute A (ρ s.val)) → ∀ g : G, Commute A (ρ g.val) := by
    intro A hA g
    have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hA x hx
    | one => simp
    | mul x y _ _ hx hy =>
      have : ρ (x * y).val = ρ x.val * ρ y.val := by
        rw [← map_mul]; rfl
      rw [this]
      exact hx.mul_right hy
    | inv x _ hx =>
      refine commute_inv A (ρ x.val) _ ?_ ?_ hx
      · rw [← map_mul]
        have : (x⁻¹).val * x.val = 1 := by
          rw [← Subgroup.coe_mul]; simp
        rw [this, map_one]
      · rw [← map_mul]
        have : x.val * (x⁻¹).val = 1 := by
          rw [← Subgroup.coe_mul]; simp
        rw [this, map_one]
  constructor
  · intro hirr A hA hA0
    have hc := hgen A hA
    have hker := hirr (LinearMap.ker A) (by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := congrArg (fun f : W →ₗ[K] W => f x) (hc g).eq
      simp only [Module.End.mul_apply] at this
      rw [this, hx, map_zero])
    rcases hker with hker | hker
    · intro hdet
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) hker
    · exact absurd (LinearMap.ker_eq_top.mp hker) hA0
  · intro htest U hU
    by_contra hcon
    push Not at hcon
    obtain ⟨hbot, htop⟩ := hcon
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
    set p : W →ₗ[K] W := U.subtype ∘ₗ π with hp
    have hpU : ∀ x, p x ∈ U := fun x => (π x).2
    have hpid : ∀ u ∈ U, p u = u := by
      intro u hu
      have := congrArg (fun f : U →ₗ[K] U => (f ⟨u, hu⟩ : W)) hπ
      simpa [hp] using this
    set P : W →ₗ[K] W := ∑ g : G, ρ g.val * p * ρ (g⁻¹).val with hP
    have hPU : ∀ x, P x ∈ U := by
      intro x
      rw [hP, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun g _ => ?_
      simp only [Module.End.mul_apply]
      exact hU g _ (hpU _)
    have hPid : ∀ u ∈ U, P u = (Fintype.card G : K) • u := by
      intro u hu
      rw [hP, LinearMap.sum_apply]
      have : ∀ g : G, (ρ g.val * p * ρ (g⁻¹).val) u = u := by
        intro g
        simp only [Module.End.mul_apply]
        rw [hpid _ (hU g⁻¹ u hu)]
        rw [← Module.End.mul_apply, ← map_mul]
        have : g.val * (g⁻¹).val = 1 := by
          rw [← Subgroup.coe_mul]; simp
        rw [this, map_one]; rfl
      simp only [this, Finset.sum_const, Finset.card_univ]
      rw [Nat.cast_smul_eq_nsmul]
    have hPcomm : ∀ s ∈ S, Commute P (ρ s.val) := by
      intro s _
      show P * ρ s.val = ρ s.val * P
      rw [hP, Finset.sum_mul, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun g => ?_
      simp only [Equiv.coe_mulLeft]
      have e1 : ρ s.val * (ρ (s⁻¹ * g).val) = ρ g.val := by
        rw [← map_mul]; congr 1
        rw [← Subgroup.coe_mul]; simp
      have e2 : ρ ((s⁻¹ * g)⁻¹).val = ρ (g⁻¹).val * ρ s.val := by
        rw [← map_mul]; congr 1
      rw [e2]
      simp only [← mul_assoc]
      rw [e1]
    have hP0 : P ≠ 0 := by
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hbot
      intro h0
      have := hPid u hu
      rw [h0] at this
      simp only [LinearMap.zero_apply] at this
      rcases smul_eq_zero.mp this.symm with h | h
      · have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        exact hc h
      · exact hu0 h
    have hdet := htest P hPcomm hP0
    have hunit : IsUnit P := (LinearMap.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hsurj : Function.Surjective P := by
      obtain ⟨u, hu⟩ := hunit
      intro y
      refine ⟨(↑u⁻¹ : W →ₗ[K] W) y, ?_⟩
      rw [← hu, ← Module.End.mul_apply, Units.mul_inv]; rfl
    apply htop
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    exact hPU x
