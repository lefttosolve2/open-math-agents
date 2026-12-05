import OMAStatements.S_mo_173610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _hρ
  constructor
  · intro hirr A hA hA0 hdet
    have hcomm : ∀ g : G, Commute A (ρ g.val) := by
      intro g
      have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hS]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact hA x hx
      | one => simp
      | mul x y _ _ hx hy =>
        have : ρ (x * y).val = ρ x.val * ρ y.val := by simp
        rw [this]; exact hx.mul_right hy
      | inv x _ hx =>
        have h1 : ρ (x⁻¹).val * ρ x.val = 1 := by rw [← map_mul]; simp
        have h2 : ρ x.val * ρ (x⁻¹).val = 1 := by rw [← map_mul]; simp
        show A * ρ (x⁻¹).val = ρ (x⁻¹).val * A
        calc A * ρ (x⁻¹).val = (ρ (x⁻¹).val * ρ x.val) * A * ρ (x⁻¹).val := by rw [h1, one_mul]
          _ = ρ (x⁻¹).val * (ρ x.val * A) * ρ (x⁻¹).val := by simp only [mul_assoc]
          _ = ρ (x⁻¹).val * (A * ρ x.val) * ρ (x⁻¹).val := by rw [hx.eq]
          _ = ρ (x⁻¹).val * A * (ρ x.val * ρ (x⁻¹).val) := by simp only [mul_assoc]
          _ = ρ (x⁻¹).val * A := by rw [h2, mul_one]
    have hker : LinearMap.ker A = ⊥ ∨ LinearMap.ker A = ⊤ := by
      apply hirr
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := congrArg (fun f : W →ₗ[K] W => f x) (hcomm g).eq
      simp only [Module.End.mul_apply] at this
      rw [this, hx, map_zero]
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero hdet
    rcases hker with h | h
    · rw [h] at hlt; exact lt_irrefl _ hlt
    · exact hA0 (LinearMap.ker_eq_top.mp h)
  · intro h U hU
    by_contra hne
    push_neg at hne
    obtain ⟨hbot, htop⟩ := hne
    obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
    have hq' : ∀ u : U, q u.val = u := fun u => by
      have := congrArg (fun f : U →ₗ[K] U => f u) hq
      simpa using this
    have hA : ∃ A : W →ₗ[K] W, A = ∑ g : G, ρ g.val * (U.subtype ∘ₗ q) * ρ (g⁻¹).val := ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ := hA
    have hAapp : ∀ w, A w = ∑ g : G, ρ g.val ((q (ρ (g⁻¹).val w) : U) : W) := by
      intro w
      rw [hAdef, LinearMap.sum_apply]
      rfl
    have hAU : ∀ w, A w ∈ U := by
      intro w
      rw [hAapp]
      exact Submodule.sum_mem _ (fun g _ => hU g _ (q _).2)
    have hAu : ∀ u ∈ U, A u = (Fintype.card G : K) • u := by
      intro u hu
      rw [hAapp]
      have hterm : ∀ g : G, ρ g.val ((q (ρ (g⁻¹).val u) : U) : W) = u := by
        intro g
        have hmem : ρ (g⁻¹).val u ∈ U := hU g⁻¹ u hu
        have h1 : ((q (ρ (g⁻¹).val u) : U) : W) = ρ (g⁻¹).val u := by
          have := hq' ⟨_, hmem⟩
          exact congrArg Subtype.val this
        rw [h1]
        have h2 : ρ g.val * ρ (g⁻¹).val = 1 := by rw [← map_mul]; simp
        have := congrArg (fun f : W →ₗ[K] W => f u) h2
        simpa using this
      rw [Finset.sum_congr rfl (fun g _ => hterm g)]
      simp [Nat.cast_smul_eq_nsmul]
    have hAcomm : ∀ s : G, Commute A (ρ s.val) := by
      intro s
      show A * ρ s.val = ρ s.val * A
      rw [hAdef, Finset.sum_mul, Finset.mul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun g => ?_)
      have e1 : ρ ((Equiv.mulLeft s g : G)).val = ρ s.val * ρ g.val := by
        rw [← map_mul]; rfl
      have e2 : ρ ((Equiv.mulLeft s g : G)⁻¹).val * ρ s.val = ρ (g⁻¹).val := by
        rw [← map_mul]; congr 1; simp
      rw [e1]
      simp only [mul_assoc]
      rw [e2]
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hA0 : A ≠ 0 := by
      intro hzero
      have h1 := hAu u huU
      rw [hzero] at h1
      simp only [LinearMap.zero_apply] at h1
      have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact (smul_ne_zero hc hu0) h1.symm
    have hdet := h A (fun s _ => hAcomm s) hA0
    apply htop
    rw [Submodule.eq_top_iff']
    intro w
    obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero A hdet).surjective w
    have hx' : A x = w := hx
    rw [← hx']
    exact hAU x
