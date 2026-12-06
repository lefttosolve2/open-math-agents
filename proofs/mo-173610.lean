import OMAStatements.S_mo_173610

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  have hcomm_all :
      ∀ A : W →ₗ[K] W, (∀ s ∈ S, Commute A (ρ s.val)) → ∀ g : G, Commute A (ρ g.val) := by
    intro A hAS g
    let H : Subgroup G :=
      { carrier := { x : G | Commute A (ρ x.val) }
        one_mem' := by
          change Commute A (ρ 1)
          rw [map_one]
          exact Commute.one_right A
        mul_mem' := by
          intro a b ha hb
          change Commute A (ρ (a.val * b.val))
          rw [map_mul]
          exact ha.mul_right hb
        inv_mem' := by
          intro a ha
          change A * ρ a.val⁻¹ = ρ a.val⁻¹ * A
          have h1 : ρ a.val⁻¹ * ρ a.val = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
          have h2 : ρ a.val * ρ a.val⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          calc
            A * ρ a.val⁻¹ = (ρ a.val⁻¹ * ρ a.val) * A * ρ a.val⁻¹ := by rw [h1, one_mul]
            _ = ρ a.val⁻¹ * (ρ a.val * A) * ρ a.val⁻¹ := by simp only [mul_assoc]
            _ = ρ a.val⁻¹ * (A * ρ a.val) * ρ a.val⁻¹ := by rw [ha.eq]
            _ = ρ a.val⁻¹ * A * (ρ a.val * ρ a.val⁻¹) := by simp only [mul_assoc]
            _ = ρ a.val⁻¹ * A := by rw [h2, mul_one] }
    have hS_le : Subgroup.closure (↑S : Set G) ≤ H :=
      (Subgroup.closure_le H).mpr fun s hs => hAS s hs
    rw [hS] at hS_le
    exact hS_le (Subgroup.mem_top g)
  constructor
  · intro hirr A hAS hAne
    have hAcomm := hcomm_all A hAS
    have hker_inv : ∀ (g : G) (x : W), x ∈ LinearMap.ker A → ρ g.val x ∈ LinearMap.ker A := by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomm_x := LinearMap.congr_fun (hAcomm g).eq x
      change A (ρ g.val x) = ρ g.val (A x) at hcomm_x
      rw [hcomm_x, hx, map_zero]
    rcases hirr (LinearMap.ker A) hker_inv with hbot | htop
    · have hunit : IsUnit A := (LinearMap.isUnit_iff_ker_eq_bot A).mpr hbot
      exact isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det A).mp hunit)
    · exfalso
      apply hAne
      ext x
      have hx : x ∈ LinearMap.ker A := htop.symm ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
  · intro hdet U hUinv
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hUbot, hUtop⟩
    rcases Submodule.exists_isCompl U with ⟨U', hcompl⟩
    let π : W →ₗ[K] W := U.subtype.comp (U.projectionOnto U' hcompl)
    have hπ_mem : ∀ x : W, π x ∈ U := fun x => (U.projectionOnto U' hcompl x).2
    have hπ_id : ∀ x : W, x ∈ U → π x = x := fun x hx =>
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩)
    let A : W →ₗ[K] W := ∑ g : G, ρ g.val * π * ρ g.val⁻¹
    have hsum_apply : ∀ (s : Finset G) (f : G → W →ₗ[K] W) (x : W),
        (∑ g ∈ s, f g) x = ∑ g ∈ s, f g x := by
      intro s f x
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hA_comm : ∀ h : G, Commute A (ρ h.val) := by
      intro h
      change A * ρ h.val = ρ h.val * A
      dsimp only [A]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft h)
        (fun x => ρ h.val * (ρ x.val * π * ρ x.val⁻¹))
        (fun g => ρ g.val * π * ρ g.val⁻¹ * ρ h.val) fun x => ?_).symm
      have h1 : (h * x).val = h.val * x.val := rfl
      have h3 : ρ h.val⁻¹ * ρ h.val = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      change ρ h.val * (ρ x.val * π * ρ x.val⁻¹) = ρ (h * x).val * π * ρ (h * x).val⁻¹ * ρ h.val
      rw [h1, mul_inv_rev, map_mul, map_mul]
      calc
        ρ h.val * (ρ x.val * π * ρ x.val⁻¹)
            = ρ h.val * ρ x.val * π * ρ x.val⁻¹ * 1 := by simp only [mul_assoc, mul_one]
        _ = ρ h.val * ρ x.val * π * ρ x.val⁻¹ * (ρ h.val⁻¹ * ρ h.val) := by rw [h3]
        _ = ρ h.val * ρ x.val * π * (ρ x.val⁻¹ * ρ h.val⁻¹) * ρ h.val := by
            simp only [mul_assoc]
    have hA_range : LinearMap.range A ≤ U := by
      rintro _ ⟨x, rfl⟩
      dsimp only [A]
      rw [hsum_apply]
      refine Submodule.sum_mem U fun g _ => ?_
      change ρ g.val (π (ρ g.val⁻¹ x)) ∈ U
      exact hUinv g _ (hπ_mem _)
    have hA_ne : A ≠ 0 := by
      have ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
        by_contra h
        push Not at h
        apply hUbot
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx.symm ▸ U.zero_mem⟩
      intro hA0
      have hAu : A u = 0 := by rw [hA0]; rfl
      have hAu_eq : A u = (Fintype.card G : K) • u := by
        dsimp only [A]
        rw [hsum_apply]
        have hterm : ∀ g : G, (ρ g.val * π * ρ g.val⁻¹) u = u := by
          intro g
          change ρ g.val (π (ρ g.val⁻¹ u)) = u
          have hinv_u : ρ g.val⁻¹ u ∈ U := hUinv g⁻¹ u huU
          rw [hπ_id _ hinv_u]
          have h1 : ρ g.val (ρ g.val⁻¹ u) = (ρ g.val * ρ g.val⁻¹) u := rfl
          rw [h1, ← map_mul, mul_inv_cancel, map_one]
          rfl
        simp only [hterm, Finset.sum_const, Finset.card_univ]
        exact (Nat.cast_smul_eq_nsmul K (Fintype.card G) u).symm
      rw [hAu_eq] at hAu
      have hcard_ne : (Fintype.card G : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
      rcases smul_eq_zero.mp hAu with hc | hu
      · exact hcard_ne hc
      · exact hu0 hu
    have hdet_ne : LinearMap.det A ≠ 0 := hdet A (fun s _ => hA_comm s) hA_ne
    have hunit : IsUnit A :=
      (LinearMap.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    have htop : LinearMap.range A = ⊤ := (LinearMap.isUnit_iff_range_eq_top A).mp hunit
    apply hUtop
    exact top_unique (htop ▸ hA_range)
