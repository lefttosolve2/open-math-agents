import OMAStatements.S_mo_270587

private theorem eq_of_sub_zero {G : Type} [AddCommGroup G] {a b : G} (h : a - b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [neg_add_cancel]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = (a - b) + b := by rw [sub_eq_add_neg]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

theorem OMA.solution : type_of% @OMA.S_mo_270587.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: ℚ is divisible as a ℤ-module, while ℚ[t] is not t-divisible
    constructor
    · intro n hn x
      have hne : (n : ℚ) ≠ 0 := by
        intro h
        have hnum : ((n : ℚ)).num = (0 : ℚ).num := congrArg Rat.num h
        exact hn hnum
      refine ⟨(n : ℚ)⁻¹ * x, ?_⟩
      rw [← Rat.mul_assoc, Rat.mul_inv_cancel (n : ℚ) hne, Rat.one_mul]
    · dsimp only
      constructor
      · intro q₁ q₂ h
        funext k
        exact congrArg (fun f => f (k + 1)) h
      · rintro ⟨q, hq⟩
        have h0 := congrArg (fun f => f 0) hq
        change (0 : ℚ) = 1 at h0
        exact Rat.zero_ne_one h0
  · -- Part 2: Exact functor T commutes with cohomology ker(g) / im(f)
    intro TK TL TM TZ TH _ _ _ _ _ Tf Tg Tι Tf' Tπ
      hTf hTg_Tι hTι_inj _ hTπ_surj hTπ_Tf' hTπ_ker
    constructor
    · intro h
      obtain ⟨z, hz⟩ := hTπ_surj h
      exact ⟨Tι z, hTg_Tι z, z, rfl, hz⟩
    · intro y₁ y₂ z₁ z₂ hy₁ hy₂
      constructor
      · intro hπ
        have hsub : Tπ (z₁ - z₂) = 0 := by
          rw [map_sub, hπ, sub_self]
        obtain ⟨x, hx⟩ := hTπ_ker (z₁ - z₂) hsub
        refine ⟨x, ?_⟩
        rw [← hTf x, hx, map_sub, hy₁, hy₂]
      · rintro ⟨x, hx⟩
        have hEq : Tι (z₁ - z₂) = Tι (Tf' x) := by
          rw [map_sub, hy₁, hy₂, hTf x, hx]
        have hz : z₁ - z₂ = Tf' x := hTι_inj _ _ hEq
        have h0 : Tπ (z₁ - z₂) = 0 := by
          rw [hz]
          exact hTπ_Tf' x
        rw [map_sub] at h0
        exact eq_of_sub_zero h0
  · -- Part 3: Acyclic Resolution Theorem via Dimension Shifting
    intro H0Z H0J H _ _ _ ι0 π0 δ0 δ
      hι0_inj hπ0_ι0 hπ0_ker hδ0_π0 hδ0_ker hδ0_surj hδ_inj hδ_surj
    dsimp only
    have hι0_injective : ∀ k (x₁ x₂ : H0Z k), ι0 k x₁ = ι0 k x₂ → x₁ = x₂ := by
      intro k x₁ x₂ h
      have h0 : ι0 k (x₁ - x₂) = 0 := by
        rw [map_sub, h, sub_self]
      exact eq_of_sub_zero (hι0_inj k (x₁ - x₂) h0)
    have h3c : ∀ m k, ∃ (f : H 1 (k + m) →+ H (m + 1) k),
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
      intro m
      induction m with
      | zero =>
        intro k
        exact ⟨AddMonoidHom.id (H 1 k), fun _ hx => hx, fun y => ⟨y, rfl⟩⟩
      | succ m ih =>
        intro k
        obtain ⟨f, hf_inj, hf_surj⟩ := ih (k + 1)
        rw [show k + (m + 1) = (k + 1) + m by omega]
        refine ⟨(δ (m + 1) k (Nat.succ_pos m)).comp f, ?_, ?_⟩
        · intro x hx
          exact hf_inj x (hδ_inj (m + 1) k (Nat.succ_pos m) (f x) hx)
        · intro y
          obtain ⟨u, hu⟩ := hδ_surj (m + 1) k (Nat.succ_pos m) y
          obtain ⟨x, hx⟩ := hf_surj u
          exact ⟨x, by change δ (m + 1) k (Nat.succ_pos m) (f x) = y; rw [hx, hu]⟩
    refine ⟨?_, ?_, h3c, ?_⟩
    · -- 3a. d² = 0
      intro k y
      change ι0 (k + 2) (π0 (k + 1) (ι0 (k + 1) (π0 k y))) = 0
      rw [hπ0_ι0 (k + 1) (π0 k y), map_zero]
    · -- 3b. Degree 0
      refine ⟨?_, hι0_injective 0, ?_⟩
      · intro x
        change ι0 1 (π0 0 (ι0 0 x)) = 0
        rw [hπ0_ι0 0 x, map_zero]
      · intro y hy
        change ι0 1 (π0 0 y) = 0 at hy
        exact hπ0_ker 0 y (hι0_inj 1 (π0 0 y) hy)
    · -- 3d. Degree m+1
      intro m
      constructor
      · intro y
        constructor
        · intro hy
          change ι0 (m + 2) (π0 (m + 1) y) = 0 at hy
          exact hπ0_ker (m + 1) y (hι0_inj (m + 2) (π0 (m + 1) y) hy)
        · rintro ⟨z, rfl⟩
          change ι0 (m + 2) (π0 (m + 1) (ι0 (m + 1) z)) = 0
          rw [hπ0_ι0 (m + 1) z, map_zero]
      · have h3c0 : ∃ (f : H 1 m →+ H (m + 1) 0),
            (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
          have h := h3c m 0
          rw [Nat.zero_add] at h
          exact h
        obtain ⟨f, hf_inj, hf_surj⟩ := h3c0
        refine ⟨f.comp (δ0 m), ?_, ?_⟩
        · intro h
          obtain ⟨u, rfl⟩ := hf_surj h
          obtain ⟨z, rfl⟩ := hδ0_surj m u
          exact ⟨z, rfl⟩
        · intro z
          constructor
          · intro hψ
            have hδ0z : δ0 m z = 0 := hf_inj (δ0 m z) hψ
            obtain ⟨x, hx⟩ := hδ0_ker m z hδ0z
            exact ⟨x, congrArg (ι0 (m + 1)) hx⟩
          · rintro ⟨x, hx⟩
            have hπx : π0 m x = z := hι0_injective (m + 1) (π0 m x) z hx
            change f (δ0 m z) = 0
            rw [← hπx, hδ0_π0 m x, map_zero]
  · -- Part 4: Abstract Flat Base Change Isomorphism Composition
    intro A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB _ _ _ _ _ _ _ _ _ _
      dA0 dA1 dB0 dB1 e0 e1 e2 ιA qA ιB qB
      he0 he1 _ hιA_ker hqA_surj hqA_ker _ hιB_ker hqB_surj hqB_ker
    have he0_symm : ∀ x : B₀, e1.symm (dB0 x) = dA0 (e0.symm x) := by
      intro x
      apply e1.injective
      rw [AddEquiv.apply_symm_apply, he0, AddEquiv.apply_symm_apply]
    have he1_symm : ∀ y : B₁, e2.symm (dB1 y) = dA1 (e1.symm y) := by
      intro y
      apply e2.injective
      rw [AddEquiv.apply_symm_apply, he1, AddEquiv.apply_symm_apply]
    let R : HA → HB → Prop := fun hA hB =>
      ∃ zA : ZA, ∃ zB : ZB, qA zA = hA ∧ qB zB = hB ∧ e1 (ιA zA) = ιB zB
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · intro hA
      obtain ⟨zA, rfl⟩ := hqA_surj hA
      have hdA1 : dA1 (ιA zA) = 0 := (hιA_ker (ιA zA)).mpr ⟨zA, rfl⟩
      have hdB1 : dB1 (e1 (ιA zA)) = 0 := by
        rw [← he1 (ιA zA), hdA1, map_zero]
      obtain ⟨zB, hzB⟩ := (hιB_ker (e1 (ιA zA))).mp hdB1
      refine ⟨qB zB, ⟨zA, zB, rfl, rfl, hzB.symm⟩, ?_⟩
      rintro hB' ⟨zA', zB', hzA', rfl, he'⟩
      have hqA_sub : qA (zA' - zA) = 0 := by
        rw [map_sub, hzA', sub_self]
      obtain ⟨x, hx⟩ := (hqA_ker (zA' - zA)).mp hqA_sub
      have hB_diff : dB0 (e0 x) = ιB (zB' - zB) := by
        rw [← he0 x, hx, map_sub, map_sub, he', ← hzB, map_sub]
      have hqB_sub : qB (zB' - zB) = 0 := (hqB_ker (zB' - zB)).mpr ⟨e0 x, hB_diff⟩
      rw [map_sub] at hqB_sub
      exact eq_of_sub_zero hqB_sub
    · intro hB
      obtain ⟨zB, rfl⟩ := hqB_surj hB
      have hdB1 : dB1 (ιB zB) = 0 := (hιB_ker (ιB zB)).mpr ⟨zB, rfl⟩
      have hdA1 : dA1 (e1.symm (ιB zB)) = 0 := by
        rw [← he1_symm (ιB zB), hdB1, map_zero]
      obtain ⟨zA, hzA⟩ := (hιA_ker (e1.symm (ιB zB))).mp hdA1
      have he_eq : e1 (ιA zA) = ιB zB := by
        rw [hzA, AddEquiv.apply_symm_apply]
      refine ⟨qA zA, ⟨zA, zB, rfl, rfl, he_eq⟩, ?_⟩
      rintro hA' ⟨zA', zB', rfl, hzB', he'⟩
      have hqB_sub : qB (zB' - zB) = 0 := by
        rw [map_sub, hzB', sub_self]
      obtain ⟨x, hx⟩ := (hqB_ker (zB' - zB)).mp hqB_sub
      have hA_diff : dA0 (e0.symm x) = ιA (zA' - zA) := by
        rw [← he0_symm x, hx, map_sub, map_sub, ← he', ← he_eq,
          AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_sub]
      have hqA_sub : qA (zA' - zA) = 0 := (hqA_ker (zA' - zA)).mpr ⟨e0.symm x, hA_diff⟩
      rw [map_sub] at hqA_sub
      exact eq_of_sub_zero hqA_sub
    · exact ⟨0, 0, map_zero qA, map_zero qB, by rw [map_zero, map_zero, map_zero]⟩
    · rintro hA₁ hA₂ hB₁ hB₂ ⟨zA₁, zB₁, rfl, rfl, h₁⟩ ⟨zA₂, zB₂, rfl, rfl, h₂⟩
      refine ⟨zA₁ + zA₂, zB₁ + zB₂, map_add qA zA₁ zA₂, map_add qB zB₁ zB₂, ?_⟩
      rw [map_add, map_add, map_add, h₁, h₂]
