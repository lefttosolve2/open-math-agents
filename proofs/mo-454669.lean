import OMAStatements.S_mo_454669

open scoped Pointwise

private lemma conj_inf {G : Type*} [Group G] (g : G) (A B : Subgroup G) :
    MulAut.conj g • (A ⊓ B) = (MulAut.conj g • A) ⊓ (MulAut.conj g • B) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]

private lemma conj_eq_self_of_normal_in {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) {k : G} (hk : k ∈ K) :
    MulAut.conj k • H = H := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    ← map_inv, MulAut.conj_apply]
  constructor
  · intro hx
    have := hHK k hk _ hx
    simpa [mul_assoc] using this
  · intro hx
    have hk' : k⁻¹ ∈ K := K.inv_mem hk
    have := hHK k⁻¹ hk' x hx
    simpa [mul_assoc] using this

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hcond p _ P H hHP
  have hkey : ∀ (A B : Subgroup G), A ≤ B →
      (∀ k ∈ B, ∀ a ∈ A, k * a * k⁻¹ ∈ A) →
      ∀ g : G, MulAut.conj g • B = B → MulAut.conj g • A = A := by
    intro A B hAB hnorm g hgB
    obtain ⟨L, hL⟩ := hcond A B hAB
    obtain ⟨k₁, hk₁, h1⟩ := hL 1
    obtain ⟨k₂, hk₂, h2⟩ := hL g
    have hA1 : B ⊓ L = A := by
      simpa [conj_eq_self_of_normal_in hnorm hk₁] using h1
    have hA2 : B ⊓ (MulAut.conj g • L) = A := by
      simpa [conj_eq_self_of_normal_in hnorm hk₂] using h2
    calc MulAut.conj g • A = MulAut.conj g • (B ⊓ L) := by rw [hA1]
      _ = (MulAut.conj g • B) ⊓ (MulAut.conj g • L) := conj_inf g B L
      _ = B ⊓ (MulAut.conj g • L) := by rw [hgB]
      _ = A := hA2
  let K : Subgroup G := (P : Subgroup G) ⊓ Subgroup.normalizer (H : Set G)
  have hHK : H ≤ K := le_inf hHP (Subgroup.le_normalizer)
  have hKP : K ≤ (P : Subgroup G) := inf_le_left
  have hHnormK : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H := by
    intro k hk h hh
    have hkN : k ∈ Subgroup.normalizer (H : Set G) := hk.2
    exact (Subgroup.mem_normalizer_iff.mp hkN h).mp hh
  have hKeq : K = (P : Subgroup G) := by
    by_contra hne
    have hlt : K < (P : Subgroup G) := lt_of_le_of_ne hKP hne
    let K' : Subgroup P := K.subgroupOf (P : Subgroup G)
    have hK'lt : K' < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hne
      apply le_antisymm hKP
      intro x hx
      have : (⟨x, hx⟩ : P) ∈ K' := by rw [htop]; trivial
      exact this
    have hnil : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hNlt : K' < Subgroup.normalizer (K' : Set P) :=
      Group.normalizerCondition_of_isNilpotent K' hK'lt
    obtain ⟨⟨g, hgP⟩, hgN, hgnotK'⟩ := SetLike.exists_of_lt hNlt
    have hgK : MulAut.conj g • K = K := by
      ext x
      simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        ← map_inv, MulAut.conj_apply, inv_inv]
      constructor
      · intro hx
        have hxP : x ∈ (P : Subgroup G) := by
          have h1 : g⁻¹ * x * g ∈ (P : Subgroup G) := hKP hx
          have : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
          rw [this]
          exact P.mul_mem (P.mul_mem hgP h1) (P.inv_mem hgP)
        have hmem : (⟨g, hgP⟩ : P)⁻¹ * ⟨x, hxP⟩ * ⟨g, hgP⟩ ∈ K' := hx
        have hgN' : (⟨g, hgP⟩ : P)⁻¹ ∈ Subgroup.normalizer (K' : Set P) :=
          (Subgroup.normalizer (K' : Set P)).inv_mem hgN
        have h1 := (Subgroup.mem_normalizer_iff.mp hgN' ⟨x, hxP⟩).mpr
        have h2 : (⟨x, hxP⟩ : P) ∈ K' := h1 (by simpa [inv_inv] using hmem)
        exact h2
      · intro hx
        have hxP : x ∈ (P : Subgroup G) := hKP hx
        have hgN' : (⟨g, hgP⟩ : P)⁻¹ ∈ Subgroup.normalizer (K' : Set P) :=
          (Subgroup.normalizer (K' : Set P)).inv_mem hgN
        have h1 := (Subgroup.mem_normalizer_iff.mp hgN' ⟨x, hxP⟩).mp hx
        have h2 : (⟨g, hgP⟩ : P)⁻¹ * ⟨x, hxP⟩ * ⟨g, hgP⟩ ∈ K' := by simpa [inv_inv] using h1
        exact h2
    have hgH : MulAut.conj g • H = H := hkey H K hHK hHnormK g hgK
    have hgNH : g ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have : g * h * g⁻¹ ∈ MulAut.conj g • H := by
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
          simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hh
        rwa [hgH] at this
      · intro hh
        rw [← hgH, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hh
        simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hh
    exact hgnotK' ⟨hgP, hgNH⟩
  intro x hx h hh
  have hxK : x ∈ K := by rwa [hKeq]
  exact hHnormK x hxK h hh
