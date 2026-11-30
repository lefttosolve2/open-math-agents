import OMAStatements.S_mo_454669
import Mathlib

open scoped Pointwise

/-- If `H ≤ K ≤ N(H)` and the condition holds for the pair `(H, K)`, then every element
normalizing `K` conjugates `H` into `H`. -/
theorem OMA.aux_key {G : Type*} [Group G] (H K : Subgroup G) (hHK : H ≤ K)
    (hKN : K ≤ Subgroup.normalizer (H : Set G))
    (hL : ∃ L : Subgroup G, ∀ g : G, ∃ k ∈ K, K ⊓ (MulAut.conj g • L) = MulAut.conj k • H)
    (x : G) (hx : ∀ y ∈ K, x * y * x⁻¹ ∈ K) : ∀ h ∈ H, x * h * x⁻¹ ∈ H := by
  obtain ⟨L, hL⟩ := hL
  -- membership in a conjugate
  have mem_conj : ∀ (g y : G) (S : Subgroup G), y ∈ MulAut.conj g • S ↔ g⁻¹ * y * g ∈ S := by
    intro g y S
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.smul_def]
  -- `H ≤ L`
  have hHL : ∀ h ∈ H, h ∈ L := by
    intro h hh
    obtain ⟨k, hk, hkeq⟩ := hL 1
    have hkN : k⁻¹ ∈ Subgroup.normalizer (H : Set G) := inv_mem (hKN hk)
    have h1 : k⁻¹ * h * k ∈ H := by
      have := (Subgroup.mem_normalizer_iff.mp hkN h).mp hh
      simpa using this
    have h2 : h ∈ MulAut.conj k • H := (mem_conj k h H).mpr h1
    rw [← hkeq] at h2
    have h3 : h ∈ MulAut.conj (1 : G) • L := (Subgroup.mem_inf.mp h2).2
    rw [mem_conj] at h3
    simpa using h3
  intro h hh
  obtain ⟨k, hk, hkeq⟩ := hL x
  have h1 : x * h * x⁻¹ ∈ K ⊓ (MulAut.conj x • L) := by
    refine Subgroup.mem_inf.mpr ⟨hx h (hHK hh), ?_⟩
    rw [mem_conj]
    have : x⁻¹ * (x * h * x⁻¹) * x = h := by group
    rw [this]
    exact hHL h hh
  rw [hkeq, mem_conj] at h1
  have h2 := (Subgroup.mem_normalizer_iff.mp (hKN hk) _).mp h1
  have h3 : k * (k⁻¹ * (x * h * x⁻¹) * k) * k⁻¹ = x * h * x⁻¹ := by group
  rwa [h3] at h2

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hG p _ P H hHP
  -- `K = N_P(H)`
  set K : Subgroup G := Subgroup.normalizer (H : Set G) ⊓ (P : Subgroup G) with hK
  have hHK : H ≤ K := le_inf Subgroup.le_normalizer hHP
  have hKN : K ≤ Subgroup.normalizer (H : Set G) := inf_le_left
  have hKP : K ≤ (P : Subgroup G) := inf_le_right
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
  have hnc : NormalizerCondition (P : Subgroup G) := Group.normalizerCondition_of_isNilpotent
  have htop : K.subgroupOf (P : Subgroup G) = ⊤ := by
    by_contra hne
    have hlt := hnc _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨x, hxN, hxK⟩ := Set.exists_of_ssubset hlt
    apply hxK
    -- `x` and `x⁻¹` normalize `K`
    have hxn : ∀ z : (P : Subgroup G), z ∈ Subgroup.normalizer ((K.subgroupOf (P : Subgroup G) : Subgroup (P : Subgroup G)) : Set (P : Subgroup G)) →
        ∀ y ∈ K, (z : G) * y * (z : G)⁻¹ ∈ K := by
      intro z hz y hy
      have := (Subgroup.mem_normalizer_iff.mp hz ⟨y, hKP hy⟩).mp
        (by simpa [Subgroup.mem_subgroupOf] using hy)
      simpa [Subgroup.mem_subgroupOf] using this
    have h1 : ∀ h ∈ H, (x : G) * h * (x : G)⁻¹ ∈ H :=
      OMA.aux_key H K hHK hKN (hG H K hHK) x (hxn x hxN)
    have h2 : ∀ h ∈ H, (x : G)⁻¹ * h * ((x : G)⁻¹)⁻¹ ∈ H := by
      have := OMA.aux_key H K hHK hKN (hG H K hHK) (x⁻¹ : (P : Subgroup G))
        (by simpa using hxn x⁻¹ (inv_mem hxN))
      simpa using this
    have hxNH : (x : G) ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      refine ⟨h1 h, fun hh => ?_⟩
      have := h2 _ hh
      have e : (x : G)⁻¹ * ((x : G) * h * (x : G)⁻¹) * ((x : G)⁻¹)⁻¹ = h := by group
      rwa [e] at this
    show x ∈ K.subgroupOf (P : Subgroup G)
    rw [Subgroup.mem_subgroupOf]
    exact ⟨hxNH, x.2⟩
  intro x hx h hh
  have hxK : (⟨x, hx⟩ : (P : Subgroup G)) ∈ K.subgroupOf (P : Subgroup G) := by
    rw [htop]; exact Subgroup.mem_top _
  rw [Subgroup.mem_subgroupOf] at hxK
  exact (Subgroup.mem_normalizer_iff.mp (hKN hxK) h).mp hh
