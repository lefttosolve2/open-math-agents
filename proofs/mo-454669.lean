import OMAStatements.S_mo_454669
import Mathlib

open scoped Pointwise

theorem OMA.mem454669 {G : Type*} [Group G] (g : G) (S : Subgroup G) (y : G) :
    y ∈ MulAut.conj g • S ↔ g⁻¹ * y * g ∈ S := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hyp p _ P H hHP
  obtain ⟨K, hKdef⟩ : ∃ K : Subgroup G, K = (P : Subgroup G) ⊓ Subgroup.normalizer (H : Set G) := ⟨_, rfl⟩
  have hHK : H ≤ K := by
    rw [hKdef]
    exact le_inf hHP Subgroup.le_normalizer
  have hKleP : K ≤ (P : Subgroup G) := by
    rw [hKdef]
    exact inf_le_left
  have hKn : ∀ k ∈ K, k ∈ Subgroup.normalizer (H : Set G) := by
    intro k hk
    rw [hKdef] at hk
    exact hk.2
  have key : ∀ x ∈ (P : Subgroup G), (∀ k, k ∈ K ↔ x * k * x⁻¹ ∈ K) → x ∈ K := by
    intro x hxP hxK
    obtain ⟨L, hL⟩ := hyp H K hHK
    obtain ⟨k1, hk1, h1⟩ := hL 1
    obtain ⟨k2, hk2, h2⟩ := hL x
    have hconjK : ∀ k ∈ K, MulAut.conj k • H = H := by
      intro k hk
      ext y
      rw [OMA.mem454669]
      have hkn := Subgroup.mem_normalizer_iff.1 (hKn k hk)
      rw [hkn (k⁻¹ * y * k)]
      have e : k * (k⁻¹ * y * k) * k⁻¹ = y := by group
      rw [e]
    rw [hconjK k1 hk1] at h1
    rw [hconjK k2 hk2] at h2
    have a1 : ∀ y, y ∈ H ↔ y ∈ K ∧ y ∈ L := by
      intro y
      have h3 : y ∈ K ⊓ MulAut.conj (1 : G) • L ↔ y ∈ H := by rw [h1]
      rw [← h3, Subgroup.mem_inf, OMA.mem454669]
      simp
    have a2 : ∀ y, y ∈ H ↔ y ∈ K ∧ x⁻¹ * y * x ∈ L := by
      intro y
      have h3 : y ∈ K ⊓ MulAut.conj x • L ↔ y ∈ H := by rw [h2]
      rw [← h3, Subgroup.mem_inf, OMA.mem454669]
    rw [hKdef]
    refine ⟨hxP, Subgroup.mem_normalizer_iff.2 fun h => ?_⟩
    rw [a2 (x * h * x⁻¹), a1 h, ← hxK h]
    have e : x⁻¹ * (x * h * x⁻¹) * x = h := by group
    rw [e]
  have hKP : K = (P : Subgroup G) := by
    by_contra hne
    haveI : Group.IsNilpotent ↥(P : Subgroup G) := P.isPGroup'.isNilpotent
    have hnc := normalizerCondition_of_isNilpotent (G := ↥(P : Subgroup G))
    have hlt : K.subgroupOf (P : Subgroup G) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      rw [Subgroup.subgroupOf_eq_top] at htop
      exact hne (le_antisymm hKleP htop)
    have hlt2 := hnc _ hlt
    obtain ⟨x, hxN, hxK⟩ := SetLike.exists_of_lt hlt2
    apply hxK
    rw [Subgroup.mem_subgroupOf]
    apply key (x : G) x.2
    intro k
    by_cases hkP : k ∈ (P : Subgroup G)
    · have h3 := Subgroup.mem_normalizer_iff.1 hxN ⟨k, hkP⟩
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at h3
      exact h3
    · constructor
      · intro hk
        exact absurd (hKleP hk) hkP
      · intro hk
        exfalso
        apply hkP
        have h3 := hKleP hk
        have e : k = (x : G)⁻¹ * ((x : G) * k * (x : G)⁻¹) * (x : G) := by group
        rw [e]
        exact (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem
          ((P : Subgroup G).inv_mem x.2) h3) x.2
  intro x hx h hh
  have hxK : x ∈ K := by
    rw [hKP]
    exact hx
  exact (Subgroup.mem_normalizer_iff.1 (hKn x hxK) h).1 hh
