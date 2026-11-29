import OMAStatements.S_mo_116176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116176.main := by
  intro G _ _ _
  constructor
  · intro hprinc
    obtain ⟨x, hx⟩ := hprinc ⊤ inferInstance
    rw [isCyclic_iff_exists_zpowers_eq_top]
    refine ⟨x, ?_⟩
    by_contra hneq
    have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    let S : Set (Subgroup G) := {K : Subgroup G | Subgroup.zpowers x ≤ K ∧ K ≠ ⊤}
    have hSfin : S.Finite := Set.toFinite S
    have hSne : hSfin.toFinset.Nonempty := ⟨Subgroup.zpowers x, hSfin.mem_toFinset.mpr ⟨le_rfl, hneq⟩⟩
    obtain ⟨M, hMmem, hMmax⟩ := hSfin.toFinset.exists_max_image (fun K : Subgroup G => (K : Set G).ncard) hSne
    have hM : M ∈ S := hSfin.mem_toFinset.mp hMmem
    have hMcoat : IsCoatom M := by
      refine ⟨hM.2, fun K hMK => ?_⟩
      by_contra hKtop
      have hKS : K ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr ⟨hM.1.trans hMK.le, hKtop⟩
      have hlt : (M : Set G).ncard < (K : Set G).ncard :=
        Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hMK) (Set.toFinite (K : Set G))
      exact not_lt_of_ge (hMmax K hKS) hlt
    have hMnorm : M.Normal := (Group.isNilpotent_of_finite_tfae.out 0 2 rfl rfl).mp inferInstance M hMcoat
    have hle : Subgroup.normalClosure ({x} : Set G) ≤ M :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (hM.1 (Subgroup.mem_zpowers x)))
    rw [← hx] at hle
    exact hM.2 (top_le_iff.mp hle)
  · intro hcyc N hN
    have : IsCyclic N := Subgroup.isCyclic N
    obtain ⟨⟨x, hxN⟩, hxgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp this
    refine ⟨x, le_antisymm ?_ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hxN))⟩
    intro y hyN
    have hy_mem : (⟨y, hyN⟩ : N) ∈ Subgroup.zpowers (⟨x, hxN⟩ : N) := by
      rw [hxgen]
      trivial
    rcases hy_mem with ⟨k, hk⟩
    have hxy : x ^ k = y := congrArg Subtype.val hk
    rw [← hxy]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton x)) k
