import OMAStatements.S_mo_426101
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

open OMA.S_mo_426101

namespace OMA.P_mo_426101

section RootSystemHelpers

variable {ι R M N : Type}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem weyl_smul_sum (P : RootPairing ι R M N) (w : P.weylGroup)
    (s : Finset ι) (c : ι → ℤ) (k : ι → ι) :
    w • (∑ j ∈ s, c j • P.root (k j)) =
      ∑ j ∈ s, c j • P.root (P.weylGroupToPerm w (k j)) := by
  change (P.weylGroupRootRep w) (∑ j ∈ s, c j • P.root (k j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg (c j • ·) (P.weylGroup_apply_root w (k j))

private theorem weyl_perm_neg (P : RootPairing ι R M N) (w : P.weylGroup) (α : ι) :
    let _ := P.indexNeg
    P.weylGroupToPerm w (-α) = -(P.weylGroupToPerm w α) := by
  let _ := P.indexNeg
  apply P.root.injective
  rw [← P.weylGroup_apply_root w (-α)]
  have hneg : ∀ i : ι, P.root (-i) = -P.root i := fun i => by simp
  rw [hneg α, hneg (P.weylGroupToPerm w α), smul_neg, P.weylGroup_apply_root]

private theorem not_isPos_iff_isPos_neg [CharZero R] {P : RootPairing ι R M N} (b : P.Base) (α : ι) :
    let _ := P.indexNeg
    ¬ b.IsPos α ↔ b.IsPos (-α) := by
  dsimp only
  let _ := P.indexNeg
  rw [b.isPos_iff, b.isPos_iff, b.height_reflectionPerm_self]
  have hne := b.height_ne_zero α
  omega

private theorem coord_eq_of_sum_eq [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {f g : ι → ℤ}
    (heq : ∑ j ∈ b.support, f j • P.root j = ∑ j ∈ b.support, g j • P.root j) :
    ∀ j ∈ b.support, f j = g j := by
  intro j hj
  rw [b.support.sum_subtype (p := (· ∈ b.support)) (by simp) (F := inferInstance),
    b.support.sum_subtype (p := (· ∈ b.support)) (by simp) (F := inferInstance)] at heq
  have aux := Fintype.linearIndependent_iffₛ.mp
    (b.linearIndepOn_root.restrict_scalars' ℤ) (f ∘ (↑)) (g ∘ (↑)) (by simpa using heq) ⟨j, hj⟩
  simpa using aux

private theorem height_sum_zsmul [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {α : ι} {s : Finset ι} {c : ι → ℤ} {k : ι → ι}
    (h : P.root α = ∑ j ∈ s, c j • P.root (k j)) :
    b.height α = ∑ j ∈ s, c j * b.height (k j) := by
  let e : ι → ι → ℤ := fun j => (b.exists_root_eq_sum_int (k j)).choose
  have he : ∀ j : ι, P.root (k j) = ∑ l ∈ b.support, e j l • P.root l := fun j =>
    (b.exists_root_eq_sum_int (k j)).choose_spec.2.2
  have hhe : ∀ j : ι, b.height (k j) = ∑ l ∈ b.support, e j l := fun j =>
    b.height_eq_sum (he j)
  have hexp : P.root α = ∑ l ∈ b.support, (∑ j ∈ s, c j * e j l) • P.root l := by
    rw [h]
    calc
      ∑ j ∈ s, c j • P.root (k j)
          = ∑ j ∈ s, c j • ∑ l ∈ b.support, e j l • P.root l :=
            Finset.sum_congr rfl fun j _ => by rw [he j]
      _ = ∑ j ∈ s, ∑ l ∈ b.support, (c j * e j l) • P.root l :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun l _ => (mul_smul (c j) (e j l) (P.root l)).symm
      _ = ∑ l ∈ b.support, ∑ j ∈ s, (c j * e j l) • P.root l := Finset.sum_comm
      _ = ∑ l ∈ b.support, (∑ j ∈ s, c j * e j l) • P.root l :=
            Finset.sum_congr rfl fun l _ => by rw [Finset.sum_smul]
  rw [b.height_eq_sum hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hhe j, Finset.mul_sum]

private theorem exists_nonneg_coords_of_isPos [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {α : ι} (hpos : b.IsPos α) :
    ∃ f : ι → ℤ, (∀ j ∈ b.support, 0 ≤ f j) ∧ P.root α = ∑ j ∈ b.support, f j • P.root j := by
  obtain ⟨f, hsupp, hsign, hsum⟩ := b.exists_root_eq_sum_int α
  rcases hsign with hgt | hlt
  · exact ⟨f, fun j _ => hgt.le j, hsum⟩
  · exfalso
    have hht : b.height α ≤ 0 := by
      rw [b.height_eq_sum hsum]
      exact Finset.sum_nonpos fun j _ => hlt.le j
    have hgt0 : 0 < b.height α := b.isPos_iff.mp hpos
    omega

private theorem leviRoots_iff_sum [DecidableEq ι] {P : RootPairing ι R M N} (K : Finset ι) (α : ι) :
    α ∈ leviRoots P K ↔ ∃ f : ι → ℤ, P.root α = ∑ j ∈ K, f j • P.root j := by
  constructor
  · intro hmem
    change P.root α ∈ Submodule.span ℤ (P.root '' (K : Set ι)) at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨fun l => if l = j then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hnot; exact absurd hj hnot
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨f, hf⟩ ⟨g, hg⟩
      refine ⟨f + g, ?_⟩
      simp [hf, hg, add_smul, Finset.sum_add_distrib]
    · rintro c _ _ ⟨f, hf⟩
      refine ⟨fun j => c * f j, ?_⟩
      rw [hf, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_smul c (f j) (P.root j)).symm
  · rintro ⟨f, hf⟩
    change P.root α ∈ Submodule.span ℤ (P.root '' (K : Set ι))
    rw [hf]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ (f j) ?_
    exact Submodule.subset_span ⟨j, hj, rfl⟩

private theorem leviRoots_neg {P : RootPairing ι R M N} (K : Finset ι) (α : ι) :
    let _ := P.indexNeg
    (-α) ∈ leviRoots P K ↔ α ∈ leviRoots P K := by
  let _ := P.indexNeg
  change P.root (-α) ∈ Submodule.span ℤ (P.root '' (K : Set ι)) ↔
    P.root α ∈ Submodule.span ℤ (P.root '' (K : Set ι))
  simp

private theorem exists_nonneg_coords_of_mem_leviRoots_pos [DecidableEq ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {K : Finset ι} (hK : K ⊆ b.support) {α : ι}
    (hlevi : α ∈ leviRoots P K) (hpos : b.IsPos α) :
    ∃ f : ι → ℤ, (∀ j ∈ K, 0 ≤ f j) ∧ P.root α = ∑ j ∈ K, f j • P.root j := by
  obtain ⟨f₁, hf₁_nn, hf₁_sum⟩ := exists_nonneg_coords_of_isPos b hpos
  obtain ⟨f₂, hf₂_sum⟩ := (leviRoots_iff_sum K α).mp hlevi
  let g : ι → ℤ := fun j => if j ∈ K then f₂ j else 0
  have hg_sum : ∑ j ∈ b.support, g j • P.root j = ∑ j ∈ K, f₂ j • P.root j := by
    rw [← Finset.sum_subset hK]
    · refine Finset.sum_congr rfl fun j hj => by simp [g, hj]
    · intro j _ hj; simp [g, hj]
  have heq := coord_eq_of_sum_eq b (hf₁_sum.symm.trans (hf₂_sum.trans hg_sum.symm))
  refine ⟨f₁, fun j hj => hf₁_nn j (hK hj), ?_⟩
  rw [hf₂_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hfj : f₁ j = g j := heq j (hK hj)
  simp only [g, hj, ↓reduceIte] at hfj
  rw [hfj]

private theorem isPos_of_mem_leviRoots_reduced [DecidableEq ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {K : Finset ι} (hK : K ⊆ b.support) {w : P.weylGroup}
    (hred : ∀ j ∈ K, b.IsPos (P.weylGroupToPerm w j))
    {α : ι} (hlevi : α ∈ leviRoots P K) (hpos : b.IsPos α) :
    b.IsPos (P.weylGroupToPerm w α) := by
  obtain ⟨f, hf_nn, hf_sum⟩ := exists_nonneg_coords_of_mem_leviRoots_pos b hK hlevi hpos
  have hroot : P.root (P.weylGroupToPerm w α) =
      ∑ j ∈ K, f j • P.root (P.weylGroupToPerm w j) := by
    rw [← P.weylGroup_apply_root w α, hf_sum, weyl_smul_sum]
  have hht : b.height (P.weylGroupToPerm w α) =
      ∑ j ∈ K, f j * b.height (P.weylGroupToPerm w j) :=
    height_sum_zsmul b hroot
  have hex : ∃ j ∈ K, 0 < f j := by
    by_contra! hall
    have hf0 : ∀ j ∈ K, f j = 0 := fun j hj => le_antisymm (hall j hj) (hf_nn j hj)
    apply P.ne_zero α
    rw [hf_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [hf0 j hj, zero_smul]
  obtain ⟨j₀, hj₀, hfj₀⟩ := hex
  rw [b.isPos_iff, hht]
  refine Finset.sum_pos' (fun j hj => ?_) ⟨j₀, hj₀, ?_⟩
  · exact mul_nonneg (hf_nn j hj) (le_of_lt (b.isPos_iff.mp (hred j hj)))
  · exact mul_pos hfj₀ (b.isPos_iff.mp (hred j₀ hj₀))

end RootSystemHelpers

section MainTheorems

variable {ι R M N : Type}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem kilmoyer_roots [DecidableEq ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {I J : Finset ι} (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    {w : P.weylGroup} (hred : IsDoubleReduced b I J w) (α : ι) :
    (α ∈ leviRoots P I ∧ P.weylGroupToPerm w⁻¹ α ∈ leviRoots P J) ↔
      α ∈ leviRoots P (intersectType P I J w) := by
  constructor
  · suffices hpos_case : ∀ γ : ι, b.IsPos γ →
        γ ∈ leviRoots P I → P.weylGroupToPerm w⁻¹ γ ∈ leviRoots P J →
        γ ∈ leviRoots P (intersectType P I J w) by
      intro ⟨hαI, hαJ⟩
      by_cases hpos : b.IsPos α
      · exact hpos_case α hpos hαI hαJ
      · let _ := P.indexNeg
        have hpos' : b.IsPos (-α) := (not_isPos_iff_isPos_neg b α).mp hpos
        have hI' : (-α) ∈ leviRoots P I := (leviRoots_neg I α).mpr hαI
        have hJ' : P.weylGroupToPerm w⁻¹ (-α) ∈ leviRoots P J := by
          rw [weyl_perm_neg]
          exact (leviRoots_neg J _).mpr hαJ
        exact (leviRoots_neg _ α).mp (hpos_case (-α) hpos' hI' hJ')
    intro γ hpos hγI hγJ
    have hβpos : b.IsPos (P.weylGroupToPerm w⁻¹ γ) :=
      isPos_of_mem_leviRoots_reduced b hI hred.1 hγI hpos
    obtain ⟨d, hd_nn, hd_sum⟩ :=
      exists_nonneg_coords_of_mem_leviRoots_pos b hJ hγJ hβpos
    have hγ_eq : P.root γ = ∑ t ∈ J, d t • P.root (P.weylGroupToPerm w t) := by
      have hw : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ γ) = γ := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      calc
        P.root γ = P.root (P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ γ)) := by rw [hw]
        _ = w • P.root (P.weylGroupToPerm w⁻¹ γ) := (P.weylGroup_apply_root w _).symm
        _ = ∑ t ∈ J, d t • P.root (P.weylGroupToPerm w t) := by
              rw [hd_sum, weyl_smul_sum]
    have hmem_each : ∀ t ∈ J, 0 < d t → P.weylGroupToPerm w t ∈ intersectType P I J w := by
      intro t ht hdt
      have hwt_pos : ∀ r ∈ J, b.IsPos (P.weylGroupToPerm w r) := hred.2
      have hcoords : ∀ r ∈ J, ∃ e : ι → ℤ, (∀ s ∈ b.support, 0 ≤ e s) ∧
          P.root (P.weylGroupToPerm w r) = ∑ s ∈ b.support, e s • P.root s :=
        fun r hr => exists_nonneg_coords_of_isPos b (hwt_pos r hr)
      classical
      let e : ι → ι → ℤ := fun r =>
        if hr : r ∈ J then (hcoords r hr).choose else 0
      have he_nn : ∀ r ∈ J, ∀ s ∈ b.support, 0 ≤ e r s := by
        intro r hr s hs
        simp only [e, hr, ↓reduceDIte]
        exact (hcoords r hr).choose_spec.1 s hs
      have he_sum : ∀ r ∈ J, P.root (P.weylGroupToPerm w r) =
          ∑ s ∈ b.support, e r s • P.root s := by
        intro r hr
        simp only [e, hr, ↓reduceDIte]
        exact (hcoords r hr).choose_spec.2
      obtain ⟨cI, hcI_sum⟩ := (leviRoots_iff_sum I γ).mp hγI
      let cSupp : ι → ℤ := fun s => if s ∈ I then cI s else 0
      have hcSupp_sum : P.root γ = ∑ s ∈ b.support, cSupp s • P.root s := by
        rw [hcI_sum, ← Finset.sum_subset hI]
        · exact Finset.sum_congr rfl fun s hs => by simp [cSupp, hs]
        · intro s _ hs; simp [cSupp, hs]
      have hdouble : P.root γ =
          ∑ s ∈ b.support, (∑ r ∈ J, d r * e r s) • P.root s := by
        rw [hγ_eq]
        calc
          ∑ r ∈ J, d r • P.root (P.weylGroupToPerm w r)
              = ∑ r ∈ J, d r • ∑ s ∈ b.support, e r s • P.root s :=
                Finset.sum_congr rfl fun r hr => by rw [he_sum r hr]
          _ = ∑ r ∈ J, ∑ s ∈ b.support, (d r * e r s) • P.root s :=
                Finset.sum_congr rfl fun r _ => by
                  rw [Finset.smul_sum]
                  exact Finset.sum_congr rfl fun s _ => (mul_smul (d r) (e r s) (P.root s)).symm
          _ = ∑ s ∈ b.support, ∑ r ∈ J, (d r * e r s) • P.root s := Finset.sum_comm
          _ = ∑ s ∈ b.support, (∑ r ∈ J, d r * e r s) • P.root s :=
                Finset.sum_congr rfl fun s _ => by rw [Finset.sum_smul]
      have hcoeff_eq := coord_eq_of_sum_eq b (hdouble.symm.trans hcSupp_sum)
      have het_zero : ∀ s ∈ b.support, s ∉ I → e t s = 0 := by
        intro s hs hsI
        have hsum0 : ∑ r ∈ J, d r * e r s = 0 := by
          have := hcoeff_eq s hs
          simp only [cSupp, hsI, ↓reduceIte] at this
          exact this
        have hterm0 : d t * e t s = 0 := by
          have hle := Finset.single_le_sum (f := fun r => d r * e r s)
            (fun r hr => mul_nonneg (hd_nn r hr) (he_nn r hr s hs)) ht
          have hge : 0 ≤ d t * e t s := mul_nonneg (hd_nn t ht) (he_nn t ht s hs)
          omega
        exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hdt)
      have hwt_I : P.root (P.weylGroupToPerm w t) = ∑ s ∈ I, e t s • P.root s := by
        rw [he_sum t ht, ← Finset.sum_subset hI]
        intro s hs hsI
        rw [het_zero s hs hsI, zero_smul]
      have ht_back : P.root t = ∑ s ∈ I, e t s • P.root (P.weylGroupToPerm w⁻¹ s) := by
        have hwinv : P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w t) = t := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        calc
          P.root t = P.root (P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w t)) := by rw [hwinv]
          _ = w⁻¹ • P.root (P.weylGroupToPerm w t) := (P.weylGroup_apply_root w⁻¹ _).symm
          _ = ∑ s ∈ I, e t s • P.root (P.weylGroupToPerm w⁻¹ s) := by
                rw [hwt_I, weyl_smul_sum]
      have hht1 : (1 : ℤ) = ∑ s ∈ I, e t s * b.height (P.weylGroupToPerm w⁻¹ s) := by
        rw [← b.height_one_of_mem_support (hJ ht)]
        exact height_sum_zsmul b ht_back
      have hex_s : ∃ s₀ ∈ I, 0 < e t s₀ := by
        by_contra! hall
        have h0 : ∀ s ∈ I, e t s = 0 := fun s hs => le_antisymm (hall s hs) (he_nn t ht s (hI hs))
        apply P.ne_zero (P.weylGroupToPerm w t)
        rw [hwt_I]
        exact Finset.sum_eq_zero fun s hs => by rw [h0 s hs, zero_smul]
      obtain ⟨s₀, hs₀, hes₀⟩ := hex_s
      have hht_ge1 : ∀ s ∈ I, 1 ≤ b.height (P.weylGroupToPerm w⁻¹ s) := fun s hs =>
        b.isPos_iff.mp (hred.1 s hs)
      have hterm_ge : ∀ s ∈ I, e t s ≤ e t s * b.height (P.weylGroupToPerm w⁻¹ s) := by
        intro s hs
        have hnn := he_nn t ht s (hI hs)
        have h1 := hht_ge1 s hs
        nlinarith
      have hsum_le1 : ∑ s ∈ I, e t s ≤ 1 := by
        rw [hht1]
        exact Finset.sum_le_sum hterm_ge
      have hes₀_eq1 : e t s₀ = 1 := by
        have hle := Finset.single_le_sum (f := fun s => e t s)
          (fun s hs => he_nn t ht s (hI hs)) hs₀
        omega
      have hother0 : ∀ s ∈ I, s ≠ s₀ → e t s = 0 := by
        intro s hs hne
        have hnn := he_nn t ht s (hI hs)
        have h2 : e t s₀ + e t s ≤ ∑ r ∈ I, e t r := by
          have hsub : ({s₀, s} : Finset ι) ⊆ I := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          calc
            e t s₀ + e t s = ∑ r ∈ ({s₀, s} : Finset ι), e t r := by
              rw [Finset.sum_pair hne.symm]
            _ ≤ ∑ r ∈ I, e t r := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun r hr _ => he_nn t ht r (hI hr))
        omega
      have hwt_eq : P.weylGroupToPerm w t = s₀ := by
        apply P.root.injective
        rw [hwt_I, Finset.sum_eq_single s₀]
        · rw [hes₀_eq1, one_smul]
        · intro s hs hne; rw [hother0 s hs hne, zero_smul]
        · intro hnot; exact absurd hs₀ hnot
      rw [hwt_eq]
      simp only [intersectType, Finset.mem_filter]
      refine ⟨hs₀, ?_⟩
      have hinv : P.weylGroupToPerm w⁻¹ s₀ = t := by
        rw [← hwt_eq, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Equiv.Perm.one_apply]
      rw [hinv]
      exact ht
    change P.root γ ∈ Submodule.span ℤ (P.root '' (intersectType P I J w : Set ι))
    rw [hγ_eq]
    refine Submodule.sum_mem _ fun t ht => ?_
    by_cases hdt : 0 < d t
    · exact Submodule.smul_mem _ (d t)
        (Submodule.subset_span ⟨P.weylGroupToPerm w t, hmem_each t ht hdt, rfl⟩)
    · have hd0 : d t = 0 := le_antisymm (by omega) (hd_nn t ht)
      rw [hd0, zero_smul]
      exact Submodule.zero_mem _
  · intro hα
    obtain ⟨f, hf⟩ := (leviRoots_iff_sum (intersectType P I J w) α).mp hα
    constructor
    · change P.root α ∈ Submodule.span ℤ (P.root '' (I : Set ι))
      rw [hf]
      refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ (f s) ?_
      have hsI : s ∈ I := by simp only [intersectType, Finset.mem_filter] at hs; exact hs.1
      exact Submodule.subset_span ⟨s, hsI, rfl⟩
    · change P.root (P.weylGroupToPerm w⁻¹ α) ∈ Submodule.span ℤ (P.root '' (J : Set ι))
      rw [← P.weylGroup_apply_root w⁻¹ α, hf, weyl_smul_sum]
      refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ (f s) ?_
      have hsJ : P.weylGroupToPerm w⁻¹ s ∈ J := by simp only [intersectType, Finset.mem_filter] at hs; exact hs.2
      exact Submodule.subset_span ⟨P.weylGroupToPerm w⁻¹ s, hsJ, rfl⟩

private theorem flagDim_add_posLevi [Fintype ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base) (K : Finset ι) :
    flagDim b K + (posLeviFinset b K).card = (posRootFinset b).card := by
  classical
  let _ := P.indexNeg
  have hbij : flagDim b K = (posRootFinset b \ posLeviFinset b K).card := by
    unfold flagDim posRootFinset posLeviFinset
    refine Finset.card_bij (fun α _ => -α) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, parabolicRoots, Set.mem_ofPred_eq,
        not_or] at hα
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(not_isPos_iff_isPos_neg b α).mp hα.1, ?_⟩
      intro ⟨_, hlevi⟩
      exact hα.2 ((leviRoots_neg K α).mp hlevi)
    · intro α₁ _ α₂ _ h
      exact neg_injective h
    · intro β hβ
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      refine ⟨-β, ?_, neg_neg β⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, parabolicRoots, Set.mem_ofPred_eq,
        not_or]
      refine ⟨?_, ?_⟩
      · intro hpos
        have := (not_isPos_iff_isPos_neg b β).mpr hpos
        exact this hβ.1
      · intro hlevi
        exact hβ.2 ⟨hβ.1, (leviRoots_neg K β).mp hlevi⟩
  have hsub : posLeviFinset b K ⊆ posRootFinset b := by
    intro α hα
    simp only [posLeviFinset, posRootFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    exact hα.1
  rw [hbij, Finset.card_sdiff_add_card_eq_card hsub]

private theorem orbitDim_eq [Fintype ι] [DecidableEq ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {I J : Finset ι} (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    {w : P.weylGroup} (hred : IsDoubleReduced b I J w) :
    orbitDim b I J w = weylLength b w + flagDim b (intersectType P I J w) := by
  classical
  let _ := P.indexNeg
  let S := Finset.univ.filter fun α : ι =>
    ¬ (α ∈ parabolicRoots b I ∧ P.weylGroupToPerm w⁻¹ α ∈ parabolicRoots b J)
  let Spos := Finset.univ.filter fun α : ι => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α)
  let Sneg := Finset.univ.filter fun α : ι => α ∉ parabolicRoots b (intersectType P I J w)
  have hS_eq : S = Spos ∪ Sneg := by
    ext α
    simp only [S, Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    change ¬((b.IsPos α ∨ α ∈ leviRoots P I) ∧
        (b.IsPos (P.weylGroupToPerm w⁻¹ α) ∨ P.weylGroupToPerm w⁻¹ α ∈ leviRoots P J)) ↔
      (b.IsPos α ∧ ¬b.IsPos (P.weylGroupToPerm w⁻¹ α)) ∨
        ¬(b.IsPos α ∨ α ∈ leviRoots P (intersectType P I J w))
    by_cases hpos : b.IsPos α
    · simp only [hpos, true_or, true_and, not_or, not_true_eq_false, or_false]
      constructor
      · intro h; exact h.1
      · intro hnot
        refine ⟨hnot, ?_⟩
        intro hleviJ
        have hpos_neg : b.IsPos (-(P.weylGroupToPerm w⁻¹ α)) :=
          (not_isPos_iff_isPos_neg b _).mp hnot
        have hlevi_neg : -(P.weylGroupToPerm w⁻¹ α) ∈ leviRoots P J :=
          (leviRoots_neg J _).mpr hleviJ
        have hw_pos := isPos_of_mem_leviRoots_reduced b hJ hred.2 hlevi_neg hpos_neg
        rw [weyl_perm_neg, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply] at hw_pos
        exact ((not_isPos_iff_isPos_neg b α).mpr hw_pos) hpos
    · simp only [hpos, false_or, false_and]
      constructor
      · intro h hK
        have ⟨hIα, hJα⟩ := (kilmoyer_roots b hI hJ hred α).mpr hK
        exact h ⟨hIα, Or.inr hJα⟩
      · intro hnotK ⟨hIα, hJpar⟩
        rcases hJpar with hJpos | hJlevi
        · have hpos_neg : b.IsPos (-α) := (not_isPos_iff_isPos_neg b α).mp hpos
          have hI_neg : (-α) ∈ leviRoots P I := (leviRoots_neg I α).mpr hIα
          have hwinv_pos := isPos_of_mem_leviRoots_reduced b hI hred.1 hI_neg hpos_neg
          rw [weyl_perm_neg] at hwinv_pos
          exact ((not_isPos_iff_isPos_neg b _).mpr hwinv_pos) hJpos
        · exact hnotK ((kilmoyer_roots b hI hJ hred α).mp ⟨hIα, hJlevi⟩)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, parabolicRoots,
      Set.mem_ofPred_eq, not_or] at h1 h2
    exact h2.1 h1.1
  have hcard : S.card = Spos.card + Sneg.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj]
  have h1 : orbitDim b I J w = S.card := by
    unfold orbitDim; congr 1; exact Finset.filter_congr_decidable _ _ _
  have h2 : weylLength b w = Spos.card := by
    unfold weylLength; congr 1; exact Finset.filter_congr_decidable _ _ _
  have h3 : flagDim b (intersectType P I J w) = Sneg.card := by
    unfold flagDim; congr 1; exact Finset.filter_congr_decidable _ _ _
  rw [h1, h2, h3]
  exact hcard

private theorem orbitDim_le_add_flagDim [Fintype ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    (I J : Finset ι) (w : P.weylGroup) :
    orbitDim b I J w ≤ flagDim b I + flagDim b J := by
  classical
  let S := Finset.univ.filter fun α : ι =>
    ¬ (α ∈ parabolicRoots b I ∧ P.weylGroupToPerm w⁻¹ α ∈ parabolicRoots b J)
  let A := Finset.univ.filter fun α : ι => α ∉ parabolicRoots b I
  let B := Finset.univ.filter fun α : ι => P.weylGroupToPerm w⁻¹ α ∉ parabolicRoots b J
  let B' := Finset.univ.filter fun α : ι => α ∉ parabolicRoots b J
  have hsub : S ⊆ A ∪ B := by
    intro α hα
    simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or] at hα ⊢
    exact hα
  have hB : B.card = B'.card := by
    refine Finset.card_bij (fun α _ => P.weylGroupToPerm w⁻¹ α) ?_ ?_ ?_
    · intro α hα
      simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα
    · intro α₁ _ α₂ _ h
      exact (P.weylGroupToPerm w⁻¹).injective h
    · intro β hβ
      refine ⟨P.weylGroupToPerm w β, ?_, ?_⟩
      · simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        exact hβ
      · rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have h1 : orbitDim b I J w = S.card := by unfold orbitDim; congr 1; exact Finset.filter_congr_decidable _ _ _
  have h2 : flagDim b I = A.card := by unfold flagDim; congr 1; exact Finset.filter_congr_decidable _ _ _
  have h3 : flagDim b J = B'.card := by unfold flagDim; congr 1; exact Finset.filter_congr_decidable _ _ _
  rw [h1, h2, h3, ← hB]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)

private theorem flagDim_empty [Fintype ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base) :
    flagDim b ∅ = (posRootFinset b).card := by
  have h := flagDim_add_posLevi b ∅
  have h0 : (posLeviFinset b ∅).card = 0 := by
    rw [Finset.card_eq_zero]
    ext α
    simp only [posLeviFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro _ hlevi
    change P.root α ∈ Submodule.span ℤ (P.root '' ((∅ : Finset ι) : Set ι)) at hlevi
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hlevi
    exact P.ne_zero α hlevi
  omega

private theorem isDoubleReduced_one [CharZero R] {P : RootPairing ι R M N} (b : P.Base)
    {I J : Finset ι} (hI : I ⊆ b.support) (hJ : J ⊆ b.support) :
    IsDoubleReduced b I J 1 := by
  constructor
  · intro α hα
    simp only [inv_one, map_one, Equiv.Perm.one_apply]
    rw [b.isPos_iff, b.height_one_of_mem_support (hI hα)]
    omega
  · intro β hβ
    simp only [map_one, Equiv.Perm.one_apply]
    rw [b.isPos_iff, b.height_one_of_mem_support (hJ hβ)]
    omega

private theorem weylLength_one [Fintype ι] [CharZero R] {P : RootPairing ι R M N} (b : P.Base) :
    weylLength b 1 = 0 := by
  unfold weylLength
  rw [Finset.card_eq_zero]
  ext α
  simp

private theorem intersectType_one [DecidableEq ι] (P : RootPairing ι R M N) (I J : Finset ι) :
    intersectType P I J 1 = I ∩ J := by
  ext α
  simp [intersectType]

end MainTheorems

end OMA.P_mo_426101

theorem OMA.solution : type_of% @OMA.S_mo_426101.main := by
  intro ι R M N _ _ _ _ _ _ _ _ P b I J hI hJ
  refine ⟨?_, ?_, ?_⟩
  · intro w hred
    have hkil := OMA.P_mo_426101.kilmoyer_roots b hI hJ hred
    have horb := OMA.P_mo_426101.orbitDim_eq b hI hJ hred
    have hflag := OMA.P_mo_426101.flagDim_add_posLevi b (intersectType P I J w)
    have hle := OMA.P_mo_426101.orbitDim_le_add_flagDim b I J w
    refine ⟨hkil, horb, by omega, by omega, hle⟩
  · intro w
    have hred0 : IsDoubleReduced b ∅ ∅ w := ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
    have horb0 := OMA.P_mo_426101.orbitDim_eq b (Finset.empty_subset _) (Finset.empty_subset _) hred0
    have hinter0 : intersectType P ∅ ∅ w = ∅ := by simp [intersectType]
    rw [hinter0, OMA.P_mo_426101.flagDim_empty b] at horb0
    exact ⟨hred0, horb0⟩
  · have hred1 := OMA.P_mo_426101.isDoubleReduced_one b hI hJ
    have hlen1 := OMA.P_mo_426101.weylLength_one b
    have horb1 := OMA.P_mo_426101.orbitDim_eq b hI hJ hred1
    rw [hlen1, zero_add, OMA.P_mo_426101.intersectType_one] at horb1
    exact ⟨hred1, hlen1, horb1⟩
