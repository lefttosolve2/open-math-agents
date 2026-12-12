import OMAStatements.S_mo_292721

/-!
# A reduction of MathOverflow 292721

The conclusion is proved here when the commutator subgroup is nilpotent,
when a nilpotent normal subgroup supplements H, and for solvable groups whose
maximal overgroups of H all have the same normal core. The two remaining
steps separate the solvable case with distinct cores from the nonsolvable case.

In the metabelian case, intersect selected maximal overgroups to get a common
supplement and a vector detecting its action. The double-coset condition then
lets a relative generator be adjusted by H so that it centralizes the normal
layer modulo all the resulting kernels. The general nilpotent-derived case
factors out the second derived subgroup and applies that result.

Source: https://mathoverflow.net/questions/292721
Credit: @sunidhiashtekar
-/

open scoped Pointwise commutatorElement
open OMA.S_mo_292721

namespace OMA.R_mo_292721_R2


section DoubleCosets

variable {G : Type} [Group G] {H K L : Subgroup G}

private theorem mul_overgroup (h : H ≤ L) : (H : Set G) * (L : Set G) = L := by
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact L.mul_mem (h hu) hv
  · intro hx
    exact Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul x⟩

/-- Under the double-coset hypothesis, a mixed double coset only depends on
its two subgroups through their product. -/
private theorem double_coset_collapse (hc : DoubleCosetCond H) (hK : H ≤ K) (hL : H ≤ L) (g : G) :
    (K : Set G) * {g} * (L : Set G) = (H : Set G) * {g} * ((K : Set G) * (L : Set G)) := by
  calc
    _ = ((K : Set G) * {g} * (H : Set G)) * (L : Set G) := by
      rw [mul_assoc ((K : Set G) * {g}), mul_overgroup hL]
    _ = _ := by rw [hc K hK g, mul_assoc ((H : Set G) * {g})]

/-- In particular, `H` and `K` have the same orbit on every coset `gK`. -/
private theorem same_orbit_coset (hc : DoubleCosetCond H) (hK : H ≤ K) (g : G) :
    (K : Set G) * {g} * (K : Set G) = (H : Set G) * {g} * (K : Set G) := by
  rw [double_coset_collapse hc hK hK, mul_overgroup (le_refl K)]

/-- Every intermediate group between `H` and `K` has the same coset orbits as `K`. -/
private theorem same_orbit_intermediate (hc : DoubleCosetCond H) (hL : H ≤ L) (hLK : L ≤ K) (g : G) :
    (L : Set G) * {g} * (K : Set G) = (K : Set G) * {g} * (K : Set G) := by
  apply Set.Subset.antisymm
  · exact Set.mul_subset_mul (Set.mul_subset_mul hLK (Set.Subset.rfl)) (Set.Subset.rfl)
  · rw [same_orbit_coset hc (hL.trans hLK) g]
    exact Set.mul_subset_mul (Set.mul_subset_mul hL (Set.Subset.rfl)) (Set.Subset.rfl)

end DoubleCosets

section NilpotentSupplement

variable {G : Type} [Group G] {H N K : Subgroup G}

/-- For a normal subgroup satisfying the normalizer condition, intersection
with a maximal subgroup not containing it is normal in the ambient group. -/
private theorem intersection_normal_of_normalizer_condition [N.Normal] (hn : NormalizerCondition N)
    (hK : IsCoatom K) (hNK : ¬ N ≤ K) : (N ⊓ K).Normal := by
  have hD : K.subgroupOf N < ⊤ := lt_top_iff_ne_top.mpr (fun h => hNK (Subgroup.subgroupOf_eq_top.mp h))
  obtain ⟨a, ha, haK⟩ := SetLike.exists_of_lt (hn _ hD)
  have haD : (a : G) ∈ Subgroup.normalizer (N ⊓ K : Subgroup G) := by
    change a ∈ (Subgroup.normalizer (N ⊓ K : Subgroup G)).subgroupOf N
    rw [Subgroup.subgroupOf_normalizer_eq inf_le_left, Subgroup.inf_subgroupOf_left]
    exact ha
  have hKD : K ≤ Subgroup.normalizer (N ⊓ K : Subgroup G) :=
    Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mp (inferInstance : (N.subgroupOf K).Normal)
  apply Subgroup.normalizer_eq_top_iff.mp
  apply hK.2
  exact lt_of_le_of_ne hKD (fun h => haK (show (a : G) ∈ K from h.symm ▸ haD))

/-- The full relative conclusion holds if `H` together with a normal subgroup
satisfying the normalizer condition factors the group. -/
private theorem relative_generator_of_normalizer_supplement [Finite G] [N.Normal]
    (hn : NormalizerCondition N) (hNH : N ⊔ H = ⊤)
    (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) :
    ∃ y : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * y * g⁻¹) = ⊤ := by
  obtain ⟨x, hx⟩ := hgen
  have hxprod : x ∈ (N : Set G) * (H : Set G) := by
    rw [← Subgroup.normal_mul, hNH]
    exact Subgroup.mem_top x
  obtain ⟨n, hnN, h, hh, rfl⟩ := Set.mem_mul.mp hxprod
  have hnH : H ⊔ Subgroup.zpowers n = ⊤ := by
    let J := H ⊔ Subgroup.zpowers n
    have hhJ : h ∈ J := (show H ≤ J from le_sup_left) hh
    have hnJ : n ∈ J := (show Subgroup.zpowers n ≤ J from le_sup_right) (Subgroup.mem_zpowers _)
    have hle : H ⊔ Subgroup.zpowers (n * h) ≤ J := sup_le le_sup_left
      (Subgroup.zpowers_le.mpr (J.mul_mem hnJ hhJ))
    exact top_unique (hx ▸ hle)
  refine ⟨n, fun g => ?_⟩
  by_contra hproper
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  have hHK : H ≤ K := le_sup_left.trans hle
  have hNK : ¬ N ≤ K := fun h => hK.1 (top_unique (hNH ▸ sup_le h hHK))
  have hpow : Subgroup.zpowers (g * n * g⁻¹) ≤ K := le_sup_right.trans hle
  have hgK := hpow (Subgroup.mem_zpowers _)
  have hgN := Subgroup.Normal.conj_mem (inferInstance : N.Normal) n hnN g
  have hD := intersection_normal_of_normalizer_condition hn hK hNK
  have hback := hD.conj_mem (g * n * g⁻¹) ⟨hgN, hgK⟩ g⁻¹
  have hnD : n ∈ N ⊓ K := by
    convert hback using 1
    group
  exact hK.1 (top_unique (hnH ▸ sup_le hHK (Subgroup.zpowers_le.mpr hnD.2)))

/-- The nilpotent-supplement case needs no double-coset hypothesis. -/
private theorem relative_generator_of_nilpotent_supplement [Finite G] [N.Normal] [Group.IsNilpotent N]
    (hNH : N ⊔ H = ⊤) (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) :
    ∃ y : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * y * g⁻¹) = ⊤ :=
  relative_generator_of_normalizer_supplement Group.normalizerCondition_of_isNilpotent hNH hgen

end NilpotentSupplement

section CommonCoreSolvable

variable {G : Type} [Group G] {H C N K : Subgroup G}

private theorem intersection_normal_of_commutator_le [N.Normal]
    (hNK : N ⊔ K = ⊤) (hcomm : ⁅N, N⁆ ≤ K) : (N ⊓ K).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hNK]
  apply sup_le
  · apply Subgroup.le_normalizer_iff.mpr
    intro a ha b hb
    refine ⟨Subgroup.Normal.conj_mem inferInstance b hb.1 a, ?_⟩
    have h : ⁅a, b⁆ ∈ K := hcomm (Subgroup.commutator_mem_commutator ha hb.1)
    have hprod := K.mul_mem h hb.2
    rw [show ⁅a, b⁆ * b = a * b * a⁻¹ by rw [commutatorElement_def]; group] at hprod
    exact hprod
  · apply Subgroup.le_normalizer_iff.mpr
    intro a ha b hb
    exact ⟨Subgroup.Normal.conj_mem inferInstance b hb.1 a, K.mul_mem (K.mul_mem ha hb.2) (K.inv_mem ha)⟩

private theorem no_mem_coatom_from_abelian_layer [N.Normal] (hK : IsCoatom K)
    (hcomm : ⁅N, N⁆ ≤ K) (hne : ¬ N ≤ K.normalCore) : N ⊓ K ≤ K.normalCore := by
  have hNK : ¬ N ≤ K := fun h => hne (Subgroup.normal_le_normalCore.mpr h)
  have hjoin : N ⊔ K = ⊤ := by
    apply hK.2
    exact lt_of_le_of_ne le_sup_right (fun h => hNK (h ▸ le_sup_left))
  let _ : (N ⊓ K).Normal := intersection_normal_of_commutator_le hjoin hcomm
  exact Subgroup.normal_le_normalCore.mpr inf_le_right

/-- A normal layer with commutator in a common core gives a simultaneous
 derangement for every maximal overgroup sharing that core. -/
private theorem common_core_from_normal_layer [Finite G] [C.Normal] [N.Normal]
    (hcomm : ⁅N, N⁆ ≤ C) (hne : ¬ N ≤ C)
    (hcore : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K.normalCore = C) :
    ∃ z : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * z * g⁻¹) = ⊤ := by
  classical
  have hchoose : ∃ z : G, z ∈ N ∧ z ∉ C := by
    by_contra! hall
    exact hne (fun z hz => hall z hz)
  obtain ⟨z, hzN, hzC⟩ := hchoose
  refine ⟨z, fun g => ?_⟩
  by_contra hproper
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  have hKC := hcore K hK (le_sup_left.trans hle)
  have hpow : Subgroup.zpowers (g * z * g⁻¹) ≤ K := le_sup_right.trans hle
  have hgK := hpow (Subgroup.mem_zpowers _)
  have hgN := Subgroup.Normal.conj_mem (inferInstance : N.Normal) z hzN g
  have hinf := no_mem_coatom_from_abelian_layer hK (hcomm.trans (hKC ▸ K.normalCore_le)) (by rwa [hKC])
  have hgC : g * z * g⁻¹ ∈ C := hKC ▸ hinf ⟨hgN, hgK⟩
  have hback := Subgroup.Normal.conj_mem (inferInstance : C.Normal) _ hgC g⁻¹
  apply hzC
  convert hback using 1
  group

/-- The common-core case of the registered conclusion for solvable groups.
 The last derived subgroup outside the core supplies the element. -/
private theorem common_core_solvable [Finite G] [Group.IsSolvable G]
    (hH : H ≠ ⊤) (hcore : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K.normalCore = C) :
    ∃ z : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * z * g⁻¹) = ⊤ := by
  classical
  obtain ⟨K, hK, hHK⟩ := (eq_top_or_exists_le_coatom _).resolve_left hH
  have hKC := hcore K hK hHK
  let _ : C.Normal := hKC ▸ K.normalCore_normal
  have hC : C ≠ ⊤ := fun h => hK.1 (top_unique (by rw [← h, ← hKC]; exact K.normalCore_le))
  have hbounded : ∃ n : ℕ, derivedSeries G n ≤ C := by
    obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
    exact ⟨n, by rw [hn]; exact bot_le⟩
  have hlast : ∃ k : ℕ, Nat.find hbounded = k + 1 := by
    have hne : Nat.find hbounded ≠ 0 := by
      intro heq
      have h := Nat.find_spec hbounded
      rw [heq, derivedSeries_zero] at h
      exact hC (top_unique h)
    exact ⟨Nat.find hbounded - 1, by omega⟩
  obtain ⟨k, hk⟩ := hlast
  let N := derivedSeries G k
  let _ : N.Normal := derivedSeries_normal G k
  have hcomm : ⁅N, N⁆ ≤ C := by
    have h := Nat.find_spec hbounded
    rw [hk, derivedSeries_succ] at h
    exact h
  have hne : ¬ N ≤ C := Nat.find_min hbounded (by omega)
  exact common_core_from_normal_layer hcomm hne hcore

end CommonCoreSolvable

section Metabelian

variable {G : Type} [Group G] {H N D K : Subgroup G}

private theorem supplement_product [N.Normal] (hK : IsCoatom K) (hNK : ¬ N ≤ K) :
    (N : Set G) * (K : Set G) = Set.univ := by
  have hNK' : N ⊔ K = ⊤ := by
    apply hK.2
    exact lt_of_le_of_ne le_sup_right (fun h => hNK (h ▸ le_sup_left))
  rw [← Subgroup.normal_mul, hNK']
  rfl

private theorem normal_intersection_abelian [N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, Commute a b) (hK : IsCoatom K) (hNK : ¬ N ≤ K) : (N ⊓ K).Normal := by
  have hNK' : N ⊔ K = ⊤ := by
    apply hK.2
    exact lt_of_le_of_ne le_sup_right (fun h => hNK (h ▸ le_sup_left))
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hNK']
  apply sup_le
  · apply Subgroup.le_normalizer_iff.mpr
    intro a ha b hb
    have h : a * b * a⁻¹ = b := by rw [(hab a ha b hb.1).eq, mul_assoc, mul_inv_cancel, mul_one]
    rwa [h]
  · exact Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mp (inferInstance : (N.subgroupOf K).Normal)

private theorem commute_quotient_iff [D.Normal] (u v : G) :
    Commute (QuotientGroup.mk' D u) (QuotientGroup.mk' D v) ↔ ⁅u, v⁆ ∈ D := by
  change (QuotientGroup.mk' D u * QuotientGroup.mk' D v =
    QuotientGroup.mk' D v * QuotientGroup.mk' D u) ↔ _
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact QuotientGroup.eq_one_iff _

private theorem mem_fixedIn_iff [D.Normal] (g v : G) :
    v ∈ (N ⊓ (Subgroup.centralizer ({QuotientGroup.mk' D g} : Set (G ⧸ D))).comap (QuotientGroup.mk' D)) ↔ v ∈ N ∧ ⁅g, v⁆ ∈ D := by
  change (v ∈ N ∧ QuotientGroup.mk' D v ∈ Subgroup.centralizer {QuotientGroup.mk' D g}) ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact and_congr_right (fun _ => Iff.trans eq_comm (commute_quotient_iff g v))

/-- On an abelian normal layer with abelian action, the fixed subspace modulo
 a normal subgroup is itself normal in the ambient group. -/
private theorem fixedIn_normal [N.Normal] [D.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, Commute a b)
    (hmet : ∀ a b : G, ⁅a, b⁆ ∈ N) (g : G) : ((N ⊓ (Subgroup.centralizer ({QuotientGroup.mk' D g} : Set (G ⧸ D))).comap (QuotientGroup.mk' D))).Normal := by
  constructor
  intro v hv a
  rw [mem_fixedIn_iff] at hv ⊢
  refine ⟨Subgroup.Normal.conj_mem inferInstance v hv.1 a, ?_⟩
  rw [← commute_quotient_iff] at hv ⊢
  let π := QuotientGroup.mk' D
  let k := ⁅a⁻¹, g⁆
  have hkv : Commute (π k) (π v) := (hab _ (hmet _ _) _ hv.1).map π
  have hg' : a⁻¹ * g * a = k * g := by dsimp [k]; rw [commutatorElement_def]; group
  have hi : Commute (π (a⁻¹ * g * a)) (π v) := by
    rw [hg', map_mul]
    exact hkv.mul_left hv.2
  change π (a⁻¹ * g * a) * π v = π v * π (a⁻¹ * g * a) at hi
  change π g * π (a * v * a⁻¹) = π (a * v * a⁻¹) * π g
  have hconj := congrArg (fun t : G ⧸ D => π a * t * (π a)⁻¹) hi
  simp only [map_mul, map_inv] at hconj ⊢
  calc
    _ = π a * ((π a)⁻¹ * π g * π a * π v) * (π a)⁻¹ := by group
    _ = π a * (π v * ((π a)⁻¹ * π g * π a)) * (π a)⁻¹ := hconj
    _ = _ := by group

private theorem commutator_detector_coatom [N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, Commute a b) (hmet : ∀ a b : G, ⁅a, b⁆ ∈ N)
    (hK : IsCoatom K) (hNK : ¬ N ≤ K) {v g : G} (hvN : v ∈ N) (hvK : v ∉ K)
    (hgv : ⁅g, v⁆ ∈ N ⊓ K) : ∀ w ∈ N, ⁅g, w⁆ ∈ N ⊓ K := by
  let D := N ⊓ K
  let _ : D.Normal := normal_intersection_abelian hab hK hNK
  let F := (N ⊓ (Subgroup.centralizer ({QuotientGroup.mk' D g} : Set (G ⧸ D))).comap (QuotientGroup.mk' D))
  let _ : F.Normal := fixedIn_normal hab hmet g
  have hvF : v ∈ F := (mem_fixedIn_iff g v).mpr ⟨hvN, hgv⟩
  have hKsup : (F : Set G) * (K : Set G) = Set.univ := supplement_product hK (fun h => hvK (h hvF))
  have hDF : D ≤ F := by
    intro u hu
    apply (mem_fixedIn_iff g u).mpr
    exact ⟨hu.1, (Subgroup.commutator_le_right ⊤ D) (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hu)⟩
  intro w hw
  obtain ⟨f, hf, k, hk, he⟩ := Set.mem_mul.mp (show w ∈ (F : Set G) * (K : Set G) by simp [hKsup])
  have hfN : f ∈ N := ((mem_fixedIn_iff g f).mp hf).1
  have hkN : k ∈ N := (N.mul_mem_cancel_left hfN).mp (he ▸ hw)
  exact ((mem_fixedIn_iff g w).mp (he ▸ F.mul_mem hf (hDF ⟨hkN, hk⟩))).2

private theorem detects_from_vmul_mod [D.Normal] {v d g : G} (hd : d ∈ D)
    (h : ⁅g, v * d⁆ ∈ D) : ⁅g, v⁆ ∈ D := by
  rw [← commute_quotient_iff] at h ⊢
  rw [map_mul, show QuotientGroup.mk' D d = 1 from (QuotientGroup.eq_one_iff d).mpr hd,
    mul_one] at h
  exact h

private theorem extend_supplement [N.Normal] {T : Subgroup G} [(N ⊓ T).Normal]
    (hNT : (N : Set G) * (T : Set G) = Set.univ) (hK : IsCoatom K) (hDK : ¬ N ⊓ T ≤ K) :
    (N : Set G) * ((T ⊓ K : Subgroup G) : Set G) = Set.univ := by
  have hprod := supplement_product hK hDK
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro g _
  obtain ⟨n, hn, t, ht, he⟩ := Set.mem_mul.mp (show g ∈ (N : Set G) * (T : Set G) by simp [hNT])
  obtain ⟨d, hd, k, hk, hdke⟩ := Set.mem_mul.mp
    (show t ∈ ((N ⊓ T : Subgroup G) : Set G) * (K : Set G) by rw [hprod]; exact Set.mem_univ t)
  have hkT : k ∈ T := (T.mul_mem_cancel_left hd.2).mp (hdke ▸ ht)
  exact Set.mem_mul.mpr ⟨n * d, N.mul_mem hn hd.1, k, ⟨hkT, hk⟩, by rw [mul_assoc, hdke, he]⟩

private theorem detector_supplement [N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, Commute a b) (hmet : ∀ a b : G, ⁅a, b⁆ ∈ N)
    (s : Finset (Subgroup G))
    (hs : ∀ K ∈ s, IsCoatom K ∧ H ≤ K ∧ ¬ N ≤ K) :
    ∃ (T : Subgroup G) (v : G), H ≤ T ∧ (N : Set G) * (T : Set G) = Set.univ ∧
      v ∈ N ∧ (N ⊓ T).Normal ∧ (∀ K ∈ s, N ⊓ T ≤ K) ∧ (∀ g : G, ⁅g, v⁆ ∈ N ⊓ T → ∀ w ∈ N, ⁅g, w⁆ ∈ N ⊓ T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have ht : (N : Set G) * ((⊤ : Subgroup G) : Set G) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro g _
      exact Set.mem_mul.mpr ⟨1, N.one_mem, g, Subgroup.mem_top g, one_mul g⟩
    refine ⟨⊤, 1, le_top, ht, N.one_mem, by simpa, by simp, ?_⟩
    intro g _ w hw
    rw [inf_top_eq]
    exact (Subgroup.commutator_le_right ⊤ N) (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hw)
  | @insert K s hk ih =>
    obtain ⟨T, v, hHT, hNT, hv, hnormal, hsold, hdet⟩ := ih (fun L hL => hs L (Finset.mem_insert_of_mem hL))
    obtain ⟨hK, hHK, hNK⟩ := hs K (Finset.mem_insert_self _ _)
    let _ : (N ⊓ T).Normal := hnormal
    by_cases he : N ⊓ T ≤ K
    · exact ⟨T, v, hHT, hNT, hv, hnormal, fun L hL => by
        rcases Finset.mem_insert.mp hL with rfl | hL
        · exact he
        · exact hsold L hL, hdet⟩
    · have hchoose : ∃ d : G, d ∈ N ⊓ T ∧ v * d ∉ K := by
        by_cases hvK : v ∈ K
        · have hex : ∃ a : G, a ∈ N ⊓ T ∧ a ∉ K := by
            by_contra! hall
            exact he (fun a ha => hall a ha)
          obtain ⟨a, ha, haK⟩ := hex
          exact ⟨a, ha, fun h => haK ((K.mul_mem_cancel_left hvK).mp h)⟩
        · exact ⟨1, (N ⊓ T).one_mem, by simpa using hvK⟩
      obtain ⟨d, hd, hvdK⟩ := hchoose
      have hvdN := N.mul_mem hv hd.1
      have hi_eq : N ⊓ (T ⊓ K) = (N ⊓ T) ⊓ (N ⊓ K) := by
        ext g
        change (g ∈ N ∧ g ∈ T ∧ g ∈ K) ↔ (g ∈ N ∧ g ∈ T) ∧ (g ∈ N ∧ g ∈ K)
        tauto
      let _ : (N ⊓ K).Normal := normal_intersection_abelian hab hK hNK
      refine ⟨T ⊓ K, v * d, le_inf hHT hHK, extend_supplement hNT hK he, hvdN,
        hi_eq.symm ▸ (inferInstance : ((N ⊓ T) ⊓ (N ⊓ K)).Normal), ?_, ?_⟩
      · intro L hL
        rcases Finset.mem_insert.mp hL with rfl | hL
        · exact inf_le_right.trans inf_le_right
        · rw [hi_eq]
          exact inf_le_left.trans (hsold L hL)
      · intro g hg w hw
        rw [hi_eq] at hg ⊢
        exact ⟨hdet g (detects_from_vmul_mod hd hg.1) w hw,
          commutator_detector_coatom hab hmet hK hNK hvdN hvdK hg.2 w hw⟩

private theorem adjust_generator_against_detector [N.Normal] {T : Subgroup G} [(N ⊓ T).Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, Commute a b) (hc : DoubleCosetCond H) (hHT : H ≤ T)
    (hNT : (N : Set G) * (T : Set G) = Set.univ) {v x : G} (hv : v ∈ N) :
    ∃ h ∈ H, ⁅x * h, v⁆ ∈ N ⊓ T := by
  obtain ⟨n, hn, t, ht, hnt⟩ := Set.mem_mul.mp (show x⁻¹ ∈ (N : Set G) * (T : Set G) by simp [hNT])
  have htvN := Subgroup.Normal.conj_mem (inferInstance : N.Normal) v hv t
  have hncomm := (hab n hn _ htvN).eq
  have htv : t * v * t⁻¹ = x⁻¹ * v * x := by
    calc
      _ = n * (t * v * t⁻¹) * n⁻¹ := by rw [hncomm]; group
      _ = (n * t) * v * (n * t)⁻¹ := by group
      _ = _ := by rw [hnt, inv_inv]
  have htmem : t * v ∈ (T : Set G) * {v} * (T : Set G) :=
    Set.mem_mul.mpr ⟨t * v, Set.mul_mem_mul ht rfl, 1, T.one_mem, mul_one _⟩
  rw [same_orbit_coset hc hHT] at htmem
  obtain ⟨_, ⟨h, hh, v', hv', rfl⟩, b, hb, he⟩ := htmem
  subst v'
  change h * v * b = t * v at he
  have hproduct : (t * v * t⁻¹) * (t * b⁻¹ * h⁻¹) = h * v * h⁻¹ := by
    calc
      _ = (t * v) * b⁻¹ * h⁻¹ := by group
      _ = _ := by rw [← he]; group
  have hdiff : (t * v * t⁻¹)⁻¹ * (h * v * h⁻¹) = t * b⁻¹ * h⁻¹ := by
    rw [← hproduct, inv_mul_cancel_left]
  have hnq : (t * v * t⁻¹)⁻¹ * (h * v * h⁻¹) ∈ N ⊓ T :=
    ⟨N.mul_mem (N.inv_mem htvN) (Subgroup.Normal.conj_mem inferInstance v hv h),
      hdiff.symm ▸ T.mul_mem (T.mul_mem ht (T.inv_mem hb)) (T.inv_mem (hHT hh))⟩
  let π := QuotientGroup.mk' (N ⊓ T)
  have hqeq : π (t * v * t⁻¹) = π (h * v * h⁻¹) := QuotientGroup.eq.mpr hnq
  have hqeq' : π (x⁻¹ * v * x) = π (h * v * h⁻¹) := htv ▸ hqeq
  refine ⟨h, hh, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change π ⁅x * h, v⁆ = 1
  rw [show ⁅x * h, v⁆ = x * (h * v * h⁻¹) * x⁻¹ * v⁻¹ by rw [commutatorElement_def]; group]
  simp only [map_mul, map_inv] at hqeq' ⊢
  rw [← hqeq']
  group

private theorem avoids_of_centralizing_layer [N.Normal] [D.Normal]
    (hmet : ∀ a b : G, ⁅a, b⁆ ∈ N) (hK : IsCoatom K) {z : G} (hzK : z ∉ K)
    (hDK : ¬ N ≤ K → D ≤ K) (hcentral : ∀ w ∈ N, ⁅z, w⁆ ∈ D) (g : G) : g * z * g⁻¹ ∉ K := by
  intro hgK
  apply hzK
  by_cases hNK : N ≤ K
  · have hgcomm : ⁅g, z⁆ ∈ K := hNK (hmet g z)
    have h := K.mul_mem (K.inv_mem hgcomm) hgK
    convert h using 1
    rw [commutatorElement_def]
    group
  · have hprod := supplement_product hK hNK
    obtain ⟨w, hw, k, hk, he⟩ := Set.mem_mul.mp (show g⁻¹ ∈ (N : Set G) * (K : Set G) by simp [hprod])
    have he_inv : (w * k)⁻¹ = g := by rw [he, inv_inv]
    have hgz : g * z * g⁻¹ = k⁻¹ * (w⁻¹ * z * w) * k := by
      calc
        _ = (w * k)⁻¹ * z * (w * k) := by rw [he_inv, he]
        _ = _ := by group
    have hwzK : w⁻¹ * z * w ∈ K := by
      have h := K.mul_mem (K.mul_mem hk hgK) (K.inv_mem hk)
      rw [hgz] at h
      convert h using 1
      group
    let π := QuotientGroup.mk' D
    have hwc : Commute (π z) (π w) := (commute_quotient_iff z w).mpr (hcentral w hw)
    have hwq : π (w⁻¹ * z * w) = π z := by
      simp only [map_mul, map_inv]
      rw [mul_assoc, hwc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    have hd : (w⁻¹ * z * w)⁻¹ * z ∈ D := QuotientGroup.eq.mp hwq
    have h := K.mul_mem hwzK (hDK hNK hd)
    simpa only [mul_inv_cancel_left] using h

/-- The exact conclusion of MO 292721 for a group with an abelian normal
 subgroup and abelian quotient. -/
private theorem metabelian_relative_generator [Finite G] [N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, Commute a b) (hmet : ∀ a b : G, ⁅a, b⁆ ∈ N)
    (hc : DoubleCosetCond H) (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) :
    ∃ z : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * z * g⁻¹) = ⊤ := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let s := Finset.univ.filter (fun K : Subgroup G => IsCoatom K ∧ H ≤ K ∧ ¬ N ≤ K)
  have hs : ∀ K ∈ s, IsCoatom K ∧ H ≤ K ∧ ¬ N ≤ K := fun K h => (Finset.mem_filter.mp h).2
  obtain ⟨T, v, hHT, hNT, hv, hnormal, hcontain, hdetect⟩ := detector_supplement hab hmet s hs
  let _ : (N ⊓ T).Normal := hnormal
  obtain ⟨x, hx⟩ := hgen
  obtain ⟨h, hh, hhdet⟩ := adjust_generator_against_detector hab hc hHT hNT (x := x) hv
  let z := x * h
  have hzgen : H ⊔ Subgroup.zpowers z = ⊤ := by
    let J := H ⊔ Subgroup.zpowers z
    have hhJ : h ∈ J := (show H ≤ J from le_sup_left) hh
    have hzJ : z ∈ J := (show Subgroup.zpowers z ≤ J from le_sup_right) (Subgroup.mem_zpowers _)
    have hxJ : x ∈ J := by simpa [z] using J.mul_mem hzJ (J.inv_mem hhJ)
    have hle : H ⊔ Subgroup.zpowers x ≤ J := sup_le le_sup_left (Subgroup.zpowers_le.mpr hxJ)
    exact top_unique (hx ▸ hle)
  refine ⟨z, fun g => ?_⟩
  by_contra hproper
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  have hHK : H ≤ K := le_sup_left.trans hle
  have hpow : Subgroup.zpowers (g * z * g⁻¹) ≤ K := le_sup_right.trans hle
  have hg := hpow (Subgroup.mem_zpowers _)
  have hzK : z ∉ K := fun hm => hK.1 (top_unique (hzgen ▸ sup_le hHK (Subgroup.zpowers_le.mpr hm)))
  have hDK (hNK : ¬ N ≤ K) : N ⊓ T ≤ K :=
    hcontain K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hHK, hNK⟩)
  exact avoids_of_centralizing_layer hmet hK hzK hDK (hdetect z hhdet) g hg

/-- In particular the registered conclusion holds for all finite metabelian groups. -/
private theorem metabelian_case [Finite G] (hmet : derivedSeries G 2 = ⊥)
    (hc : DoubleCosetCond H) (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) :
    ∃ z : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * z * g⁻¹) = ⊤ := by
  apply metabelian_relative_generator (N := commutator G) _ _ hc hgen
  · intro a ha b hb
    have hm := Subgroup.commutator_mem_commutator ha hb
    change ⁅a, b⁆ ∈ derivedSeries G 2 at hm
    rw [hmet] at hm
    exact commutatorElement_eq_one_iff_mul_comm.mp hm
  · intro a b
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

end Metabelian

section NilpotentDerived

variable {G Q : Type} [Group G] [Group Q] {H N K : Subgroup G}

/-- The interval double-coset condition passes through a surjection. -/
private theorem double_coset_of_surjection (f : G →* Q) (hf : Function.Surjective f)
    (hc : DoubleCosetCond H) : DoubleCosetCond (H.map f) := by
  intro K hHK q
  let L := K.comap f
  have hHL : H ≤ L := (Subgroup.map_le_iff_le_comap).mp hHK
  obtain ⟨g, rfl⟩ := hf q
  have he := congrArg (fun S : Set G => f '' S) (hc L hHL g)
  change f '' ((L : Set G) * {g} * (H : Set G)) = f '' ((H : Set G) * {g} * (L : Set G)) at he
  rw [Set.image_mul, Set.image_mul, Set.image_mul, Set.image_mul, Set.image_singleton,
    ← Subgroup.coe_map, ← Subgroup.coe_map, Subgroup.map_comap_eq_self_of_surjective hf] at he
  exact he

/-- A quotient solution lifts if the kernel is contained in every relevant coatom. -/
private theorem relative_derangement_of_surjection [Finite G] (f : G →* Q) (hf : Function.Surjective f)
    (hker : ∀ K : Subgroup G, IsCoatom K → H ≤ K → f.ker ≤ K)
    (hq : ∃ y : Q, ∀ g : Q, H.map f ⊔ Subgroup.zpowers (g * y * g⁻¹) = ⊤) :
    ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤ := by
  obtain ⟨y, hy⟩ := hq
  obtain ⟨x, hx⟩ := hf y
  refine ⟨x, fun g => ?_⟩
  by_contra hproper
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  have hHK : H ≤ K := le_sup_left.trans hle
  have hmap : (H ⊔ Subgroup.zpowers (g * x * g⁻¹)).map f = ⊤ := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, map_mul, map_mul, map_inv, hx]
    exact hy (f g)
  have htop : K.map f = ⊤ := top_unique (hmap ▸ Subgroup.map_mono hle)
  have hcomp := Subgroup.comap_map_eq_self (hker K hK hHK)
  rw [htop, Subgroup.comap_top] at hcomp
  exact hK.1 hcomp.symm

private theorem commutator_nilpotent_normal_le_coatom [N.Normal] [Group.IsNilpotent N]
    (hK : IsCoatom K) : ⁅N, N⁆ ≤ K := by
  by_cases hNK : N ≤ K
  · exact N.commutator_le_self.trans hNK
  let D := N ⊓ K
  let _ : D.Normal := intersection_normal_of_normalizer_condition Group.normalizerCondition_of_isNilpotent hK hNK
  let π := QuotientGroup.mk' D
  let M := N.map π
  let _ : M.Normal := Subgroup.Normal.map inferInstance π QuotientGroup.mk_surjective
  let f : N →* M := (π.comp N.subtype).codRestrict M (fun n => Subgroup.mem_map_of_mem π n.2)
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha, hab⟩ := Subgroup.mem_map.mp b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  let _ : Group.IsNilpotent M := Group.nilpotent_of_surjective f hsurj
  have hex : ∃ n : G, n ∈ N ∧ n ∉ K := by
    by_contra! hall
    exact hNK (fun n hn => hall n hn)
  obtain ⟨n, hn, hnK⟩ := hex
  have hne : f ⟨n, hn⟩ ≠ 1 := by
    intro he
    have he' : π n = 1 := congrArg Subtype.val he
    exact hnK ((QuotientGroup.eq_one_iff n).mp he').2
  let _ : Nontrivial M := ⟨⟨f ⟨n, hn⟩, 1, hne⟩⟩
  let Z := N ⊓ (Subgroup.centralizer (M : Set (G ⧸ D))).comap π
  let _ : Z.Normal := inferInstance
  have hz0 := lt_of_le_of_ne (bot_le : (⊥ : Subgroup M) ≤ Subgroup.center M)
    (Ne.symm (Group.IsNilpotent.center_ne_bot M))
  obtain ⟨b, hb, hbne⟩ := SetLike.exists_of_lt hz0
  obtain ⟨a, ha⟩ := hsurj b
  have haZ : (a : G) ∈ Z := by
    refine ⟨a.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro m hm
    have hb' : b ∈ Subgroup.center M := hb
    have hc := congrArg Subtype.val (Subgroup.mem_center_iff.mp hb' (⟨m, hm⟩ : M))
    change m * b.val = b.val * m at hc
    have ha' : π (a : G) = b.val := congrArg Subtype.val ha
    change m * π (a : G) = π (a : G) * m
    rw [ha']
    exact hc
  have haK : (a : G) ∉ K := by
    intro haK
    have he := (QuotientGroup.eq_one_iff (a : G)).mpr (show (a : G) ∈ D from ⟨a.2, haK⟩)
    apply hbne
    change b = 1
    exact ha.symm.trans (Subtype.ext he)
  have hZK : Z ⊔ K = ⊤ := by
    exact hK.2 _ (lt_of_le_of_ne le_sup_right (fun h => haK ((h ▸ le_sup_left : Z ≤ K) haZ)))
  have hprod : (Z : Set G) * (K : Set G) = Set.univ := by
    rw [← Subgroup.normal_mul, hZK]
    rfl
  have hDZ : D ≤ Z := by
    intro u hu
    refine ⟨hu.1, ?_⟩
    change π u ∈ Subgroup.centralizer (M : Set (G ⧸ D))
    have he : π u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    rw [he]
    exact Subgroup.one_mem _
  have hNZ : N ≤ Z := by
    intro u hu
    obtain ⟨z, hz, k, hk, he⟩ := Set.mem_mul.mp (show u ∈ (Z : Set G) * (K : Set G) by simp [hprod])
    have hkN : k ∈ N := (N.mul_mem_cancel_left hz.1).mp (he ▸ hu)
    exact he ▸ Z.mul_mem hz (hDZ ⟨hkN, hk⟩)
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  have hcentre : π a ∈ Subgroup.centralizer (M : Set (G ⧸ D)) := (hNZ ha).2
  have hcomm := Subgroup.mem_centralizer_iff.mp hcentre (π b) (Subgroup.mem_map_of_mem π hb)
  have hD : ⁅a, b⁆ ∈ D := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm.symm
  exact hD.2

/-- The exact conclusion of MO 292721 for finite groups with nilpotent
 commutator subgroup, by descending to the metabelian quotient. -/
private theorem nilpotent_derived_case [Finite G] [Group.IsNilpotent (commutator G)]
    (hc : DoubleCosetCond H) (hgen : ∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) :
    ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤ := by
  let D := derivedSeries G 2
  let _ : D.Normal := derivedSeries_normal G 2
  let π := QuotientGroup.mk' D
  have hsurj : Function.Surjective π := QuotientGroup.mk_surjective
  apply relative_derangement_of_surjection π hsurj
  · intro K hK _
    rw [QuotientGroup.ker_mk']
    exact commutator_nilpotent_normal_le_coatom (N := commutator G) hK
  · have hmeta : derivedSeries (G ⧸ D) 2 = ⊥ := by
      rw [← map_derivedSeries_eq hsurj]
      exact (Subgroup.map_eq_bot_iff D).mpr (QuotientGroup.ker_mk' D).ge
    apply metabelian_case hmeta (double_coset_of_surjection π hsurj hc)
    obtain ⟨x, hx⟩ := hgen
    refine ⟨π x, ?_⟩
    have h := congrArg (Subgroup.map π) hx
    simpa only [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_top_of_surjective π hsurj] using h

end NilpotentDerived

/-- The remaining solvable groups have nonnilpotent derived subgroup,
no nilpotent normal supplement of H, and at least two different normal cores
among the maximal overgroups of H. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G), H ≠ ⊤ →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
    ¬ Group.IsNilpotent (commutator G) →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ⊔ H ≠ ⊤) →
    (∃ K L : Subgroup G, IsCoatom K ∧ IsCoatom L ∧ H ≤ K ∧ H ≤ L ∧ K.normalCore ≠ L.normalCore) →
    ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤

/-- The remaining nonsolvable groups have no nilpotent normal supplement
of H. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
    ¬ Group.IsSolvable G →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ⊔ H ≠ ⊤) →
    ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_292721.main := by
  classical
  intro h1 h2 G _ _ H hH hgen hc
  by_cases hnil : Group.IsNilpotent (commutator G)
  · let _ : Group.IsNilpotent (commutator G) := hnil
    exact nilpotent_derived_case hc hgen
  by_cases hsupp : ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ N ⊔ H = ⊤
  · obtain ⟨N, hN, hn, hNH⟩ := hsupp
    let _ : N.Normal := hN
    let _ : Group.IsNilpotent N := hn
    exact relative_generator_of_nilpotent_supplement hNH hgen
  have hnosupp (N : Subgroup G) (hN : N.Normal) (hn : Group.IsNilpotent N) : N ⊔ H ≠ ⊤ :=
    fun hNH => hsupp ⟨N, hN, hn, hNH⟩
  by_cases hsolv : Group.IsSolvable G
  · let _ : Group.IsSolvable G := hsolv
    by_cases hcores : ∃ K L : Subgroup G,
        IsCoatom K ∧ IsCoatom L ∧ H ≤ K ∧ H ≤ L ∧ K.normalCore ≠ L.normalCore
    · exact h1 G H hH hgen hc hnil hnosupp hcores
    · obtain ⟨K, hK, hHK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
      apply common_core_solvable (C := K.normalCore) hH
      intro L hL hHL
      by_contra hne
      exact hcores ⟨L, K, hL, hK, hHL, hHK, hne⟩
  · exact h2 G H hH hgen hc hsolv hnosupp

end OMA.R_mo_292721_R2
