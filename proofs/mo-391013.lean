import OMAStatements.S_mo_391013
import Mathlib

/-!
# Proof of MathOverflow 391013

We prove that for any locally profinite group `G`, closed subgroup `H`, left Haar measures
`μG` on `G` and `μH` on `H`, and smooth `ℂ`-representation `(σ, W)` of `H`, the explicit
correspondence `Φ(f ⊗ w)(g) = ∫_H f(h g) • σ h⁻¹ w ∂μH` induces the unique canonical
`ℂ`-linear, `G`-equivariant, and `ℋ(G)`-equivariant bijection
`ℋ(G) ⊗_{ℋ(H), R} σ ≃ c-Ind_H^G(Δ_H ⊗ σ)`, natural in `σ`, and equivalently
`ℋ(G) ⊗_{ℋ(H), R} (Δ_H⁻¹ ⊗ σ) ≃ c-Ind_H^G(σ)`.
-/

universe u

open MeasureTheory OMA.S_mo_391013
open scoped TensorProduct NNReal Pointwise

namespace OMA.S_mo_391013_Proof

/-! ## Section 1: Locally profinite groups and compact open subgroups -/

lemma mem_leftCoset_iff {G : Type u} [Group G] [TopologicalSpace G]
    (K : OpenSubgroup G) (g x : G) :
    x ∈ (fun k : G => g * k) '' (K : Set G) ↔ g⁻¹ * x ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk
  · intro hx; exact ⟨g⁻¹ * x, hx, by simp⟩

lemma leftCoset_eq_preimage {G : Type u} [Group G] [TopologicalSpace G]
    (K : OpenSubgroup G) (g : G) :
    (fun k : G => g * k) '' (K : Set G) = (fun x : G => g⁻¹ * x) ⁻¹' (K : Set G) := by
  ext x; exact mem_leftCoset_iff K g x

lemma isOpen_leftCoset {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (g : G) :
    IsOpen ((fun k : G => g * k) '' (K : Set G)) := by
  rw [leftCoset_eq_preimage]
  exact K.isOpen.preimage (continuous_const_mul g⁻¹)

lemma isClosed_leftCoset {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (g : G) :
    IsClosed ((fun k : G => g * k) '' (K : Set G)) := by
  rw [leftCoset_eq_preimage]
  exact K.isClosed.preimage (continuous_const_mul g⁻¹)

lemma isCompact_leftCoset {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (g : G) :
    IsCompact ((fun k : G => g * k) '' (K : Set G)) :=
  hKc.image (continuous_const_mul g)

lemma isCompact_inf_openSubgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K₁ K₂ : OpenSubgroup G} (hK₁ : IsCompact (K₁ : Set G)) :
    IsCompact ((K₁ ⊓ K₂ : OpenSubgroup G) : Set G) :=
  hK₁.of_isClosed_subset (K₁ ⊓ K₂).isClosed (fun _ hx => hx.1)

/-- Van Dantzig's theorem: every open neighborhood of `1` in a locally profinite group contains a
compact open subgroup. -/
lemma exists_compact_openSubgroup_subset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  obtain ⟨N, hNc, hN_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hU'_open : IsOpen (interior N ∩ U) := isOpen_interior.inter hU
  have h1_U' : (1 : G) ∈ interior N ∩ U := ⟨mem_interior_iff_mem_nhds.mpr hN_nhds, h1⟩
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  have h1_mem : (⟨1, interior_subset h1_U'.1⟩ : N) ∈
      (Subtype.val : N → G) ⁻¹' (interior N ∩ U) := h1_U'
  obtain ⟨V, hV_clopen, h1V, hV_sub⟩ := compact_exists_isClopen_in_isOpen
    (hU'_open.preimage (continuous_subtype_val : Continuous (Subtype.val : N → G))) h1_mem
  let C : Set G := Subtype.val '' V
  have hCc : IsCompact C := hV_clopen.1.isCompact.image continuous_subtype_val
  have h1C : (1 : G) ∈ C := ⟨⟨1, interior_subset h1_U'.1⟩, h1V, rfl⟩
  have hCU : C ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact (hV_sub hx).2
  have hCo : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    rintro g ⟨x, hx, rfl⟩
    obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp hV_clopen.2
    refine ⟨W ∩ interior N, ?_, hWo.inter isOpen_interior, ?_, (hV_sub hx).1⟩
    · rintro y ⟨hyW, hy_int⟩
      refine ⟨⟨y, interior_subset hy_int⟩, ?_, rfl⟩
      have : (⟨y, interior_subset hy_int⟩ : N) ∈ (Subtype.val : N → G) ⁻¹' W := hyW
      rwa [hW_eq] at this
    · have : x ∈ (Subtype.val : N → G) ⁻¹' W := by rwa [hW_eq]
      exact this
  have hB : ∀ c ∈ C, ∃ A B : Set G, IsOpen A ∧ IsOpen B ∧ c ∈ A ∧ (1 : G) ∈ B ∧
      ∀ a ∈ A, ∀ b ∈ B, a * b ∈ C := by
    intro c hc
    have hnhds : (fun p : G × G => p.1 * p.2) ⁻¹' C ∈ nhds (c, (1 : G)) :=
      (hCo.preimage continuous_mul).mem_nhds (by simpa using hc)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A', hA', B', hB', hAB⟩ := hnhds
    obtain ⟨A, hAA', hAo, hcA⟩ := mem_nhds_iff.mp hA'
    obtain ⟨B, hBB', hBo, h1B⟩ := mem_nhds_iff.mp hB'
    exact ⟨A, B, hAo, hBo, hcA, h1B, fun a ha b hb => hAB (Set.mk_mem_prod (hAA' ha) (hBB' hb))⟩
  choose A B hAo hBo hcA h1B hAB using fun c : C => hB c.1 c.2
  obtain ⟨S, hScover⟩ := hCc.elim_finite_subcover (fun c : C => A c) (fun c => hAo c)
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcA ⟨c, hc⟩⟩)
  let V₀ : Set G := ⋂ c ∈ S, B c
  have hV₀o : IsOpen V₀ := isOpen_biInter_finset (fun c _ => hBo c)
  have h1V₀ : (1 : G) ∈ V₀ := Set.mem_iInter₂.mpr (fun c _ => h1B c)
  have hCV₀ : ∀ x ∈ C, ∀ y ∈ V₀, x * y ∈ C := by
    intro x hx y hy
    obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp (hScover hx)
    exact hAB c x hxc y (Set.mem_iInter₂.mp hy c hcS)
  let W : Set G := V₀ ∩ (fun g : G => g⁻¹) ⁻¹' V₀
  have hWo : IsOpen W := hV₀o.inter (hV₀o.preimage continuous_inv)
  have h1W : (1 : G) ∈ W := ⟨h1V₀, by simpa using h1V₀⟩
  have hW_inv : ∀ w ∈ W, w⁻¹ ∈ W := fun w hw => ⟨hw.2, by simpa using hw.1⟩
  let Ksub : Subgroup G :=
    { carrier := { x : G | ∃ l : List G, (∀ w ∈ l, w ∈ W) ∧ x = l.prod }
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
        exact ⟨l₁ ++ l₂, fun w hw => (List.mem_append.mp hw).elim (h₁ w) (h₂ w), by simp⟩
      inv_mem' := by
        rintro _ ⟨l, hl, rfl⟩
        refine ⟨l.reverse.map (fun w => w⁻¹), ?_, ?_⟩
        · intro w hw
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          exact hW_inv u (hl u (List.mem_reverse.mp hu))
        · induction l with
          | nil => simp
          | cons a t ih =>
            rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
              List.prod_singleton, List.prod_cons, mul_inv_rev,
              ih (fun w hw => hl w (List.mem_cons_of_mem a hw))] }
  have hKW : W ⊆ (Ksub : Set G) := fun w hw => ⟨[w], by simpa using hw, by simp⟩
  have hKopen : IsOpen (Ksub : Set G) := by
    rw [isOpen_iff_forall_mem_open]
    intro k hk
    refine ⟨(fun w : G => k * w) '' W, ?_, ?_, ⟨1, h1W, mul_one k⟩⟩
    · rintro _ ⟨w, hw, rfl⟩; exact Ksub.mul_mem hk (hKW hw)
    · have heq : (fun w : G => k * w) '' W = (fun x : G => k⁻¹ * x) ⁻¹' W := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa [mul_assoc] using hw
        · intro hx; exact ⟨k⁻¹ * x, hx, by simp⟩
      rw [heq]; exact hWo.preimage (continuous_const_mul k⁻¹)
  let K : OpenSubgroup G := ⟨Ksub, hKopen⟩
  have hKC : (K : Set G) ⊆ C := by
    rintro x ⟨l, hl, rfl⟩
    have hprod : ∀ (c : G), c ∈ C → ∀ (m : List G), (∀ w ∈ m, w ∈ W) → c * m.prod ∈ C := by
      intro c hc m
      induction m generalizing c with
      | nil => intro _; simpa using hc
      | cons a t ih =>
        intro hm
        have hca : c * a ∈ C := hCV₀ c hc a (hm a (by simp)).1
        simpa [mul_assoc] using ih (c * a) hca (fun w hw => hm w (by simp [hw]))
    simpa using hprod 1 h1C l hl
  exact ⟨K, hCc.of_isClosed_subset K.isClosed hKC, hKC.trans hCU⟩

/-- Conjugating an open subgroup preserves openness and compactness. -/
def conjOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (K : OpenSubgroup G) : OpenSubgroup G where
  carrier := { x : G | g⁻¹ * x * g ∈ K }
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change g⁻¹ * (a * b) * g ∈ K
    have : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    rw [this]; exact K.mul_mem ha hb
  inv_mem' := by
    intro a ha
    change g⁻¹ * a⁻¹ * g ∈ K
    have : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
    rw [this]; exact K.inv_mem ha
  isOpen' := K.isOpen.preimage ((continuous_const_mul g⁻¹).mul_const g)

lemma isCompact_conjOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) :
    IsCompact (conjOpenSubgroup g K : Set G) := by
  have heq : (conjOpenSubgroup g K : Set G) = (fun k : G => g * k * g⁻¹) '' (K : Set G) := by
    ext x
    constructor
    · intro hx; exact ⟨g⁻¹ * x * g, hx, by group⟩
    · rintro ⟨k, hk, rfl⟩
      change g⁻¹ * (g * k * g⁻¹) * g ∈ K
      simpa [mul_assoc] using hk
  rw [heq]
  exact hKc.image ((continuous_const_mul g).mul_const g⁻¹)

/-- Restricting an open subgroup of `G` to a closed subgroup `H` preserves compactness. -/
def restrictOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (K : OpenSubgroup G) : OpenSubgroup H where
  carrier := { h : H | (h : G) ∈ K }
  one_mem' := K.one_mem
  mul_mem' := fun ha hb => K.mul_mem ha hb
  inv_mem' := fun ha => K.inv_mem ha
  isOpen' := K.isOpen.preimage continuous_subtype_val

lemma isCompact_restrictOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) :
    IsCompact (restrictOpenSubgroup H K : Set H) := by
  have hcl : IsClosed ((K : Set G) ∩ (H : Set G)) := K.isClosed.inter ‹IsClosed (H : Set G)›
  have hcp : IsCompact ((K : Set G) ∩ (H : Set G)) := hKc.of_isClosed_subset hcl (fun _ hx => hx.1)
  have hpre : (Subtype.val : H → G) '' (restrictOpenSubgroup H K : Set H) =
      (K : Set G) ∩ (H : Set G) := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨hh, h.2⟩
    · rintro ⟨hxK, hxH⟩; exact ⟨⟨x, hxH⟩, hxK, rfl⟩
  rw [show IsCompact (restrictOpenSubgroup H K : Set H) ↔
      IsCompact ((Subtype.val : H → G) '' (restrictOpenSubgroup H K : Set H)) from
        Topology.IsInducing.subtypeVal.isCompact_iff
          (s := (restrictOpenSubgroup H K : Set H)), hpre]
  exact hcp

/-- Every Hecke function is invariant under right translation by some compact open subgroup. -/
lemma exists_compact_open_fix_right {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (f : HeckeSpace G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ g k : G, k ∈ K → f.1 (g * k) = f.1 g := by
  have hC : IsCompact (tsupport f.1) := f.2.2
  have hloc : ∀ c ∈ tsupport f.1, ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (∀ v ∈ V, v⁻¹ ∈ V) ∧ ∀ v₁ ∈ V, ∀ v₂ ∈ V, f.1 (c * v₁ * v₂) = f.1 c := by
    intro c _
    have hO : IsOpen (f.1 ⁻¹' {f.1 c}) := f.2.1 {f.1 c}
    have hcont : Continuous (fun p : G × G => c * p.1 * p.2) :=
      ((continuous_const_mul c).comp continuous_fst).mul continuous_snd
    have hnhds : (fun p : G × G => c * p.1 * p.2) ⁻¹' (f.1 ⁻¹' {f.1 c}) ∈ nhds ((1 : G), 1) :=
      (hO.preimage hcont).mem_nhds (by simp)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A', hA', B', hB', hAB⟩ := hnhds
    obtain ⟨A, hAA', hAo, h1A⟩ := mem_nhds_iff.mp hA'
    obtain ⟨B, hBB', hBo, h1B⟩ := mem_nhds_iff.mp hB'
    let V₀ := A ∩ B
    let V := V₀ ∩ (fun g : G => g⁻¹) ⁻¹' V₀
    refine ⟨V, (hAo.inter hBo).inter ((hAo.inter hBo).preimage continuous_inv),
      ⟨⟨h1A, h1B⟩, by show (1 : G)⁻¹ ∈ A ∩ B; rw [inv_one]; exact ⟨h1A, h1B⟩⟩,
      fun v hv => ⟨hv.2, by simpa using hv.1⟩, ?_⟩
    intro v₁ hv₁ v₂ hv₂
    exact hAB (Set.mk_mem_prod (hAA' hv₁.1.1) (hBB' hv₂.1.2))
  choose V hVo h1V hVinv hVeq using fun c : tsupport f.1 => hloc c.1 c.2
  have hcov_open : ∀ c : tsupport f.1, IsOpen ((fun v => c.1 * v) '' V c) := by
    intro c
    have heq : (fun v => c.1 * v) '' V c = (fun x => c.1⁻¹ * x) ⁻¹' V c := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩; simpa [mul_assoc] using hv
      · intro hx; exact ⟨c.1⁻¹ * x, hx, by simp⟩
    rw [heq]; exact (hVo c).preimage (continuous_const_mul c.1⁻¹)
  obtain ⟨S, hScover⟩ := hC.elim_finite_subcover
    (fun c : tsupport f.1 => (fun v => c.1 * v) '' V c) hcov_open
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ⟨1, h1V ⟨c, hc⟩, mul_one c⟩⟩)
  obtain ⟨K, hKc, hKU⟩ := exists_compact_openSubgroup_subset
    (isOpen_biInter_finset (fun c _ => hVo c)) (Set.mem_iInter₂.mpr (fun c _ => h1V c))
  refine ⟨K, hKc, fun g k hk => ?_⟩
  have hkU := hKU hk
  by_cases hg : g ∈ tsupport f.1
  · obtain ⟨c, hcS, ⟨v, hv, rfl⟩⟩ := Set.mem_iUnion₂.mp (hScover hg)
    have hkc : k ∈ V c := Set.mem_iInter₂.mp hkU c hcS
    simpa [mul_assoc] using (hVeq c v hv k hkc).trans (hVeq c v hv 1 (h1V c)).symm
  · by_cases hgk : g * k ∈ tsupport f.1
    · obtain ⟨c, hcS, ⟨v, hv, hcv⟩⟩ := Set.mem_iUnion₂.mp (hScover hgk)
      have hkc : k⁻¹ ∈ V c := hVinv c k (Set.mem_iInter₂.mp hkU c hcS)
      have h1 : f.1 (g * k) = f.1 c.1 := by
        rw [← hcv]; simpa [mul_assoc] using hVeq c v hv 1 (h1V c)
      have h2 : f.1 g = f.1 c.1 := by
        have hg_eq : g = c.1 * v * k⁻¹ := by
          calc g = g * k * k⁻¹ := by group
            _ = c.1 * v * k⁻¹ := by rw [← hcv]
        rw [hg_eq]; exact hVeq c v hv k⁻¹ hkc
      exact h1.trans h2.symm
    · rw [image_eq_zero_of_notMem_tsupport hg, image_eq_zero_of_notMem_tsupport hgk]

/-- Every Hecke function is invariant under left translation by some compact open subgroup. -/
lemma exists_compact_open_fix_left {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (f : HeckeSpace G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ k g : G, k ∈ K → f.1 (k * g) = f.1 g := by
  let fi : HeckeSpace G := ⟨fun g => f.1 g⁻¹,
    ⟨f.2.1.comp_continuous continuous_inv, f.2.2.comp_homeomorph (Homeomorph.inv G)⟩⟩
  obtain ⟨K, hKc, hfix⟩ := exists_compact_open_fix_right fi
  refine ⟨K, hKc, fun k g hk => ?_⟩
  have := hfix g⁻¹ k⁻¹ (K.inv_mem hk)
  simpa [fi, mul_inv_rev] using this

/-- Uniform left-invariance of a Hecke function over a compact set `C`. -/
lemma exists_compact_open_fix_conj {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (f : HeckeSpace G) {C : Set G} (hC : IsCompact C) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      ∀ c ∈ C, ∀ k ∈ K, ∀ g : G, f.1 (c * k * g) = f.1 (c * g) := by
  obtain ⟨K₀, _, hfix₀⟩ := exists_compact_open_fix_left f
  have hcov : ∀ c ∈ C, ∃ A B : Set G, IsOpen A ∧ IsOpen B ∧ c ∈ A ∧ (1 : G) ∈ B ∧
      ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ K₀ := by
    intro c _
    have hcont : Continuous (fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
      (continuous_fst.mul continuous_snd).mul continuous_fst.inv
    have hnhds : (fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' (K₀ : Set G) ∈ nhds (c, (1 : G)) :=
      (K₀.isOpen.preimage hcont).mem_nhds (by simp)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A', hA', B', hB', hAB⟩ := hnhds
    obtain ⟨A, hAA', hAo, hcA⟩ := mem_nhds_iff.mp hA'
    obtain ⟨B, hBB', hBo, h1B⟩ := mem_nhds_iff.mp hB'
    exact ⟨A, B, hAo, hBo, hcA, h1B, fun a ha b hb => hAB (Set.mk_mem_prod (hAA' ha) (hBB' hb))⟩
  choose A B hAo hBo hcA h1B hAB using fun c : C => hcov c.1 c.2
  obtain ⟨S, hScover⟩ := hC.elim_finite_subcover (fun c : C => A c) (fun c => hAo c)
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcA ⟨c, hc⟩⟩)
  obtain ⟨K, hKc, hKU⟩ := exists_compact_openSubgroup_subset
    (isOpen_biInter_finset (fun c _ => hBo c)) (Set.mem_iInter₂.mpr (fun c _ => h1B c))
  refine ⟨K, hKc, fun c hc k hk g => ?_⟩
  obtain ⟨d, hdS, hcd⟩ := Set.mem_iUnion₂.mp (hScover hc)
  have hconj : c * k * c⁻¹ ∈ K₀ := hAB d c hcd k (Set.mem_iInter₂.mp (hKU hk) d hdS)
  have heq : c * k * g = (c * k * c⁻¹) * (c * g) := by group
  rw [heq]; exact hfix₀ (c * k * c⁻¹) (c * g) hconj

/-- Uniform right-invariance of `h ↦ σ h⁻¹ w` over a compact set `C`. -/
lemma exists_compact_open_fix_rep_inv_right {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ H W) (hσ : IsSmoothRep σ) (w : W) {C : Set H} (hC : IsCompact C) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      ∀ h ∈ C, ∀ k ∈ K, σ (h * k)⁻¹ w = σ h⁻¹ w := by
  choose V hV using fun c : C => hσ (σ c.1⁻¹ w)
  have hcov_open : ∀ c : C, IsOpen ((fun v : H => c.1 * v) '' (V c : Set H)) :=
    fun c => isOpen_leftCoset (V c) c.1
  obtain ⟨S, hScover⟩ := hC.elim_finite_subcover
    (fun c : C => (fun v : H => c.1 * v) '' (V c : Set H)) hcov_open
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ⟨1, (V ⟨c, hc⟩).one_mem, mul_one c⟩⟩)
  obtain ⟨K, hKc, hKU⟩ := exists_compact_openSubgroup_subset
    (isOpen_biInter_finset (fun c _ => (V c).isOpen))
    (Set.mem_iInter₂.mpr (fun c _ => (V c).one_mem))
  refine ⟨K, hKc, fun h hh k hk => ?_⟩
  obtain ⟨c, hcS, ⟨v, hv, rfl⟩⟩ := Set.mem_iUnion₂.mp (hScover hh)
  have hkV : k ∈ V c := Set.mem_iInter₂.mp (hKU hk) c hcS
  have h1 : σ (c.1 * v)⁻¹ w = σ c.1⁻¹ w := by
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, hV c v⁻¹ ((V c).inv_mem hv)]
  have h2 : σ (c.1 * v * k)⁻¹ w = σ c.1⁻¹ w := by
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, h1, hV c k⁻¹ ((V c).inv_mem hkV)]
  exact h2.trans h1.symm

/-- Any compact set is covered by finitely many pairwise disjoint left cosets of an open
subgroup `K`. -/
lemma exists_finset_cosets_covering {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {C : Set G} (hC : IsCompact C) (K : OpenSubgroup G) :
    ∃ S : Finset G,
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ K → s₁ = s₂) ∧
      (∀ g ∈ C, ∃ s ∈ S, s⁻¹ * g ∈ K) := by
  obtain ⟨T, hTcov⟩ := hC.elim_finite_subcover (fun g : G => (fun k => g * k) '' (K : Set G))
    (fun g => isOpen_leftCoset K g) (fun g _ => Set.mem_iUnion.mpr ⟨g, ⟨1, K.one_mem, mul_one g⟩⟩)
  classical
  have hdedup : ∀ (L : Finset G), ∃ S : Finset G,
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ K → s₁ = s₂) ∧
      (∀ t ∈ L, ∃ s ∈ S, s⁻¹ * t ∈ K) := by
    intro L
    induction L using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨S, hdisj, hcov⟩ := ih
      by_cases hex : ∃ b ∈ S, b⁻¹ * a ∈ K
      · refine ⟨S, hdisj, fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | hts
        · exact hex
        · exact hcov t hts
      · refine ⟨insert a S, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · rfl
          · exfalso; exact hex ⟨y, hyS, by
              have := K.inv_mem hxy; simpa [mul_inv_rev] using this⟩
          · exfalso; exact hex ⟨x, hxS, hxy⟩
          · exact hdisj x hxS y hyS hxy
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | hts
          · exact ⟨t, Finset.mem_insert_self _ _, by simp⟩
          · obtain ⟨b, hb, hbt⟩ := hcov t hts
            exact ⟨b, Finset.mem_insert_of_mem hb, hbt⟩
  obtain ⟨S, hdisj, hcov⟩ := hdedup T
  refine ⟨S, hdisj, fun g hg => ?_⟩
  obtain ⟨t, htT, hgt⟩ := Set.mem_iUnion₂.mp (hTcov hg)
  have ht_g : t⁻¹ * g ∈ K := (mem_leftCoset_iff K t g).mp hgt
  obtain ⟨s, hsS, hst⟩ := hcov t htT
  refine ⟨s, hsS, ?_⟩
  have : s⁻¹ * g = (s⁻¹ * t) * (t⁻¹ * g) := by group
  rw [this]; exact K.mul_mem hst ht_g

/-- Positive finite real Haar measure of a compact open subgroup. -/
lemma haar_toReal_pos {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) :
    0 < (μ (K : Set G)).toReal :=
  ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne

lemma haar_toReal_ne_zero {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) :
    ((μ (K : Set G)).toReal : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (haar_toReal_pos μ K hKc).ne'

/-- Indicator of a left coset of a compact open subgroup is a Hecke function. -/
lemma isHeckeFun_indicator_coset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (g : G) (c : ℂ) :
    IsHeckeFun (Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c)) := by
  refine ⟨?_, ?_⟩
  · intro s
    by_cases h1 : c ∈ s <;> by_cases h0 : (0 : ℂ) ∈ s
    · have : Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c) ⁻¹' s = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        by_cases hx : x ∈ (fun k : G => g * k) '' (K : Set G)
        · rw [Set.indicator_of_mem hx]; exact h1
        · rw [Set.indicator_of_notMem hx]; exact h0
      rw [this]; exact isOpen_univ
    · have : Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c) ⁻¹' s =
          (fun k : G => g * k) '' (K : Set G) := by
        ext x; simp only [Set.mem_preimage]
        by_cases hx : x ∈ (fun k : G => g * k) '' (K : Set G)
        · rw [Set.indicator_of_mem hx]; exact ⟨fun _ => hx, fun _ => h1⟩
        · rw [Set.indicator_of_notMem hx]; exact ⟨fun h => absurd h h0, fun h => absurd h hx⟩
      rw [this]; exact isOpen_leftCoset K g
    · have : Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c) ⁻¹' s =
          ((fun k : G => g * k) '' (K : Set G))ᶜ := by
        ext x; simp only [Set.mem_preimage, Set.mem_compl_iff]
        by_cases hx : x ∈ (fun k : G => g * k) '' (K : Set G)
        · rw [Set.indicator_of_mem hx]; exact ⟨fun h => absurd h h1, fun h => absurd hx h⟩
        · rw [Set.indicator_of_notMem hx]; exact ⟨fun _ => hx, fun _ => h0⟩
      rw [this]; exact (isClosed_leftCoset K g).isOpen_compl
    · have : Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c) ⁻¹' s = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        by_cases hx : x ∈ (fun k : G => g * k) '' (K : Set G)
        · rw [Set.indicator_of_mem hx]; exact h1
        · rw [Set.indicator_of_notMem hx]; exact h0
      rw [this]; exact isOpen_empty
  · exact HasCompactSupport.intro (isCompact_leftCoset K hKc g)
      (fun x hx => Set.indicator_of_notMem hx _)

lemma isHeckeFun_idempFun {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G]
    (μ : Measure G) (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (g : G) :
    IsHeckeFun (idempFun μ K g) :=
  isHeckeFun_indicator_coset K hKc g _

lemma measure_leftCoset {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (K : OpenSubgroup G) (g : G) :
    μ ((fun k : G => g * k) '' (K : Set G)) = μ (K : Set G) := by
  rw [leftCoset_eq_preimage, measure_preimage_mul]

lemma integral_indicator_leftCoset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (K : OpenSubgroup G) (g : G) (c : ℂ) :
    ∫ x, Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c) x ∂μ =
      ((μ (K : Set G)).toReal : ℂ) * c := by
  rw [integral_indicator (isOpen_leftCoset K g).measurableSet, setIntegral_const,
    Measure.real_def, measure_leftCoset μ K g, Complex.real_smul]

lemma integrable_ind_coset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (K : OpenSubgroup G) (hKc : IsCompact (K : Set G))
    (g : G) (c : ℂ) :
    Integrable (Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => c)) μ :=
  (integrableOn_const (by rw [measure_leftCoset μ K g]; exact hKc.measure_lt_top.ne))
    |>.integrable_indicator (isOpen_leftCoset K g).measurableSet

lemma eq_sum_indicator_of_fix_right {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : OpenSubgroup G) (S : Finset G) (ψ : G → W)
    (hfix : ∀ g : G, ∀ k ∈ K, ψ (g * k) = ψ g)
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ K → s₁ = s₂)
    (hcov : ∀ g : G, ψ g ≠ 0 → ∃ s ∈ S, s⁻¹ * g ∈ K) (x : G) :
    ψ x = ∑ s ∈ S, Set.indicator ((fun k : G => s * k) '' (K : Set G)) (fun _ => ψ s) x := by
  by_cases h0 : ψ x = 0
  · rw [h0]; symm
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hx : x ∈ (fun k : G => s * k) '' (K : Set G)
    · rw [Set.indicator_of_mem hx]
      have hsx : s⁻¹ * x ∈ K := (mem_leftCoset_iff K s x).mp hx
      have := hfix s (s⁻¹ * x) hsx
      rw [mul_inv_cancel_left] at this
      exact this.symm.trans h0
    · exact Set.indicator_of_notMem hx _
  · obtain ⟨s₀, hs₀, hxs₀⟩ := hcov x h0
    rw [Finset.sum_eq_single s₀]
    · rw [Set.indicator_of_mem ((mem_leftCoset_iff K s₀ x).mpr hxs₀)]
      have := hfix s₀ (s₀⁻¹ * x) hxs₀
      rwa [mul_inv_cancel_left] at this
    · intro s hs hne
      apply Set.indicator_of_notMem
      intro hx
      have hsx : s⁻¹ * x ∈ K := (mem_leftCoset_iff K s x).mp hx
      have : s⁻¹ * s₀ ∈ K := by
        have heq : s⁻¹ * s₀ = (s⁻¹ * x) * (s₀⁻¹ * x)⁻¹ := by group
        rw [heq]; exact K.mul_mem hsx (K.inv_mem hxs₀)
      exact hne (hdisj s hs s₀ hs₀ this)
    · intro h; exact absurd hs₀ h

lemma real_integral_mul_right_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (f : G → ℝ) (hf_cont : Continuous f) (hf_comp : HasCompactSupport f) (a : G) :
    ∫ x, f (x * a) ∂μ = (Measure.modularCharacter a : ℝ) * ∫ x, f x ∂μ := by
  have h1 := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport
    (Measure.map (· * a) μ) μ
    hf_cont hf_comp
  rw [integral_map (AEMeasurable.mul_const aemeasurable_id' a) hf_cont.aestronglyMeasurable] at h1
  rw [← Measure.modularCharacterFun_eq_haarScalarFactor μ a, integral_smul_nnreal_measure] at h1
  simpa [Measure.modularCharacter, NNReal.smul_def] using h1

lemma measure_compact_open_mul_right {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (a : G) :
    (μ ((fun x : G => x * a⁻¹) '' (K : Set G))).toReal =
      (Measure.modularCharacter a : ℝ) * (μ (K : Set G)).toReal := by
  let f : G → ℝ := Set.indicator (K : Set G) (fun _ => (1 : ℝ))
  have hf_cont : Continuous f := by
    refine continuous_def.mpr fun s _ => ?_
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
    · have : f ⁻¹' s = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        by_cases hx : x ∈ (K : Set G) <;> simp [f, hx, h1, h0]
      rw [this]; exact isOpen_univ
    · have : f ⁻¹' s = (K : Set G) := by
        ext x; simp only [Set.mem_preimage]
        by_cases hx : x ∈ (K : Set G) <;> simp [f, hx, h1, h0]
      rw [this]; exact K.isOpen
    · have : f ⁻¹' s = (K : Set G)ᶜ := by
        ext x; simp only [Set.mem_preimage, Set.mem_compl_iff]
        by_cases hx : x ∈ (K : Set G) <;> simp [f, hx, h1, h0]
      rw [this]; exact K.isClosed.isOpen_compl
    · have : f ⁻¹' s = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        by_cases hx : x ∈ (K : Set G) <;> simp [f, hx, h1, h0]
      rw [this]; exact isOpen_empty
  have hf_comp : HasCompactSupport f :=
    HasCompactSupport.intro hKc (fun x hx => Set.indicator_of_notMem hx _)
  have hsc := real_integral_mul_right_eq μ f hf_cont hf_comp a
  have hpre : (fun x : G => f (x * a)) =
      Set.indicator ((fun y : G => y * a⁻¹) '' (K : Set G)) (fun _ => (1 : ℝ)) := by
    ext x
    have hmem : x * a ∈ (K : Set G) ↔ x ∈ (fun y : G => y * a⁻¹) '' (K : Set G) := by
      constructor
      · intro hx; exact ⟨x * a, hx, by group⟩
      · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
    by_cases hx : x * a ∈ (K : Set G) <;> simp [f, hx]
  have hmeas_open : IsOpen ((fun y : G => y * a⁻¹) '' (K : Set G)) := by
    have : (fun y : G => y * a⁻¹) '' (K : Set G) = (fun x : G => x * a) ⁻¹' (K : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
      · intro hx; exact ⟨x * a, hx, by group⟩
    rw [this]; exact K.isOpen.preimage (continuous_mul_const a)
  rw [hpre, integral_indicator hmeas_open.measurableSet, setIntegral_const,
    Measure.real_def, smul_eq_mul, mul_one,
    integral_indicator K.isOpen.measurableSet, setIntegral_const,
    Measure.real_def, smul_eq_mul, mul_one] at hsc
  exact hsc

lemma modularCharacter_eq_one_of_mem {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) :
    Measure.modularCharacter k = 1 := by
  have h := measure_compact_open_mul_right μ K hKc k
  have heq : (fun x : G => x * k⁻¹) '' (K : Set G) = (K : Set G) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact K.mul_mem hy (K.inv_mem hk)
    · intro hx; exact ⟨x * k, K.mul_mem hx hk, by group⟩
  rw [heq] at h
  have h1 : (Measure.modularCharacter k : ℝ) = 1 :=
    mul_right_cancel₀ (haar_toReal_pos μ K hKc).ne' (by linarith)
  exact NNReal.coe_injective (by simpa using h1)

lemma modCharC_ne_zero {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (h : H) : modCharC h ≠ 0 := by
  have hpos : 0 < Measure.modularCharacter h := Measure.modularCharacterFun_pos h
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr hpos).ne'

lemma measure_conjOpenSubgroup_toReal {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (a : G) :
    (μ (conjOpenSubgroup a K : Set G)).toReal =
      (Measure.modularCharacter a : ℝ) * (μ (K : Set G)).toReal := by
  have heq : (conjOpenSubgroup a K : Set G) =
      (fun x : G => a⁻¹ * x) ⁻¹' ((fun y : G => y * a⁻¹) '' (K : Set G)) := by
    ext x
    constructor
    · intro hx; exact ⟨a⁻¹ * x * a, hx, by group⟩
    · rintro ⟨y, hy, hyx⟩
      change a⁻¹ * x * a ∈ K
      have : a⁻¹ * x * a = y := by
        dsimp only at hyx
        calc a⁻¹ * x * a = (y * a⁻¹) * a := by rw [← hyx]
          _ = y := by group
      rw [this]; exact hy
  rw [heq, measure_preimage_mul]
  exact measure_compact_open_mul_right μ K hKc a

/-! ## Section 2: General `HasHaarIntegral` calculus -/

lemma index_mul_haar_eq {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    {K K₁ : OpenSubgroup G} (hle : K ≤ K₁) (hK₁c : IsCompact (K₁ : Set G)) :
    ∃ T : Finset G,
      (∀ t ∈ T, t ∈ K₁) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁⁻¹ * t₂ ∈ K → t₁ = t₂) ∧
      (∀ x ∈ K₁, ∃ t ∈ T, t⁻¹ * x ∈ K) ∧
      (T.card : ℝ) * (μ (K : Set G)).toReal = (μ (K₁ : Set G)).toReal := by
  obtain ⟨T₀, hdisj₀, hcov₀⟩ := exists_finset_cosets_covering hK₁c K
  classical
  let T : Finset G := T₀.filter (fun t => ∃ x ∈ K₁, t⁻¹ * x ∈ K)
  let f : G → G := fun t => if h : ∃ x ∈ K₁, t⁻¹ * x ∈ K then Classical.choose h else 1
  let T' : Finset G := T.image f
  have hT'_mem : ∀ t' ∈ T', t' ∈ K₁ := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    have hx := (Finset.mem_filter.mp ht).2
    simpa [f, hx] using (Classical.choose_spec hx).1
  have hT'_coset : ∀ t ∈ T, t⁻¹ * f t ∈ K := by
    intro t ht
    have hx := (Finset.mem_filter.mp ht).2
    simpa [f, hx] using (Classical.choose_spec hx).2
  have hT'_disj : ∀ t₁ ∈ T', ∀ t₂ ∈ T', t₁⁻¹ * t₂ ∈ K → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ h12
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp ht₂
    have ha₁2 : a₁⁻¹ * a₂ ∈ K := by
      have : a₁⁻¹ * a₂ = (a₁⁻¹ * f a₁) * ((f a₁)⁻¹ * f a₂) * (a₂⁻¹ * f a₂)⁻¹ := by group
      rw [this]
      exact K.mul_mem (K.mul_mem (hT'_coset a₁ ha₁) h12) (K.inv_mem (hT'_coset a₂ ha₂))
    rw [hdisj₀ a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 ha₁2]
  have hT'_cov : ∀ x ∈ K₁, ∃ t' ∈ T', t'⁻¹ * x ∈ K := by
    intro x hx
    obtain ⟨a, ha₀, hax⟩ := hcov₀ x hx
    have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha₀, ⟨x, hx, hax⟩⟩
    refine ⟨f a, Finset.mem_image_of_mem f haT, ?_⟩
    have : (f a)⁻¹ * x = (a⁻¹ * f a)⁻¹ * (a⁻¹ * x) := by group
    rw [this]; exact K.mul_mem (K.inv_mem (hT'_coset a haT)) hax
  have hcard : (T'.card : ℝ) * (μ (K : Set G)).toReal = (μ (K₁ : Set G)).toReal := by
    have hunion : (K₁ : Set G) = ⋃ t' ∈ T', (fun k : G => t' * k) '' (K : Set G) := by
      ext x
      constructor
      · intro hx
        obtain ⟨t', ht', htx⟩ := hT'_cov x hx
        exact Set.mem_iUnion₂.mpr ⟨t', ht', (mem_leftCoset_iff K t' x).mpr htx⟩
      · intro hx
        obtain ⟨t', ht', htx⟩ := Set.mem_iUnion₂.mp hx
        have heq : x = t' * (t'⁻¹ * x) := by group
        rw [heq]; exact K₁.mul_mem (hT'_mem t' ht') (hle ((mem_leftCoset_iff K t' x).mp htx))
    have hpd : (T' : Set G).PairwiseDisjoint (fun t' => (fun k : G => t' * k) '' (K : Set G)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      change Disjoint _ _; rw [Set.disjoint_iff]
      rintro x ⟨hx₁, hx₂⟩
      have : t₁⁻¹ * t₂ ∈ K := by
        have heq : t₁⁻¹ * t₂ = (t₁⁻¹ * x) * (t₂⁻¹ * x)⁻¹ := by group
        rw [heq]; exact K.mul_mem ((mem_leftCoset_iff K t₁ x).mp hx₁)
          (K.inv_mem ((mem_leftCoset_iff K t₂ x).mp hx₂))
      exact hne (hT'_disj t₁ ht₁ t₂ ht₂ this)
    have hmeas : μ (K₁ : Set G) = ∑ t' ∈ T', μ (K : Set G) := by
      rw [hunion, measure_biUnion_finset hpd (fun t' _ => (isOpen_leftCoset K t').measurableSet)]
      exact Finset.sum_congr rfl fun t' _ => measure_leftCoset μ K t'
    rw [hmeas, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  exact ⟨T', hT'_mem, hT'_disj, hT'_cov, hcard⟩

lemma cosetSum_refine {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K K₁ : OpenSubgroup H} (hle : K ≤ K₁) (hK₁c : IsCompact (K₁ : Set H))
    (S₁ S : Finset H) (ψ : H → W)
    (hfix₁ : ∀ h : H, ∀ k ∈ K₁, ψ (h * k) = ψ h)
    (hdisj₁ : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₁, s₁⁻¹ * s₂ ∈ K₁ → s₁ = s₂)
    (hcov₁ : ∀ h : H, ψ h ≠ 0 → ∃ s₁ ∈ S₁, s₁⁻¹ * h ∈ K₁)
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ K → s₁ = s₂)
    (hcov : ∀ h : H, ψ h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K) :
    ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) • ψ s₁ =
      ∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • ψ s := by
  classical
  obtain ⟨T, hT_mem, hT_disj, hT_cov, hcard⟩ := index_mul_haar_eq μH hle hK₁c
  have h1 : ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) • ψ s₁ =
      ∑ s₁ ∈ S₁, ∑ t ∈ T, ((μH (K : Set H)).toReal : ℂ) • ψ (s₁ * t) := by
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => by rw [hfix₁ s₁ t (hT_mem t ht)]),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hcard]
  rw [h1]
  let P : Finset H := S₁.biUnion (fun s₁ => T.image (fun t => s₁ * t))
  have hP_sum : ∑ s₁ ∈ S₁, ∑ t ∈ T, ((μH (K : Set H)).toReal : ℂ) • ψ (s₁ * t) =
      ∑ p ∈ P, ((μH (K : Set H)).toReal : ℂ) • ψ p := by
    symm
    refine (Finset.sum_biUnion ?_).trans
      (Finset.sum_congr rfl fun s₁ _ => Finset.sum_image (fun _ _ _ _ h => mul_left_cancel h))
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    rintro _ hx₁ hx₂
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hx₂
    have : a₁⁻¹ * a₂ ∈ K₁ := by
      have h : a₁⁻¹ * a₂ = t₁ * t₂⁻¹ := by
        calc a₁⁻¹ * a₂ = a₁⁻¹ * (a₂ * t₂ * t₂⁻¹) := by group
          _ = a₁⁻¹ * (a₁ * t₁ * t₂⁻¹) := by rw [heq]
          _ = t₁ * t₂⁻¹ := by group
      rw [h]; exact K₁.mul_mem (hT_mem t₁ ht₁) (K₁.inv_mem (hT_mem t₂ ht₂))
    exact hne (hdisj₁ a₁ ha₁ a₂ ha₂ this)
  rw [hP_sum]
  have hP_disj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁⁻¹ * p₂ ∈ K → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h12
    obtain ⟨s₁, hs₁, hp₁'⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hp₁'
    obtain ⟨s₂, hs₂, hp₂'⟩ := Finset.mem_biUnion.mp hp₂
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hp₂'
    have hs12 : s₁⁻¹ * s₂ ∈ K₁ := by
      have : s₁⁻¹ * s₂ = t₁ * ((s₁ * t₁)⁻¹ * (s₂ * t₂)) * t₂⁻¹ := by group
      rw [this]; exact K₁.mul_mem (K₁.mul_mem (hT_mem t₁ ht₁) (hle h12))
        (K₁.inv_mem (hT_mem t₂ ht₂))
    have hseq := hdisj₁ s₁ hs₁ s₂ hs₂ hs12; subst hseq
    have ht12 : t₁⁻¹ * t₂ ∈ K := by
      have : t₁⁻¹ * t₂ = (s₁ * t₁)⁻¹ * (s₁ * t₂) := by group
      rw [this]; exact h12
    rw [hT_disj t₁ ht₁ t₂ ht₂ ht12]
  have hP_cov : ∀ h : H, ψ h ≠ 0 → ∃ p ∈ P, p⁻¹ * h ∈ K := by
    intro h hh
    obtain ⟨s₁, hs₁, hs₁h⟩ := hcov₁ h hh
    obtain ⟨t, ht, hth⟩ := hT_cov (s₁⁻¹ * h) hs₁h
    exact ⟨s₁ * t, Finset.mem_biUnion.mpr ⟨s₁, hs₁, Finset.mem_image_of_mem _ ht⟩,
      by simpa [mul_assoc] using hth⟩
  let Pnz := P.filter (fun p => ψ p ≠ 0)
  let Snz := S.filter (fun s => ψ s ≠ 0)
  have hPnz : ∑ p ∈ P, ((μH (K : Set H)).toReal : ℂ) • ψ p =
      ∑ p ∈ Pnz, ((μH (K : Set H)).toReal : ℂ) • ψ p := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp' => by
      simp [show ψ p = 0 by simpa [Pnz, hp] using hp']
  have hSnz : ∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • ψ s =
      ∑ s ∈ Snz, ((μH (K : Set H)).toReal : ℂ) • ψ s := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hs' => by
      simp [show ψ s = 0 by simpa [Snz, hs] using hs']
  rw [hPnz, hSnz]
  refine Finset.sum_bij (fun p hp => Classical.choose (hcov p (Finset.mem_filter.mp hp).2))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hsp := Classical.choose_spec (hcov p (Finset.mem_filter.mp hp).2)
    refine Finset.mem_filter.mpr ⟨hsp.1, ?_⟩
    have : ψ (Classical.choose (hcov p (Finset.mem_filter.mp hp).2)) = ψ p := by
      have h' := hfix₁ (Classical.choose (hcov p (Finset.mem_filter.mp hp).2))
        ((Classical.choose (hcov p (Finset.mem_filter.mp hp).2))⁻¹ * p) (hle hsp.2)
      rw [mul_inv_cancel_left] at h'; exact h'.symm
    rw [this]; exact (Finset.mem_filter.mp hp).2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Classical.choose_spec (hcov p₁ (Finset.mem_filter.mp hp₁).2)).2
    have h2 := (Classical.choose_spec (hcov p₂ (Finset.mem_filter.mp hp₂).2)).2
    rw [← heq] at h2
    have : p₁⁻¹ * p₂ ∈ K := by
      have h : p₁⁻¹ * p₂ = ((Classical.choose (hcov p₁ (Finset.mem_filter.mp hp₁).2))⁻¹ * p₁)⁻¹ *
          ((Classical.choose (hcov p₁ (Finset.mem_filter.mp hp₁).2))⁻¹ * p₂) := by group
      rw [h]; exact K.mul_mem (K.inv_mem h1) h2
    exact hP_disj p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 this
  · intro s hs
    obtain ⟨p, hp, hps⟩ := hP_cov s (Finset.mem_filter.mp hs).2
    have hp_nz : ψ p ≠ 0 := by
      have : ψ p = ψ s := by simpa using (hfix₁ p (p⁻¹ * s) (hle hps)).symm
      rw [this]; exact (Finset.mem_filter.mp hs).2
    refine ⟨p, Finset.mem_filter.mpr ⟨hp, hp_nz⟩, ?_⟩
    have hsp := Classical.choose_spec (hcov p hp_nz)
    have : (Classical.choose (hcov p hp_nz))⁻¹ * s ∈ K := by
      have h : (Classical.choose (hcov p hp_nz))⁻¹ * s =
          ((Classical.choose (hcov p hp_nz))⁻¹ * p) * (p⁻¹ * s) := by group
      rw [h]; exact K.mul_mem hsp.2 hps
    exact hdisj _ hsp.1 s (Finset.mem_filter.mp hs).1 this
  · intro p hp
    have hsp := (Classical.choose_spec (hcov p (Finset.mem_filter.mp hp).2)).2
    have : ψ (Classical.choose (hcov p (Finset.mem_filter.mp hp).2)) = ψ p := by
      have h' := hfix₁ (Classical.choose (hcov p (Finset.mem_filter.mp hp).2))
        ((Classical.choose (hcov p (Finset.mem_filter.mp hp).2))⁻¹ * p) (hle hsp)
      rw [mul_inv_cancel_left] at h'; exact h'.symm
    rw [this]

lemma hasHaarIntegral_unique {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type*} [AddCommGroup W] [Module ℂ W] {ψ : H → W} {v₁ v₂ : W}
    (h₁ : HasHaarIntegral μH ψ v₁) (h₂ : HasHaarIntegral μH ψ v₂) : v₁ = v₂ := by
  obtain ⟨K₁, S₁, hK₁c, hfix₁, hdisj₁, hcov₁, rfl⟩ := h₁
  obtain ⟨K₂, S₂, hK₂c, hfix₂, hdisj₂, hcov₂, rfl⟩ := h₂
  let K : OpenSubgroup H := K₁ ⊓ K₂
  have hC : IsCompact (⋃ s₁ ∈ S₁, (fun k : H => s₁ * k) '' (K₁ : Set H)) :=
    S₁.finite_toSet.isCompact_biUnion (fun s₁ _ => isCompact_leftCoset K₁ hK₁c s₁)
  obtain ⟨S, hdisj, hcovC⟩ := exists_finset_cosets_covering hC K
  have hcov : ∀ h : H, ψ h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K := by
    intro h hh
    obtain ⟨s₁, hs₁, hs₁h⟩ := hcov₁ h hh
    exact hcovC h (Set.mem_iUnion₂.mpr ⟨s₁, hs₁, (mem_leftCoset_iff K₁ s₁ h).mpr hs₁h⟩)
  exact (cosetSum_refine μH inf_le_left hK₁c S₁ S ψ hfix₁ hdisj₁ hcov₁ hdisj hcov).trans
    (cosetSum_refine μH inf_le_right hK₂c S₂ S ψ hfix₂ hdisj₂ hcov₂ hdisj hcov).symm

lemma hasHaarIntegral_exists {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] (μH : Measure H)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : OpenSubgroup H) (hKc : IsCompact (K : Set H))
    {C : Set H} (hC : IsCompact C) (ψ : H → W)
    (hfix : ∀ h : H, ∀ k ∈ K, ψ (h * k) = ψ h)
    (hsupp : ∀ h : H, ψ h ≠ 0 → h ∈ C) :
    ∃ v : W, HasHaarIntegral μH ψ v := by
  obtain ⟨S, hdisj, hcovC⟩ := exists_finset_cosets_covering hC K
  exact ⟨∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • ψ s,
    K, S, hKc, hfix, hdisj, fun h hh => hcovC h (hsupp h hh), rfl⟩

lemma hasHaarIntegral_eq_integral {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [Measure.IsHaarMeasure μH]
    {φ : H → ℂ} {v : ℂ} (hv : HasHaarIntegral μH φ v) :
    v = ∫ h, φ h ∂μH := by
  obtain ⟨K, S, hKc, hfix, hdisj, hcov, rfl⟩ := hv
  have hexp : φ = fun x =>
      ∑ s ∈ S, Set.indicator ((fun k : H => s * k) '' (K : Set H)) (fun _ => φ s) x := by
    funext x; exact eq_sum_indicator_of_fix_right K S φ hfix hdisj hcov x
  have hint : ∫ x, φ x ∂μH = ∫ x, ∑ s ∈ S,
      Set.indicator ((fun k : H => s * k) '' (K : Set H)) (fun _ => φ s) x ∂μH :=
    congrArg (fun g => ∫ x, g x ∂μH) hexp
  rw [hint, integral_finsetSum S (fun s _ => integrable_ind_coset μH K hKc s (φ s))]
  exact Finset.sum_congr rfl fun s _ => by
    rw [integral_indicator_leftCoset μH K s (φ s), smul_eq_mul]

lemma hasHaarIntegral_of_hecke {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    (φ : HeckeSpace H) :
    HasHaarIntegral μH φ.1 (∫ h, φ.1 h ∂μH) := by
  obtain ⟨K, hKc, hfix⟩ := exists_compact_open_fix_right φ
  obtain ⟨v, hv⟩ := hasHaarIntegral_exists μH K hKc φ.2.2 φ.1 hfix
    (fun h hh => subset_tsupport φ.1 hh)
  rwa [hasHaarIntegral_eq_integral μH hv] at hv

lemma hasHaarIntegral_congr {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (μH : Measure H) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ψ₁ ψ₂ : H → W} {v : W} (h : ψ₁ = ψ₂) (hv : HasHaarIntegral μH ψ₁ v) :
    HasHaarIntegral μH ψ₂ v := h ▸ hv

lemma hasHaarIntegral_zero {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] [MeasurableSpace H]
    (μH : Measure H) {W : Type*} [AddCommGroup W] [Module ℂ W] :
    HasHaarIntegral μH (fun _ : H => (0 : W)) 0 := by
  obtain ⟨K, hKc, _⟩ := exists_compact_openSubgroup_subset isOpen_univ (Set.mem_univ (1 : H))
  exact ⟨K, ∅, hKc, fun _ _ _ => rfl, by simp, by simp, by simp⟩

lemma hasHaarIntegral_smul {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (μH : Measure H) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (c : ℂ) {ψ : H → W} {v : W} (hv : HasHaarIntegral μH ψ v) :
    HasHaarIntegral μH (fun h => c • ψ h) (c • v) := by
  obtain ⟨K, S, hKc, hfix, hdisj, hcov, rfl⟩ := hv
  refine ⟨K, S, hKc, fun h k hk => by simp [hfix h k hk], hdisj,
    fun h hh => hcov h (fun h0 => hh (by simp [h0])), ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => smul_comm c _ _

lemma hasHaarIntegral_add {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ψ₁ ψ₂ : H → W} {v₁ v₂ : W}
    (h₁ : HasHaarIntegral μH ψ₁ v₁) (h₂ : HasHaarIntegral μH ψ₂ v₂) :
    HasHaarIntegral μH (fun h => ψ₁ h + ψ₂ h) (v₁ + v₂) := by
  obtain ⟨K₁, S₁, hK₁c, hfix₁, hdisj₁, hcov₁, rfl⟩ := h₁
  obtain ⟨K₂, S₂, hK₂c, hfix₂, hdisj₂, hcov₂, rfl⟩ := h₂
  let K : OpenSubgroup H := K₁ ⊓ K₂
  have hKc : IsCompact (K : Set H) := isCompact_inf_openSubgroup hK₁c
  have hC : IsCompact ((⋃ s₁ ∈ S₁, (fun k : H => s₁ * k) '' (K₁ : Set H)) ∪
      (⋃ s₂ ∈ S₂, (fun k : H => s₂ * k) '' (K₂ : Set H))) :=
    (S₁.finite_toSet.isCompact_biUnion (fun s₁ _ => isCompact_leftCoset K₁ hK₁c s₁)).union
      (S₂.finite_toSet.isCompact_biUnion (fun s₂ _ => isCompact_leftCoset K₂ hK₂c s₂))
  obtain ⟨S, hdisj, hcovC⟩ := exists_finset_cosets_covering hC K
  have hcov_1 : ∀ h : H, ψ₁ h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K := by
    intro h hh; obtain ⟨s₁, hs₁, hs₁h⟩ := hcov₁ h hh
    exact hcovC h (Or.inl (Set.mem_iUnion₂.mpr ⟨s₁, hs₁, (mem_leftCoset_iff K₁ s₁ h).mpr hs₁h⟩))
  have hcov_2 : ∀ h : H, ψ₂ h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K := by
    intro h hh; obtain ⟨s₂, hs₂, hs₂h⟩ := hcov₂ h hh
    exact hcovC h (Or.inr (Set.mem_iUnion₂.mpr ⟨s₂, hs₂, (mem_leftCoset_iff K₂ s₂ h).mpr hs₂h⟩))
  have hcov_12 : ∀ h : H, ψ₁ h + ψ₂ h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K := fun h hh => by
    classical
    exact if h10 : ψ₁ h = 0 then hcov_2 h (by simpa [h10] using hh) else hcov_1 h h10
  refine ⟨K, S, hKc, fun h k hk => by simp [hfix₁ h k hk.1, hfix₂ h k hk.2], hdisj, hcov_12, ?_⟩
  rw [cosetSum_refine μH inf_le_left hK₁c S₁ S ψ₁ hfix₁ hdisj₁ hcov₁ hdisj hcov_1,
    cosetSum_refine μH inf_le_right hK₂c S₂ S ψ₂ hfix₂ hdisj₂ hcov₂ hdisj hcov_2,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => (smul_add _ _ _).symm

lemma hasHaarIntegral_sum {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W ι : Type*} [AddCommGroup W] [Module ℂ W] (I : Finset ι)
    (ψ : ι → H → W) (v : ι → W) (hv : ∀ i ∈ I, HasHaarIntegral μH (ψ i) (v i)) :
    HasHaarIntegral μH (fun h => ∑ i ∈ I, ψ i h) (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasHaarIntegral_zero μH
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using hasHaarIntegral_add μH
      (hv a (Finset.mem_insert_self a s)) (ih (fun i hi => hv i (Finset.mem_insert_of_mem hi)))

lemma hasHaarIntegral_map {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (μH : Measure H) {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] (T : W₁ →ₗ[ℂ] W₂)
    {ψ : H → W₁} {v : W₁} (hv : HasHaarIntegral μH ψ v) :
    HasHaarIntegral μH (fun h => T (ψ h)) (T v) := by
  obtain ⟨K, S, hKc, hfix, hdisj, hcov, rfl⟩ := hv
  refine ⟨K, S, hKc, fun h k hk => by simp [hfix h k hk], hdisj,
    fun h hh => hcov h (fun h0 => hh (by simp [h0])), ?_⟩
  rw [map_sum]; exact Finset.sum_congr rfl fun s _ => map_smul T _ _

lemma hasHaarIntegral_mul_left {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] (μH : Measure H) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (a : H) {ψ : H → W} {v : W} (hv : HasHaarIntegral μH ψ v) :
    HasHaarIntegral μH (fun h => ψ (a * h)) v := by
  obtain ⟨K, S, hKc, hfix, hdisj, hcov, rfl⟩ := hv
  classical
  refine ⟨K, S.image (fun s => a⁻¹ * s), hKc,
    fun h k hk => by simpa [mul_assoc] using hfix (a * h) k hk, ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ h12
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hs₂
    have : t₁⁻¹ * t₂ ∈ K := by
      have h : t₁⁻¹ * t₂ = (a⁻¹ * t₁)⁻¹ * (a⁻¹ * t₂) := by group
      rw [h]; exact h12
    rw [hdisj t₁ ht₁ t₂ ht₂ this]
  · intro h hh
    obtain ⟨t, ht, hth⟩ := hcov (a * h) hh
    exact ⟨a⁻¹ * t, Finset.mem_image_of_mem _ ht, by simpa [mul_assoc] using hth⟩
  · rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel h)]
    exact Finset.sum_congr rfl fun s _ => by simp

lemma hasHaarIntegral_mul_right {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [Measure.IsHaarMeasure μH] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (a : H) {ψ : H → W} {v : W} (hv : HasHaarIntegral μH ψ v) :
    HasHaarIntegral μH (fun h => ψ (h * a)) (modCharC a • v) := by
  obtain ⟨K, S, hKc, hfix, hdisj, hcov, rfl⟩ := hv
  classical
  let K' : OpenSubgroup H := conjOpenSubgroup a K
  have hK'c : IsCompact (K' : Set H) := isCompact_conjOpenSubgroup a K hKc
  refine ⟨K', S.image (fun s => s * a⁻¹), hK'c, ?_, ?_, ?_, ?_⟩
  · intro h k hk
    change ψ (h * k * a) = ψ (h * a)
    have heq : h * k * a = (h * a) * (a⁻¹ * k * a) := by group
    rw [heq]; exact hfix (h * a) (a⁻¹ * k * a) hk
  · intro s₁ hs₁ s₂ hs₂ h12
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hs₂
    have : t₁⁻¹ * t₂ ∈ K := by
      have h : t₁⁻¹ * t₂ = a⁻¹ * ((t₁ * a⁻¹)⁻¹ * (t₂ * a⁻¹)) * a := by group
      rw [h]; exact h12
    rw [hdisj t₁ ht₁ t₂ ht₂ this]
  · intro h hh
    obtain ⟨t, ht, hth⟩ := hcov (h * a) hh
    refine ⟨t * a⁻¹, Finset.mem_image_of_mem _ ht, ?_⟩
    change a⁻¹ * ((t * a⁻¹)⁻¹ * h) * a ∈ K
    have : a⁻¹ * ((t * a⁻¹)⁻¹ * h) * a = t⁻¹ * (h * a) := by group
    rw [this]; exact hth
  · rw [Finset.sum_image (fun _ _ _ _ h => mul_right_cancel h), Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [measure_conjOpenSubgroup_toReal μH K hKc a, Complex.ofReal_mul, mul_smul]
    simp [modCharC, mul_assoc]

lemma hasHaarIntegral_single_coset {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H]
    (μH : Measure H) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : OpenSubgroup H) (hKc : IsCompact (K : Set H)) (s : H) (w : W) :
    HasHaarIntegral μH
      (fun h => Set.indicator ((fun k : H => s * k) '' (K : Set H)) (fun _ => (1 : ℂ)) h • w)
      (((μH (K : Set H)).toReal : ℂ) • w) := by
  refine ⟨K, {s}, hKc, ?_, by simp, ?_, by simp⟩
  · intro h k hk
    have hiff : h * k ∈ (fun u : H => s * u) '' (K : Set H) ↔
        h ∈ (fun u : H => s * u) '' (K : Set H) := by
      simp only [mem_leftCoset_iff]
      exact ⟨fun hhk => by
        have : s⁻¹ * h = (s⁻¹ * (h * k)) * k⁻¹ := by group
        rw [this]; exact K.mul_mem hhk (K.inv_mem hk),
        fun hh => by simpa [mul_assoc] using K.mul_mem hh hk⟩
    by_cases hh : h ∈ (fun u : H => s * u) '' (K : Set H)
    · simp only [Set.indicator_of_mem hh, Set.indicator_of_mem (hiff.mpr hh)]
    · simp only [Set.indicator_of_notMem hh, Set.indicator_of_notMem (mt hiff.mp hh)]
  · intro h hh
    by_cases hmem : h ∈ (fun u : H => s * u) '' (K : Set H)
    · exact ⟨s, Finset.mem_singleton_self s, (mem_leftCoset_iff K s h).mp hmem⟩
    · exact absurd (by simp only [Set.indicator_of_notMem hmem, zero_smul]) hh

/-! ## Section 3: Convolution, `ℋ(H)`-action on `W`, `R`, and `leftHeckeFun` -/

lemma convFun_eq_sum {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (f₁ f₂ : HeckeSpace G) (K₁ : OpenSubgroup G) (hK₁c : IsCompact (K₁ : Set G)) (S₁ : Finset G)
    (hfix₁ : ∀ g k, k ∈ K₁ → f₁.1 (g * k) = f₁.1 g)
    (hfix₂ : ∀ k g, k ∈ K₁ → f₂.1 (k * g) = f₂.1 g)
    (hdisj₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, a⁻¹ * b ∈ K₁ → a = b)
    (hcov₁ : ∀ g, f₁.1 g ≠ 0 → ∃ s ∈ S₁, s⁻¹ * g ∈ K₁) (x : G) :
    convFun μ f₁.1 f₂.1 x =
      ∑ s ∈ S₁, ((μ (K₁ : Set G)).toReal : ℂ) * (f₁.1 s * f₂.1 (s⁻¹ * x)) := by
  have hh : HasHaarIntegral μ (fun y => f₁.1 y * f₂.1 (y⁻¹ * x))
      (∑ s ∈ S₁, ((μ (K₁ : Set G)).toReal : ℂ) • (f₁.1 s * f₂.1 (s⁻¹ * x))) := by
    refine ⟨K₁, S₁, hK₁c, ?_, hdisj₁, fun y hy => hcov₁ y (fun h0 => hy (by simp [h0])), rfl⟩
    intro y k hk
    simp only [hfix₁ y k hk, mul_inv_rev, mul_assoc]
    rw [hfix₂ k⁻¹ (y⁻¹ * x) (K₁.inv_mem hk)]
  simpa [convFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μ hh).symm

lemma isHeckeFun_finset_sum {G ι : Type u} [TopologicalSpace G]
    (I : Finset ι) (f : ι → G → ℂ) (hf : ∀ i ∈ I, IsHeckeFun (f i)) :
    IsHeckeFun (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]; exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩

lemma isHeckeFun_convFun {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (f₁ f₂ : HeckeSpace G) : IsHeckeFun (convFun μ f₁.1 f₂.1) := by
  obtain ⟨K₁r, hK₁rc, hfix₁r⟩ := exists_compact_open_fix_right f₁
  obtain ⟨K₂l, _, hfix₂l⟩ := exists_compact_open_fix_left f₂
  let K₁ : OpenSubgroup G := K₁r ⊓ K₂l
  have hK₁c : IsCompact (K₁ : Set G) := isCompact_inf_openSubgroup hK₁rc
  obtain ⟨S₁, hdisj₁, hcov₁⟩ := exists_finset_cosets_covering f₁.2.2 K₁
  have hexp : convFun μ f₁.1 f₂.1 = fun x =>
      ∑ s ∈ S₁, (((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s) * f₂.1 (s⁻¹ * x) := by
    funext x
    rw [convFun_eq_sum μ f₁ f₂ K₁ hK₁c S₁
      (fun g k hk => hfix₁r g k hk.1) (fun k g hk => hfix₂l k g hk.2) hdisj₁
      (fun g hg => hcov₁ g (subset_tsupport f₁.1 hg)) x]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hexp]
  refine isHeckeFun_finset_sum S₁ _ fun s _ => ?_
  exact ⟨(f₂.2.1.comp_continuous (continuous_const_mul s⁻¹)).comp
      (fun z => (((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s) * z),
    (f₂.2.2.comp_homeomorph (Homeomorph.mulLeft s⁻¹)).mul_left⟩

lemma convFun_assoc {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    (f₁ f₂ f₃ : HeckeSpace G) :
    convFun μ (convFun μ f₁.1 f₂.1) f₃.1 = convFun μ f₁.1 (convFun μ f₂.1 f₃.1) := by
  obtain ⟨K₁r, hK₁rc, hfix₁r⟩ := exists_compact_open_fix_right f₁
  obtain ⟨K₂l, _, hfix₂l⟩ := exists_compact_open_fix_left f₂
  obtain ⟨K₂r, hK₂rc, hfix₂r⟩ := exists_compact_open_fix_right f₂
  obtain ⟨K₃l, _, hfix₃l⟩ := exists_compact_open_fix_left f₃
  let K₁ : OpenSubgroup G := K₁r ⊓ K₂l
  let K₂ : OpenSubgroup G := K₂r ⊓ K₃l
  have hK₁c : IsCompact (K₁ : Set G) := isCompact_inf_openSubgroup hK₁rc
  have hK₂c : IsCompact (K₂ : Set G) := isCompact_inf_openSubgroup hK₂rc
  obtain ⟨S₁, hdisj₁, hcov₁C⟩ := exists_finset_cosets_covering f₁.2.2 K₁
  obtain ⟨S₂, hdisj₂, hcov₂C⟩ := exists_finset_cosets_covering f₂.2.2 K₂
  have hcov₁ : ∀ g, f₁.1 g ≠ 0 → ∃ s ∈ S₁, s⁻¹ * g ∈ K₁ :=
    fun g hg => hcov₁C g (subset_tsupport f₁.1 hg)
  have hcov₂ : ∀ g, f₂.1 g ≠ 0 → ∃ s ∈ S₂, s⁻¹ * g ∈ K₂ :=
    fun g hg => hcov₂C g (subset_tsupport f₂.1 hg)
  funext x
  have h12_exp : convFun μ f₁.1 f₂.1 = fun z =>
      ∑ s₁ ∈ S₁, ((μ (K₁ : Set G)).toReal : ℂ) * (f₁.1 s₁ * f₂.1 (s₁⁻¹ * z)) := by
    funext z; exact convFun_eq_sum μ f₁ f₂ K₁ hK₁c S₁
      (fun g k hk => hfix₁r g k hk.1) (fun k g hk => hfix₂l k g hk.2) hdisj₁ hcov₁ z
  let target : ℂ := ∑ s₁ ∈ S₁, ((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s₁ *
    (∑ s₂ ∈ S₂, ((μ (K₂ : Set G)).toReal : ℂ) * (f₂.1 s₂ * f₃.1 ((s₁ * s₂)⁻¹ * x)))
  have hLHS : convFun μ (convFun μ f₁.1 f₂.1) f₃.1 x = target := by
    have hhi : HasHaarIntegral μ (fun z => convFun μ f₁.1 f₂.1 z * f₃.1 (z⁻¹ * x)) target := by
      have hterm : ∀ s₁ ∈ S₁, HasHaarIntegral μ
          (fun z => ((μ (K₁ : Set G)).toReal : ℂ) * (f₁.1 s₁ * f₂.1 (s₁⁻¹ * z)) * f₃.1 (z⁻¹ * x))
          (((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s₁ *
            (∑ s₂ ∈ S₂, ((μ (K₂ : Set G)).toReal : ℂ) *
              (f₂.1 s₂ * f₃.1 ((s₁ * s₂)⁻¹ * x)))) := by
        intro s₁ _
        have hbase : HasHaarIntegral μ (fun u => f₂.1 u * f₃.1 (u⁻¹ * (s₁⁻¹ * x)))
            (∑ s₂ ∈ S₂, ((μ (K₂ : Set G)).toReal : ℂ) •
              (f₂.1 s₂ * f₃.1 (s₂⁻¹ * (s₁⁻¹ * x)))) := by
          refine ⟨K₂, S₂, hK₂c, ?_, hdisj₂, fun u hu => hcov₂ u (fun h0 => hu (by simp [h0])), rfl⟩
          intro u k hk
          simp only [hfix₂r u k hk.1, mul_inv_rev, mul_assoc]
          rw [hfix₃l k⁻¹ (u⁻¹ * (s₁⁻¹ * x)) (K₃l.inv_mem hk.2)]
        have hsm := hasHaarIntegral_smul μ (((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s₁)
          (hasHaarIntegral_mul_left μ s₁⁻¹ hbase)
        have hfun : (fun z => ((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s₁ •
            (f₂.1 (s₁⁻¹ * z) * f₃.1 ((s₁⁻¹ * z)⁻¹ * (s₁⁻¹ * x)))) =
            (fun z => ((μ (K₁ : Set G)).toReal : ℂ) * (f₁.1 s₁ * f₂.1 (s₁⁻¹ * z)) *
              f₃.1 (z⁻¹ * x)) := by
          funext z; simp only [smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        have hval : (((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s₁) •
            (∑ s₂ ∈ S₂, ((μ (K₂ : Set G)).toReal : ℂ) •
              (f₂.1 s₂ * f₃.1 (s₂⁻¹ * (s₁⁻¹ * x)))) =
            ((μ (K₁ : Set G)).toReal : ℂ) * f₁.1 s₁ *
              (∑ s₂ ∈ S₂, ((μ (K₂ : Set G)).toReal : ℂ) *
                (f₂.1 s₂ * f₃.1 ((s₁ * s₂)⁻¹ * x))) := by
          simp only [smul_eq_mul, mul_inv_rev, mul_assoc]
        rw [hval] at hsm
        exact hasHaarIntegral_congr μ (by
          funext z
          simp only [smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]) hsm
      exact hasHaarIntegral_congr μ
        (by funext z; rw [h12_exp, Finset.sum_mul]) (hasHaarIntegral_sum μ S₁ _ _ hterm)
    exact (hasHaarIntegral_eq_integral μ hhi).symm
  have hRHS : convFun μ f₁.1 (convFun μ f₂.1 f₃.1) x = target := by
    have h23_fix_l : ∀ k g, k ∈ K₁ → convFun μ f₂.1 f₃.1 (k * g) = convFun μ f₂.1 f₃.1 g := by
      intro k g hk
      have hsub : convFun μ f₂.1 f₃.1 (k * g) = ∫ y, f₂.1 (k * y) * f₃.1 (y⁻¹ * g) ∂μ := by
        have := integral_mul_left_eq_self (μ := μ) (fun z => f₂.1 z * f₃.1 (z⁻¹ * (k * g))) k
        simpa [convFun, mul_inv_rev, mul_assoc] using this.symm
      rw [hsub]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only; rw [hfix₂l k y hk.2])
    rw [convFun_eq_sum μ f₁ ⟨convFun μ f₂.1 f₃.1, isHeckeFun_convFun μ f₂ f₃⟩
      K₁ hK₁c S₁ (fun g k hk => hfix₁r g k hk.1) h23_fix_l hdisj₁ hcov₁ x]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    change ((μ (K₁ : Set G)).toReal : ℂ) * (f₁.1 s₁ * convFun μ f₂.1 f₃.1 (s₁⁻¹ * x)) = _
    rw [convFun_eq_sum μ f₂ f₃ K₂ hK₂c S₂
      (fun g k hk => hfix₂r g k hk.1) (fun k g hk => hfix₃l k g hk.2) hdisj₂ hcov₂ (s₁⁻¹ * x)]
    simp only [mul_inv_rev, mul_assoc]
  rw [hLHS, hRHS]

lemma heckeAct_exists_unique {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (_hσ : IsSmoothRep σ) (φ : HeckeSpace H) (w : W) :
    ∃! w' : W, HasHaarIntegral μH (fun h => φ.1 h • σ h w) w' := by
  obtain ⟨Kφ, hKφc, hfixφ⟩ := exists_compact_open_fix_right φ
  obtain ⟨Kw, hKw⟩ := _hσ w
  let K : OpenSubgroup H := Kφ ⊓ Kw
  obtain ⟨v, hv⟩ := hasHaarIntegral_exists μH K (isCompact_inf_openSubgroup hKφc) φ.2.2
    (fun h => φ.1 h • σ h w)
    (fun h k hk => by simp only [hfixφ h k hk.1, map_mul, Module.End.mul_apply, hKw k hk.2])
    (fun h hh => subset_tsupport φ.1 (fun h0 => hh (by simp [h0])))
  exact ⟨v, hv, fun u hu => hasHaarIntegral_unique μH hu hv⟩

lemma heckeAct_assoc {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (_hσ : IsSmoothRep σ) (φ₁ φ₂ : HeckeSpace H) (w w₂ w₁₂ : W)
    (h₂ : HasHaarIntegral μH (fun h => φ₂.1 h • σ h w) w₂)
    (h₁₂ : HasHaarIntegral μH (fun h => φ₁.1 h • σ h w₂) w₁₂) :
    HasHaarIntegral μH (fun h => convFun μH φ₁.1 φ₂.1 h • σ h w) w₁₂ := by
  obtain ⟨K₁r, hK₁rc, hfix₁r⟩ := exists_compact_open_fix_right φ₁
  obtain ⟨K₂l, _, hfix₂l⟩ := exists_compact_open_fix_left φ₂
  let K₁ : OpenSubgroup H := K₁r ⊓ K₂l
  have hK₁c : IsCompact (K₁ : Set H) := isCompact_inf_openSubgroup hK₁rc
  obtain ⟨S₁, hdisj₁, hcov₁C⟩ := exists_finset_cosets_covering φ₁.2.2 K₁
  have hcov₁ : ∀ h, φ₁.1 h ≠ 0 → ∃ s ∈ S₁, s⁻¹ * h ∈ K₁ :=
    fun h hh => hcov₁C h (subset_tsupport φ₁.1 hh)
  have hKw₂ : ∀ k ∈ K₁, σ k w₂ = w₂ := by
    intro k hk
    have hlin : HasHaarIntegral μH (fun h => φ₂.1 h • σ (k * h) w) (σ k w₂) :=
      hasHaarIntegral_congr μH
        (by funext h; simp [map_smul, map_mul, Module.End.mul_apply])
        (hasHaarIntegral_map μH (σ k) h₂)
    have hsh : HasHaarIntegral μH (fun h => φ₂.1 h • σ (k * h) w) w₂ :=
      hasHaarIntegral_congr μH
        (by funext h; rw [hfix₂l k h hk.2]) (hasHaarIntegral_mul_left μH k h₂)
    exact hasHaarIntegral_unique μH hlin hsh
  have hw₁₂_eq : w₁₂ = ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) • (φ₁.1 s₁ • σ s₁ w₂) :=
    hasHaarIntegral_unique μH h₁₂ ⟨K₁, S₁, hK₁c,
      fun h k hk => by simp [hfix₁r h k hk.1, map_mul, Module.End.mul_apply, hKw₂ k hk],
      hdisj₁, fun h hh => hcov₁ h (fun h0 => hh (by simp [h0])), rfl⟩
  have hconv_exp : convFun μH φ₁.1 φ₂.1 = fun z =>
      ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) * (φ₁.1 s₁ * φ₂.1 (s₁⁻¹ * z)) := by
    funext z; exact convFun_eq_sum μH φ₁ φ₂ K₁ hK₁c S₁
      (fun g k hk => hfix₁r g k hk.1) (fun k g hk => hfix₂l k g hk.2) hdisj₁ hcov₁ z
  have hsum : HasHaarIntegral μH
      (fun h => ∑ s₁ ∈ S₁, (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) •
        (φ₂.1 (s₁⁻¹ * h) • σ h w))
      (∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) • (φ₁.1 s₁ • σ s₁ w₂)) := by
    refine hasHaarIntegral_sum μH S₁ _ _ fun s₁ _ => ?_
    have h1 : HasHaarIntegral μH (fun h => φ₂.1 h • σ (s₁ * h) w) (σ s₁ w₂) :=
      hasHaarIntegral_congr μH (by funext h; simp [map_smul, map_mul, Module.End.mul_apply])
        (hasHaarIntegral_map μH (σ s₁) h₂)
    have h2 : HasHaarIntegral μH (fun h => φ₂.1 (s₁⁻¹ * h) • σ h w) (σ s₁ w₂) :=
      hasHaarIntegral_congr μH (by funext h; simp)
        (hasHaarIntegral_mul_left μH s₁⁻¹ h1)
    simpa [mul_smul] using hasHaarIntegral_smul μH (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) h2
  rw [hw₁₂_eq]
  exact hasHaarIntegral_congr μH (by
    funext h; rw [hconv_exp, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s₁ _ => by simp [mul_smul]) hsum

lemma heckeAct_idemp_fix {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (w : W) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      HasHaarIntegral μH (fun h => idempFun μH K 1 h • σ h w) w := by
  obtain ⟨Kw, hKw⟩ := hσ w
  obtain ⟨K, hKc, hKle⟩ := exists_compact_openSubgroup_subset Kw.isOpen Kw.one_mem
  refine ⟨K, hKc, ?_⟩
  have h2 := hasHaarIntegral_smul μH ((μH (K : Set H)).toReal : ℂ)⁻¹
    (hasHaarIntegral_single_coset μH K hKc 1 w)
  have hval : ((μH (K : Set H)).toReal : ℂ)⁻¹ • (((μH (K : Set H)).toReal : ℂ) • w) = w := by
    rw [smul_smul, inv_mul_cancel₀ (haar_toReal_ne_zero μH K hKc), one_smul]
  rw [hval] at h2
  refine hasHaarIntegral_congr μH ?_ h2
  funext h
  by_cases hh : h ∈ (fun k : H => (1 : H) * k) '' (K : Set H)
  · have hm : h ∈ K := by rw [mem_leftCoset_iff, inv_one, one_mul] at hh; exact hh
    simp only [idempFun, Set.indicator_of_mem hh, hKw h (hKle hm), smul_smul, mul_one]
  · simp only [idempFun, Set.indicator_of_notMem hh, zero_smul, smul_zero]

/-- Common compact open subgroup + finite coset expansion for `rightActFun`. -/
lemma rightActFun_coset_exp {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    (φ : HeckeSpace H) (f : HeckeSpace G) :
    ∃ (K : OpenSubgroup H) (S : Finset H), IsCompact (K : Set H) ∧
      (∀ h k, k ∈ K → φ.1 (h * k) = φ.1 h) ∧
      (∀ h ∈ tsupport φ.1, ∀ k ∈ K, ∀ g : G, f.1 ((h : G) * (k : G) * g) = f.1 ((h : G) * g)) ∧
      (∀ a ∈ S, ∀ b ∈ S, a⁻¹ * b ∈ K → a = b) ∧
      (∀ h, φ.1 h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K) ∧
      ∀ g : G, rightActFun H μH φ.1 f.1 g =
        ∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) * (φ.1 s * f.1 ((s : G) * g)) := by
  obtain ⟨Kφ, hKφc, hfixφ⟩ := exists_compact_open_fix_right φ
  obtain ⟨Kc, _, hfixc⟩ := exists_compact_open_fix_conj f (φ.2.2.image continuous_subtype_val)
  let K : OpenSubgroup H := Kφ ⊓ restrictOpenSubgroup H Kc
  have hKc : IsCompact (K : Set H) := isCompact_inf_openSubgroup hKφc
  obtain ⟨S, hdisj, hcovC⟩ := exists_finset_cosets_covering φ.2.2 K
  have hcov : ∀ h, φ.1 h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K :=
    fun h hh => hcovC h (subset_tsupport φ.1 hh)
  refine ⟨K, S, hKc, fun h k hk => hfixφ h k hk.1,
    fun h hh k hk g => hfixc (h : G) ⟨h, hh, rfl⟩ (k : G) hk.2 g, hdisj, hcov, fun g => ?_⟩
  have hh : HasHaarIntegral μH (fun h : H => φ.1 h * f.1 ((h : G) * g))
      (∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • (φ.1 s * f.1 ((s : G) * g))) := by
    refine ⟨K, S, hKc, ?_, hdisj, fun h hh => hcov h (fun h0 => hh (by simp [h0])), rfl⟩
    intro h k hk
    by_cases hmem : h ∈ tsupport φ.1
    · simp only [hfixφ h k hk.1, Subgroup.coe_mul, hfixc (h : G) ⟨h, hmem, rfl⟩ (k : G) hk.2 g]
    · have h0 : φ.1 h = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [hfixφ h k hk.1, h0]
  simpa [rightActFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μH hh).symm

lemma isHeckeFun_rightActFun {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    (φ : HeckeSpace H) (f : HeckeSpace G) :
    IsHeckeFun (rightActFun H μH φ.1 f.1) := by
  obtain ⟨K, S, _, _, _, _, _, hexp⟩ := rightActFun_coset_exp H μH φ f
  have heq : rightActFun H μH φ.1 f.1 = fun g =>
      ∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) * f.1 ((s : G) * g) := by
    funext g; rw [hexp g]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [heq]
  exact isHeckeFun_finset_sum S _ fun s _ =>
    ⟨(f.2.1.comp_continuous (continuous_const_mul (s : G))).comp
        (fun z => (((μH (K : Set H)).toReal : ℂ) * φ.1 s) * z),
      (f.2.2.comp_homeomorph (Homeomorph.mulLeft (s : G))).mul_left⟩

lemma rightActFun_assoc {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    (φ₁ φ₂ : HeckeSpace H) (f : HeckeSpace G) :
    rightActFun H μH (convFun μH φ₁.1 φ₂.1) f.1 =
      rightActFun H μH φ₂.1 (rightActFun H μH φ₁.1 f.1) := by
  obtain ⟨K₁r, hK₁rc, hfix₁r⟩ := exists_compact_open_fix_right φ₁
  obtain ⟨K₂l, _, hfix₂l⟩ := exists_compact_open_fix_left φ₂
  obtain ⟨K₂r, hK₂rc, hfix₂r⟩ := exists_compact_open_fix_right φ₂
  obtain ⟨Kc₁, _, hfixc₁⟩ := exists_compact_open_fix_conj f (φ₁.2.2.image continuous_subtype_val)
  obtain ⟨Kc₁₂, _, hfixc₁₂⟩ := exists_compact_open_fix_conj f
    ((φ₁.2.2.image (continuous_subtype_val : Continuous (Subtype.val : H → G))).mul
      (φ₂.2.2.image (continuous_subtype_val : Continuous (Subtype.val : H → G))))
  let K₁ : OpenSubgroup H := K₁r ⊓ K₂l ⊓ restrictOpenSubgroup H Kc₁
  let K₂ : OpenSubgroup H := K₂r ⊓ restrictOpenSubgroup H Kc₁₂
  have hK₁c : IsCompact (K₁ : Set H) :=
    isCompact_inf_openSubgroup (isCompact_inf_openSubgroup hK₁rc)
  have hK₂c : IsCompact (K₂ : Set H) := isCompact_inf_openSubgroup hK₂rc
  obtain ⟨S₁, hdisj₁, hcov₁C⟩ := exists_finset_cosets_covering φ₁.2.2 K₁
  obtain ⟨S₂, hdisj₂, hcov₂C⟩ := exists_finset_cosets_covering φ₂.2.2 K₂
  have hcov₁ : ∀ h, φ₁.1 h ≠ 0 → ∃ s ∈ S₁, s⁻¹ * h ∈ K₁ :=
    fun h hh => hcov₁C h (subset_tsupport φ₁.1 hh)
  have hcov₂ : ∀ h, φ₂.1 h ≠ 0 → ∃ s ∈ S₂, s⁻¹ * h ∈ K₂ :=
    fun h hh => hcov₂C h (subset_tsupport φ₂.1 hh)
  have h12_exp : convFun μH φ₁.1 φ₂.1 = fun z =>
      ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) * (φ₁.1 s₁ * φ₂.1 (s₁⁻¹ * z)) := by
    funext z; exact convFun_eq_sum μH φ₁ φ₂ K₁ hK₁c S₁
      (fun g k hk => hfix₁r g k hk.1.1) (fun k g hk => hfix₂l k g hk.1.2) hdisj₁ hcov₁ z
  funext g
  let target : ℂ := ∑ s₁ ∈ S₁, ∑ s₂ ∈ S₂,
    ((μH (K₁ : Set H)).toReal : ℂ) * ((μH (K₂ : Set H)).toReal : ℂ) *
      (φ₁.1 s₁ * φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))
  have hLHS : rightActFun H μH (convFun μH φ₁.1 φ₂.1) f.1 g = target := by
    have hsum : HasHaarIntegral μH
        (fun h => ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁ •
          (φ₂.1 (s₁⁻¹ * h) * f.1 ((h : G) * g))) target := by
      have hterm : ∀ s₁ ∈ S₁, HasHaarIntegral μH
          (fun h => ((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁ •
            (φ₂.1 (s₁⁻¹ * h) * f.1 ((h : G) * g)))
          (∑ s₂ ∈ S₂, ((μH (K₁ : Set H)).toReal : ℂ) * ((μH (K₂ : Set H)).toReal : ℂ) *
            (φ₁.1 s₁ * φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))) := by
        intro s₁ _
        by_cases h10 : φ₁.1 s₁ = 0
        · have hz : HasHaarIntegral μH (fun _ : H => (0 : ℂ)) 0 := hasHaarIntegral_zero μH
          have h0_sum : ∑ s₂ ∈ S₂, ((μH (K₁ : Set H)).toReal : ℂ) *
              ((μH (K₂ : Set H)).toReal : ℂ) * (φ₁.1 s₁ * φ₂.1 s₂ *
              f.1 ((s₁ : G) * (s₂ : G) * g)) = 0 := by simp [h10]
          rw [h0_sum]
          exact hasHaarIntegral_congr μH (by funext h; simp [h10]) hz
        · have hs₁_mem : s₁ ∈ tsupport φ₁.1 := subset_tsupport φ₁.1 h10
          have hbase : HasHaarIntegral μH
              (fun u => φ₂.1 u * f.1 ((s₁ : G) * (u : G) * g))
              (∑ s₂ ∈ S₂, ((μH (K₂ : Set H)).toReal : ℂ) •
                (φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))) := by
            refine ⟨K₂, S₂, hK₂c, ?_, hdisj₂,
              fun u hu => hcov₂ u (fun h0 => hu (by simp [h0])), rfl⟩
            intro u k hk
            by_cases hu : u ∈ tsupport φ₂.1
            · have hf' := hfixc₁₂ ((s₁ : G) * (u : G))
                (Set.mul_mem_mul ⟨s₁, hs₁_mem, rfl⟩ ⟨u, hu, rfl⟩) (k : G) hk.2 g
              simp only [hfix₂r u k hk.1, Subgroup.coe_mul, ← mul_assoc, hf']
            · simp [hfix₂r u k hk.1, image_eq_zero_of_notMem_tsupport hu]
          have hsh := hasHaarIntegral_mul_left μH s₁⁻¹ hbase
          have hsm := hasHaarIntegral_smul μH (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) hsh
          have hfun : (fun h => (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) •
              (φ₂.1 (s₁⁻¹ * h) * f.1 ((s₁ : G) * ((s₁⁻¹ * h : H) : G) * g))) =
              (fun h => ((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁ •
                (φ₂.1 (s₁⁻¹ * h) * f.1 ((h : G) * g))) := by
            funext h; simp [smul_eq_mul, Subgroup.coe_mul, mul_assoc]
          have hval : (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) •
              (∑ s₂ ∈ S₂, ((μH (K₂ : Set H)).toReal : ℂ) •
                (φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))) =
              ∑ s₂ ∈ S₂, ((μH (K₁ : Set H)).toReal : ℂ) * ((μH (K₂ : Set H)).toReal : ℂ) *
                (φ₁.1 s₁ * φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g)) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun s₂ _ => by simp only [smul_eq_mul]; ring
          rw [hval] at hsm; exact hasHaarIntegral_congr μH hfun hsm
      exact hasHaarIntegral_sum μH S₁ _ _ hterm
    have hhi : HasHaarIntegral μH (fun h => convFun μH φ₁.1 φ₂.1 h * f.1 ((h : G) * g)) target :=
      hasHaarIntegral_congr μH (by
        funext h; rw [h12_exp, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s₁ _ => by simp only [smul_eq_mul]; ring) hsum
    exact (hasHaarIntegral_eq_integral μH hhi).symm
  have hRHS : rightActFun H μH φ₂.1 (rightActFun H μH φ₁.1 f.1) g = target := by
    have hR1 : ∀ x, rightActFun H μH φ₁.1 f.1 x =
        ∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) * (φ₁.1 s₁ * f.1 ((s₁ : G) * x)) := by
      intro x
      have hh : HasHaarIntegral μH (fun h : H => φ₁.1 h * f.1 ((h : G) * x))
          (∑ s₁ ∈ S₁, ((μH (K₁ : Set H)).toReal : ℂ) • (φ₁.1 s₁ * f.1 ((s₁ : G) * x))) := by
        refine ⟨K₁, S₁, hK₁c, ?_, hdisj₁,
          fun h hh => hcov₁ h (fun h0 => hh (by simp [h0])), rfl⟩
        intro h k hk
        by_cases hmem : h ∈ tsupport φ₁.1
        · simp only [hfix₁r h k hk.1.1, Subgroup.coe_mul,
            hfixc₁ (h : G) ⟨h, hmem, rfl⟩ (k : G) hk.2 x]
        · simp [hfix₁r h k hk.1.1, image_eq_zero_of_notMem_tsupport hmem]
      simpa [rightActFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μH hh).symm
    have hhi : HasHaarIntegral μH
        (fun h => φ₂.1 h * rightActFun H μH φ₁.1 f.1 ((h : G) * g)) target := by
      have hterm : ∀ s₁ ∈ S₁, HasHaarIntegral μH
          (fun h => φ₂.1 h * (((μH (K₁ : Set H)).toReal : ℂ) *
            (φ₁.1 s₁ * f.1 ((s₁ : G) * ((h : G) * g)))))
          (∑ s₂ ∈ S₂, ((μH (K₁ : Set H)).toReal : ℂ) * ((μH (K₂ : Set H)).toReal : ℂ) *
            (φ₁.1 s₁ * φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))) := by
        intro s₁ _
        by_cases h10 : φ₁.1 s₁ = 0
        · have hz : HasHaarIntegral μH (fun _ : H => (0 : ℂ)) 0 := hasHaarIntegral_zero μH
          have h0_sum : ∑ s₂ ∈ S₂, ((μH (K₁ : Set H)).toReal : ℂ) *
              ((μH (K₂ : Set H)).toReal : ℂ) * (φ₁.1 s₁ * φ₂.1 s₂ *
              f.1 ((s₁ : G) * (s₂ : G) * g)) = 0 := by simp [h10]
          rw [h0_sum]
          exact hasHaarIntegral_congr μH (by funext h; simp [h10]) hz
        · have hs₁_mem : s₁ ∈ tsupport φ₁.1 := subset_tsupport φ₁.1 h10
          have hbase : HasHaarIntegral μH
              (fun h => φ₂.1 h * f.1 ((s₁ : G) * (h : G) * g))
              (∑ s₂ ∈ S₂, ((μH (K₂ : Set H)).toReal : ℂ) •
                (φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))) := by
            refine ⟨K₂, S₂, hK₂c, ?_, hdisj₂,
              fun h hh => hcov₂ h (fun h0 => hh (by simp [h0])), rfl⟩
            intro h k hk
            by_cases hh : h ∈ tsupport φ₂.1
            · have hmem12 : (s₁ : G) * (h : G) ∈ ((Subtype.val : H → G) '' tsupport φ₁.1) *
                  ((Subtype.val : H → G) '' tsupport φ₂.1) :=
                Set.mul_mem_mul ⟨s₁, hs₁_mem, rfl⟩ ⟨h, hh, rfl⟩
              have hf' := hfixc₁₂ ((s₁ : G) * (h : G)) hmem12 (k : G) hk.2 g
              simp only [hfix₂r h k hk.1, Subgroup.coe_mul, ← mul_assoc, hf']
            · simp [hfix₂r h k hk.1, image_eq_zero_of_notMem_tsupport hh]
          have hsm := hasHaarIntegral_smul μH (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) hbase
          have hfun : (fun h => (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) •
              (φ₂.1 h * f.1 ((s₁ : G) * (h : G) * g))) =
              (fun h => φ₂.1 h * (((μH (K₁ : Set H)).toReal : ℂ) *
                (φ₁.1 s₁ * f.1 ((s₁ : G) * ((h : G) * g))))) := by
            funext h; simp only [smul_eq_mul, mul_assoc]; ring
          have hval : (((μH (K₁ : Set H)).toReal : ℂ) * φ₁.1 s₁) •
              (∑ s₂ ∈ S₂, ((μH (K₂ : Set H)).toReal : ℂ) •
                (φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g))) =
              ∑ s₂ ∈ S₂, ((μH (K₁ : Set H)).toReal : ℂ) * ((μH (K₂ : Set H)).toReal : ℂ) *
                (φ₁.1 s₁ * φ₂.1 s₂ * f.1 ((s₁ : G) * (s₂ : G) * g)) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun s₂ _ => by simp only [smul_eq_mul]; ring
          rw [hval] at hsm; exact hasHaarIntegral_congr μH hfun hsm
      have hsum := hasHaarIntegral_sum μH S₁ _ _ hterm
      have hfun : (fun h => ∑ s₁ ∈ S₁, φ₂.1 h * (((μH (K₁ : Set H)).toReal : ℂ) *
          (φ₁.1 s₁ * f.1 ((s₁ : G) * ((h : G) * g))))) =
          (fun h => φ₂.1 h * rightActFun H μH φ₁.1 f.1 ((h : G) * g)) := by
        funext h; rw [hR1 ((h : G) * g), Finset.mul_sum]
      exact hasHaarIntegral_congr μH hfun hsum
    exact (hasHaarIntegral_eq_integral μH hhi).symm
  rw [hLHS, hRHS]

lemma rightActFun_idemp_fix {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    (f : HeckeSpace G) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      rightActFun H μH (idempFun μH K 1) f.1 = f.1 := by
  obtain ⟨Kfl, hKflc, hfixl⟩ := exists_compact_open_fix_left f
  let K : OpenSubgroup H := restrictOpenSubgroup H Kfl
  have hKc : IsCompact (K : Set H) := isCompact_restrictOpenSubgroup H Kfl hKflc
  refine ⟨K, hKc, ?_⟩
  funext g
  have h1 := hasHaarIntegral_single_coset μH K hKc 1 (f.1 g)
  have h2 := hasHaarIntegral_smul μH ((μH (K : Set H)).toReal : ℂ)⁻¹ h1
  have hval : ((μH (K : Set H)).toReal : ℂ)⁻¹ •
      (((μH (K : Set H)).toReal : ℂ) • f.1 g) = f.1 g := by
    rw [smul_smul, inv_mul_cancel₀ (haar_toReal_ne_zero μH K hKc), one_smul]
  rw [hval] at h2
  have hh : HasHaarIntegral μH (fun h : H => idempFun μH K 1 h * f.1 ((h : G) * g)) (f.1 g) := by
    refine hasHaarIntegral_congr μH ?_ h2
    funext h
    by_cases hh : h ∈ (fun k : H => (1 : H) * k) '' (K : Set H)
    · have hmem : (h : G) ∈ Kfl := by
        rw [mem_leftCoset_iff, inv_one, one_mul] at hh; exact hh
      have hh1 : h ∈ (fun a : H => a) '' (K : Set H) := by simpa using hh
      simp only [idempFun, Set.indicator_of_mem hh1,
        hfixl (h : G) g hmem, smul_eq_mul, one_mul]
    · simp only [idempFun, Set.indicator_of_notMem hh, zero_mul, smul_eq_mul, mul_zero]
  exact (hasHaarIntegral_eq_integral μH hh).symm

lemma leftHeckeFun_eq_sum {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [Measure.IsHaarMeasure μG]
    (ψ f : HeckeSpace G) (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (S : Finset G)
    (hfixψ : ∀ g k, k ∈ K → ψ.1 (g * k) = ψ.1 g)
    (hfixf : ∀ g k, k ∈ K → f.1 (g * k) = f.1 g)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a⁻¹ * b ∈ K → a = b)
    (hcov : ∀ g, ψ.1 g ≠ 0 → ∃ s ∈ S, s⁻¹ * g ∈ K) (x : G) :
    leftHeckeFun μG ψ.1 f.1 x =
      ∑ s ∈ S, ((μG (K : Set G)).toReal : ℂ) * (ψ.1 s * f.1 (x * s)) := by
  have hh : HasHaarIntegral μG (fun g₀ => ψ.1 g₀ * f.1 (x * g₀))
      (∑ s ∈ S, ((μG (K : Set G)).toReal : ℂ) • (ψ.1 s * f.1 (x * s))) := by
    refine ⟨K, S, hKc,
      fun g₀ k hk => by simp only [hfixψ g₀ k hk, ← mul_assoc, hfixf (x * g₀) k hk],
      hdisj, fun g₀ hg₀ => hcov g₀ (fun h0 => hg₀ (by simp [h0])), rfl⟩
  simpa [leftHeckeFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μG hh).symm

lemma isHeckeFun_leftHeckeFun {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [Measure.IsHaarMeasure μG]
    (ψ f : HeckeSpace G) : IsHeckeFun (leftHeckeFun μG ψ.1 f.1) := by
  obtain ⟨Kψ, hKψc, hfixψ⟩ := exists_compact_open_fix_right ψ
  obtain ⟨Kf, _, hfixf⟩ := exists_compact_open_fix_right f
  let K : OpenSubgroup G := Kψ ⊓ Kf
  have hKc : IsCompact (K : Set G) := isCompact_inf_openSubgroup hKψc
  obtain ⟨S, hdisj, hcov⟩ := exists_finset_cosets_covering ψ.2.2 K
  have hexp : leftHeckeFun μG ψ.1 f.1 = fun x =>
      ∑ s ∈ S, (((μG (K : Set G)).toReal : ℂ) * ψ.1 s) * f.1 (x * s) := by
    funext x
    rw [leftHeckeFun_eq_sum μG ψ f K hKc S (fun g k hk => hfixψ g k hk.1)
      (fun g k hk => hfixf g k hk.2) hdisj (fun g hg => hcov g (subset_tsupport ψ.1 hg)) x]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hexp]
  exact isHeckeFun_finset_sum S _ fun s _ =>
    ⟨(f.2.1.comp_continuous (continuous_mul_const s)).comp
        (fun z => (((μG (K : Set G)).toReal : ℂ) * ψ.1 s) * z),
      (f.2.2.comp_homeomorph (Homeomorph.mulRight s)).mul_left⟩

lemma leftHeckeFun_assoc {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [Measure.IsHaarMeasure μG]
    (ψ₁ ψ₂ f : HeckeSpace G) :
    leftHeckeFun μG (convFun μG ψ₁.1 ψ₂.1) f.1 =
      leftHeckeFun μG ψ₁.1 (leftHeckeFun μG ψ₂.1 f.1) := by
  obtain ⟨K₁r, hK₁rc, hfix₁r⟩ := exists_compact_open_fix_right ψ₁
  obtain ⟨K₂l, _, hfix₂l⟩ := exists_compact_open_fix_left ψ₂
  obtain ⟨K₂r, hK₂rc, hfix₂r⟩ := exists_compact_open_fix_right ψ₂
  obtain ⟨Kf, _, hfixf⟩ := exists_compact_open_fix_right f
  let K₁ : OpenSubgroup G := K₁r ⊓ K₂l
  let K₂ : OpenSubgroup G := K₂r ⊓ Kf
  have hK₁c : IsCompact (K₁ : Set G) := isCompact_inf_openSubgroup hK₁rc
  have hK₂c : IsCompact (K₂ : Set G) := isCompact_inf_openSubgroup hK₂rc
  obtain ⟨S₁, hdisj₁, hcov₁C⟩ := exists_finset_cosets_covering ψ₁.2.2 K₁
  obtain ⟨S₂, hdisj₂, hcov₂C⟩ := exists_finset_cosets_covering ψ₂.2.2 K₂
  have hcov₁ : ∀ g, ψ₁.1 g ≠ 0 → ∃ s ∈ S₁, s⁻¹ * g ∈ K₁ :=
    fun g hg => hcov₁C g (subset_tsupport ψ₁.1 hg)
  have hcov₂ : ∀ g, ψ₂.1 g ≠ 0 → ∃ s ∈ S₂, s⁻¹ * g ∈ K₂ :=
    fun g hg => hcov₂C g (subset_tsupport ψ₂.1 hg)
  have h12_exp : convFun μG ψ₁.1 ψ₂.1 = fun z =>
      ∑ s₁ ∈ S₁, ((μG (K₁ : Set G)).toReal : ℂ) * (ψ₁.1 s₁ * ψ₂.1 (s₁⁻¹ * z)) := by
    funext z; exact convFun_eq_sum μG ψ₁ ψ₂ K₁ hK₁c S₁
      (fun g k hk => hfix₁r g k hk.1) (fun k g hk => hfix₂l k g hk.2) hdisj₁ hcov₁ z
  funext x
  let target : ℂ := ∑ s₁ ∈ S₁, ((μG (K₁ : Set G)).toReal : ℂ) * ψ₁.1 s₁ *
    (∑ s₂ ∈ S₂, ((μG (K₂ : Set G)).toReal : ℂ) * (ψ₂.1 s₂ * f.1 (x * (s₁ * s₂))))
  have hLHS : leftHeckeFun μG (convFun μG ψ₁.1 ψ₂.1) f.1 x = target := by
    have hsum : HasHaarIntegral μG
        (fun g => ∑ s₁ ∈ S₁, ((μG (K₁ : Set G)).toReal : ℂ) * (ψ₁.1 s₁ * ψ₂.1 (s₁⁻¹ * g)) *
          f.1 (x * g)) target := by
      refine hasHaarIntegral_sum μG S₁ _ _ fun s₁ _ => ?_
      have hbase : HasHaarIntegral μG (fun u => ψ₂.1 u * f.1 ((x * s₁) * u))
          (∑ s₂ ∈ S₂, ((μG (K₂ : Set G)).toReal : ℂ) • (ψ₂.1 s₂ * f.1 ((x * s₁) * s₂))) := by
        refine ⟨K₂, S₂, hK₂c,
          fun u k hk => by simp only [hfix₂r u k hk.1, ← mul_assoc, hfixf ((x * s₁) * u) k hk.2],
          hdisj₂, fun u hu => hcov₂ u (fun h0 => hu (by simp [h0])), rfl⟩
      have hsm := hasHaarIntegral_smul μG (((μG (K₁ : Set G)).toReal : ℂ) * ψ₁.1 s₁)
        (hasHaarIntegral_mul_left μG s₁⁻¹ hbase)
      have hfun : (fun g => (((μG (K₁ : Set G)).toReal : ℂ) * ψ₁.1 s₁) •
          (ψ₂.1 (s₁⁻¹ * g) * f.1 ((x * s₁) * (s₁⁻¹ * g)))) =
          (fun g => ((μG (K₁ : Set G)).toReal : ℂ) * (ψ₁.1 s₁ * ψ₂.1 (s₁⁻¹ * g)) *
            f.1 (x * g)) := by
        funext g; simp only [smul_eq_mul, mul_assoc, mul_inv_cancel_left]
      have hval : (((μG (K₁ : Set G)).toReal : ℂ) * ψ₁.1 s₁) •
          (∑ s₂ ∈ S₂, ((μG (K₂ : Set G)).toReal : ℂ) • (ψ₂.1 s₂ * f.1 ((x * s₁) * s₂))) =
          ((μG (K₁ : Set G)).toReal : ℂ) * ψ₁.1 s₁ *
            (∑ s₂ ∈ S₂, ((μG (K₂ : Set G)).toReal : ℂ) * (ψ₂.1 s₂ * f.1 (x * (s₁ * s₂)))) := by
        simp only [smul_eq_mul, mul_assoc]
      rw [hval] at hsm; exact hasHaarIntegral_congr μG hfun hsm
    have hhi : HasHaarIntegral μG (fun g => convFun μG ψ₁.1 ψ₂.1 g * f.1 (x * g)) target :=
      hasHaarIntegral_congr μG (by funext g; rw [h12_exp, Finset.sum_mul]) hsum
    exact (hasHaarIntegral_eq_integral μG hhi).symm
  have hRHS : leftHeckeFun μG ψ₁.1 (leftHeckeFun μG ψ₂.1 f.1) x = target := by
    have h2f_fix : ∀ g k, k ∈ K₁ →
        leftHeckeFun μG ψ₂.1 f.1 (g * k) = leftHeckeFun μG ψ₂.1 f.1 g := by
      intro g k hk
      have hsub : leftHeckeFun μG ψ₂.1 f.1 (g * k) = ∫ u, ψ₂.1 (k⁻¹ * u) * f.1 (g * u) ∂μG := by
        have := integral_mul_left_eq_self (μ := μG) (fun z => ψ₂.1 (k⁻¹ * z) * f.1 (g * z)) k
        simpa [leftHeckeFun, mul_assoc] using this
      --
      rw [hsub]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
        dsimp only; rw [hfix₂l k⁻¹ u (K₂l.inv_mem hk.2)])
    rw [leftHeckeFun_eq_sum μG ψ₁ ⟨leftHeckeFun μG ψ₂.1 f.1, isHeckeFun_leftHeckeFun μG ψ₂ f⟩
      K₁ hK₁c S₁ (fun g k hk => hfix₁r g k hk.1) h2f_fix hdisj₁ hcov₁ x]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    change ((μG (K₁ : Set G)).toReal : ℂ) * (ψ₁.1 s₁ * leftHeckeFun μG ψ₂.1 f.1 (x * s₁)) = _
    rw [leftHeckeFun_eq_sum μG ψ₂ f K₂ hK₂c S₂
      (fun g k hk => hfix₂r g k hk.1) (fun g k hk => hfixf g k hk.2) hdisj₂ hcov₂ (x * s₁)]
    simp only [mul_assoc]
  rw [hLHS, hRHS]

lemma leftHeckeFun_idemp_fix {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [Measure.IsHaarMeasure μG]
    (f : HeckeSpace G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      leftHeckeFun μG (idempFun μG K 1) f.1 = f.1 := by
  obtain ⟨K, hKc, hfix⟩ := exists_compact_open_fix_right f
  refine ⟨K, hKc, ?_⟩
  funext x
  have h2 := hasHaarIntegral_smul μG ((μG (K : Set G)).toReal : ℂ)⁻¹
    (hasHaarIntegral_single_coset μG K hKc 1 (f.1 x))
  have hval : ((μG (K : Set G)).toReal : ℂ)⁻¹ •
      (((μG (K : Set G)).toReal : ℂ) • f.1 x) = f.1 x := by
    rw [smul_smul, inv_mul_cancel₀ (haar_toReal_ne_zero μG K hKc), one_smul]
  rw [hval] at h2
  have hh : HasHaarIntegral μG (fun g₀ => idempFun μG K 1 g₀ * f.1 (x * g₀)) (f.1 x) := by
    refine hasHaarIntegral_congr μG ?_ h2
    funext g₀
    by_cases hg : g₀ ∈ (fun k : G => (1 : G) * k) '' (K : Set G)
    · have hmem : g₀ ∈ K := by rw [mem_leftCoset_iff, inv_one, one_mul] at hg; exact hg
      have hg1 : g₀ ∈ (fun a : G => a) '' (K : Set G) := by simpa using hg
      simp only [idempFun, Set.indicator_of_mem hg1,
        hfix x g₀ hmem, smul_eq_mul, one_mul]
    · simp only [idempFun, Set.indicator_of_notMem hg, zero_mul, smul_eq_mul, mul_zero]
  exact (hasHaarIntegral_eq_integral μG hh).symm

lemma rightActFun_comm_leftHeckeFun {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (μG : Measure G) [Measure.IsHaarMeasure μG] (μH : Measure H) [Measure.IsHaarMeasure μH]
    (φ : HeckeSpace H) (ψ f : HeckeSpace G) :
    rightActFun H μH φ.1 (leftHeckeFun μG ψ.1 f.1) =
      leftHeckeFun μG ψ.1 (rightActFun H μH φ.1 f.1) := by
  obtain ⟨Kφ, hKφc, hfixφ⟩ := exists_compact_open_fix_right φ
  obtain ⟨Kc, _, hfixc⟩ := exists_compact_open_fix_conj f (φ.2.2.image continuous_subtype_val)
  let KH : OpenSubgroup H := Kφ ⊓ restrictOpenSubgroup H Kc
  have hKHc : IsCompact (KH : Set H) := isCompact_inf_openSubgroup hKφc
  obtain ⟨SH, hdisjH, hcovHC⟩ := exists_finset_cosets_covering φ.2.2 KH
  have hcovH : ∀ h, φ.1 h ≠ 0 → ∃ s ∈ SH, s⁻¹ * h ∈ KH :=
    fun h hh => hcovHC h (subset_tsupport φ.1 hh)
  obtain ⟨Kψ, hKψc, hfixψ⟩ := exists_compact_open_fix_right ψ
  obtain ⟨Kfr, _, hfixfr⟩ := exists_compact_open_fix_right f
  let KG : OpenSubgroup G := Kψ ⊓ Kfr
  have hKGc : IsCompact (KG : Set G) := isCompact_inf_openSubgroup hKψc
  obtain ⟨SG, hdisjG, hcovGC⟩ := exists_finset_cosets_covering ψ.2.2 KG
  have hcovG : ∀ g, ψ.1 g ≠ 0 → ∃ s ∈ SG, s⁻¹ * g ∈ KG :=
    fun g hg => hcovGC g (subset_tsupport ψ.1 hg)
  have hR : ∀ x, rightActFun H μH φ.1 f.1 x =
      ∑ s ∈ SH, ((μH (KH : Set H)).toReal : ℂ) * (φ.1 s * f.1 ((s : G) * x)) := by
    intro x
    have hh : HasHaarIntegral μH (fun h : H => φ.1 h * f.1 ((h : G) * x))
        (∑ s ∈ SH, ((μH (KH : Set H)).toReal : ℂ) • (φ.1 s * f.1 ((s : G) * x))) := by
      refine ⟨KH, SH, hKHc, ?_, hdisjH, fun h hh => hcovH h (fun h0 => hh (by simp [h0])), rfl⟩
      intro h k hk
      by_cases hm : h ∈ tsupport φ.1
      · simp only [hfixφ h k hk.1, Subgroup.coe_mul, hfixc (h : G) ⟨h, hm, rfl⟩ (k : G) hk.2 x]
      · simp [hfixφ h k hk.1, image_eq_zero_of_notMem_tsupport hm]
    simpa [rightActFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μH hh).symm
  have hL : ∀ x, leftHeckeFun μG ψ.1 f.1 x =
      ∑ t ∈ SG, ((μG (KG : Set G)).toReal : ℂ) * (ψ.1 t * f.1 (x * t)) :=
    fun x => leftHeckeFun_eq_sum μG ψ f KG hKGc SG
      (fun g k hk => hfixψ g k hk.1) (fun g k hk => hfixfr g k hk.2) hdisjG hcovG x
  have hR_L : ∀ x, rightActFun H μH φ.1 (leftHeckeFun μG ψ.1 f.1) x =
      ∑ s ∈ SH, ((μH (KH : Set H)).toReal : ℂ) * (φ.1 s * leftHeckeFun μG ψ.1 f.1 ((s : G) * x))
      := by
    intro x
    have hh : HasHaarIntegral μH (fun h : H => φ.1 h * leftHeckeFun μG ψ.1 f.1 ((h : G) * x))
        (∑ s ∈ SH, ((μH (KH : Set H)).toReal : ℂ) •
          (φ.1 s * leftHeckeFun μG ψ.1 f.1 ((s : G) * x))) := by
      refine ⟨KH, SH, hKHc, ?_, hdisjH, fun h hh => hcovH h (fun h0 => hh (by simp [h0])), rfl⟩
      intro h k hk
      by_cases hm : h ∈ tsupport φ.1
      · have hLf : leftHeckeFun μG ψ.1 f.1 ((h : G) * (k : G) * x) =
            leftHeckeFun μG ψ.1 f.1 ((h : G) * x) := by
          simp only [leftHeckeFun]
          exact integral_congr_ae (Filter.Eventually.of_forall fun g₀ => by
            dsimp only; rw [mul_assoc ((h : G) * (k : G)) x g₀, mul_assoc (h : G) x g₀]
            exact congrArg (ψ.1 g₀ * ·)
              (hfixc (h : G) ⟨h, hm, rfl⟩ (k : G) hk.2 (x * g₀)))
        simp only [hfixφ h k hk.1, Subgroup.coe_mul, hLf]
      · simp [hfixφ h k hk.1, image_eq_zero_of_notMem_tsupport hm]
    simpa [rightActFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μH hh).symm
  have hL_R : ∀ x, leftHeckeFun μG ψ.1 (rightActFun H μH φ.1 f.1) x =
      ∑ t ∈ SG, ((μG (KG : Set G)).toReal : ℂ) * (ψ.1 t * rightActFun H μH φ.1 f.1 (x * t)) := by
    intro x
    refine leftHeckeFun_eq_sum μG ψ ⟨rightActFun H μH φ.1 f.1, isHeckeFun_rightActFun H μH φ f⟩
      KG hKGc SG (fun g k hk => hfixψ g k hk.1) ?_ hdisjG hcovG x
    intro g k hk; simp only [rightActFun]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
      dsimp only; rw [← mul_assoc (h : G) g k, hfixfr ((h : G) * g) k hk.2])
  funext x
  rw [hR_L x, hL_R x]
  simp_rw [hL, hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_assoc]; ring

lemma rightActFun_comm_rightTransFun {G : Type u} [Group G] [TopologicalSpace G]
    (H : Subgroup G) [MeasurableSpace H] (μH : Measure H)
    (g₀ : G) (φ : HeckeSpace H) (f : HeckeSpace G) :
    rightActFun H μH φ.1 (rightTransFun g₀ f.1) =
      rightTransFun g₀ (rightActFun H μH φ.1 f.1) := by
  funext x; simp only [rightActFun, rightTransFun, mul_assoc]

/-! ## Section 4: `c-Ind_H^G` closure properties and double coset decomposition -/

lemma isOpen_image_rightCosetProj {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) {U : Set G} (hU : IsOpen U) :
    IsOpen (rightCosetProj H '' U) := by
  rw [isOpen_coinduced]
  change IsOpen (rightCosetProj H ⁻¹' (rightCosetProj H '' U))
  have hpre : rightCosetProj H ⁻¹' (rightCosetProj H '' U) =
      ⋃ h : H, (fun x : G => (h : G)⁻¹ * x) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨u, hu, hrel⟩
      obtain ⟨h, hh⟩ := Quotient.exact hrel
      have hh' : (h : G) * x = u := hh
      exact Set.mem_iUnion.mpr ⟨h⁻¹, by
        show ((h⁻¹ : H) : G)⁻¹ * x ∈ U
        simpa [hh'] using hu⟩
    · intro hx
      obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hx
      refine ⟨(h : G)⁻¹ * x, hh, Quotient.sound ⟨h⁻¹, ?_⟩⟩
      rfl
  rw [hpre]
  exact isOpen_iUnion fun h => hU.preimage (continuous_const_mul (h : G)⁻¹)

lemma isClosed_support_of_fix_right {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Type*} [Zero W]
    (F : G → W) (K : OpenSubgroup G) (hK : ∀ g k : G, k ∈ K → F (g * k) = F g) :
    IsClosed (Function.support F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun k : G => g * k) '' (K : Set G), ?_, isOpen_leftCoset K g, ⟨1, K.one_mem, mul_one g⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  change ¬ F (g * k) = 0 → False
  rw [hK g k hk]; exact hg

lemma isClosed_image_support_of_isCInd {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W)
    {F : G → W} (hF_eq : ∀ (h : H) (g : G), F ((h : G) * g) = σ' h (F g))
    {K : OpenSubgroup G} (hK : ∀ g k : G, k ∈ K → F (g * k) = F g) :
    IsClosed (rightCosetProj H '' Function.support F) := by
  rw [isClosed_coinduced]
  change IsClosed (rightCosetProj H ⁻¹' (rightCosetProj H '' Function.support F))
  have hpre : rightCosetProj H ⁻¹' (rightCosetProj H '' Function.support F) =
      Function.support F := by
    ext g
    constructor
    · rintro ⟨g', hg', hrel⟩
      obtain ⟨h, hh⟩ := Quotient.exact hrel
      have hh' : (h : G) * g = g' := hh
      intro h0; apply hg'
      rw [← hh', hF_eq h g, h0, map_zero]
    · intro hg; exact ⟨g, hg, rfl⟩
  rw [hpre]
  exact isClosed_support_of_fix_right F K hK

lemma isCIndFun_zero {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W) :
    IsCIndFun H σ' (0 : G → W) :=
  ⟨fun h _ => (map_zero (σ' h)).symm, ⟨⊤, fun _ _ _ => rfl⟩, by simp⟩

lemma isCIndFun_add {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W)
    {F₁ F₂ : G → W} (h₁ : IsCIndFun H σ' F₁) (h₂ : IsCIndFun H σ' F₂) :
    IsCIndFun H σ' (F₁ + F₂) := by
  obtain ⟨K₁, hK₁⟩ := h₁.2.1
  obtain ⟨K₂, hK₂⟩ := h₂.2.1
  have heq : ∀ (h : H) (g : G), (F₁ + F₂) ((h : G) * g) = σ' h ((F₁ + F₂) g) :=
    fun h g => by simp [h₁.1 h g, h₂.1 h g, map_add]
  have hfix : ∀ g k : G, k ∈ K₁ ⊓ K₂ → (F₁ + F₂) (g * k) = (F₁ + F₂) g :=
    fun g k hk => by simp [hK₁ g k hk.1, hK₂ g k hk.2]
  refine ⟨heq, ⟨K₁ ⊓ K₂, hfix⟩, ?_⟩
  have hcl := isClosed_image_support_of_isCInd H σ' heq hfix
  have hcomp : IsCompact (rightCosetProj H '' (Function.support F₁ ∪ Function.support F₂)) := by
    rw [Set.image_union]; exact h₁.2.2.union h₂.2.2
  exact hcomp.of_isClosed_subset hcl (Set.image_mono (Function.support_add F₁ F₂))

lemma isCIndFun_smul {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W)
    (c : ℂ) {F : G → W} (hF : IsCIndFun H σ' F) :
    IsCIndFun H σ' (c • F) := by
  obtain ⟨K, hK⟩ := hF.2.1
  refine ⟨fun h g => by simp [hF.1 h g, map_smul], ⟨K, fun g k hk => by simp [hK g k hk]⟩, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  · have : Function.support (c • F) = Function.support F := by
      ext g; simp [Function.mem_support, hc]
    rw [this]; exact hF.2.2

lemma isCIndFun_rightTransFun {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) {W : Type u} [AddCommGroup W] [Module ℂ W] (σ' : Representation ℂ H W)
    (g₀ : G) {F : G → W} (hF : IsCIndFun H σ' F) :
    IsCIndFun H σ' (rightTransFun g₀ F) := by
  obtain ⟨K, hK⟩ := hF.2.1
  refine ⟨fun h g => by simpa [rightTransFun, mul_assoc] using hF.1 h (g * g₀),
    ⟨conjOpenSubgroup g₀ K, fun g k hk => by
      change F (g * k * g₀) = F (g * g₀)
      have : g * k * g₀ = (g * g₀) * (g₀⁻¹ * k * g₀) := by group
      rw [this]; exact hK (g * g₀) (g₀⁻¹ * k * g₀) hk⟩, ?_⟩
  let rmap : Quotient (MulAction.orbitRel H G) → Quotient (MulAction.orbitRel H G) :=
    Quotient.map (fun x => x * g₀⁻¹) (by
      rintro a b ⟨h, hh⟩
      exact ⟨h, by
        show (h : G) * (b * g₀⁻¹) = a * g₀⁻¹
        rw [← mul_assoc]; exact congrArg (· * g₀⁻¹) hh⟩)
  have hcont : Continuous rmap :=
    (continuous_quotient_mk'.comp (continuous_mul_const g₀⁻¹)).quotient_lift _
  have himg : rightCosetProj H '' Function.support (rightTransFun g₀ F) =
      rmap '' (rightCosetProj H '' Function.support F) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨rightCosetProj H (x * g₀), ⟨x * g₀, hx, rfl⟩, ?_⟩
      change rightCosetProj H (x * g₀ * g₀⁻¹) = rightCosetProj H x
      simp
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y * g₀⁻¹, by simpa [rightTransFun] using hy, rfl⟩
  rw [himg]; exact hF.2.2.image hcont

/-- Decompose a compact subset of `H \ G` into finitely many pairwise disjoint double cosets
`H * r * K` for any open subgroup `K`. -/
lemma exists_finset_doubleCosets {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) {S : Set G}
    (hC : IsCompact (rightCosetProj H '' S)) (K : OpenSubgroup G) :
    ∃ R : Finset G,
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ h : H, ∀ k : G, k ∈ K → (h : G) * r₁ * k = r₂ → r₁ = r₂) ∧
      (∀ g ∈ S, ∃ r ∈ R, ∃ h : H, ∃ k : G, k ∈ K ∧ g = (h : G) * r * k) := by
  obtain ⟨T, hTcov⟩ := hC.elim_finite_subcover
    (fun g : G => rightCosetProj H '' ((fun k : G => g * k) '' (K : Set G)))
    (fun g => isOpen_image_rightCosetProj H (isOpen_leftCoset K g))
    (fun q hq => by
      obtain ⟨g, _, rfl⟩ := hq
      exact Set.mem_iUnion.mpr ⟨g, ⟨g, ⟨1, K.one_mem, mul_one g⟩, rfl⟩⟩)
  classical
  have hsame : ∀ a b : G, (∃ h : H, ∃ k : G, k ∈ K ∧ (h : G) * a * k = b) ↔
      rightCosetProj H b ∈ rightCosetProj H '' ((fun k : G => a * k) '' (K : Set G)) := by
    intro a b
    constructor
    · rintro ⟨h, k, hk, hab⟩
      refine ⟨a * k, ⟨k, hk, rfl⟩, Quotient.sound ⟨h⁻¹, ?_⟩⟩
      show (h : G)⁻¹ * b = a * k
      rw [← hab]; group
    · rintro ⟨_, ⟨k, hk, rfl⟩, hrel⟩
      obtain ⟨h, hh⟩ := Quotient.exact hrel
      have hh' : (h : G) * b = a * k := hh
      exact ⟨h⁻¹, k, hk, by
        show (h : G)⁻¹ * a * k = b
        rw [mul_assoc, ← hh']; group⟩

  have hdedup : ∀ (L : Finset G), ∃ R : Finset G,
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ h : H, ∀ k : G, k ∈ K → (h : G) * r₁ * k = r₂ → r₁ = r₂) ∧
      (∀ t ∈ L, ∃ r ∈ R, ∃ h : H, ∃ k : G, k ∈ K ∧ t = (h : G) * r * k) := by
    intro L
    induction L using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨R, hdisj, hcov⟩ := ih
      by_cases hex : ∃ r ∈ R, ∃ h : H, ∃ k : G, k ∈ K ∧ a = (h : G) * r * k
      · refine ⟨R, hdisj, fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | hts
        · exact hex
        · exact hcov t hts
      · refine ⟨insert a R, ?_, ?_⟩
        · intro r₁ hr₁ r₂ hr₂ h k hk heq
          rcases Finset.mem_insert.mp hr₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hr₂ with rfl | h2
          · rfl
          · exfalso; exact hex ⟨r₂, h2, h⁻¹, k⁻¹, K.inv_mem hk, by
              calc r₁ = (h : G)⁻¹ * ((h : G) * r₁ * k) * k⁻¹ := by group
                _ = (h⁻¹ : H) * r₂ * k⁻¹ := by rw [heq]; rfl⟩
          · exfalso; exact hex ⟨r₁, h1, h, k, hk, heq.symm⟩
          · exact hdisj r₁ h1 r₂ h2 h k hk heq
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | hts
          · exact ⟨t, Finset.mem_insert_self _ _, 1, 1, K.one_mem, by simp⟩
          · obtain ⟨r, hr, h, k, hk, ht'⟩ := hcov t hts
            exact ⟨r, Finset.mem_insert_of_mem hr, h, k, hk, ht'⟩
  obtain ⟨R, hdisj, hcovR⟩ := hdedup T
  refine ⟨R, hdisj, fun g hg => ?_⟩
  obtain ⟨t, htT, hgt⟩ := Set.mem_iUnion₂.mp (hTcov ⟨g, hg, rfl⟩)
  obtain ⟨h₁, k₁, hk₁, ht_g⟩ := (hsame t g).mpr hgt
  obtain ⟨r, hrR, h₂, k₂, hk₂, htr⟩ := hcovR t htT
  refine ⟨r, hrR, h₁ * h₂, k₂ * k₁, K.mul_mem hk₂ hk₁, ?_⟩
  calc g = (h₁ : G) * t * k₁ := ht_g.symm
    _ = (h₁ : G) * ((h₂ : G) * r * k₂) * k₁ := by rw [htr]
    _ = ((h₁ * h₂ : H) : G) * r * (k₂ * k₁) := by simp [Subgroup.coe_mul, mul_assoc]

/-! ## Section 5: Canonical isomorphism `Φ : ℋ(G) ⊗_{ℋ(H), R} σ ≃ c-Ind_H^G(Δ_H ⊗ σ)` -/

/-- Existence and uniqueness of `Φ` on pure tensors `(f, w)` at `g`. -/
lemma phi_hasHaarIntegral_exists {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (w : W) (g : G) :
    ∃ v : W, HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w) v := by
  let Cg : Set G := (fun x : G => x * g⁻¹) '' tsupport f.1
  have hCg : IsCompact Cg := f.2.2.image (continuous_mul_const g⁻¹)
  let CH : Set H := (Subtype.val : H → G) ⁻¹' Cg
  have hCHc : IsCompact CH := by
    have hcl : IsClosed (Cg ∩ (H : Set G)) := hCg.isClosed.inter ‹IsClosed (H : Set G)›
    have hcp : IsCompact (Cg ∩ (H : Set G)) := hCg.of_isClosed_subset hcl (fun _ hx => hx.1)
    have himg : (Subtype.val : H → G) '' CH = Cg ∩ (H : Set G) := by
      ext x; constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨hh, h.2⟩
      · rintro ⟨hxC, hxH⟩; exact ⟨⟨x, hxH⟩, hxC, rfl⟩
    rw [show IsCompact CH ↔ IsCompact ((Subtype.val : H → G) '' CH) from
      Topology.IsInducing.subtypeVal.isCompact_iff (s := CH), himg]; exact hcp
  obtain ⟨Kf, _, hfixf⟩ := exists_compact_open_fix_conj f hCg
  obtain ⟨Kw, _, hfixw⟩ := exists_compact_open_fix_rep_inv_right σ hσ w hCHc
  let K : OpenSubgroup H := restrictOpenSubgroup H Kf ⊓ Kw
  obtain ⟨K₀, hK₀c, hK₀le⟩ := exists_compact_openSubgroup_subset K.isOpen K.one_mem
  refine hasHaarIntegral_exists μH K₀ hK₀c hCHc (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w)
    (fun h k hk => ?_) (fun h hh => ?_)
  · have hk' := hK₀le hk
    by_cases hm : h ∈ CH
    · have hf1 := hfixf (h : G) hm (k : G) hk'.1 g
      have hw1 := hfixw h hm k hk'.2
      simp only [Subgroup.coe_mul, hf1, hw1]
    · by_cases hm' : h * k ∈ CH
      · have hf1 := hfixf ((h * k : H) : G) hm' ((k⁻¹ : H) : G) (Kf.inv_mem hk'.1) g
        have hw1 := hfixw (h * k) hm' k⁻¹ (Kw.inv_mem hk'.2)
        have hfeq : f.1 ((h : G) * g) = f.1 (((h * k : H) : G) * g) := by
          simpa [Subgroup.coe_mul, mul_assoc] using hf1
        have hweq : σ h⁻¹ w = σ (h * k)⁻¹ w := by simpa [mul_assoc] using hw1
        rw [hfeq, hweq]
      · have h0 : f.1 ((h : G) * g) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hc => hm ⟨(h : G) * g, hc, by group⟩)
        have h0' : f.1 (((h * k : H) : G) * g) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hc => hm' ⟨((h * k : H) : G) * g, hc, by group⟩)
        rw [h0, h0', zero_smul, zero_smul]
  · exact ⟨(h : G) * g, subset_tsupport f.1 (fun h0 => hh (by simp [h0])), by group⟩

/-- Noncomputable value of `Φ(f ⊗ w)(g)`. -/
noncomputable def phiVal {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (w : W) (g : G) : W :=
  Classical.choose (phi_hasHaarIntegral_exists H μH σ hσ f w g)

lemma phiVal_spec {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (w : W) (g : G) :
    HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w) (phiVal H μH σ hσ f w g) :=
  Classical.choose_spec (phi_hasHaarIntegral_exists H μH σ hσ f w g)

lemma phiVal_eq_of_hasHaarIntegral {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (w : W) (g : G) {v : W}
    (hv : HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w) v) :
    phiVal H μH σ hσ f w g = v :=
  hasHaarIntegral_unique μH (phiVal_spec H μH σ hσ f w g) hv

lemma phiVal_isCInd {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (w : W) :
    IsCIndFun H (twistModChar σ) (phiVal H μH σ hσ f w) := by
  obtain ⟨K, _, hfix⟩ := exists_compact_open_fix_right f
  have heq : ∀ (h₀ : H) (g : G),
      phiVal H μH σ hσ f w ((h₀ : G) * g) = twistModChar σ h₀ (phiVal H μH σ hσ f w g) := by
    intro h₀ g
    have h1 := hasHaarIntegral_map μH (σ h₀) (phiVal_spec H μH σ hσ f w g)
    have h2 := hasHaarIntegral_mul_right μH h₀ h1
    have hfun : (fun h : H => σ h₀ (f.1 (((h * h₀ : H) : G) * g) • σ (h * h₀)⁻¹ w)) =
        (fun h : H => f.1 ((h : G) * ((h₀ : G) * g)) • σ h⁻¹ w) := by
      funext h
      simp [map_smul, mul_inv_rev, map_mul, Module.End.mul_apply, Subgroup.coe_mul, mul_assoc]
    have h3 : HasHaarIntegral μH (fun h : H => f.1 ((h : G) * ((h₀ : G) * g)) • σ h⁻¹ w)
        (modCharC h₀ • σ h₀ (phiVal H μH σ hσ f w g)) :=
      hasHaarIntegral_congr μH hfun h2
    exact phiVal_eq_of_hasHaarIntegral H μH σ hσ f w ((h₀ : G) * g) h3
  have hK : ∀ g k : G, k ∈ K →
      phiVal H μH σ hσ f w (g * k) = phiVal H μH σ hσ f w g := by
    intro g k hk
    exact phiVal_eq_of_hasHaarIntegral H μH σ hσ f w (g * k)
      (hasHaarIntegral_congr μH
        (by funext h; rw [← mul_assoc, hfix ((h : G) * g) k hk])
        (phiVal_spec H μH σ hσ f w g))
  refine ⟨heq, ⟨K, hK⟩, ?_⟩
  have hcl := isClosed_image_support_of_isCInd H (twistModChar σ) heq hK
  have hsub : rightCosetProj H '' Function.support (phiVal H μH σ hσ f w) ⊆
      rightCosetProj H '' tsupport f.1 := by
    rintro _ ⟨g, hg, rfl⟩
    by_contra hno
    apply hg
    refine phiVal_eq_of_hasHaarIntegral H μH σ hσ f w g
      (hasHaarIntegral_congr μH ?_ (hasHaarIntegral_zero μH))
    funext h
    have hnot : (h : G) * g ∉ tsupport f.1 := by
      intro hmem; apply hno
      refine ⟨(h : G) * g, hmem, Quotient.sound ⟨h, ?_⟩⟩
      rfl
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hcont_proj : Continuous (rightCosetProj H) := continuous_quotient_mk'
  exact (f.2.2.image hcont_proj).of_isClosed_subset hcl hsub

/-- Balancedness of `phiVal`: `Φ(R(φ) f, w) = Φ(f, σ_H(φ) w)`. -/
lemma phiVal_balanced' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (φ : HeckeSpace H) (f f' : HeckeSpace G) (w w' : W)
    (hf' : f'.1 = rightActFun H μH φ.1 f.1)
    (hw' : HasHaarIntegral μH (fun h => φ.1 h • σ h w) w') (g : G) :
    phiVal H μH σ hσ f' w g = phiVal H μH σ hσ f w' g := by
  obtain ⟨Kφ, _, hfixφ⟩ := exists_compact_open_fix_right φ
  obtain ⟨Kw, hKw⟩ := hσ w
  obtain ⟨Kc, _, hfixc⟩ := exists_compact_open_fix_conj f (φ.2.2.image continuous_subtype_val)
  let Kbig : OpenSubgroup H := Kφ ⊓ Kw ⊓ restrictOpenSubgroup H Kc
  obtain ⟨K, hKc, hKle⟩ := exists_compact_openSubgroup_subset Kbig.isOpen Kbig.one_mem
  obtain ⟨S, hdisj, hcovC⟩ := exists_finset_cosets_covering φ.2.2 K
  have hcov : ∀ h, φ.1 h ≠ 0 → ∃ s ∈ S, s⁻¹ * h ∈ K :=
    fun h hh => hcovC h (subset_tsupport φ.1 hh)
  have hf'_exp : f'.1 = fun x =>
      ∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) * (φ.1 s * f.1 ((s : G) * x)) := by
    funext x; rw [hf']
    have hh : HasHaarIntegral μH (fun h : H => φ.1 h * f.1 ((h : G) * x))
        (∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • (φ.1 s * f.1 ((s : G) * x))) := by
      refine ⟨K, S, hKc, ?_, hdisj, fun h hh => hcov h (fun h0 => hh (by simp [h0])), rfl⟩
      intro h k hk
      have hk' := hKle hk
      by_cases hm : h ∈ tsupport φ.1
      · simp only [hfixφ h k hk'.1.1, Subgroup.coe_mul,
          hfixc (h : G) ⟨h, hm, rfl⟩ (k : G) hk'.2 x]
      · simp [hfixφ h k hk'.1.1, image_eq_zero_of_notMem_tsupport hm]
    simpa [rightActFun, smul_eq_mul] using (hasHaarIntegral_eq_integral μH hh).symm
  have hw'_eq : w' = ∑ s ∈ S, ((μH (K : Set H)).toReal : ℂ) • (φ.1 s • σ s w) :=
    hasHaarIntegral_unique μH hw' ⟨K, S, hKc, fun h k hk => by
      have hk' := hKle hk
      simp only [hfixφ h k hk'.1.1, map_mul, Module.End.mul_apply, hKw k hk'.1.2],
      hdisj, fun h hh => hcov h (fun h0 => hh (by simp [h0])), rfl⟩
  have hsum_L : HasHaarIntegral μH
      (fun h : H => ∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) •
        (f.1 ((s : G) * ((h : G) * g)) • σ h⁻¹ w))
      (∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) •
        (phiVal H μH σ hσ f (σ s w) g)) := by
    refine hasHaarIntegral_sum μH S _ _ fun s _ => ?_
    have h1 := hasHaarIntegral_mul_left μH s (phiVal_spec H μH σ hσ f (σ s w) g)
    have hfun : (fun h : H => f.1 (((s * h : H) : G) * g) • σ (s * h)⁻¹ (σ s w)) =
        (fun h : H => f.1 ((s : G) * ((h : G) * g)) • σ h⁻¹ w) := by
      funext h; simp [Subgroup.coe_mul, mul_assoc, mul_inv_rev, map_mul, Module.End.mul_apply]
    exact hasHaarIntegral_smul μH (((μH (K : Set H)).toReal : ℂ) * φ.1 s)
      (hasHaarIntegral_congr μH hfun h1)
  have hLHS : phiVal H μH σ hσ f' w g =
      ∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) •
        (phiVal H μH σ hσ f (σ s w) g) :=
    phiVal_eq_of_hasHaarIntegral H μH σ hσ f' w g
      (hasHaarIntegral_congr μH (by
        funext h; rw [hf'_exp, Finset.sum_smul]
        exact Finset.sum_congr rfl fun s _ => by simp only [mul_smul]) hsum_L)
  have hsum_R : HasHaarIntegral μH
      (fun h : H => ∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) •
        (f.1 ((h : G) * g) • σ h⁻¹ (σ s w)))
      (∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) •
        (phiVal H μH σ hσ f (σ s w) g)) :=
    hasHaarIntegral_sum μH S _ _ fun s _ =>
      hasHaarIntegral_smul μH (((μH (K : Set H)).toReal : ℂ) * φ.1 s)
        (phiVal_spec H μH σ hσ f (σ s w) g)
  have hRHS : phiVal H μH σ hσ f w' g =
      ∑ s ∈ S, (((μH (K : Set H)).toReal : ℂ) * φ.1 s) •
        (phiVal H μH σ hσ f (σ s w) g) :=
    phiVal_eq_of_hasHaarIntegral H μH σ hσ f w' g
      (hasHaarIntegral_congr μH (by
        funext h; rw [hw'_eq, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => by
          simp only [map_smul, smul_smul]; congr 1; ring) hsum_R)
  rw [hLHS, hRHS]

private lemma phiVal_add_w {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (w₁ w₂ : W) :
    phiVal H μH σ hσ f (w₁ + w₂) = phiVal H μH σ hσ f w₁ + phiVal H μH σ hσ f w₂ := by
  funext g
  exact phiVal_eq_of_hasHaarIntegral H μH σ hσ f (w₁ + w₂) g
    (hasHaarIntegral_congr μH (by funext h; rw [map_add, smul_add])
      (hasHaarIntegral_add μH (phiVal_spec H μH σ hσ f w₁ g)
        (phiVal_spec H μH σ hσ f w₂ g)))

private lemma phiVal_smul_w {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f : HeckeSpace G) (c : ℂ) (w : W) :
    phiVal H μH σ hσ f (c • w) = c • phiVal H μH σ hσ f w := by
  funext g
  exact phiVal_eq_of_hasHaarIntegral H μH σ hσ f (c • w) g
    (hasHaarIntegral_congr μH (by funext h; rw [map_smul, smul_comm])
      (hasHaarIntegral_smul μH c (phiVal_spec H μH σ hσ f w g)))

private lemma phiVal_add_f {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (f₁ f₂ : HeckeSpace G) (w : W) :
    phiVal H μH σ hσ (f₁ + f₂) w = phiVal H μH σ hσ f₁ w + phiVal H μH σ hσ f₂ w := by
  funext g
  exact phiVal_eq_of_hasHaarIntegral H μH σ hσ (f₁ + f₂) w g
    (hasHaarIntegral_congr μH (by funext h; simp [add_smul])
      (hasHaarIntegral_add μH (phiVal_spec H μH σ hσ f₁ w g)
        (phiVal_spec H μH σ hσ f₂ w g)))

private lemma phiVal_smul_f {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (c : ℂ) (f : HeckeSpace G) (w : W) :
    phiVal H μH σ hσ (c • f) w = c • phiVal H μH σ hσ f w := by
  funext g
  exact phiVal_eq_of_hasHaarIntegral H μH σ hσ (c • f) w g
    (hasHaarIntegral_congr μH (by funext h; simp [mul_smul])
      (hasHaarIntegral_smul μH c (phiVal_spec H μH σ hσ f w g)))

/-- Linear map `ℋ(G) ⊗_ℂ W →ₗ[ℂ] (G → W)` realizing `Φ`. -/
noncomputable def phiTensorLinear {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) : (HeckeSpace G ⊗[ℂ] W) →ₗ[ℂ] (G → W) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun w => phiVal H μH σ hσ f w
          map_add' := phiVal_add_w H μH σ hσ f
          map_smul' := phiVal_smul_w H μH σ hσ f }
      map_add' := fun f₁ f₂ => LinearMap.ext (phiVal_add_f H μH σ hσ f₁ f₂)
      map_smul' := fun c f => LinearMap.ext (phiVal_smul_f H μH σ hσ c f) }

private lemma phiTensorLinear_ker {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) :
    Submodule.span ℂ (heckeRelSet H μH σ) ≤ LinearMap.ker (phiTensorLinear H μH σ hσ) := by
  rw [Submodule.span_le]
  rintro t ⟨φ, f, f', w, w', hf', hw', rfl⟩
  change phiTensorLinear H μH σ hσ (f' ⊗ₜ[ℂ] w - f ⊗ₜ[ℂ] w') = 0
  rw [map_sub]
  funext g
  simp only [Pi.sub_apply, Pi.zero_apply, phiTensorLinear, TensorProduct.lift.tmul,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact sub_eq_zero.mpr (phiVal_balanced' H μH σ hσ φ f f' w w' hf' hw' g)

/-- Descended linear map `Φ : ℋ(G) ⊗_{ℋ(H), R} W →ₗ[ℂ] (G → W)`. -/
noncomputable def phiQuotLinear {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) : HeckeTensor H μH σ →ₗ[ℂ] (G → W) :=
  Submodule.liftQ (Submodule.span ℂ (heckeRelSet H μH σ))
    (phiTensorLinear H μH σ hσ) (phiTensorLinear_ker H μH σ hσ)

lemma phiQuotLinear_mem_cInd {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (x : HeckeTensor H μH σ) :
    IsCIndFun H (twistModChar σ) (phiQuotLinear H μH σ hσ x) := by
  induction x using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change IsCIndFun H (twistModChar σ) (phiTensorLinear H μH σ hσ 0)
      rw [map_zero]; exact isCIndFun_zero H _
    | tmul f w => exact phiVal_isCInd H μH σ hσ f w
    | add a b iha ihb =>
      change IsCIndFun H (twistModChar σ) (phiTensorLinear H μH σ hσ (a + b))
      rw [map_add]; exact isCIndFun_add H _ iha ihb

/-- The canonical map `Φ : HeckeTensor H μH σ → CIndSpace H (twistModChar σ)`. -/
noncomputable def phiMap {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (x : HeckeTensor H μH σ) : CIndSpace H (twistModChar σ) :=
  ⟨phiQuotLinear H μH σ hσ x, phiQuotLinear_mem_cInd H μH σ hσ x⟩

/-- Helper: indicator Hecke element `1_{gK}`. -/
noncomputable def indCosetHecke {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (g : G) :
    HeckeSpace G :=
  ⟨Set.indicator ((fun k : G => g * k) '' (K : Set G)) (fun _ => (1 : ℂ)),
    isHeckeFun_indicator_coset K hKc g 1⟩

/-- Evaluation of `phiVal` on `1_{rK} ⊗ w` when `w` is fixed by `K_r = H ∩ r K r⁻¹`. -/
lemma phiVal_indCoset_at {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (K : OpenSubgroup G) (hKc : IsCompact (K : Set G))
    (r : G) (w : W)
    (hfixw : ∀ k ∈ restrictOpenSubgroup H (conjOpenSubgroup r K), σ k w = w) :
    phiVal H μH σ hσ (indCosetHecke K hKc r) w r =
      ((μH (restrictOpenSubgroup H (conjOpenSubgroup r K) : Set H)).toReal : ℂ) • w := by
  let Kr : OpenSubgroup H := restrictOpenSubgroup H (conjOpenSubgroup r K)
  have hKrc : IsCompact (Kr : Set H) :=
    isCompact_restrictOpenSubgroup H (conjOpenSubgroup r K) (isCompact_conjOpenSubgroup r K hKc)
  refine phiVal_eq_of_hasHaarIntegral H μH σ hσ _ w r ?_
  refine hasHaarIntegral_congr μH ?_ (hasHaarIntegral_single_coset μH Kr hKrc 1 w)
  funext h
  have hmem : (h : G) * r ∈ (fun k : G => r * k) '' (K : Set G) ↔
      h ∈ (fun k : H => (1 : H) * k) '' (Kr : Set H) := by
    rw [mem_leftCoset_iff, mem_leftCoset_iff]
    change r⁻¹ * ((h : G) * r) ∈ K ↔ r⁻¹ * (1⁻¹ * h : H) * r ∈ K
    simp [mul_assoc]
  by_cases hh : h ∈ (fun k : H => (1 : H) * k) '' (Kr : Set H)
  · have hKr : h ∈ Kr := by simpa [mem_leftCoset_iff] using hh
    simp only [indCosetHecke, Set.indicator_of_mem hh, Set.indicator_of_mem (hmem.mpr hh),
      hfixw h⁻¹ (Kr.inv_mem hKr)]
  · simp only [indCosetHecke, Set.indicator_of_notMem hh,
      Set.indicator_of_notMem (mt hmem.mp hh), zero_smul]

/-- Surjectivity of `phiMap`. -/
lemma phiMap_surjective {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) : Function.Surjective (phiMap H μH σ hσ) := by
  rintro ⟨F, hF_eq, ⟨KF, hKF⟩, hF_comp⟩
  obtain ⟨K, hKc, hKle⟩ := exists_compact_openSubgroup_subset KF.isOpen KF.one_mem
  have hK : ∀ g k : G, k ∈ K → F (g * k) = F g := fun g k hk => hKF g k (hKle hk)
  obtain ⟨R, hdisj, hcov⟩ := exists_finset_doubleCosets H hF_comp K
  let Kr : G → OpenSubgroup H := fun r => restrictOpenSubgroup H (conjOpenSubgroup r K)
  have hKrc : ∀ r, IsCompact (Kr r : Set H) := fun r =>
    isCompact_restrictOpenSubgroup H (conjOpenSubgroup r K) (isCompact_conjOpenSubgroup r K hKc)
  let mkTerm : G → HeckeTensor H μH σ := fun r =>
    Submodule.Quotient.mk
      ((((μH (Kr r : Set H)).toReal : ℂ)⁻¹ • indCosetHecke K hKc r) ⊗ₜ[ℂ] F r)
  refine ⟨∑ r ∈ R, mkTerm r, Subtype.ext ?_⟩
  funext g
  have hphi_sum : (phiMap H μH σ hσ (∑ r ∈ R, mkTerm r)).1 g =
      ∑ r ∈ R, ((μH (Kr r : Set H)).toReal : ℂ)⁻¹ •
        phiVal H μH σ hσ (indCosetHecke K hKc r) (F r) g := by
    change phiQuotLinear H μH σ hσ (∑ r ∈ R, mkTerm r) g = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    change phiTensorLinear H μH σ hσ
      ((((μH (Kr r : Set H)).toReal : ℂ)⁻¹ • indCosetHecke K hKc r) ⊗ₜ[ℂ] F r) g = _
    rw [← TensorProduct.smul_tmul', map_smul, Pi.smul_apply]
    rfl
  change (phiMap H μH σ hσ (∑ r ∈ R, mkTerm r)).1 g = F g
  rw [hphi_sum]
  by_cases hg0 : F g = 0
  · rw [hg0]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hin : ∃ h : H, ∃ k : G, k ∈ K ∧ g = (h : G) * r * k
    · obtain ⟨h, k, hk, rfl⟩ := hin
      have hFr : F r = 0 := by
        have h1 : F ((h : G) * r * k) = F ((h : G) * r) := hK _ k hk
        rw [h1, hF_eq h r] at hg0
        have : σ h (F r) = 0 := by
          change modCharC h • σ h (F r) = 0 at hg0
          exact (smul_eq_zero.mp hg0).resolve_left (modCharC_ne_zero h)
        have := congrArg (σ h⁻¹) this
        simpa [← Module.End.mul_apply, ← map_mul] using this
      have h0 : phiVal H μH σ hσ (indCosetHecke K hKc r) (F r) ((h : G) * r * k) = 0 := by
        rw [hFr]
        exact phiVal_eq_of_hasHaarIntegral H μH σ hσ _ 0 _
          (hasHaarIntegral_congr μH (by funext u; simp) (hasHaarIntegral_zero μH))
      simp [h0]
    · have h0 : phiVal H μH σ hσ (indCosetHecke K hKc r) (F r) g = 0 :=
        phiVal_eq_of_hasHaarIntegral H μH σ hσ _ _ g
          (hasHaarIntegral_congr μH (by
            funext h
            have hn : (h : G) * g ∉ (fun k : G => r * k) '' (K : Set G) := by
              rw [mem_leftCoset_iff]; intro hm
              exact hin ⟨h⁻¹, r⁻¹ * ((h : G) * g), hm,
                by change g = (h : G)⁻¹ * r * (r⁻¹ * ((h : G) * g)); group⟩
            simp only [indCosetHecke, Set.indicator_of_notMem hn, zero_smul])
            (hasHaarIntegral_zero μH))
      simp [h0]
  · obtain ⟨r₀, hr₀, h₀, k₀, hk₀, rfl⟩ := hcov g hg0
    rw [Finset.sum_eq_single r₀]
    · have hfixw : ∀ k ∈ Kr r₀, σ k (F r₀) = F r₀ := by
        intro k hk
        have h1 : F ((k : G) * r₀) = F r₀ := by
          have heq : (k : G) * r₀ = r₀ * (r₀⁻¹ * (k : G) * r₀) := by group
          rw [heq]; exact hK r₀ _ hk
        rw [hF_eq k r₀] at h1
        have hmod : modCharC k = 1 := by
          simp [modCharC, modularCharacter_eq_one_of_mem μH (Kr r₀) (hKrc r₀) hk]
        simpa [twistModChar, hmod] using h1
      have hK_r : phiVal H μH σ hσ (indCosetHecke K hKc r₀) (F r₀) ((h₀ : G) * r₀ * k₀) =
          twistModChar σ h₀ (phiVal H μH σ hσ (indCosetHecke K hKc r₀) (F r₀) r₀) := by
        have hc := phiVal_isCInd H μH σ hσ (indCosetHecke K hKc r₀) (F r₀)
        have h1 : phiVal H μH σ hσ (indCosetHecke K hKc r₀) (F r₀) ((h₀ : G) * r₀ * k₀) =
            phiVal H μH σ hσ (indCosetHecke K hKc r₀) (F r₀) ((h₀ : G) * r₀) :=
          phiVal_eq_of_hasHaarIntegral H μH σ hσ _ _ _
            (hasHaarIntegral_congr μH (by
              funext h
              have hiff : (h : G) * ((h₀ : G) * r₀ * k₀) ∈ (fun k : G => r₀ * k) '' (K : Set G) ↔
                  (h : G) * ((h₀ : G) * r₀) ∈ (fun k : G => r₀ * k) '' (K : Set G) := by
                simp only [mem_leftCoset_iff]
                exact ⟨fun hm => by
                  have : r₀⁻¹ * ((h : G) * ((h₀ : G) * r₀)) =
                      (r₀⁻¹ * ((h : G) * ((h₀ : G) * r₀ * k₀))) * k₀⁻¹ := by group
                  rw [this]; exact K.mul_mem hm (K.inv_mem hk₀),
                  fun hm => by
                    have : r₀⁻¹ * ((h : G) * ((h₀ : G) * r₀ * k₀)) =
                        (r₀⁻¹ * ((h : G) * ((h₀ : G) * r₀))) * k₀ := by group
                    rw [this]; exact K.mul_mem hm hk₀⟩
              by_cases hm : (h : G) * ((h₀ : G) * r₀) ∈ (fun k : G => r₀ * k) '' (K : Set G)
              · simp only [indCosetHecke, Set.indicator_of_mem hm,
                  Set.indicator_of_mem (hiff.mpr hm)]
              · simp only [indCosetHecke, Set.indicator_of_notMem hm,
                  Set.indicator_of_notMem (mt hiff.mp hm)])
              (phiVal_spec H μH σ hσ (indCosetHecke K hKc r₀) (F r₀) ((h₀ : G) * r₀)))
        rw [h1, hc.1 h₀ r₀]
      rw [hK_r, phiVal_indCoset_at H μH σ hσ K hKc r₀ (F r₀) hfixw, map_smul, smul_smul,
        inv_mul_cancel₀ (haar_toReal_ne_zero μH (Kr r₀) (hKrc r₀)), one_smul]
      change twistModChar σ h₀ (F r₀) = F ((h₀ : G) * r₀ * k₀)
      rw [hK _ k₀ hk₀, hF_eq h₀ r₀]
    · intro r hr hne
      have h0 : phiVal H μH σ hσ (indCosetHecke K hKc r) (F r) ((h₀ : G) * r₀ * k₀) = 0 :=
        phiVal_eq_of_hasHaarIntegral H μH σ hσ _ _ _
          (hasHaarIntegral_congr μH (by
            funext h
            have hn : (h : G) * ((h₀ : G) * r₀ * k₀) ∉ (fun k : G => r * k) '' (K : Set G) := by
              rw [mem_leftCoset_iff]; intro hm
              have : ((h * h₀)⁻¹ : H) * r *
                  (r⁻¹ * ((h : G) * ((h₀ : G) * r₀ * k₀)) * k₀⁻¹) = r₀ := by
                change ((h * h₀ : H) : G)⁻¹ * r *
                  (r⁻¹ * ((h : G) * ((h₀ : G) * r₀ * k₀)) * k₀⁻¹) = r₀
                simp [Subgroup.coe_mul]; group
              exact hne (hdisj r hr r₀ hr₀ (h * h₀)⁻¹ _ (K.mul_mem hm (K.inv_mem hk₀)) this)
            simp only [indCosetHecke, Set.indicator_of_notMem hn, zero_smul])
            (hasHaarIntegral_zero μH))
      simp [h0]
    · intro h; exact absurd hr₀ h

/-- Tensor relation in `HeckeTensor`: shifting a coset indicator `1_{h r K}` across `⊗` to
`1_{r K} ⊗ σ h⁻¹ v`. -/
lemma heckeTensor_shift_coset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (K : OpenSubgroup G) (hKc : IsCompact (K : Set G))
    (r : G) (h : H) (v : W) :
    (Submodule.Quotient.mk (indCosetHecke K hKc ((h : G) * r) ⊗ₜ[ℂ] v) : HeckeTensor H μH σ) =
      Submodule.Quotient.mk (indCosetHecke K hKc r ⊗ₜ[ℂ] σ h⁻¹ v) := by
  let K' : OpenSubgroup H := restrictOpenSubgroup H (conjOpenSubgroup ((h : G) * r) K)
  obtain ⟨Kv, hKv⟩ := hσ v
  obtain ⟨Kw, hKwc, hKwle⟩ := exists_compact_openSubgroup_subset
    ((K' ⊓ Kv : OpenSubgroup H).isOpen) (K' ⊓ Kv).one_mem
  let φ : HeckeSpace H := ⟨idempFun μH Kw h⁻¹, isHeckeFun_idempFun μH Kw hKwc h⁻¹⟩
  have hR : (indCosetHecke K hKc ((h : G) * r)).1 =
      rightActFun H μH φ.1 (indCosetHecke K hKc r).1 := by
    funext y
    have h1 := hasHaarIntegral_single_coset μH Kw hKwc h⁻¹ ((indCosetHecke K hKc ((h : G) * r)).1 y)
    have h2 := hasHaarIntegral_smul μH ((μH (Kw : Set H)).toReal : ℂ)⁻¹ h1
    have hval : ((μH (Kw : Set H)).toReal : ℂ)⁻¹ •
        (((μH (Kw : Set H)).toReal : ℂ) • (indCosetHecke K hKc ((h : G) * r)).1 y) =
        (indCosetHecke K hKc ((h : G) * r)).1 y := by
      rw [smul_smul, inv_mul_cancel₀ (haar_toReal_ne_zero μH Kw hKwc), one_smul]
    rw [hval] at h2
    have hh : HasHaarIntegral μH (fun u : H => φ.1 u * (indCosetHecke K hKc r).1 ((u : G) * y))
        ((indCosetHecke K hKc ((h : G) * r)).1 y) := by
      refine hasHaarIntegral_congr μH ?_ h2
      funext u
      by_cases hu : u ∈ (fun k : H => h⁻¹ * k) '' (Kw : Set H)
      · have hmem : h * u ∈ Kw := by simpa [mem_leftCoset_iff] using hu
        have hK' : ((h * u : H) : G) ∈ conjOpenSubgroup ((h : G) * r) K := (hKwle hmem).1
        have hiff : (u : G) * y ∈ (fun k : G => r * k) '' (K : Set G) ↔
            y ∈ (fun k : G => (h : G) * r * k) '' (K : Set G) := by
          simp only [mem_leftCoset_iff]
          constructor
          · intro hm
            have : ((h : G) * r)⁻¹ * y =
                (((h : G) * r)⁻¹ * ((h * u : H) : G) * ((h : G) * r))⁻¹ *
                  (r⁻¹ * ((u : G) * y)) := by simp [Subgroup.coe_mul]; group
            rw [this]; exact K.mul_mem (K.inv_mem hK') hm
          · intro hm
            have : r⁻¹ * ((u : G) * y) =
                (((h : G) * r)⁻¹ * ((h * u : H) : G) * ((h : G) * r)) *
                  (((h : G) * r)⁻¹ * y) := by simp [Subgroup.coe_mul]; group
            rw [this]; exact K.mul_mem hK' hm
        by_cases hy : y ∈ (fun k : G => (h : G) * r * k) '' (K : Set G)
        · simp only [φ, idempFun, indCosetHecke, Set.indicator_of_mem hu, Set.indicator_of_mem hy,
            Set.indicator_of_mem (hiff.mpr hy), mul_one, smul_eq_mul]
        · simp only [φ, idempFun, indCosetHecke, Set.indicator_of_mem hu,
            Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (mt hiff.mp hy), mul_zero, smul_eq_mul]
      · simp only [φ, idempFun, Set.indicator_of_notMem hu, zero_mul, smul_eq_mul, mul_zero]
    exact hasHaarIntegral_eq_integral μH hh
  have hw' : HasHaarIntegral μH (fun u : H => φ.1 u • σ u v) (σ h⁻¹ v) := by
    have h2 := hasHaarIntegral_smul μH ((μH (Kw : Set H)).toReal : ℂ)⁻¹
      (hasHaarIntegral_single_coset μH Kw hKwc h⁻¹ (σ h⁻¹ v))
    have hval : ((μH (Kw : Set H)).toReal : ℂ)⁻¹ •
        (((μH (Kw : Set H)).toReal : ℂ) • σ h⁻¹ v) = σ h⁻¹ v := by
      rw [smul_smul, inv_mul_cancel₀ (haar_toReal_ne_zero μH Kw hKwc), one_smul]
    rw [hval] at h2
    refine hasHaarIntegral_congr μH ?_ h2
    funext u
    by_cases hu : u ∈ (fun k : H => h⁻¹ * k) '' (Kw : Set H)
    · have hmem : h * u ∈ Kv := (hKwle (by simpa [mem_leftCoset_iff] using hu)).2
      have hsu : σ u v = σ h⁻¹ v := by
        have : u = h⁻¹ * (h * u) := by group
        rw [this, map_mul, Module.End.mul_apply, hKv (h * u) hmem]
      simp only [φ, idempFun, Set.indicator_of_mem hu, hsu, smul_smul, mul_one]
    · simp only [φ, idempFun, Set.indicator_of_notMem hu, zero_smul, smul_zero]
  have hrel : indCosetHecke K hKc ((h : G) * r) ⊗ₜ[ℂ] v -
      indCosetHecke K hKc r ⊗ₜ[ℂ] σ h⁻¹ v ∈ Submodule.span ℂ (heckeRelSet H μH σ) :=
    Submodule.subset_span ⟨φ, indCosetHecke K hKc r, indCosetHecke K hKc ((h : G) * r),
      v, σ h⁻¹ v, hR, hw', rfl⟩
  exact (Submodule.Quotient.eq _).mpr hrel

/-- Every element of `HeckeTensor H μH σ` can be represented as a finite sum of `1_{g_j K} ⊗ v_j`
for a single compact open subgroup `K : OpenSubgroup G`. -/
lemma heckeTensor_exists_coset_list {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (x : HeckeTensor H μH σ) :
    ∃ (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (L : List (G × W)),
      x = (L.map fun p => (Submodule.Quotient.mk
        (indCosetHecke K hKc p.1 ⊗ₜ[ℂ] p.2) : HeckeTensor H μH σ)).sum := by
  have htmul : ∀ (f : HeckeSpace G) (w : W),
      ∃ (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (L : List (G × W)),
        (f ⊗ₜ[ℂ] w : HeckeSpace G ⊗[ℂ] W) =
          (L.map fun p => indCosetHecke K hKc p.1 ⊗ₜ[ℂ] p.2).sum := by
    intro f w
    obtain ⟨K, hKc, hfix⟩ := exists_compact_open_fix_right f
    obtain ⟨S, hdisj, hcovC⟩ := exists_finset_cosets_covering f.2.2 K
    have hf_eq : f = ∑ s ∈ S, f.1 s • indCosetHecke K hKc s := by
      apply Subtype.ext; funext g
      rw [Submodule.coe_sum, Finset.sum_apply,
        eq_sum_indicator_of_fix_right K S f.1 hfix hdisj
          (fun g hg => hcovC g (subset_tsupport f.1 hg)) g]
      exact Finset.sum_congr rfl fun s _ => by
        by_cases hg : g ∈ (fun k : G => s * k) '' (K : Set G)
        · change Set.indicator ((fun k : G => s * k) '' (K : Set G)) (fun _ => f.1 s) g =
            f.1 s * Set.indicator ((fun k : G => s * k) '' (K : Set G)) (fun _ => (1 : ℂ)) g
          rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, mul_one]
        · change Set.indicator ((fun k : G => s * k) '' (K : Set G)) (fun _ => f.1 s) g =
            f.1 s * Set.indicator ((fun k : G => s * k) '' (K : Set G)) (fun _ => (1 : ℂ)) g
          rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, mul_zero]
    refine ⟨K, hKc, S.toList.map (fun s => (s, f.1 s • w)), ?_⟩
    conv_lhs => rw [hf_eq]
    rw [TensorProduct.sum_tmul]
    rw [List.map_map]
    have hls : (S.toList.map (fun s => indCosetHecke K hKc s ⊗ₜ[ℂ] (f.1 s • w))).sum =
        ∑ s ∈ S, indCosetHecke K hKc s ⊗ₜ[ℂ] (f.1 s • w) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change ∑ s ∈ S, (f.1 s • indCosetHecke K hKc s) ⊗ₜ[ℂ] w =
      (S.toList.map (fun s => indCosetHecke K hKc s ⊗ₜ[ℂ] (f.1 s • w))).sum
    rw [hls]
    exact Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul _ _ _
  have hrefine : ∀ {K₁ K₂ : OpenSubgroup G} (hle : K₂ ≤ K₁) (hK₁c : IsCompact (K₁ : Set G))
      (hK₂c : IsCompact (K₂ : Set G)) (g : G) (w : W),
      ∃ L : List (G × W),
        (indCosetHecke K₁ hK₁c g ⊗ₜ[ℂ] w : HeckeSpace G ⊗[ℂ] W) =
          (L.map fun p => indCosetHecke K₂ hK₂c p.1 ⊗ₜ[ℂ] p.2).sum := by
    intro K₁ K₂ hle hK₁c hK₂c g w
    have hcov : ∃ T : Finset G,
        (∀ t ∈ T, t ∈ K₁) ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁⁻¹ * t₂ ∈ K₂ → t₁ = t₂) ∧
        (∀ y ∈ K₁, ∃ t ∈ T, t⁻¹ * y ∈ K₂) := by
      obtain ⟨T₀, hd, hc⟩ := exists_finset_cosets_covering hK₁c K₂
      classical
      let T := T₀.filter (fun t => ∃ y ∈ K₁, t⁻¹ * y ∈ K₂)
      let p : G → G := fun t => if h : ∃ y ∈ K₁, t⁻¹ * y ∈ K₂ then Classical.choose h else 1
      refine ⟨T.image p, fun t' ht' => ?_, fun t₁ ht₁ t₂ ht₂ h12 => ?_, fun y hy => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
        have hx := (Finset.mem_filter.mp ht).2
        simpa [p, hx] using (Classical.choose_spec hx).1
      · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp ht₁
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp ht₂
        have h1 := (Classical.choose_spec (Finset.mem_filter.mp ha₁).2).2
        have h2 := (Classical.choose_spec (Finset.mem_filter.mp ha₂).2).2
        have hp1 : a₁⁻¹ * p a₁ ∈ K₂ := by
          simpa [p, (Finset.mem_filter.mp ha₁).2] using h1
        have hp2 : a₂⁻¹ * p a₂ ∈ K₂ := by
          simpa [p, (Finset.mem_filter.mp ha₂).2] using h2
        have : a₁⁻¹ * a₂ ∈ K₂ := by
          have heq : a₁⁻¹ * a₂ = (a₁⁻¹ * p a₁) * ((p a₁)⁻¹ * p a₂) * (a₂⁻¹ * p a₂)⁻¹ := by group
          rw [heq]; exact K₂.mul_mem (K₂.mul_mem hp1 h12) (K₂.inv_mem hp2)
        rw [hd a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 this]
      · obtain ⟨a, ha₀, hay⟩ := hc y hy
        have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha₀, ⟨y, hy, hay⟩⟩
        have hpa : a⁻¹ * p a ∈ K₂ := by
          simpa [p, (Finset.mem_filter.mp haT).2] using
            (Classical.choose_spec (Finset.mem_filter.mp haT).2).2
        exact ⟨p a, Finset.mem_image_of_mem p haT, by
          have : (p a)⁻¹ * y = (a⁻¹ * p a)⁻¹ * (a⁻¹ * y) := by group
          rw [this]; exact K₂.mul_mem (K₂.inv_mem hpa) hay⟩
    obtain ⟨T, hTmem, hTdisj, hTcov⟩ := hcov
    have hind : indCosetHecke K₁ hK₁c g = ∑ t ∈ T, indCosetHecke K₂ hK₂c (g * t) := by
      apply Subtype.ext; funext y
      rw [Submodule.coe_sum, Finset.sum_apply]
      by_cases hy : y ∈ (fun k : G => g * k) '' (K₁ : Set G)
      · have hgy : g⁻¹ * y ∈ K₁ := (mem_leftCoset_iff K₁ g y).mp hy
        obtain ⟨t₀, ht₀, ht₀y⟩ := hTcov (g⁻¹ * y) hgy
        rw [Finset.sum_eq_single t₀]
        · have : y ∈ (fun k : G => g * t₀ * k) '' (K₂ : Set G) := by
            rw [mem_leftCoset_iff]; simpa [mul_assoc] using ht₀y
          simp only [indCosetHecke, Set.indicator_of_mem hy, Set.indicator_of_mem this]
        · intro t ht hne
          have : y ∉ (fun k : G => g * t * k) '' (K₂ : Set G) := by
            rw [mem_leftCoset_iff]; intro hty
            have : t⁻¹ * t₀ ∈ K₂ := by
              have heq : t⁻¹ * t₀ = ((g * t)⁻¹ * y) * (t₀⁻¹ * (g⁻¹ * y))⁻¹ := by group
              rw [heq]; exact K₂.mul_mem hty (K₂.inv_mem ht₀y)
            exact hne (hTdisj t ht t₀ ht₀ this)
          simp only [indCosetHecke, Set.indicator_of_notMem this]
        · intro h; exact absurd ht₀ h
      · simp only [indCosetHecke, Set.indicator_of_notMem hy]; symm
        refine Finset.sum_eq_zero fun t ht => ?_
        have : y ∉ (fun k : G => g * t * k) '' (K₂ : Set G) := by
          rw [mem_leftCoset_iff]; intro hty
          apply hy; rw [mem_leftCoset_iff]
          have : g⁻¹ * y = t * ((g * t)⁻¹ * y) := by group
          rw [this]; exact K₁.mul_mem (hTmem t ht) (hle hty)
        simp only [Set.indicator_of_notMem this]
    refine ⟨T.toList.map (fun t => (g * t, w)), ?_⟩
    rw [hind, TensorProduct.sum_tmul]; simp [List.map_map, Function.comp_def]
  have hrefine_list : ∀ {K₁ K₂ : OpenSubgroup G} (hle : K₂ ≤ K₁) (hK₁c : IsCompact (K₁ : Set G))
      (hK₂c : IsCompact (K₂ : Set G)) (L : List (G × W)),
      ∃ L' : List (G × W),
        (L.map fun p => (indCosetHecke K₁ hK₁c p.1 ⊗ₜ[ℂ] p.2 : HeckeSpace G ⊗[ℂ] W)).sum =
          (L'.map fun p => indCosetHecke K₂ hK₂c p.1 ⊗ₜ[ℂ] p.2).sum := by
    intro K₁ K₂ hle hK₁c hK₂c L
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons hd tl ih =>
      obtain ⟨L₁, hL₁⟩ := hrefine hle hK₁c hK₂c hd.1 hd.2
      obtain ⟨L₂, hL₂⟩ := ih
      exact ⟨L₁ ++ L₂, by simp [hL₁, hL₂, List.map_append, List.sum_append]⟩
  induction x using Submodule.Quotient.induction_on with
  | H t =>
    suffices h : ∃ (K : OpenSubgroup G) (hKc : IsCompact (K : Set G)) (L : List (G × W)),
        t = (L.map fun p => indCosetHecke K hKc p.1 ⊗ₜ[ℂ] p.2).sum by
      obtain ⟨K, hKc, L, rfl⟩ := h
      refine ⟨K, hKc, L, ?_⟩
      induction L with
      | nil => rfl
      | cons hd tl ih => simp [ih]
    induction t using TensorProduct.induction_on with
    | zero =>
      obtain ⟨K, hKc, _⟩ := exists_compact_openSubgroup_subset isOpen_univ (Set.mem_univ (1 : G))
      exact ⟨K, hKc, [], rfl⟩
    | tmul f w => exact htmul f w
    | add a b iha ihb =>
      obtain ⟨K₁, hK₁c, L₁, rfl⟩ := iha
      obtain ⟨K₂, hK₂c, L₂, rfl⟩ := ihb
      let K : OpenSubgroup G := K₁ ⊓ K₂
      have hKc : IsCompact (K : Set G) := isCompact_inf_openSubgroup hK₁c
      obtain ⟨L₁', hL₁'⟩ := hrefine_list inf_le_left hK₁c hKc L₁
      obtain ⟨L₂', hL₂'⟩ := hrefine_list inf_le_right hK₂c hKc L₂
      exact ⟨K₁ ⊓ K₂, hKc, L₁' ++ L₂', by simp [hL₁', hL₂', List.map_append, List.sum_append]⟩

/-- Injectivity of `phiMap`. -/
lemma phiMap_injective {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) : Function.Injective (phiMap H μH σ hσ) := by
  intro x₁ x₂ heq
  suffices h0 : ∀ x : HeckeTensor H μH σ, phiQuotLinear H μH σ hσ x = 0 → x = 0 by
    have : phiQuotLinear H μH σ hσ (x₁ - x₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val heq)
    exact sub_eq_zero.mp (h0 (x₁ - x₂) this)
  intro x hx0
  obtain ⟨K, hKc, L, hxL⟩ := heckeTensor_exists_coset_list H μH σ x
  let pts : Set G := { g | ∃ w, (g, w) ∈ L }
  classical
  have hpts_fin : pts.Finite := (L.toFinset.image Prod.fst).finite_toSet.subset (by
    rintro g ⟨w, hw⟩; exact Finset.mem_image.mpr ⟨(g, w), List.mem_toFinset.mpr hw, rfl⟩)
  obtain ⟨R, hdisj, hcov⟩ := exists_finset_doubleCosets H
    (hpts_fin.image (rightCosetProj H)).isCompact K
  -- Rewrite every `(g, v)` in `L` to `(r, σ h⁻¹ v)` with `r ∈ R`.
  classical
  have hcoll : ∀ (M : List (G × W)), (∀ p ∈ M, p.1 ∈ pts) →
      ∃ u : G → W,
        (M.map fun p => (Submodule.Quotient.mk
          (indCosetHecke K hKc p.1 ⊗ₜ[ℂ] p.2) : HeckeTensor H μH σ)).sum =
        ∑ r ∈ R, Submodule.Quotient.mk (indCosetHecke K hKc r ⊗ₜ[ℂ] u r) := by
    intro M
    induction M with
    | nil => exact fun _ => ⟨fun _ => 0, by simp⟩
    | cons hd tl ih =>
      intro hM
      obtain ⟨r₀, hr₀, h₀, k₀, hk₀, hhd⟩ := hcov hd.1 (hM hd (by simp))
      obtain ⟨u, hu⟩ := ih (fun p hp => hM p (by simp [hp]))
      have hcoset : indCosetHecke K hKc hd.1 = indCosetHecke K hKc ((h₀ : G) * r₀) := by
        apply Subtype.ext; funext y
        have hiff : y ∈ (fun k : G => hd.1 * k) '' (K : Set G) ↔
            y ∈ (fun k : G => (h₀ : G) * r₀ * k) '' (K : Set G) := by
          simp only [mem_leftCoset_iff, hhd]
          exact ⟨fun hm => by
            have : ((h₀ : G) * r₀)⁻¹ * y = k₀ * (((h₀ : G) * r₀ * k₀)⁻¹ * y) := by group
            rw [this]; exact K.mul_mem hk₀ hm,
            fun hm => by
              have : ((h₀ : G) * r₀ * k₀)⁻¹ * y = k₀⁻¹ * (((h₀ : G) * r₀)⁻¹ * y) := by group
              rw [this]; exact K.mul_mem (K.inv_mem hk₀) hm⟩
        by_cases hy : y ∈ (fun k : G => (h₀ : G) * r₀ * k) '' (K : Set G)
        · simp only [indCosetHecke, Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mpr hy)]
        · simp only [indCosetHecke, Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (mt hiff.mp hy)]
      refine ⟨fun r => if r = r₀ then u r + σ h₀⁻¹ hd.2 else u r, ?_⟩
      simp only [List.map_cons, List.sum_cons, hu, hcoset,
        heckeTensor_shift_coset H μH σ hσ K hKc r₀ h₀ hd.2]
      rw [← Finset.add_sum_erase R _ hr₀, ← Finset.add_sum_erase R _ hr₀]
      simp only [if_true]
      have hrest : ∑ r ∈ R.erase r₀, (Submodule.Quotient.mk
          (indCosetHecke K hKc r ⊗ₜ[ℂ] (if r = r₀ then u r + σ h₀⁻¹ hd.2 else u r)) :
          HeckeTensor H μH σ) =
          ∑ r ∈ R.erase r₀, Submodule.Quotient.mk (indCosetHecke K hKc r ⊗ₜ[ℂ] u r) :=
        Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
      have hsplit : (Submodule.Quotient.mk (indCosetHecke K hKc r₀ ⊗ₜ[ℂ] (u r₀ + σ h₀⁻¹ hd.2)) :
          HeckeTensor H μH σ) =
          Submodule.Quotient.mk (indCosetHecke K hKc r₀ ⊗ₜ[ℂ] u r₀) +
          Submodule.Quotient.mk (indCosetHecke K hKc r₀ ⊗ₜ[ℂ] σ h₀⁻¹ hd.2) := by
        rw [TensorProduct.tmul_add]; rfl
      rw [hrest, hsplit]; abel
  obtain ⟨u, hu_eq⟩ := hcoll L (fun p hp => ⟨p.2, hp⟩)
  -- Average each `u r` by `e_r = idempFun μH K_r 1` so `u' r` is fixed by `K_r`.
  let Kr : G → OpenSubgroup H := fun r => restrictOpenSubgroup H (conjOpenSubgroup r K)
  have hKrc : ∀ r, IsCompact (Kr r : Set H) := fun r =>
    isCompact_restrictOpenSubgroup H (conjOpenSubgroup r K) (isCompact_conjOpenSubgroup r K hKc)
  have havg : ∀ r : G, ∃ u' : W,
      (∀ k ∈ Kr r, σ k u' = u') ∧
      (Submodule.Quotient.mk (indCosetHecke K hKc r ⊗ₜ[ℂ] u r) : HeckeTensor H μH σ) =
        Submodule.Quotient.mk (indCosetHecke K hKc r ⊗ₜ[ℂ] u') := by
    intro r
    let er : HeckeSpace H := ⟨idempFun μH (Kr r) 1, isHeckeFun_idempFun μH (Kr r) (hKrc r) 1⟩
    obtain ⟨u', hu', _⟩ := heckeAct_exists_unique μH σ hσ er (u r)
    have hfix : ∀ k ∈ Kr r, σ k u' = u' := by
      intro k hk
      have h1 : HasHaarIntegral μH (fun h : H => er.1 h • σ (k * h) (u r)) (σ k u') :=
        hasHaarIntegral_congr μH (by funext h; simp [map_smul, map_mul, Module.End.mul_apply])
          (hasHaarIntegral_map μH (σ k) hu')
      have h2 : HasHaarIntegral μH (fun h : H => er.1 h • σ (k * h) (u r)) u' := by
        have hker : ∀ h : H, er.1 (k * h) = er.1 h := by
          intro h
          have hiff : k * h ∈ (fun z : H => (1 : H) * z) '' (Kr r : Set H) ↔
              h ∈ (fun z : H => (1 : H) * z) '' (Kr r : Set H) := by
            simp only [one_mul]
            exact ⟨fun hkh => by
                have hkh' : k * h ∈ Kr r := by simpa using hkh
                simpa using (Kr r).mul_mem ((Kr r).inv_mem hk) hkh',
              fun hh => by
                have hh' : h ∈ Kr r := by simpa [Set.image_id] using hh
                simpa [Set.image_id] using (Kr r).mul_mem hk hh'⟩
          by_cases hh : h ∈ (fun z : H => (1 : H) * z) '' (Kr r : Set H)
          · simp only [er, idempFun, Set.indicator_of_mem hh, Set.indicator_of_mem (hiff.mpr hh)]
          · simp only [er, idempFun, Set.indicator_of_notMem hh,
              Set.indicator_of_notMem (mt hiff.mp hh)]
        exact hasHaarIntegral_congr μH (by funext h; rw [hker h])
          (hasHaarIntegral_mul_left μH k hu')
      exact hasHaarIntegral_unique μH h1 h2
    have hR : (indCosetHecke K hKc r).1 = rightActFun H μH er.1 (indCosetHecke K hKc r).1 := by
      funext y
      have h2 := hasHaarIntegral_smul μH ((μH (Kr r : Set H)).toReal : ℂ)⁻¹
        (hasHaarIntegral_single_coset μH (Kr r) (hKrc r) 1 ((indCosetHecke K hKc r).1 y))
      have hval : ((μH (Kr r : Set H)).toReal : ℂ)⁻¹ •
          (((μH (Kr r : Set H)).toReal : ℂ) • (indCosetHecke K hKc r).1 y) =
          (indCosetHecke K hKc r).1 y := by
        rw [smul_smul, inv_mul_cancel₀ (haar_toReal_ne_zero μH (Kr r) (hKrc r)), one_smul]
      rw [hval] at h2
      have hh : HasHaarIntegral μH (fun h : H => er.1 h * (indCosetHecke K hKc r).1 ((h : G) * y))
          ((indCosetHecke K hKc r).1 y) := by
        refine hasHaarIntegral_congr μH ?_ h2
        funext h
        by_cases hmem : h ∈ (fun z : H => (1 : H) * z) '' (Kr r : Set H)
        · have hKr : (h : G) ∈ conjOpenSubgroup r K := by
            rw [mem_leftCoset_iff, inv_one, one_mul] at hmem; exact hmem
          have hiff : (h : G) * y ∈ (fun k : G => r * k) '' (K : Set G) ↔
              y ∈ (fun k : G => r * k) '' (K : Set G) := by
            simp only [mem_leftCoset_iff]
            exact ⟨fun hm => by
              have : r⁻¹ * y = (r⁻¹ * (h : G) * r)⁻¹ * (r⁻¹ * ((h : G) * y)) := by group
              rw [this]; exact K.mul_mem (K.inv_mem hKr) hm,
              fun hm => by
                have : r⁻¹ * ((h : G) * y) = (r⁻¹ * (h : G) * r) * (r⁻¹ * y) := by group
                rw [this]; exact K.mul_mem hKr hm⟩
          by_cases hy : y ∈ (fun k : G => r * k) '' (K : Set G)
          · simp only [er, idempFun, indCosetHecke, Set.indicator_of_mem hmem,
              Set.indicator_of_mem hy,
              Set.indicator_of_mem (hiff.mpr hy), mul_one, smul_eq_mul]
          · simp only [er, idempFun, indCosetHecke, Set.indicator_of_mem hmem,
              Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mp hy),
              mul_zero, smul_eq_mul]
        · simp only [er, idempFun, Set.indicator_of_notMem hmem, zero_mul, smul_eq_mul, mul_zero]
      exact hasHaarIntegral_eq_integral μH hh
    have hrel : indCosetHecke K hKc r ⊗ₜ[ℂ] u r -
        indCosetHecke K hKc r ⊗ₜ[ℂ] u' ∈ Submodule.span ℂ (heckeRelSet H μH σ) :=
      Submodule.subset_span
        ⟨er, indCosetHecke K hKc r, indCosetHecke K hKc r, u r, u', hR, hu', rfl⟩
    exact ⟨u', hfix, (Submodule.Quotient.eq _).mpr hrel⟩
  choose u' hu'_fix hu'_eq using havg
  have hx_eq : x = ∑ r ∈ R, Submodule.Quotient.mk (indCosetHecke K hKc r ⊗ₜ[ℂ] u' r) := by
    rw [hxL, hu_eq]; exact Finset.sum_congr rfl fun r _ => hu'_eq r
  rw [hx_eq]
  refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
  have hev : phiQuotLinear H μH σ hσ x r₀ = 0 := congrFun hx0 r₀
  rw [hx_eq, map_sum, Finset.sum_apply, Finset.sum_eq_single r₀] at hev
  · change phiVal H μH σ hσ (indCosetHecke K hKc r₀) (u' r₀) r₀ = 0 at hev
    rw [phiVal_indCoset_at H μH σ hσ K hKc r₀ (u' r₀) (hu'_fix r₀)] at hev
    have hu0 : u' r₀ = 0 := by
      have hne : ((μH (Kr r₀ : Set H)).toReal : ℂ) ≠ 0 := haar_toReal_ne_zero μH (Kr r₀) (hKrc r₀)
      have := congrArg (fun v => ((μH (Kr r₀ : Set H)).toReal : ℂ)⁻¹ • v) hev
      simp only [smul_zero] at this
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      exact this
    simp [hu0]
  · intro r hr hne
    change phiVal H μH σ hσ (indCosetHecke K hKc r) (u' r) r₀ = 0
    refine phiVal_eq_of_hasHaarIntegral H μH σ hσ _ _ r₀
      (hasHaarIntegral_congr μH ?_ (hasHaarIntegral_zero μH))
    funext h
    have hn : (h : G) * r₀ ∉ (fun k : G => r * k) '' (K : Set G) := by
      rw [mem_leftCoset_iff]; intro hm
      have : ((h⁻¹ : H) : G) * r * (r⁻¹ * ((h : G) * r₀)) = r₀ := by
        change (h : G)⁻¹ * r * (r⁻¹ * ((h : G) * r₀)) = r₀
        group
      exact hne (hdisj r hr r₀ hr₀ h⁻¹ _ hm this)
    simp only [indCosetHecke, Set.indicator_of_notMem hn, zero_smul]
  · intro h; exact absurd hr₀ h

/-- `ℋ(G)`-equivariance of `phiVal`. -/
lemma phiVal_leftHecke_equivar {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (μG : Measure G) [Measure.IsHaarMeasure μG] (μH : Measure H) [Measure.IsHaarMeasure μH]
    {W : Type u} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
    (hσ : IsSmoothRep σ) (ψ f : HeckeSpace G) (w : W) (hf' : IsHeckeFun (leftHeckeFun μG ψ.1 f.1))
    (g : G) :
    HasHaarIntegral μG (fun g₀ => ψ.1 g₀ • phiVal H μH σ hσ f w (g * g₀))
      (phiVal H μH σ hσ ⟨leftHeckeFun μG ψ.1 f.1, hf'⟩ w g) := by
  obtain ⟨Kψ, hKψc, hfixψ⟩ := exists_compact_open_fix_right ψ
  obtain ⟨Kf, _, hfixf⟩ := exists_compact_open_fix_right f
  let KG : OpenSubgroup G := Kψ ⊓ Kf
  have hKGc : IsCompact (KG : Set G) := isCompact_inf_openSubgroup hKψc
  obtain ⟨SG, hdisjG, hcovGC⟩ := exists_finset_cosets_covering ψ.2.2 KG
  have hcovG : ∀ g₀, ψ.1 g₀ ≠ 0 → ∃ s ∈ SG, s⁻¹ * g₀ ∈ KG :=
    fun g₀ hg₀ => hcovGC g₀ (subset_tsupport ψ.1 hg₀)
  have hL_exp : leftHeckeFun μG ψ.1 f.1 = fun x =>
      ∑ s ∈ SG, ((μG (KG : Set G)).toReal : ℂ) * (ψ.1 s * f.1 (x * s)) := by
    funext x; exact leftHeckeFun_eq_sum μG ψ f KG hKGc SG
      (fun a k hk => hfixψ a k hk.1) (fun a k hk => hfixf a k hk.2) hdisjG hcovG x
  have hphi_eq : phiVal H μH σ hσ ⟨leftHeckeFun μG ψ.1 f.1, hf'⟩ w g =
      ∑ s ∈ SG, ((μG (KG : Set G)).toReal : ℂ) • (ψ.1 s • phiVal H μH σ hσ f w (g * s)) := by
    refine phiVal_eq_of_hasHaarIntegral H μH σ hσ _ w g ?_
    have hsum : HasHaarIntegral μH
        (fun h : H => ∑ s ∈ SG, (((μG (KG : Set G)).toReal : ℂ) * ψ.1 s) •
          (f.1 ((h : G) * (g * s)) • σ h⁻¹ w))
        (∑ s ∈ SG, (((μG (KG : Set G)).toReal : ℂ) * ψ.1 s) •
          phiVal H μH σ hσ f w (g * s)) :=
      hasHaarIntegral_sum μH SG _ _ fun s _ =>
        hasHaarIntegral_smul μH (((μG (KG : Set G)).toReal : ℂ) * ψ.1 s)
          (phiVal_spec H μH σ hσ f w (g * s))
    have hval : ∑ s ∈ SG, (((μG (KG : Set G)).toReal : ℂ) * ψ.1 s) •
        phiVal H μH σ hσ f w (g * s) =
        ∑ s ∈ SG, ((μG (KG : Set G)).toReal : ℂ) • (ψ.1 s • phiVal H μH σ hσ f w (g * s)) :=
      Finset.sum_congr rfl fun s _ => mul_smul _ _ _
    rw [hval] at hsum
    exact hasHaarIntegral_congr μH (by
      funext h
      change _ = leftHeckeFun μG ψ.1 f.1 ((h : G) * g) • σ h⁻¹ w
      rw [hL_exp, Finset.sum_smul]
      exact Finset.sum_congr rfl fun s _ => by simp [mul_smul, mul_assoc]) hsum
  rw [hphi_eq]
  refine ⟨KG, SG, hKGc, ?_, hdisjG, fun g₀ hg₀ => hcovG g₀ (fun h0 => hg₀ (by simp [h0])), rfl⟩
  intro g₀ k hk
  have hfix_phi : phiVal H μH σ hσ f w (g * (g₀ * k)) = phiVal H μH σ hσ f w (g * g₀) :=
    phiVal_eq_of_hasHaarIntegral H μH σ hσ f w (g * (g₀ * k))
      (hasHaarIntegral_congr μH (by
        funext h; rw [← mul_assoc g g₀ k, ← mul_assoc (h : G) (g * g₀) k,
          hfixf ((h : G) * (g * g₀)) k hk.2])
        (phiVal_spec H μH σ hσ f w (g * g₀)))
  dsimp only; rw [hfixψ g₀ k hk.1, hfix_phi]

/-- Main theorem proved. -/
theorem main_proved : type_of% @OMA.S_mo_391013.main := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ μG _ μH _ W _ _ σ hσ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Convolution algebra and Bochner coincidence
  · exact isHeckeFun_convFun μG
  · exact convFun_assoc μG
  · exact isHeckeFun_convFun μH
  · exact convFun_assoc μH
  · exact hasHaarIntegral_of_hecke μH
  -- (2) Smooth left ℋ(H)-action on W
  · exact heckeAct_exists_unique μH σ hσ
  · exact heckeAct_assoc μH σ hσ
  · exact heckeAct_idemp_fix μH σ hσ
  -- (3) Smooth right ℋ(H)-action R and smooth left ℋ(G)-action on ℋ(G)
  · exact isHeckeFun_rightActFun H μH
  · exact rightActFun_assoc H μH
  · exact rightActFun_idemp_fix H μH
  · exact isHeckeFun_leftHeckeFun μG
  · exact leftHeckeFun_assoc μG
  · exact leftHeckeFun_idemp_fix μG
  · exact rightActFun_comm_leftHeckeFun H μG μH
  · exact rightActFun_comm_rightTransFun H μH
  -- (4) c-Ind_H^G(Δ_H ⊗ σ) closure properties
  · exact isCIndFun_zero H (twistModChar σ)
  · intro F₁ F₂; exact isCIndFun_add H (twistModChar σ) F₁.2 F₂.2
  · intro c F; exact isCIndFun_smul H (twistModChar σ) c F.2
  · intro g₀ F; exact isCIndFun_rightTransFun H (twistModChar σ) g₀ F.2
  -- (5) Unique canonical isomorphism Φ
  · let Φ := phiMap H μH σ hσ
    have hΦ_bij : Function.Bijective Φ :=
      ⟨phiMap_injective H μH σ hσ, phiMap_surjective H μH σ hσ⟩
    have hΦ_add : ∀ x y : HeckeTensor H μH σ, (Φ (x + y)).1 = (Φ x).1 + (Φ y).1 :=
      fun x y => map_add (phiQuotLinear H μH σ hσ) x y
    have hΦ_smul : ∀ (c : ℂ) (x : HeckeTensor H μH σ), (Φ (c • x)).1 = c • (Φ x).1 :=
      fun c x => map_smul (phiQuotLinear H μH σ hσ) c x
    have hΦ_spec : ∀ (f : HeckeSpace G) (w : W) (g : G),
        HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ h⁻¹ w)
          ((Φ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 g) :=
      fun f w g => phiVal_spec H μH σ hσ f w g
    have hΦ_G : ∀ (g₀ : G) (f : HeckeSpace G) (w : W) (hf' : IsHeckeFun (rightTransFun g₀ f.1)),
        (Φ (Submodule.Quotient.mk (⟨rightTransFun g₀ f.1, hf'⟩ ⊗ₜ[ℂ] w))).1 =
          rightTransFun g₀ (Φ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 := by
      intro g₀ f w hf'; funext g
      exact phiVal_eq_of_hasHaarIntegral H μH σ hσ ⟨rightTransFun g₀ f.1, hf'⟩ w g
        (hasHaarIntegral_congr μH (by funext h; simp [rightTransFun, mul_assoc])
          (phiVal_spec H μH σ hσ f w (g * g₀)))
    have hΦ_HG : ∀ (ψ f : HeckeSpace G) (w : W)
        (hf' : IsHeckeFun (leftHeckeFun μG ψ.1 f.1)) (g : G),
        HasHaarIntegral μG
          (fun g₀ => ψ.1 g₀ • (Φ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 (g * g₀))
          ((Φ (Submodule.Quotient.mk (⟨leftHeckeFun μG ψ.1 f.1, hf'⟩ ⊗ₜ[ℂ] w))).1 g) :=
      fun ψ f w hf' g => phiVal_leftHecke_equivar H μG μH σ hσ ψ f w hf' g
    refine ⟨Φ, ⟨hΦ_bij, hΦ_add, hΦ_smul, hΦ_spec, hΦ_G, hΦ_HG⟩, ?_⟩
    rintro Φ' ⟨_, hΦ'_add, _, hΦ'_spec, _, _⟩
    funext x
    induction x using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.induction_on with
      | zero =>
        apply Subtype.ext
        have h0 : (Φ' 0).1 = 0 := by
          have := hΦ'_add 0 0; rw [add_zero] at this
          have := congrArg (fun f => f - (Φ' 0).1) this
          simpa using this.symm
        change (Φ' 0).1 = (Φ 0).1
        rw [h0]
        change (0 : G → W) = phiQuotLinear H μH σ hσ 0
        exact (map_zero _).symm
      | tmul f w =>
        apply Subtype.ext; funext g
        exact hasHaarIntegral_unique μH (hΦ'_spec f w g) (hΦ_spec f w g)
      | add a b iha ihb =>
        apply Subtype.ext
        have h1 : (Φ' (Submodule.Quotient.mk (a + b))).1 =
            (Φ' (Submodule.Quotient.mk a)).1 + (Φ' (Submodule.Quotient.mk b)).1 :=
          hΦ'_add (Submodule.Quotient.mk a) (Submodule.Quotient.mk b)
        have h2 : (Φ (Submodule.Quotient.mk (a + b))).1 =
            (Φ (Submodule.Quotient.mk a)).1 + (Φ (Submodule.Quotient.mk b)).1 :=
          hΦ_add (Submodule.Quotient.mk a) (Submodule.Quotient.mk b)
        rw [h1, h2, congrArg Subtype.val iha, congrArg Subtype.val ihb]
  -- (6) Equivalent untwisted target c-Ind_H^G(σ) via twisting the source by Δ_H⁻¹
  · have hσ_inv : IsSmoothRep (twistInvModChar σ) := by
      intro w
      obtain ⟨Kw, hKw⟩ := hσ w
      obtain ⟨K, hKc, hKle⟩ := exists_compact_openSubgroup_subset Kw.isOpen Kw.one_mem
      refine ⟨K, fun k hk => ?_⟩
      have hmod : modCharC k = 1 := by simp [modCharC, modularCharacter_eq_one_of_mem μH K hKc hk]
      simp [twistInvModChar, hmod, hKw k (hKle hk)]
    have htw_eq : twistModChar (twistInvModChar σ) = σ := by
      ext h w
      simp [twistModChar, twistInvModChar, smul_smul, mul_inv_cancel₀ (modCharC_ne_zero h)]
    have hmod_inv : ∀ h : H, (modCharC h⁻¹)⁻¹ = modCharC h := by
      intro h
      have : Measure.modularCharacter h⁻¹ = (Measure.modularCharacter h)⁻¹ := map_inv _ h
      have h1 : modCharC h⁻¹ = (modCharC h)⁻¹ := by
        simp [modCharC, this]
      rw [h1, inv_inv]
    let eCInd : CIndSpace H (twistModChar (twistInvModChar σ)) ≃ CIndSpace H σ :=
      { toFun := fun F => ⟨F.1, ⟨fun h g => by
          exact (F.2.1 h g).trans
            (congrArg (fun ρ : Representation ℂ H W => ρ h (F.1 g)) htw_eq), F.2.2.1, F.2.2.2⟩⟩
        invFun := fun F => ⟨F.1, ⟨fun h g => by
          rw [htw_eq]; exact F.2.1 h g, F.2.2.1, F.2.2.2⟩⟩
        left_inv := fun F => Subtype.ext rfl
        right_inv := fun F => Subtype.ext rfl }
    refine ⟨eCInd ∘ phiMap H μH (twistInvModChar σ) hσ_inv,
      eCInd.bijective.comp ⟨phiMap_injective H μH _ hσ_inv, phiMap_surjective H μH _ hσ_inv⟩,
      fun x y => map_add (phiQuotLinear H μH _ hσ_inv) x y,
      fun c x => map_smul (phiQuotLinear H μH _ hσ_inv) c x,
      fun f w g => ?_⟩
    exact hasHaarIntegral_congr μH (by
      funext h; simp [twistInvModChar, hmod_inv h])
      (phiVal_spec H μH (twistInvModChar σ) hσ_inv f w g)
  -- (7) Naturality in σ
  · intro W₂ _ _ σ₂ _ T hT Φ₁ Φ₂ hΦ₁ hΦ₂ f w g
    have hmap := hasHaarIntegral_map μH T (hΦ₁ f w g)
    have hcongr : HasHaarIntegral μH (fun h : H => f.1 ((h : G) * g) • σ₂ h⁻¹ (T w))
        (T ((Φ₁ (Submodule.Quotient.mk (f ⊗ₜ[ℂ] w))).1 g)) :=
      hasHaarIntegral_congr μH (by funext h; rw [map_smul, hT h⁻¹ w]) hmap
    exact hasHaarIntegral_unique μH (hΦ₂ f (T w) g) hcongr

end OMA.S_mo_391013_Proof

theorem OMA.solution : type_of% @OMA.S_mo_391013.main :=
  OMA.S_mo_391013_Proof.main_proved
