import OMAStatements.S_mo_196467
import Mathlib

namespace OMA.P_mo_196467

open Set Filter Topology RealInnerProductSpace

/-- General convex cone predicate on any real inner product space. -/
private def IsCone {E : Type*} [AddCommMonoid E] [SMul ℝ E] (C : Set E) : Prop :=
  0 ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C

/-- General polyhedral set predicate on any real inner product space. -/
private def IsPoly {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (m : ℕ) (f : Fin m → E →ₗ[ℝ] ℝ) (b : Fin m → ℝ), S = ⋂ i, {x | f i x ≤ b i}

/-- General polyhedral cone predicate on any real inner product space. -/
private def IsPolyCone {E : Type*} [AddCommGroup E] [Module ℝ E] (C : Set E) : Prop :=
  ∃ (m : ℕ) (f : Fin m → E →ₗ[ℝ] ℝ), C = ⋂ i, {x | f i x ≤ 0}

/-- Radial cone of `K` at `p`. -/
private def radialCone {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (p : E) : Set E :=
  {v | ∃ s : ℝ, 0 < s ∧ p + s • v ∈ K}

-- Part 1: Basic polyhedral and affine subspace lemmas

private lemma finrank_map_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (hf : Function.Injective f)
    (S : Submodule ℝ E) : Module.finrank ℝ (S.map f) = Module.finrank ℝ S := by
  have h : S.map f = LinearMap.range (f.comp S.subtype) := by
    ext y; simp [Submodule.mem_map, LinearMap.mem_range]
  rw [h]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

private lemma isCone_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : IsCone C) : Convex ℝ C := by
  intro x hx y hy a b ha hb _
  exact hC.2.1 _ (hC.2.2 a ha x hx) _ (hC.2.2 b hb y hy)

private lemma isPoly_isClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsPoly S) : IsClosed S := by
  rcases hS with ⟨m, f, b, rfl⟩
  refine isClosed_iInter fun i => ?_
  exact isClosed_le (f i).continuous_of_finiteDimensional continuous_const

private lemma isPoly_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hS : IsPoly S) (hT : IsPoly T) : IsPoly (S ∩ T) := by
  rcases hS with ⟨m₁, f₁, b₁, rfl⟩
  rcases hT with ⟨m₂, f₂, b₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append f₁ f₂, Fin.append b₁ b₂, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using h₁ j
    · simpa [Fin.append_right] using h₂ j
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simpa [Fin.append_left] using h (Fin.castAdd m₂ j)
    · simpa [Fin.append_right] using h (Fin.natAdd m₁ j)

private lemma isPoly_affineSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : AffineSubspace ℝ E) : IsPoly (P : Set E) := by
  by_cases hne : (P : Set E).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let b := Module.finBasis ℝ (P.directionᗮ)
    let k := Module.finrank ℝ (P.directionᗮ)
    let f₁ : Fin k → E →ₗ[ℝ] ℝ := fun i => (innerSL ℝ (b i : E)).toLinearMap
    let f₂ : Fin k → E →ₗ[ℝ] ℝ := fun i => -((innerSL ℝ (b i : E)).toLinearMap)
    let b₁ : Fin k → ℝ := fun i => ⟪(b i : E), x₀⟫
    let b₂ : Fin k → ℝ := fun i => -⟪(b i : E), x₀⟫
    refine ⟨k + k, Fin.append f₁ f₂, Fin.append b₁ b₂, ?_⟩
    ext x
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx i
      have hsub : x - x₀ ∈ P.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₀
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have horth : ⟪(b j : E), x - x₀⟫ = 0 := by
          rw [real_inner_comm]
          exact (b j).2 _ hsub
        rw [inner_sub_right] at horth
        change Fin.append f₁ f₂ (Fin.castAdd k j) x ≤ Fin.append b₁ b₂ (Fin.castAdd k j)
        rw [Fin.append_left, Fin.append_left]
        simp [f₁, b₁, sub_eq_zero.mp horth]
      · have horth : ⟪(b j : E), x - x₀⟫ = 0 := by
          rw [real_inner_comm]
          exact (b j).2 _ hsub
        rw [inner_sub_right] at horth
        change Fin.append f₁ f₂ (Fin.natAdd k j) x ≤ Fin.append b₁ b₂ (Fin.natAdd k j)
        rw [Fin.append_right, Fin.append_right]
        simp [f₂, b₂, sub_eq_zero.mp horth]
    · intro h
      have hmem : x - x₀ ∈ P.directionᗮᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hw_eq : w = ∑ j : Fin k, (b.repr ⟨w, hw⟩ j) • (b j : E) := by
          have hrepr : (∑ j : Fin k, (b.repr ⟨w, hw⟩ j) • b j : P.directionᗮ) = ⟨w, hw⟩ :=
            b.sum_repr ⟨w, hw⟩
          have hval : ((∑ j : Fin k, (b.repr ⟨w, hw⟩ j) • b j : P.directionᗮ) : E) = w :=
            congrArg Subtype.val hrepr
          rw [AddSubmonoidClass.coe_finsetSum] at hval
          exact hval.symm
        rw [hw_eq, sum_inner]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [real_inner_smul_left]
        have h1 : ⟪(b j : E), x⟫ ≤ ⟪(b j : E), x₀⟫ := by
          have hj := h (Fin.castAdd k j)
          rw [Fin.append_left, Fin.append_left] at hj
          simpa [f₁, b₁] using hj
        have h2 : -⟪(b j : E), x⟫ ≤ -⟪(b j : E), x₀⟫ := by
          have hj := h (Fin.natAdd k j)
          rw [Fin.append_right, Fin.append_right] at hj
          simpa [f₂, b₂] using hj
        have heq : ⟪(b j : E), x⟫ = ⟪(b j : E), x₀⟫ := le_antisymm h1 (neg_le_neg_iff.mp h2)
        rw [inner_sub_right, heq, sub_self, mul_zero]
      rw [Submodule.orthogonal_orthogonal] at hmem
      have := AffineSubspace.vadd_mem_of_mem_direction hmem hx₀
      simpa [vadd_eq_add, sub_add_cancel] using this
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨1, fun _ => 0, fun _ => -1, ?_⟩
    ext x
    simp

private lemma isPolyCone_iff_isPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : IsCone C) : IsPolyCone C ↔ IsPoly C := by
  constructor
  · rintro ⟨m, f, rfl⟩
    exact ⟨m, f, fun _ => 0, rfl⟩
  · rintro ⟨m, f, b, hEq⟩
    refine ⟨m, f, ?_⟩
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx i
      by_contra hpos
      push Not at hpos
      have hbig : ∃ t : ℝ, 0 ≤ t ∧ b i < t * f i x := by
        refine ⟨max 0 (b i / f i x + 1), le_max_left _ _, ?_⟩
        have h1 : b i / f i x + 1 ≤ max 0 (b i / f i x + 1) := le_max_right _ _
        have h2 : b i < (b i / f i x + 1) * f i x := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul]
          linarith
        exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right h1 (le_of_lt hpos))
      rcases hbig with ⟨t, ht, hlt⟩
      have htx : t • x ∈ C := hC.2.2 t ht x hx
      rw [hEq, mem_iInter] at htx
      have hle : f i (t • x) ≤ b i := htx i
      rw [map_smul, smul_eq_mul] at hle
      linarith
    · intro hx
      rw [hEq, mem_iInter]
      intro i
      have h0 : 0 ∈ C := hC.1
      rw [hEq, mem_iInter] at h0
      have hb : 0 ≤ b i := by simpa using h0 i
      exact le_trans (hx i) hb

private lemma isPolyCone_forward {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : IsPolyCone C) (P : AffineSubspace ℝ E) :
    IsPoly (C ∩ (P : Set E)) := by
  rcases hC with ⟨m, f, rfl⟩
  exact isPoly_inter ⟨m, f, fun _ => 0, rfl⟩ (isPoly_affineSubspace P)

private lemma isPoly_preimage_add_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {S : Set E} (hS : IsPoly S) (p : E) (g : F →ₗ[ℝ] E) :
    IsPoly ((fun y : F => p + g y) ⁻¹' S) := by
  rcases hS with ⟨m, f, b, rfl⟩
  refine ⟨m, fun i => (f i).comp g, fun i => b i - f i p, ?_⟩
  ext y
  simp only [mem_preimage, mem_iInter, mem_ofPred_eq, map_add, LinearMap.comp_apply]
  constructor <;> intro h i <;> linarith [h i]

-- Part 2: Radial cones of polyhedral sets are closed

private lemma isClosed_radialCone_of_isPoly {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsPoly S) {p : E} (hp : p ∈ S) : IsClosed (radialCone S p) := by
  rcases hS with ⟨m, f, b, rfl⟩
  have hEq : radialCone (⋂ i, {x | f i x ≤ b i}) p =
      ⋂ i : {i : Fin m // f i p = b i}, {v | f i.1 v ≤ 0} := by
    ext v
    simp only [radialCone, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨s, hs, hmem⟩ ⟨i, hi⟩
      have hle : f i (p + s • v) ≤ b i := hmem i
      rw [map_add, map_smul, smul_eq_mul, hi] at hle
      nlinarith
    · intro hv
      rw [mem_iInter] at hp
      have hfp : ∀ i, f i p ≤ b i := fun i => hp i
      let I := Finset.univ.filter fun i : Fin m => f i p < b i ∧ 0 < f i v
      by_cases hI : I.Nonempty
      · let s := I.inf' hI fun i => (b i - f i p) / f i v
        have hs : 0 < s := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact div_pos (sub_pos.mpr hi.1) hi.2
        refine ⟨s, hs, fun i => ?_⟩
        rw [map_add, map_smul, smul_eq_mul]
        rcases eq_or_lt_of_le (hfp i) with heq | hlt
        · have hvi : f i v ≤ 0 := hv ⟨i, heq⟩
          nlinarith
        · by_cases hpos : 0 < f i v
          · have hiI : i ∈ I := by simp [I, hlt, hpos]
            have hsle : s ≤ (b i - f i p) / f i v := Finset.inf'_le _ hiI
            have := (le_div_iff₀ hpos).mp hsle
            linarith
          · push Not at hpos
            nlinarith
      · refine ⟨1, zero_lt_one, fun i => ?_⟩
        rw [one_smul, map_add]
        rcases eq_or_lt_of_le (hfp i) with heq | hlt
        · have hvi : f i v ≤ 0 := hv ⟨i, heq⟩
          linarith
        · have hnot : ¬ (0 < f i v) := fun hpos => hI ⟨i, by simp [I, hlt, hpos]⟩
          linarith
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_le (f i.1).continuous_of_finiteDimensional continuous_const

private lemma isCone_radialCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {p : E} (hp : p ∈ K) : IsCone (radialCone K p) := by
  refine ⟨⟨1, zero_lt_one, by simpa using hp⟩, ?_, ?_⟩
  · rintro v ⟨s₁, hs₁, hv₁⟩ w ⟨s₂, hs₂, hv₂⟩
    have hs : 0 < s₁ * s₂ / (s₁ + s₂) := div_pos (mul_pos hs₁ hs₂) (add_pos hs₁ hs₂)
    refine ⟨s₁ * s₂ / (s₁ + s₂), hs, ?_⟩
    have hcomb := hK hv₁ hv₂ (a := s₂ / (s₁ + s₂)) (b := s₁ / (s₁ + s₂))
      (div_nonneg hs₂.le (add_pos hs₁ hs₂).le)
      (div_nonneg hs₁.le (add_pos hs₁ hs₂).le)
      (by field_simp; ring)
    convert hcomb using 1
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]
    have h1 : (s₂ / (s₁ + s₂)) • p + (s₁ / (s₁ + s₂)) • p = p := by
      rw [← add_smul]
      have : s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂) = 1 := by field_simp; ring
      rw [this, one_smul]
    have h2 : s₂ / (s₁ + s₂) * s₁ = s₁ * s₂ / (s₁ + s₂) := by ring
    have h3 : s₁ / (s₁ + s₂) * s₂ = s₁ * s₂ / (s₁ + s₂) := by ring
    rw [h2, h3]
    calc p + ((s₁ * s₂ / (s₁ + s₂)) • v + (s₁ * s₂ / (s₁ + s₂)) • w)
        = ((s₂ / (s₁ + s₂)) • p + (s₁ / (s₁ + s₂)) • p) +
          ((s₁ * s₂ / (s₁ + s₂)) • v + (s₁ * s₂ / (s₁ + s₂)) • w) := by rw [h1]
      _ = (s₂ / (s₁ + s₂)) • p + (s₁ * s₂ / (s₁ + s₂)) • v +
          ((s₁ / (s₁ + s₂)) • p + (s₁ * s₂ / (s₁ + s₂)) • w) := by abel
  · intro c hc v ⟨s, hs, hv⟩
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · exact ⟨1, zero_lt_one, by simpa using hp⟩
    · refine ⟨s / c, div_pos hs hcpos, ?_⟩
      rwa [smul_smul, div_mul_cancel₀ _ (ne_of_gt hcpos)]

-- Part 3: 2D polyhedral sections imply closedness and closed radial cones

private lemma finrank_span_singleton_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a : E) :
    Module.finrank ℝ (Submodule.span ℝ ({a} : Set E)) ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton ha]

private lemma finrank_span_pair_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a b : E) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
  have hpair : Submodule.span ℝ ({a, b} : Set E) =
      Submodule.span ℝ ({a} : Set E) ⊔ Submodule.span ℝ ({b} : Set E) := by
    rw [← Submodule.span_union, Set.singleton_union]
  rw [hpair]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ ({a} : Set E)) (Submodule.span ℝ ({b} : Set E))
  have ha := finrank_span_singleton_le_one a
  have hb := finrank_span_singleton_le_one b
  omega

private lemma exists_finrank_two_sup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E}
    (hV : Module.finrank ℝ V ≤ 2) (hE : 2 ≤ Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, V ≤ W ∧ Module.finrank ℝ W = 2 := by
  have hex : ∀ r : ℕ, ∀ U : Submodule ℝ E, Module.finrank ℝ U + r = 2 →
      ∃ W : Submodule ℝ E, U ≤ W ∧ Module.finrank ℝ W = 2 := by
    intro r
    induction r with
    | zero =>
      intro U hU
      exact ⟨U, le_rfl, by omega⟩
    | succ r ih =>
      intro U hU
      have hne : U ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top] at hU
        omega
      obtain ⟨x, hx⟩ : ∃ x : E, x ∉ U := by
        by_contra h
        push Not at h
        exact hne (eq_top_iff.mpr fun x _ => h x)
      let U' := U ⊔ Submodule.span ℝ {x}
      have hrank : Module.finrank ℝ U' = Module.finrank ℝ U + 1 := by
        have hdisj : Disjoint U (Submodule.span ℝ {x}) := by
          rw [Submodule.disjoint_span_singleton]
          intro hmem
          exact absurd hmem hx
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {x})
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
        have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ U.zero_mem)
        rw [finrank_span_singleton hx0] at hsum
        exact hsum
      obtain ⟨W, hUW, hW⟩ := ih U' (by omega)
      exact ⟨W, le_trans le_sup_left hUW, hW⟩
  exact hex (2 - Module.finrank ℝ V) V (by omega)

private lemma isClosed_radialCone_of_2d_poly {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty)
    (h2d : ∀ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 → IsPoly (K ∩ (P : Set E)))
    (hE : 2 ≤ Module.finrank ℝ E)
    {p : E} (hp : p ∈ K) : IsClosed (radialCone K p) := by
  rcases hint with ⟨x₀, hx₀⟩
  have hrc_conv : Convex ℝ (radialCone K p) := isCone_convex (isCone_radialCone hK hp)
  have hsub : (fun y => y - p) '' K ⊆ radialCone K p := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨1, zero_lt_one, by simpa using hy⟩
  have hx₀_int : x₀ - p ∈ interior (radialCone K p) := by
    have hopen : IsOpen ((fun y => y - p) '' interior K) :=
      (Homeomorph.subRight p).isOpenMap _ isOpen_interior
    have hmem : x₀ - p ∈ (fun y => y - p) '' interior K := ⟨x₀, hx₀, rfl⟩
    have hsub' : (fun y => y - p) '' interior K ⊆ radialCone K p :=
      Subset.trans (image_mono interior_subset) hsub
    exact interior_maximal hsub' hopen hmem
  rw [← closure_subset_iff_isClosed]
  intro w hw
  obtain ⟨W, hVW, hW⟩ := exists_finrank_two_sup (finrank_span_pair_le_two (x₀ - p) w) hE
  let P : AffineSubspace ℝ E := AffineSubspace.mk' p W
  have hPdir : Module.finrank ℝ P.direction = 2 := by
    rw [AffineSubspace.direction_mk']
    exact hW
  have hKP_poly : IsPoly (K ∩ (P : Set E)) := h2d P hPdir
  have hpP : p ∈ K ∩ (P : Set E) := ⟨hp, AffineSubspace.self_mem_mk' p W⟩
  have hKP_closed : IsClosed (radialCone (K ∩ (P : Set E)) p) :=
    isClosed_radialCone_of_isPoly hKP_poly hpP
  have hw_lim : Tendsto (fun n : ℕ => w + ((n + 2 : ℝ)⁻¹) • ((x₀ - p) - w)) atTop (𝓝 w) := by
    have h0 : Tendsto (fun n : ℕ => ((n + 2 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := w)).add (h0.smul (tendsto_const_nhds (x := (x₀ - p) - w)))
    simpa using h1
  have hmem_seq : ∀ n : ℕ, w + ((n + 2 : ℝ)⁻¹) • ((x₀ - p) - w) ∈ radialCone (K ∩ (P : Set E)) p := by
    intro n
    have ht0 : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have ht1 : (n + 2 : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith
    have hmem_rc : w + ((n + 2 : ℝ)⁻¹) • ((x₀ - p) - w) ∈ radialCone K p :=
      interior_subset (hrc_conv.add_smul_sub_mem_interior' hw hx₀_int ⟨ht0, ht1⟩)
    rcases hmem_rc with ⟨s, hs, hps⟩
    refine ⟨s, hs, hps, ?_⟩
    have hx₀W : x₀ - p ∈ W := hVW (Submodule.subset_span (by simp))
    have hwW : w ∈ W := hVW (Submodule.subset_span (by simp))
    have hvW : w + ((n + 2 : ℝ)⁻¹) • ((x₀ - p) - w) ∈ W :=
      W.add_mem hwW (W.smul_mem _ (W.sub_mem hx₀W hwW))
    have hsvW : s • (w + ((n + 2 : ℝ)⁻¹) • ((x₀ - p) - w)) ∈ W := W.smul_mem s hvW
    have := AffineSubspace.vadd_mem_of_mem_direction (p := p) (s := P)
      (by rw [AffineSubspace.direction_mk']; exact hsvW) (AffineSubspace.self_mem_mk' p W)
    simpa [vadd_eq_add, add_comm] using this
  have hw_in : w ∈ radialCone (K ∩ (P : Set E)) p :=
    hKP_closed.mem_of_tendsto hw_lim (Eventually.of_forall hmem_seq)
  rcases hw_in with ⟨s, hs, hps, _⟩
  exact ⟨s, hs, hps⟩

private lemma isClosed_of_2d_poly_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hint : (interior C).Nonempty)
    (h2d : ∀ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 → IsPoly (C ∩ (P : Set E)))
    (hE : 2 ≤ Module.finrank ℝ E) : IsClosed C := by
  rcases hint with ⟨x₀, hx₀⟩
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨W, hVW, hW⟩ := exists_finrank_two_sup (finrank_span_pair_le_two (y - x₀) 0) hE
  let P : AffineSubspace ℝ E := AffineSubspace.mk' x₀ W
  have hCP_closed : IsClosed (C ∩ (P : Set E)) :=
    isPoly_isClosed (h2d P (by rw [AffineSubspace.direction_mk']; exact hW))
  have hlim : Tendsto (fun n : ℕ => y + ((n + 2 : ℝ)⁻¹) • (x₀ - y)) atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => ((n + 2 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := y)).add (h0.smul (tendsto_const_nhds (x := x₀ - y)))
    simpa using h1
  have hmem : ∀ n : ℕ, y + ((n + 2 : ℝ)⁻¹) • (x₀ - y) ∈ C ∩ (P : Set E) := by
    intro n
    have ht0 : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have ht1 : (n + 2 : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith
    refine ⟨interior_subset (hC.add_smul_sub_mem_interior' hy hx₀ ⟨ht0, ht1⟩), ?_⟩
    have hyx : y - x₀ ∈ W := hVW (Submodule.subset_span (by simp))
    have hvec : (1 - (n + 2 : ℝ)⁻¹) • (y - x₀) ∈ W := W.smul_mem _ hyx
    have hmemP : (1 - (n + 2 : ℝ)⁻¹) • (y - x₀) + x₀ ∈ (P : Set E) := by
      have := AffineSubspace.vadd_mem_of_mem_direction (p := x₀) (s := P)
        (by rw [AffineSubspace.direction_mk']; exact hvec) (AffineSubspace.self_mem_mk' x₀ W)
      simpa [vadd_eq_add] using this
    have heq : y + ((n + 2 : ℝ)⁻¹) • (x₀ - y) = (1 - (n + 2 : ℝ)⁻¹) • (y - x₀) + x₀ := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [heq]
    exact hmemP
  exact (hCP_closed.mem_of_tendsto hlim (Eventually.of_forall hmem)).1

-- Part 4: The Radial Cone Theorem (closed radial cones imply finitely many extreme points)

/-- Upper-triangular back-substitution with asymptotic ratios. -/
private lemma upper_triangular_solve {j : ℕ} (M : Fin j → Fin j → ℝ)
    (hU : ∀ m i : Fin j, i < m → M m i = 0)
    (hD : ∀ i : Fin j, 0 < M i i)
    (a b : ℕ → Fin j → ℝ)
    (ha_pos : ∀ k i, 0 < a k i)
    (ha_ratio : ∀ i₁ i₂ : Fin j, i₁ < i₂ → Tendsto (fun k => a k i₂ / a k i₁) atTop (𝓝 0))
    (hb_ratio : ∀ i : Fin j, Tendsto (fun k => b k i / a k i) atTop (𝓝 0)) :
    ∃ c : ℕ → Fin j → ℝ,
      (∀ (k : ℕ) (m : Fin j), ∑ i : Fin j, M m i * c k i = a k m - b k m) ∧
      (∀ i : Fin j, Tendsto (fun k => c k i / a k i) atTop (𝓝 ((M i i)⁻¹))) := by
  induction j with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ m => Fin.elim0 m, fun i => Fin.elim0 i⟩
  | succ j ih =>
    let M' : Fin j → Fin j → ℝ := fun m i => M m.succ i.succ
    have hU' : ∀ m i : Fin j, i < m → M' m i = 0 := fun m i h => hU m.succ i.succ (Fin.succ_lt_succ_iff.mpr h)
    have hD' : ∀ i : Fin j, 0 < M' i i := fun i => hD i.succ
    obtain ⟨c', hc'_eq, hc'_lim⟩ := ih M' hU' hD'
      (fun k i => a k i.succ) (fun k i => b k i.succ)
      (fun k i => ha_pos k i.succ)
      (fun i₁ i₂ h => ha_ratio i₁.succ i₂.succ (Fin.succ_lt_succ_iff.mpr h))
      (fun i => hb_ratio i.succ)
    let c0 : ℕ → ℝ := fun k =>
      (M 0 0)⁻¹ * (a k 0 - b k 0 - ∑ i : Fin j, M 0 i.succ * c' k i)
    let c : ℕ → Fin (j + 1) → ℝ := fun k => Fin.cons (c0 k) (c' k)
    refine ⟨c, ?_, ?_⟩
    · intro k m
      refine Fin.cases ?_ (fun m' => ?_) m
      · rw [Fin.sum_univ_succ]
        simp only [c, Fin.cons_zero, Fin.cons_succ, c0]
        have hM0 : M 0 0 ≠ 0 := ne_of_gt (hD 0)
        field_simp [hM0]
        ring
      · rw [Fin.sum_univ_succ]
        simp only [c, Fin.cons_zero, Fin.cons_succ]
        rw [hU m'.succ 0 (Fin.succ_pos m'), zero_mul, zero_add]
        exact hc'_eq k m'
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · have hsum : Tendsto (fun k => (∑ m : Fin j, M 0 m.succ * c' k m) / a k 0) atTop (𝓝 0) := by
          have hrew : (fun k => (∑ m : Fin j, M 0 m.succ * c' k m) / a k 0) =
              fun k => ∑ m : Fin j, M 0 m.succ * ((c' k m / a k m.succ) * (a k m.succ / a k 0)) := by
            ext k
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hne : a k m.succ ≠ 0 := ne_of_gt (ha_pos k m.succ)
            field_simp [hne]
          rw [hrew]
          have hzero : (0 : ℝ) = ∑ _m : Fin j, (0 : ℝ) := by simp
          rw [hzero]
          refine tendsto_finsetSum Finset.univ fun m _ => ?_
          have h1 := (hc'_lim m).mul (ha_ratio 0 m.succ (Fin.succ_pos m))
          have h2 := h1.const_mul (M 0 m.succ)
          simpa using h2
        have hrew0 : (fun k => c k 0 / a k 0) =
            fun k => (M 0 0)⁻¹ * (1 - b k 0 / a k 0 - (∑ m : Fin j, M 0 m.succ * c' k m) / a k 0) := by
          ext k
          simp only [c, Fin.cons_zero, c0]
          have hne : a k 0 ≠ 0 := ne_of_gt (ha_pos k 0)
          field_simp [hne]
        rw [hrew0]
        have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb_ratio 0)).sub hsum
        simpa using hlim.const_mul (M 0 0)⁻¹
      · simpa [c] using hc'_lim i'

/-- Upper-triangular algebraic solver for a single vector `w : Fin j → ℝ`. -/
private lemma upper_triangular_exists_sol {j : ℕ} (M : Fin j → Fin j → ℝ)
    (hU : ∀ m i : Fin j, i < m → M m i = 0)
    (hD : ∀ i : Fin j, 0 < M i i)
    (w : Fin j → ℝ) :
    ∃ c : Fin j → ℝ, ∀ m : Fin j, ∑ i : Fin j, M m i * c i = w m := by
  induction j with
  | zero => exact ⟨fun i => Fin.elim0 i, fun m => Fin.elim0 m⟩
  | succ j ih =>
    obtain ⟨c', hc'⟩ := ih (fun m i => M m.succ i.succ)
      (fun m i h => hU m.succ i.succ (Fin.succ_lt_succ_iff.mpr h))
      (fun i => hD i.succ) (fun m => w m.succ)
    let c0 := (M 0 0)⁻¹ * (w 0 - ∑ i : Fin j, M 0 i.succ * c' i)
    refine ⟨Fin.cons c0 c', fun m => ?_⟩
    refine Fin.cases ?_ (fun m' => ?_) m
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, c0]
      have hM0 : M 0 0 ≠ 0 := ne_of_gt (hD 0)
      field_simp [hM0]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hU m'.succ 0 (Fin.succ_pos m'), zero_mul, zero_add]
      exact hc' m'

/-- No extreme point of a set in a space of dimension ≥ 1 can lie in its interior. -/
private lemma not_mem_interior_of_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 1 ≤ Module.finrank ℝ E)
    {K : Set E} {x : E} (hx : x ∈ K.extremePoints ℝ) : x ∉ interior K := by
  intro hint
  have hne : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨ε, hε, hball⟩
  let w := (ε / (2 * ‖v‖)) • v
  have hw_norm : ‖w‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    field_simp [hv0]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    linarith
  have hx1 : x + w ∈ K := hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hw_norm]; linarith)
  have hx2 : x - w ∈ K := hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hw_norm]; linarith)
  have hseg : x ∈ openSegment ℝ (x + w) (x - w) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add, smul_sub]
    module
  have heq : x + w = x := hx.2 hx1 hx2 hseg
  have : w = 0 := by simpa using congrArg (fun z => z - x) heq
  exact hw_ne this

/-- Strict convex combination with one point in `interior K` lands in `interior K`. -/
private lemma convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {ι : Type*} [Fintype ι]
    (q : ι → E) (hq : ∀ i, q i ∈ K) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    {z : E} (hz : z ∈ interior K) {t : ℝ} (ht : 0 < t)
    (hsum : ∑ i, c i + t = 1) :
    ∑ i, c i • q i + t • z ∈ interior K := by
  by_cases h1 : t = 1
  · have hcsum : ∑ i, c i = 0 := by linarith
    have hc0 : ∀ i, c i = 0 := fun i =>
      le_antisymm (by
        have := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
        linarith) (hc i)
    simp [hc0, h1, hz]
  · have ht1 : t < 1 := lt_of_le_of_ne (by
      have : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
      linarith) h1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    let x := (1 - t)⁻¹ • ∑ i, c i • q i
    have hxK : x ∈ K := by
      have hsum' : ∑ i, (1 - t)⁻¹ * c i = 1 := by
        rw [← Finset.mul_sum]
        have : ∑ i, c i = 1 - t := by linarith
        rw [this, inv_mul_cancel₀ (ne_of_gt h1t)]
      have hmem := hK.sum_mem (t := Finset.univ) (w := fun i => (1 - t)⁻¹ * c i) (z := q)
        (fun i _ => mul_nonneg (inv_nonneg.mpr h1t.le) (hc i)) hsum' (fun i _ => hq i)
      convert hmem using 1
      simp only [x]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have hmem := hK.add_smul_sub_mem_interior hxK hz ⟨ht, le_of_lt ht1⟩
    convert hmem using 1
    have hne : 1 - t ≠ 0 := ne_of_gt h1t
    calc ∑ i, c i • q i + t • z
        = (1 - t) • x + t • z := by
          simp only [x, smul_smul, mul_inv_cancel₀ hne, one_smul]
      _ = x + t • (z - x) := by
          rw [sub_smul, one_smul, smul_sub]
          abel

/-- Step data for the inner induction in the Radial Cone Theorem. -/
private structure StepData {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (p : E) (j : ℕ) where
  u : Fin j → E
  hu : Orthonormal ℝ u
  q : Fin (j + 1) → E
  hq0 : q 0 = p
  hqK : ∀ i, q i ∈ K
  r : E
  hr_eq : r = ((j + 1 : ℝ)⁻¹) • ∑ i : Fin (j + 1), q i
  hr_not_int : r ∉ interior K
  δ : Fin j → ℝ
  hδ : ∀ i, 0 < δ i
  hq_span : ∀ i : Fin j, q i.succ - p ∈ Submodule.span ℝ (Set.range u)
  hq_ut : ∀ (m i : Fin j), i < m → ⟪q i.succ - p, u m⟫ = 0
  hq_diag : ∀ i : Fin j, ⟪q i.succ - p, u i⟫ = δ i
  y : ℕ → E
  hy_inj : Function.Injective y
  hy_ext : ∀ k, y k ∈ K.extremePoints ℝ
  hy_ne : ∀ k, y k ≠ p
  hy_lim : Tendsto y atTop (𝓝 p)
  hα_pos : ∀ k (i : Fin j), 0 < ⟪y k - p, u i⟫
  hα_ratio : ∀ (i₁ i₂ : Fin j), i₁ < i₂ →
    Tendsto (fun k => ⟪y k - p, u i₂⟫ / ⟪y k - p, u i₁⟫) atTop (𝓝 0)
  hv_ratio : ∀ (hj : 0 < j),
    Tendsto (fun k => ‖(y k - p) - ∑ i : Fin j, ⟪y k - p, u i⟫ • u i‖ /
      ⟪y k - p, u ⟨j - 1, by omega⟩⟫) atTop (𝓝 0)

/-- Expansion of any vector in `span (range u)` along an orthonormal family `u`. -/
private lemma orthonormal_sum_repr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} {u : Fin j → E} (hu : Orthonormal ℝ u) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) :
    x = ∑ i : Fin j, ⟪x, u i⟫ • u i := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  rcases hx with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [sum_inner]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1 i, one_pow, mul_one]
  · intro m _ hm
    rw [real_inner_smul_left, hu.2 hm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Helper: `sd.r - p` lies in `span (range sd.u)`. -/
private lemma stepData_r_sub_p_mem_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {p : E} {j : ℕ} (sd : StepData K p j) :
    sd.r - p ∈ Submodule.span ℝ (Set.range sd.u) := by
  have hrsub : sd.r - p = ((j + 1 : ℝ)⁻¹) • ∑ i : Fin j, (sd.q i.succ - p) := by
    rw [sd.hr_eq, Fin.sum_univ_succ, sd.hq0, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib]
    have hj0 : (j + 1 : ℝ) ≠ 0 := by positivity
    have h1 : (j + 1 : ℝ)⁻¹ • p - p = (-((j : ℝ) * (j + 1 : ℝ)⁻¹)) • p := by
      have : (j + 1 : ℝ)⁻¹ • p - p = ((j + 1 : ℝ)⁻¹ - 1) • p := by rw [sub_smul, one_smul]
      rw [this]
      congr 1
      field_simp [hj0]
      ring
    have h2 : ∑ _i : Fin j, ((j + 1 : ℝ)⁻¹ • p) = ((j : ℝ) * (j + 1 : ℝ)⁻¹) • p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [h2]
    calc (j + 1 : ℝ)⁻¹ • p + ∑ i : Fin j, (j + 1 : ℝ)⁻¹ • sd.q i.succ - p
        = ((j + 1 : ℝ)⁻¹ • p - p) + ∑ i : Fin j, (j + 1 : ℝ)⁻¹ • sd.q i.succ := by abel
      _ = (-((j : ℝ) * (j + 1 : ℝ)⁻¹)) • p + ∑ i : Fin j, (j + 1 : ℝ)⁻¹ • sd.q i.succ := by rw [h1]
      _ = ∑ i : Fin j, (j + 1 : ℝ)⁻¹ • sd.q i.succ - ((j : ℝ) * (j + 1 : ℝ)⁻¹) • p := by
          rw [neg_smul]; abel
  rw [hrsub]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => sd.hq_span i)

/-- Helper: `sd.r ∈ K` when `K` is convex. -/
private lemma stepData_r_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {p : E} {j : ℕ} (sd : StepData K p j) :
    sd.r ∈ K := by
  rw [sd.hr_eq]
  have hsum : ∑ _i : Fin (j + 1), ((j + 1 : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have : (j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [this]
  have := hK.sum_mem (t := Finset.univ) (w := fun _ => (j + 1 : ℝ)⁻¹)
    (z := sd.q) (fun _ _ => by positivity) hsum (fun i _ => sd.hqK i)
  simpa [Finset.smul_sum] using this

/-- Any vector in `span (range u)` lies in `radialCone K sd.r`. -/
private lemma span_subset_radialCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {p : E} {j : ℕ} (sd : StepData K p j)
    {z : E} (hz : z ∈ Submodule.span ℝ (Set.range sd.u)) :
    z ∈ radialCone K sd.r := by
  let M : Fin j → Fin j → ℝ := fun m i => ⟪sd.q i.succ - p, sd.u m⟫
  have hU : ∀ m i : Fin j, i < m → M m i = 0 := sd.hq_ut
  have hD : ∀ i : Fin j, 0 < M i i := fun i => by simpa [M, sd.hq_diag i] using sd.hδ i
  obtain ⟨c, hc⟩ := upper_triangular_exists_sol M hU hD (fun m => ⟪z, sd.u m⟫)
  have hz_eq : z = ∑ i : Fin j, c i • (sd.q i.succ - p) := by
    have h1 := orthonormal_sum_repr sd.hu hz
    have h2 : ∑ i : Fin j, c i • (sd.q i.succ - p) =
        ∑ m : Fin j, (∑ i : Fin j, M m i * c i) • sd.u m := by
      calc ∑ i : Fin j, c i • (sd.q i.succ - p)
          = ∑ i : Fin j, c i • (∑ m : Fin j, M m i • sd.u m) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← orthonormal_sum_repr sd.hu (sd.hq_span i)]
        _ = ∑ i : Fin j, ∑ m : Fin j, (c i * M m i) • sd.u m := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [smul_smul]
        _ = ∑ m : Fin j, ∑ i : Fin j, (M m i * c i) • sd.u m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring_nf
        _ = ∑ m : Fin j, (∑ i : Fin j, M m i * c i) • sd.u m := by
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_smul]
    rw [h2]
    convert h1 using 1
    refine Finset.sum_congr rfl fun m _ => by rw [hc m]
  let B : ℝ := 1 + ∑ i : Fin j, |c i|
  have hB : 0 < B := by
    have : 0 ≤ ∑ i : Fin j, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  let s : ℝ := ((j + 1 : ℝ) * B)⁻¹
  have hs : 0 < s := inv_pos.mpr (mul_pos (by positivity) hB)
  refine ⟨s, hs, ?_⟩
  let w : Fin (j + 1) → ℝ := Fin.cons ((j + 1 : ℝ)⁻¹ - s * ∑ i : Fin j, c i)
    (fun i => (j + 1 : ℝ)⁻¹ + s * c i)
  have hw_nonneg : ∀ i : Fin (j + 1), 0 ≤ w i := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [w, Fin.cons_zero]
      have h1 : |∑ i : Fin j, c i| ≤ B := by
        calc |∑ i : Fin j, c i| ≤ ∑ i : Fin j, |c i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ B := by linarith
      have h2 : s * ∑ i : Fin j, c i ≤ (j + 1 : ℝ)⁻¹ := by
        calc s * ∑ i : Fin j, c i ≤ s * |∑ i : Fin j, c i| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
          _ ≤ s * B := mul_le_mul_of_nonneg_left h1 hs.le
          _ = (j + 1 : ℝ)⁻¹ := by simp only [s]; field_simp [ne_of_gt hB]
      linarith
    · simp only [w, Fin.cons_succ]
      have h1 : |c i'| ≤ B := by
        have hle : |c i'| ≤ ∑ i : Fin j, |c i| :=
          Finset.single_le_sum (fun m _ => abs_nonneg (c m)) (Finset.mem_univ i')
        linarith
      have h2 : s * |c i'| ≤ (j + 1 : ℝ)⁻¹ := by
        calc s * |c i'| ≤ s * B := mul_le_mul_of_nonneg_left h1 hs.le
          _ = (j + 1 : ℝ)⁻¹ := by simp only [s]; field_simp [ne_of_gt hB]
      have h3 : -|c i'| ≤ c i' := neg_abs_le _
      nlinarith
  have hw_sum : ∑ i : Fin (j + 1), w i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hj]
    ring
  have hmem := hK.sum_mem (t := Finset.univ) (w := w) (z := sd.q) (fun i _ => hw_nonneg i) hw_sum
    (fun i _ => sd.hqK i)
  convert hmem using 1
  rw [sd.hr_eq, hz_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [w, Fin.cons_zero, Fin.cons_succ, sd.hq0]
  calc ((j + 1 : ℝ)⁻¹ • p + ∑ i : Fin j, (j + 1 : ℝ)⁻¹ • sd.q i.succ) +
        ∑ i : Fin j, s • c i • (sd.q i.succ - p)
      = ((j + 1 : ℝ)⁻¹ • p - ∑ i : Fin j, (s * c i) • p) +
        ∑ i : Fin j, ((j + 1 : ℝ)⁻¹ • sd.q i.succ + (s * c i) • sd.q i.succ) := by
          simp only [smul_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          abel
    _ = ((j + 1 : ℝ)⁻¹ - s * ∑ i : Fin j, c i) • p +
        ∑ i : Fin j, ((j + 1 : ℝ)⁻¹ + s * c i) • sd.q i.succ := by
          rw [← Finset.sum_smul, ← Finset.mul_sum, ← sub_smul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm

/-- Helper: convex combination of shifted points in a submodule. -/
private lemma add_smul_sub_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Submodule ℝ E} {K : Set E} (hK : Convex ℝ K) (x₀ : E) :
    Convex ℝ ({z : S | x₀ + (z : E) ∈ K}) := by
  intro a ha b hb s t hs ht hst
  show x₀ + (s • a + t • b : S).1 ∈ K
  have hcomb := hK ha hb hs ht hst
  convert hcomb using 1
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
  have hx0 : x₀ = (s + t) • x₀ := by rw [hst, one_smul]
  conv_lhs => rw [hx0]
  rw [add_smul, smul_add, smul_add]
  abel

/-- Helper: shifted preimage of a compact set in a submodule is compact. -/
private lemma isCompact_shift_preimage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Submodule ℝ E} {K : Set E} (hKcomp : IsCompact K) (x₀ : E) :
    IsCompact ({z : S | x₀ + (z : E) ∈ K}) := by
  have hclosed : IsClosed ({z : S | x₀ + (z : E) ∈ K}) :=
    hKcomp.isClosed.preimage (continuous_const.add continuous_subtype_val)
  have hbdd : Bornology.IsBounded ({z : S | x₀ + (z : E) ∈ K}) := by
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall x₀
    rw [Metric.isBounded_iff_subset_closedBall (0 : S)]
    refine ⟨R, fun z hz => ?_⟩
    have hzK : x₀ + (z : E) ∈ Metric.closedBall x₀ R := hR hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzK
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The Radial Cone Theorem: a compact convex set in a finite-dimensional inner product space
whose radial cone at every point is closed has only finitely many extreme points. -/
private lemma finite_extremePoints_of_isClosed_radialCone :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ (K : Set E), IsCompact K → Convex ℝ K →
        (∀ p ∈ K, IsClosed (radialCone K p)) →
        (K.extremePoints ℝ).Finite := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro E _ _ _ hdim K hKcomp hKconv hKrad
    by_cases hd0 : d = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp (hdim.trans hd0)
      exact Set.toFinite _
    by_cases hKne : K.Nonempty
    · by_cases hint : (interior K).Nonempty
      · by_contra hinf
        rw [Set.not_finite] at hinf
        let emb := hinf.natEmbedding
        have hseq_mem : ∀ n, (emb n : E) ∈ K := fun n => extremePoints_subset (emb n).2
        obtain ⟨p, hpK, φ, hφ_mono, hφ_lim⟩ := hKcomp.tendsto_subseq hseq_mem
        have hφ_inj : Function.Injective (fun n => (emb (φ n) : E)) :=
          (Subtype.val_injective.comp emb.injective).comp hφ_mono.injective
        have hshift : ∃ N : ℕ, ∀ k, (emb (φ (k + N)) : E) ≠ p := by
          by_cases hex : ∃ n, (emb (φ n) : E) = p
          · rcases hex with ⟨n, hn⟩
            refine ⟨n + 1, fun k hk => ?_⟩
            have := hφ_inj (hk.trans hn.symm)
            omega
          · push Not at hex
            exact ⟨0, fun k => by simpa using hex k⟩
        rcases hshift with ⟨N, hN⟩
        let y₀ : ℕ → E := fun k => (emb (φ (k + N)) : E)
        have hy₀_inj : Function.Injective y₀ := fun a b h => by
          have := hφ_inj h; omega
        have hy₀_ext : ∀ k, y₀ k ∈ K.extremePoints ℝ := fun k => (emb (φ (k + N))).2
        have hy₀_lim : Tendsto y₀ atTop (𝓝 p) :=
          hφ_lim.comp (tendsto_add_atTop_nat N)
        have hp_not_int : p ∉ interior K := by
          intro hpint
          have hmem := hy₀_lim.eventually (isOpen_interior.mem_nhds hpint)
          rcases hmem.exists with ⟨k, hk⟩
          exact not_mem_interior_of_mem_extremePoints (by omega) (hy₀_ext k) hk
        have hstep0 : Nonempty (StepData K p 0) := ⟨{
          u := fun i => Fin.elim0 i
          hu := by constructor <;> intro i <;> exact Fin.elim0 i
          q := fun _ => p
          hq0 := rfl
          hqK := fun _ => hpK
          r := p
          hr_eq := by simp
          hr_not_int := hp_not_int
          δ := fun i => Fin.elim0 i
          hδ := fun i => Fin.elim0 i
          hq_span := fun i => Fin.elim0 i
          hq_ut := fun _ i => Fin.elim0 i
          hq_diag := fun i => Fin.elim0 i
          y := y₀
          hy_inj := hy₀_inj
          hy_ext := hy₀_ext
          hy_ne := hN
          hy_lim := hy₀_lim
          hα_pos := fun _ i => Fin.elim0 i
          hα_ratio := fun i => Fin.elim0 i
          hv_ratio := fun h => absurd h (Nat.lt_irrefl 0)
        }⟩
        have hstep : ∀ j, j ≤ d → Nonempty (StepData K p j) := by
          intro j
          induction j with
          | zero => intro _; exact hstep0
          | succ j ihj =>
            intro hjle
            obtain ⟨sd⟩ := ihj (by omega)
            let V : Submodule ℝ E := Submodule.span ℝ (Set.range sd.u)
            let v : ℕ → E := fun k => (sd.y k - p) - ∑ i : Fin j, ⟪sd.y k - p, sd.u i⟫ • sd.u i
            have hv_orth : ∀ k (i : Fin j), ⟪v k, sd.u i⟫ = 0 := by
              intro k i
              simp only [v, inner_sub_left, sum_inner]
              rw [Finset.sum_eq_single i]
              · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sd.hu.1 i, one_pow, mul_one, sub_self]
              · intro m _ hm
                rw [real_inner_smul_left, sd.hu.2 hm, mul_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            have hv_ev_ne : ∀ᶠ k in atTop, v k ≠ 0 := by
              by_contra hnot
              rw [Filter.not_eventually] at hnot
              have hinfV : {k : ℕ | v k = 0}.Infinite := by
                rw [Set.infinite_iff_exists_gt]
                intro n
                rcases (Filter.frequently_atTop.mp hnot) (n + 1) with ⟨k, hk1, hk2⟩
                exact ⟨k, by simpa using hk2, by omega⟩
              let K' : Set V := {z : V | p + (z : E) ∈ K}
              have hVrank : Module.finrank ℝ V = j := by
                have := finrank_span_eq_card sd.hu.linearIndependent
                simpa [V] using this
              have hK'comp : IsCompact K' := isCompact_shift_preimage hKcomp p
              have hK'conv : Convex ℝ K' := add_smul_sub_convex hKconv p
              have hK'rad : ∀ z ∈ K', IsClosed (radialCone K' z) := by
                intro z hz
                have hpre : radialCone K' z = ((↑) : V → E) ⁻¹' radialCone K (p + (z : E)) := by
                  ext w
                  simp only [radialCone, mem_ofPred_eq, mem_preimage, K']
                  constructor <;> rintro ⟨s, hs, hmem⟩ <;> refine ⟨s, hs, ?_⟩
                  · simpa [add_assoc] using hmem
                  · simpa [add_assoc] using hmem
                rw [hpre]
                exact (hKrad (p + (z : E)) hz).preimage continuous_subtype_val
              have hfin' := ih j (by omega) hVrank K' hK'comp hK'conv hK'rad
              have hsub_ext : (fun k : {k // v k = 0} =>
                  (⟨sd.y k.1 - p, by
                    have heq : sd.y k.1 - p = ∑ i : Fin j, ⟪sd.y k.1 - p, sd.u i⟫ • sd.u i :=
                      sub_eq_zero.mp k.2
                    rw [heq]
                    exact Submodule.sum_mem V fun i _ =>
                      V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : V)) '' Set.univ ⊆
                  K'.extremePoints ℝ := by
                rintro _ ⟨⟨k, hk⟩, -, rfl⟩
                refine ⟨by simpa [K'] using extremePoints_subset (sd.hy_ext k), ?_⟩
                intro a ha b hb hseg
                have hsegE : sd.y k ∈ openSegment ℝ (p + (a : E)) (p + (b : E)) := by
                  rcases hseg with ⟨s, t, hs, ht, hst, heq⟩
                  refine ⟨s, t, hs, ht, hst, ?_⟩
                  have hval := congrArg Subtype.val heq
                  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hval
                  calc s • (p + (a : E)) + t • (p + (b : E))
                      = (s + t) • p + (s • (a : E) + t • (b : E)) := by
                        rw [smul_add, smul_add, add_smul]; abel
                    _ = p + (sd.y k - p) := by rw [hst, one_smul, hval]
                    _ = sd.y k := add_sub_cancel p _
                have heqE := (sd.hy_ext k).2 ha hb hsegE
                ext
                have := congrArg (fun x => x - p) heqE
                simpa using this
              have hinj_map : Function.Injective (fun k : {k // v k = 0} =>
                  (⟨sd.y k.1 - p, by
                    have heq : sd.y k.1 - p = ∑ i : Fin j, ⟪sd.y k.1 - p, sd.u i⟫ • sd.u i :=
                      sub_eq_zero.mp k.2
                    rw [heq]
                    exact Submodule.sum_mem V fun i _ =>
                      V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : V)) := by
                intro ⟨k₁, _⟩ ⟨k₂, _⟩ h
                have hval := congrArg Subtype.val h
                simp only at hval
                have heq : sd.y k₁ = sd.y k₂ := by
                  have := congrArg (fun x => x + p) hval
                  simpa using this
                exact Subtype.ext (sd.hy_inj heq)
              have hfin_dom : Set.Finite (Set.univ : Set {k // v k = 0}) :=
                (hfin'.subset hsub_ext).of_finite_image hinj_map.injOn
              exact hinfV (Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_dom))
            rcases Filter.eventually_atTop.mp hv_ev_ne with ⟨N₁, hN₁⟩
            let w : ℕ → E := fun k => (‖v (k + N₁)‖)⁻¹ • v (k + N₁)
            have hw_norm : ∀ k, ‖w k‖ = 1 := fun k => by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hN₁ (k + N₁) (Nat.le_add_left N₁ k)))]
            have hw_sphere : ∀ k, w k ∈ Metric.sphere (0 : E) 1 := fun k => by
              simpa [Metric.mem_sphere] using hw_norm k
            obtain ⟨u_new, hu_sphere, ψ, hψ_mono, hψ_lim⟩ :=
              (isCompact_sphere (0 : E) 1).tendsto_subseq hw_sphere
            have hu_norm : ‖u_new‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere
            have hu_orth : ∀ i : Fin j, ⟪u_new, sd.u i⟫ = 0 := by
              intro i
              have hlim : Tendsto (fun k => ⟪w (ψ k), sd.u i⟫) atTop (𝓝 ⟪u_new, sd.u i⟫) :=
                (continuous_id.inner continuous_const).continuousAt.tendsto.comp hψ_lim
              have hzero : ∀ k, ⟪w (ψ k), sd.u i⟫ = 0 := fun k => by
                simp only [w, real_inner_smul_left, hv_orth, mul_zero]
              simp_rw [hzero] at hlim
              exact tendsto_nhds_unique hlim tendsto_const_nhds
            have hrK : sd.r ∈ K := stepData_r_mem hKconv sd
            have hrV : sd.r - p ∈ V := stepData_r_sub_p_mem_span sd
            have hu_rc : u_new ∈ radialCone K sd.r := by
              have hrc_cone := isCone_radialCone hKconv hrK
              have hmem_w : ∀ k, w (ψ k) ∈ radialCone K sd.r := by
                intro k
                let m := ψ k + N₁
                have hm_pos : 0 < ‖v m‖ := norm_pos_iff.mpr (hN₁ m (Nat.le_add_left N₁ _))
                have hym : sd.y m - sd.r ∈ radialCone K sd.r :=
                  ⟨1, zero_lt_one, by simpa using extremePoints_subset (sd.hy_ext m)⟩
                have hdiffV : (sd.r - p) - ∑ i : Fin j, ⟪sd.y m - p, sd.u i⟫ • sd.u i ∈ V :=
                  V.sub_mem hrV (Submodule.sum_mem V fun i _ =>
                    V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
                have hdiff_rc := span_subset_radialCone hKconv sd hdiffV
                have hvm_eq : v m = (sd.y m - sd.r) + ((sd.r - p) - ∑ i : Fin j, ⟪sd.y m - p, sd.u i⟫ • sd.u i) := by
                  simp only [v]; abel
                have hvm_rc : v m ∈ radialCone K sd.r := hvm_eq ▸ hrc_cone.2.1 _ hym _ hdiff_rc
                exact hrc_cone.2.2 (‖v m‖⁻¹) (inv_nonneg.mpr hm_pos.le) _ hvm_rc
              exact (hKrad sd.r hrK).mem_of_tendsto hψ_lim (Eventually.of_forall hmem_w)
            rcases hu_rc with ⟨δ_new, hδ_new, hq_newK⟩
            let q_new : E := sd.r + δ_new • u_new
            let r_new : E := ((j + 2 : ℝ)⁻¹) • (∑ i : Fin (j + 1), sd.q i + q_new)
            have hr_new_eq : r_new = sd.r + (δ_new / (j + 2 : ℝ)) • u_new := by
              have hsumq : ∑ i : Fin (j + 1), sd.q i = (j + 1 : ℝ) • sd.r := by
                rw [sd.hr_eq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
              simp only [r_new, q_new, hsumq]
              have h1 : (j + 1 : ℝ) • sd.r + (sd.r + δ_new • u_new) =
                  (j + 2 : ℝ) • sd.r + δ_new • u_new := by
                module
              rw [h1, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
                inv_mul_eq_div]
            have hr_new_not_int : r_new ∉ interior K := by
              intro hrint
              let M : Fin j → Fin j → ℝ := fun m i => ⟪sd.q i.succ - p, sd.u m⟫
              let idx : ℕ → ℕ := fun k => ψ k + N₁
              have hidx_top : Tendsto idx atTop atTop :=
                (tendsto_add_atTop_nat N₁).comp hψ_mono.tendsto_atTop
              let tseq : ℕ → ℝ := fun k => ((j + 2 : ℝ) / δ_new) * ‖v (idx k)‖
              have ht_pos : ∀ k, 0 < tseq k := fun k =>
                mul_pos (div_pos (by positivity) hδ_new)
                  (norm_pos_iff.mpr (hN₁ (idx k) (Nat.le_add_left N₁ _)))
              have hlim_y : Tendsto (fun k => sd.y (idx k) - p) atTop (𝓝 0) := by
                have := (sd.hy_lim.comp hidx_top).sub (tendsto_const_nhds (x := p))
                simpa using this
              have ha_lim0 : ∀ i : Fin j, Tendsto (fun k => ⟪sd.y (idx k) - p, sd.u i⟫) atTop (𝓝 0) := by
                intro i
                have h1 : Tendsto ((fun z : E => ⟪z, sd.u i⟫) ∘ fun k => sd.y (idx k) - p) atTop (𝓝 ⟪(0 : E), sd.u i⟫) :=
                  (continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim_y
                simpa [Function.comp_def] using h1
              have hv_lim0 : Tendsto (fun k => ‖v (idx k)‖) atTop (𝓝 0) := by
                have hsum0 : Tendsto (fun k => ∑ i : Fin j, ⟪sd.y (idx k) - p, sd.u i⟫ • sd.u i) atTop (𝓝 0) := by
                  have hz0 : (0 : E) = ∑ _i : Fin j, (0 : E) := by simp
                  rw [hz0]
                  refine tendsto_finsetSum Finset.univ fun i _ => ?_
                  have := (ha_lim0 i).smul (tendsto_const_nhds (x := sd.u i))
                  simpa using this
                have hv_cont : Tendsto (fun k => v (idx k)) atTop (𝓝 0) := by
                  simpa [v] using hlim_y.sub hsum0
                simpa using hv_cont.norm
              have ht_lim0 : Tendsto tseq atTop (𝓝 0) := by
                simpa [tseq] using hv_lim0.const_mul ((j + 2 : ℝ) / δ_new)
              have ha_pos : ∀ k (i : Fin j), 0 < ⟪sd.y (idx k) - p, sd.u i⟫ :=
                fun k i => sd.hα_pos (idx k) i
              have ha_ratio : ∀ i₁ i₂ : Fin j, i₁ < i₂ →
                  Tendsto (fun k => ⟪sd.y (idx k) - p, sd.u i₂⟫ / ⟪sd.y (idx k) - p, sd.u i₁⟫) atTop (𝓝 0) :=
                fun i₁ i₂ h => (sd.hα_ratio i₁ i₂ h).comp hidx_top
              have hb_ratio : ∀ i : Fin j,
                  Tendsto (fun k => (tseq k * ⟪sd.r - p, sd.u i⟫) / ⟪sd.y (idx k) - p, sd.u i⟫) atTop (𝓝 0) := by
                intro i
                have hi_lt := i.isLt
                have hjpos : 0 < j := by omega
                let last : Fin j := ⟨j - 1, by omega⟩
                have hlast : Tendsto (fun k => ‖v (idx k)‖ / ⟪sd.y (idx k) - p, sd.u last⟫) atTop (𝓝 0) :=
                  (sd.hv_ratio hjpos).comp hidx_top
                have hratio_i : Tendsto (fun k => ‖v (idx k)‖ / ⟪sd.y (idx k) - p, sd.u i⟫) atTop (𝓝 0) := by
                  rcases eq_or_lt_of_le (show i ≤ last from by change i.1 ≤ j - 1; omega) with heq | hlt
                  · rw [heq]; exact hlast
                  · have hmul := hlast.mul (ha_ratio i last hlt)
                    simpa using hmul.congr fun k => by
                      have hne : ⟪sd.y (idx k) - p, sd.u last⟫ ≠ 0 := ne_of_gt (ha_pos k last)
                      field_simp [hne]
                have hconst := hratio_i.const_mul (((j + 2 : ℝ) / δ_new) * ⟪sd.r - p, sd.u i⟫)
                simpa [tseq, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hconst
              obtain ⟨c, hc_eq, hc_lim⟩ := upper_triangular_solve M sd.hq_ut
                (fun i => by simpa [M, sd.hq_diag i] using sd.hδ i)
                (fun k i => ⟪sd.y (idx k) - p, sd.u i⟫)
                (fun k i => tseq k * ⟪sd.r - p, sd.u i⟫)
                ha_pos ha_ratio hb_ratio
              have hc_pos_ev : ∀ i : Fin j, ∀ᶠ k in atTop, 0 < c k i := by
                intro i
                have hinv : 0 < (M i i)⁻¹ := inv_pos.mpr (by simpa [M, sd.hq_diag i] using sd.hδ i)
                filter_upwards [(hc_lim i).eventually (Ioi_mem_nhds hinv)] with k hk
                have := mul_pos hk (ha_pos k i)
                rwa [div_mul_cancel₀ _ (ne_of_gt (ha_pos k i))] at this
              have hc_lim0 : ∀ i : Fin j, Tendsto (fun k => c k i) atTop (𝓝 0) := by
                intro i
                have hmul := (hc_lim i).mul (ha_lim0 i)
                simpa using hmul.congr fun k => by
                  rw [div_mul_cancel₀ _ (ne_of_gt (ha_pos k i))]
              have hsum_lim0 : Tendsto (fun k => ∑ i : Fin j, c k i + tseq k) atTop (𝓝 0) := by
                have h1 : Tendsto (fun k => ∑ i : Fin j, c k i) atTop (𝓝 0) := by
                  have hz : (0 : ℝ) = ∑ _i : Fin j, (0 : ℝ) := by simp
                  rw [hz]
                  exact tendsto_finsetSum Finset.univ fun i _ => hc_lim0 i
                simpa using h1.add ht_lim0
              let zseq : ℕ → E := fun k => sd.r + (δ_new / (j + 2 : ℝ)) • w (ψ k)
              have hz_lim : Tendsto zseq atTop (𝓝 r_new) := by
                rw [hr_new_eq]
                exact tendsto_const_nhds.add (hψ_lim.const_smul _)
              have hz_int_ev : ∀ᶠ k in atTop, zseq k ∈ interior K :=
                hz_lim.eventually (isOpen_interior.mem_nhds hrint)
              have hall_ev : ∀ᶠ k in atTop,
                  (∀ i : Fin j, 0 < c k i) ∧ ∑ i : Fin j, c k i + tseq k < 1 ∧ zseq k ∈ interior K := by
                have h1 : ∀ᶠ k in atTop, ∀ i : Fin j, 0 < c k i := eventually_all.mpr hc_pos_ev
                have h2 : ∀ᶠ k in atTop, ∑ i : Fin j, c k i + tseq k < 1 :=
                  hsum_lim0.eventually (Iio_mem_nhds zero_lt_one)
                exact h1.and (h2.and hz_int_ev)
              rcases hall_ev.exists with ⟨k, hck_pos, hsum_lt, hzk_int⟩
              let c0k : ℝ := 1 - (∑ i : Fin j, c k i + tseq k)
              let coeff : Fin (j + 1) → ℝ := Fin.cons c0k (c k)
              have hcoeff_nn : ∀ i : Fin (j + 1), 0 ≤ coeff i := fun i =>
                Fin.cases (by simp [coeff, c0k]; linarith) (fun i' => le_of_lt (hck_pos i')) i
              have hcoeff_sum : ∑ i : Fin (j + 1), coeff i + tseq k = 1 := by
                rw [Fin.sum_univ_succ]
                simp only [coeff, Fin.cons_zero, Fin.cons_succ, c0k]
                ring
              have hy_int := convex_combo_mem_interior hKconv sd.q sd.hqK coeff hcoeff_nn
                hzk_int (ht_pos k) hcoeff_sum
              have hy_eq : ∑ i : Fin (j + 1), coeff i • sd.q i + tseq k • zseq k = sd.y (idx k) := by
                have hcombV : ∑ i : Fin j, c k i • (sd.q i.succ - p) + tseq k • (sd.r - p) =
                    ∑ m : Fin j, ⟪sd.y (idx k) - p, sd.u m⟫ • sd.u m := by
                  have h1 : ∑ i : Fin j, c k i • (sd.q i.succ - p) =
                      ∑ m : Fin j, (∑ i : Fin j, M m i * c k i) • sd.u m := by
                    calc ∑ i : Fin j, c k i • (sd.q i.succ - p)
                        = ∑ i : Fin j, c k i • (∑ m : Fin j, M m i • sd.u m) :=
                          Finset.sum_congr rfl fun i _ => by rw [← orthonormal_sum_repr sd.hu (sd.hq_span i)]
                      _ = ∑ m : Fin j, (∑ i : Fin j, M m i * c k i) • sd.u m := by
                          simp_rw [Finset.smul_sum, smul_smul]
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun m _ => ?_
                          rw [Finset.sum_smul]
                          refine Finset.sum_congr rfl fun i _ => by ring_nf
                  have h2 : tseq k • (sd.r - p) = ∑ m : Fin j, (tseq k * ⟪sd.r - p, sd.u m⟫) • sd.u m := by
                    conv_lhs => rw [orthonormal_sum_repr sd.hu hrV]
                    rw [Finset.smul_sum]
                    refine Finset.sum_congr rfl fun m _ => by rw [smul_smul]
                  rw [h1, h2, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [← add_smul, hc_eq k m, sub_add_cancel]
                have htv : tseq k • ((δ_new / (j + 2 : ℝ)) • w (ψ k)) = v (idx k) := by
                  simp only [tseq, w, idx, smul_smul]
                  have hj2 : (j + 2 : ℝ) ≠ 0 := by positivity
                  have hdn : δ_new ≠ 0 := ne_of_gt hδ_new
                  have hvn : ‖v (ψ k + N₁)‖ ≠ 0 := norm_ne_zero_iff.mpr (hN₁ _ (Nat.le_add_left N₁ _))
                  have : (j + 2 : ℝ) / δ_new * ‖v (ψ k + N₁)‖ * (δ_new / (j + 2 : ℝ) * ‖v (ψ k + N₁)‖⁻¹) = 1 := by
                    field_simp [hj2, hdn, hvn]
                  rw [this, one_smul]
                have hmain : ∑ i : Fin (j + 1), coeff i • sd.q i + tseq k • zseq k - p =
                    sd.y (idx k) - p := by
                  rw [Fin.sum_univ_succ]
                  simp only [coeff, Fin.cons_zero, Fin.cons_succ, sd.hq0, c0k, zseq, smul_add, htv]
                  have hrew : (1 - (∑ i : Fin j, c k i + tseq k)) • p +
                      ∑ i : Fin j, c k i • sd.q i.succ + (tseq k • sd.r + v (idx k)) - p =
                      (∑ i : Fin j, c k i • (sd.q i.succ - p) + tseq k • (sd.r - p)) + v (idx k) := by
                    simp only [sub_smul, one_smul, add_smul, smul_sub, Finset.sum_sub_distrib,
                      Finset.sum_smul]
                    abel
                  rw [hrew, hcombV]
                  simp only [v]
                  abel
                exact sub_left_inj.mp hmain
              rw [hy_eq] at hy_int
              exact not_mem_interior_of_mem_extremePoints (by omega) (sd.hy_ext (idx k)) hy_int
            have hinner_lim : Tendsto (fun k => ⟪w (ψ k), u_new⟫) atTop (𝓝 1) := by
              have hcont : Continuous (fun z : E => ⟪z, u_new⟫) :=
                continuous_id.inner continuous_const
              have h1 := hcont.continuousAt.tendsto.comp hψ_lim
              simpa [Function.comp_def, real_inner_self_eq_norm_sq, hu_norm] using h1
            rcases Filter.eventually_atTop.mp (hinner_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) with ⟨N₂, hN₂⟩
            let idx' : ℕ → ℕ := fun k => ψ (k + N₂) + N₁
            have hidx'_top : Tendsto idx' atTop atTop :=
              (tendsto_add_atTop_nat N₁).comp (hψ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₂))
            have hidx'_inj : Function.Injective idx' := fun a b h => by
              have h1 : ψ (a + N₂) = ψ (b + N₂) := Nat.add_right_cancel h
              have h2 : a + N₂ = b + N₂ := hψ_mono.injective h1
              exact Nat.add_right_cancel h2
            let u' : Fin (j + 1) → E := Fin.snoc sd.u u_new
            have hu' : Orthonormal ℝ u' := by
              constructor
              · intro i
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp [u', hu_norm]
                · simp [u', sd.hu.1 i']
              · intro i₁ i₂
                refine Fin.lastCases ?_ (fun i₁' => ?_) i₁
                · refine Fin.lastCases ?_ (fun i₂' => ?_) i₂
                  · intro hne; exact absurd rfl hne
                  · intro _; simpa [u'] using hu_orth i₂'
                · refine Fin.lastCases ?_ (fun i₂' => ?_) i₂
                  · intro _; rw [real_inner_comm]; simpa [u'] using hu_orth i₁'
                  · intro hne
                    simp only [u', Fin.snoc_castSucc]
                    exact sd.hu.2 (fun h => hne (congrArg Fin.castSucc h))
            let q' : Fin (j + 2) → E := Fin.snoc sd.q q_new
            have hq'_cast : ∀ i' : Fin j, q' i'.castSucc.succ = sd.q i'.succ := fun i' => by
              have hidx : i'.castSucc.succ = i'.succ.castSucc := Fin.ext rfl
              simp only [q']
              rw [hidx]
              simp only [Fin.snoc_castSucc]
            have hq'_last : q' (Fin.last j).succ = q_new := by
              have hidx : (Fin.last j).succ = Fin.last (j + 1) := Fin.ext rfl
              simp only [q']
              rw [hidx]
              simp only [Fin.snoc_last]
            have hq'_span : ∀ i : Fin (j + 1), q' i.succ - p ∈ Submodule.span ℝ (Set.range u') := by
              have hVle : V ≤ Submodule.span ℝ (Set.range u') := by
                apply Submodule.span_mono
                rintro _ ⟨i, rfl⟩
                exact ⟨i.castSucc, by simp [u']⟩
              intro i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · rw [hq'_last]
                have hqn : q_new - p = (sd.r - p) + δ_new • u_new := by simp only [q_new]; abel
                rw [hqn]
                exact Submodule.add_mem _ (hVle hrV)
                  (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last j, by simp [u']⟩))
              · rw [hq'_cast i']
                exact hVle (sd.hq_span i')
            have hinner_v : ∀ k, ⟪sd.y (idx' k) - p, u_new⟫ = ‖v (idx' k)‖ * ⟪w (ψ (k + N₂)), u_new⟫ := by
              intro k
              have hdiff : sd.y (idx' k) - p = v (idx' k) + ∑ i : Fin j, ⟪sd.y (idx' k) - p, sd.u i⟫ • sd.u i := by
                simp only [v]; abel
              rw [hdiff, inner_add_left, sum_inner]
              have hsum0 : ∑ i : Fin j, ⟪⟪sd.y (idx' k) - p, sd.u i⟫ • sd.u i, u_new⟫ = 0 :=
                Finset.sum_eq_zero fun i _ => by
                  rw [real_inner_smul_left, real_inner_comm u_new (sd.u i), hu_orth i, mul_zero]
              rw [hsum0, add_zero]
              have hvw : v (idx' k) = ‖v (idx' k)‖ • w (ψ (k + N₂)) := by
                simp only [w, idx', smul_smul,
                  mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hN₁ _ (Nat.le_add_left N₁ _))), one_smul]
              conv_lhs => rw [hvw]
              rw [real_inner_smul_left]
            refine ⟨{
              u := u'
              hu := hu'
              q := q'
              hq0 := by
                have : (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc := Fin.ext rfl
                rw [this]; simp [q', sd.hq0]
              hqK := fun i => Fin.lastCases (by simp [q', q_new, hq_newK]) (fun i' => by simp [q', sd.hqK i']) i
              r := r_new
              hr_eq := by
                simp only [r_new, q', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
                have hcast : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
                rw [hcast]
              hr_not_int := hr_new_not_int
              δ := Fin.snoc sd.δ δ_new
              hδ := fun i => Fin.lastCases (by simp [hδ_new]) (fun i' => by simp [sd.hδ i']) i
              hq_span := hq'_span
              hq_ut := fun m i => by
                refine Fin.lastCases ?_ (fun m' => ?_) m
                · refine Fin.lastCases ?_ (fun i' => ?_) i
                  · intro hlt; exact absurd hlt (lt_irrefl _)
                  · intro _
                    rw [hq'_cast i']
                    simp only [u', Fin.snoc_last]
                    rw [orthonormal_sum_repr sd.hu (sd.hq_span i'), sum_inner]
                    exact Finset.sum_eq_zero fun t _ => by
                      rw [real_inner_smul_left, real_inner_comm u_new (sd.u t), hu_orth t, mul_zero]
                · refine Fin.lastCases ?_ (fun i' => ?_) i
                  · intro hlt; exact absurd hlt (not_lt.mpr (Fin.le_last _))
                  · intro hlt
                    rw [hq'_cast i']
                    simp only [u', Fin.snoc_castSucc]
                    exact sd.hq_ut m' i' (Fin.castSucc_lt_castSucc_iff.mp hlt)
              hq_diag := fun i => by
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · rw [hq'_last]
                  simp only [u', Fin.snoc_last, q_new]
                  have hqn : sd.r + δ_new • u_new - p = (sd.r - p) + δ_new • u_new := by abel
                  rw [hqn, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
                    hu_norm, one_pow, mul_one]
                  rw [orthonormal_sum_repr sd.hu hrV, sum_inner]
                  have h0 : ∑ m : Fin j, ⟪⟪sd.r - p, sd.u m⟫ • sd.u m, u_new⟫ = 0 :=
                    Finset.sum_eq_zero fun m _ => by
                      rw [real_inner_smul_left, real_inner_comm u_new (sd.u m), hu_orth m, mul_zero]
                  rw [h0, zero_add]
                · rw [hq'_cast i']
                  simp only [u', Fin.snoc_castSucc]
                  exact sd.hq_diag i'
              y := fun k => sd.y (idx' k)
              hy_inj := sd.hy_inj.comp hidx'_inj
              hy_ext := fun k => sd.hy_ext (idx' k)
              hy_ne := fun k => sd.hy_ne (idx' k)
              hy_lim := sd.hy_lim.comp hidx'_top
              hα_pos := fun k i => by
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp only [u', Fin.snoc_last]
                  rw [hinner_v k]
                  exact mul_pos (norm_pos_iff.mpr (hN₁ _ (Nat.le_add_left N₁ _)))
                    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hN₂ (k + N₂) (Nat.le_add_left N₂ k)))
                · simp only [u', Fin.snoc_castSucc]
                  exact sd.hα_pos (idx' k) i'
              hα_ratio := fun i₁ i₂ => by
                refine Fin.lastCases ?_ (fun i₂' => ?_) i₂
                · refine Fin.lastCases ?_ (fun i₁' => ?_) i₁
                  · intro hlt; exact absurd hlt (lt_irrefl _)
                  · intro _
                    simp only [u', Fin.snoc_last, Fin.snoc_castSucc]
                    have hi1_lt := i₁'.isLt
                    have hjpos : 0 < j := by omega
                    let last : Fin j := ⟨j - 1, by omega⟩
                    have hlast : Tendsto (fun k => ‖v (idx' k)‖ / ⟪sd.y (idx' k) - p, sd.u last⟫) atTop (𝓝 0) :=
                      (sd.hv_ratio hjpos).comp hidx'_top
                    have hv_over_i1 : Tendsto (fun k => ‖v (idx' k)‖ / ⟪sd.y (idx' k) - p, sd.u i₁'⟫) atTop (𝓝 0) := by
                      rcases eq_or_lt_of_le (show i₁' ≤ last from by change i₁'.1 ≤ j - 1; omega) with heq | hlt'
                      · rw [heq]; exact hlast
                      · have hmul := hlast.mul ((sd.hα_ratio i₁' last hlt').comp hidx'_top)
                        simpa [Function.comp_def] using hmul.congr fun k => by
                          have hne : ⟪sd.y (idx' k) - p, sd.u last⟫ ≠ 0 := ne_of_gt (sd.hα_pos (idx' k) last)
                          simp only [Function.comp_def]
                          field_simp [hne]
                    have hmul' : Tendsto (fun k =>
                        (‖v (idx' k)‖ / ⟪sd.y (idx' k) - p, sd.u i₁'⟫) * ⟪w (ψ (k + N₂)), u_new⟫)
                        atTop (𝓝 (0 * 1)) :=
                      hv_over_i1.mul (hinner_lim.comp (tendsto_add_atTop_nat N₂))
                    rw [zero_mul] at hmul'
                    refine hmul'.congr fun k => ?_
                    rw [hinner_v k]; ring
                · refine Fin.lastCases ?_ (fun i₁' => ?_) i₁
                  · intro hlt; exact absurd hlt (not_lt.mpr (Fin.le_last _))
                  · intro hlt
                    simp only [u', Fin.snoc_castSucc]
                    exact (sd.hα_ratio i₁' i₂' (Fin.castSucc_lt_castSucc_iff.mp hlt)).comp hidx'_top
              hv_ratio := fun _ => by
                have hlim_rem : Tendsto (fun k =>
                    ‖w (ψ (k + N₂)) - ⟪w (ψ (k + N₂)), u_new⟫ • u_new‖ / ⟪w (ψ (k + N₂)), u_new⟫)
                    atTop (𝓝 0) := by
                  have h1 : Tendsto (fun k => w (ψ (k + N₂)) - ⟪w (ψ (k + N₂)), u_new⟫ • u_new) atTop (𝓝 0) := by
                    have hsub := (hψ_lim.comp (tendsto_add_atTop_nat N₂)).sub
                      ((hinner_lim.comp (tendsto_add_atTop_nat N₂)).smul (tendsto_const_nhds (x := u_new)))
                    simpa using hsub
                  have h1n : Tendsto (fun k => ‖w (ψ (k + N₂)) - ⟪w (ψ (k + N₂)), u_new⟫ • u_new‖) atTop (𝓝 0) := by
                    simpa using h1.norm
                  have h2 := h1n.div (hinner_lim.comp (tendsto_add_atTop_nat N₂)) one_ne_zero
                  rw [zero_div] at h2
                  exact h2.congr fun _ => rfl
                refine hlim_rem.congr fun k => ?_
                have hfin_eq : (⟨j + 1 - 1, by omega⟩ : Fin (j + 1)) = Fin.last j := by ext; simp
                rw [hfin_eq]
                simp only [u', Fin.snoc_last]
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                have hsub_eq : (sd.y (idx' k) - p) - (∑ i : Fin j, ⟪sd.y (idx' k) - p, sd.u i⟫ • sd.u i +
                    ⟪sd.y (idx' k) - p, u_new⟫ • u_new) =
                    ‖v (idx' k)‖ • (w (ψ (k + N₂)) - ⟪w (ψ (k + N₂)), u_new⟫ • u_new) := by
                  have hvw : v (idx' k) = ‖v (idx' k)‖ • w (ψ (k + N₂)) := by
                    simp only [w, idx', smul_smul,
                      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hN₁ _ (Nat.le_add_left N₁ _))), one_smul]
                  rw [smul_sub, ← hvw, smul_smul, ← hinner_v k]
                  simp only [v]
                  abel
                rw [hsub_eq, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hinner_v k]
                have hvn : ‖v (idx' k)‖ ≠ 0 := norm_ne_zero_iff.mpr (hN₁ _ (Nat.le_add_left N₁ _))
                field_simp [hvn]
            }⟩
        obtain ⟨sd⟩ := hstep d le_rfl
        have hVtop : Submodule.span ℝ (Set.range sd.u) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have := finrank_span_eq_card sd.hu.linearIndependent
          simpa [hdim] using this
        let L : (Fin d → ℝ) →ₗ[ℝ] E :=
          { toFun := fun c => ∑ i : Fin d, c i • (sd.q i.succ - p)
            map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
        have hLsurj : Function.Surjective L := by
          intro z
          let M : Fin d → Fin d → ℝ := fun m i => ⟪sd.q i.succ - p, sd.u m⟫
          obtain ⟨c, hc⟩ := upper_triangular_exists_sol M sd.hq_ut
            (fun i => by simpa [M, sd.hq_diag i] using sd.hδ i) (fun m => ⟪z, sd.u m⟫)
          refine ⟨c, ?_⟩
          have hzV : z ∈ Submodule.span ℝ (Set.range sd.u) := by rw [hVtop]; trivial
          have h1 := orthonormal_sum_repr sd.hu hzV
          have h2 : L c = ∑ m : Fin d, (∑ i : Fin d, M m i * c i) • sd.u m := by
            show ∑ i : Fin d, c i • (sd.q i.succ - p) = _
            calc ∑ i : Fin d, c i • (sd.q i.succ - p)
                = ∑ i : Fin d, c i • (∑ m : Fin d, M m i • sd.u m) :=
                  Finset.sum_congr rfl fun i _ => by rw [← orthonormal_sum_repr sd.hu (sd.hq_span i)]
              _ = ∑ m : Fin d, (∑ i : Fin d, M m i * c i) • sd.u m := by
                  simp_rw [Finset.smul_sum, smul_smul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [Finset.sum_smul]
                  refine Finset.sum_congr rfl fun i _ => by ring_nf
          rw [h2]
          convert h1.symm using 1
          refine Finset.sum_congr rfl fun m _ => by rw [hc m]
        have hLinj : Function.Injective L := by
          rw [← LinearMap.ker_eq_bot]
          have hsum := LinearMap.finrank_range_add_finrank_ker L
          rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, hdim] at hsum
          have hfd : Module.finrank ℝ (Fin d → ℝ) = d := by simp
          rw [hfd] at hsum
          exact Submodule.finrank_eq_zero.mp (by omega)
        let eL : (Fin d → ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
        have hcont : Continuous eL.symm := eL.symm.toLinearMap.continuous_of_finiteDimensional
        have hr_int : sd.r ∈ interior K := by
          let U : Set E := {x | ∑ i : Fin d, |eL.symm (x - sd.r) i| < (d + 1 : ℝ)⁻¹}
          have hUopen : IsOpen U := by
            have hfc : Continuous (fun x : E => ∑ i : Fin d, |eL.symm (x - sd.r) i|) :=
              continuous_finsetSum Finset.univ fun i _ =>
                ((continuous_apply i).comp (hcont.comp (continuous_id.sub continuous_const))).abs
            exact isOpen_lt hfc continuous_const
          have hrU : sd.r ∈ U := by
            simp only [U, mem_ofPred_eq, sub_self, map_zero, Pi.zero_apply, abs_zero,
              Finset.sum_const_zero]
            positivity
          have hUK : U ⊆ K := by
            intro x hxU
            let c := eL.symm (x - sd.r)
            have hc_sum_abs : ∑ i : Fin d, |c i| < (d + 1 : ℝ)⁻¹ := hxU
            let w : Fin (d + 1) → ℝ := Fin.cons ((d + 1 : ℝ)⁻¹ - ∑ i : Fin d, c i)
              (fun i => (d + 1 : ℝ)⁻¹ + c i)
            have hw_nn : ∀ i : Fin (d + 1), 0 ≤ w i := fun i =>
              Fin.cases (by
                simp only [w, Fin.cons_zero]
                have := le_trans (le_abs_self _) (Finset.abs_sum_le_sum_abs c Finset.univ)
                linarith) (fun i' => by
                simp only [w, Fin.cons_succ]
                have hle : |c i'| ≤ ∑ i : Fin d, |c i| :=
                  Finset.single_le_sum (fun m _ => abs_nonneg (c m)) (Finset.mem_univ i')
                have := neg_abs_le (c i')
                linarith) i
            have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
              rw [Fin.sum_univ_succ]
              simp only [w, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hd1]; ring
            have hmem := hKconv.sum_mem (t := Finset.univ) (w := w) (z := sd.q)
              (fun i _ => hw_nn i) hw_sum (fun i _ => sd.hqK i)
            convert hmem using 1
            have hx_eq : x = sd.r + ∑ i : Fin d, c i • (sd.q i.succ - p) := by
              have hLc : ∑ i : Fin d, c i • (sd.q i.succ - p) = x - sd.r := eL.apply_symm_apply (x - sd.r)
              rw [hLc]; abel
            rw [hx_eq, sd.hr_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
            simp only [w, Fin.cons_zero, Fin.cons_succ, sd.hq0, sub_smul, add_smul, smul_sub,
              Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_smul]
            abel
          exact interior_maximal hUK hUopen hrU
        exact sd.hr_not_int hr_int
      · rcases hKne with ⟨x₀, hx₀⟩
        have hnot_top : affineSpan ℝ K ≠ ⊤ := by
          intro htop
          exact hint (hKconv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
        let S : Submodule ℝ E := (affineSpan ℝ K).direction
        have hS_ne_top : S ≠ ⊤ := by
          intro hStop
          apply hnot_top
          rw [eq_top_iff]
          intro y _
          have hmem : y - x₀ ∈ (affineSpan ℝ K).direction := by
            change y - x₀ ∈ S; rw [hStop]; trivial
          have := AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ K hx₀)
          simpa [vadd_eq_add, sub_add_cancel] using this
        have hS_lt : Module.finrank ℝ S < d := by
          rw [← hdim]
          exact Submodule.finrank_lt hS_ne_top
        let K' : Set S := {z : S | x₀ + (z : E) ∈ K}
        have hK'comp : IsCompact K' := isCompact_shift_preimage hKcomp x₀
        have hK'conv : Convex ℝ K' := add_smul_sub_convex hKconv x₀
        have hK'rad : ∀ z ∈ K', IsClosed (radialCone K' z) := by
          intro z hz
          have hpre : radialCone K' z = ((↑) : S → E) ⁻¹' radialCone K (x₀ + (z : E)) := by
            ext w
            simp only [radialCone, mem_ofPred_eq, mem_preimage, K']
            constructor <;> rintro ⟨s, hs, hmem⟩ <;> refine ⟨s, hs, ?_⟩
            · simpa [add_assoc] using hmem
            · simpa [add_assoc] using hmem
          rw [hpre]
          exact (hKrad (x₀ + (z : E)) hz).preimage continuous_subtype_val
        have hfin' := ih (Module.finrank ℝ S) hS_lt rfl K' hK'comp hK'conv hK'rad
        have hsub : K.extremePoints ℝ ⊆ (fun z : S => x₀ + (z : E)) '' K'.extremePoints ℝ := by
          intro y hy
          have hyK : y ∈ K := extremePoints_subset hy
          have hyS : y - x₀ ∈ S := by
            simpa [S, vsub_eq_sub] using
              AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hyK) (subset_affineSpan ℝ K hx₀)
          refine ⟨⟨y - x₀, hyS⟩, ⟨by simpa [K'] using hyK, ?_⟩, by simp⟩
          intro a ha b hb hseg
          have hsegE : y ∈ openSegment ℝ (x₀ + (a : E)) (x₀ + (b : E)) := by
            rcases hseg with ⟨s, t, hs, ht, hst, heq⟩
            refine ⟨s, t, hs, ht, hst, ?_⟩
            have hval := congrArg Subtype.val heq
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hval
            calc s • (x₀ + (a : E)) + t • (x₀ + (b : E))
                = (s + t) • x₀ + (s • (a : E) + t • (b : E)) := by
                  rw [smul_add, smul_add, add_smul]; abel
              _ = x₀ + (y - x₀) := by rw [hst, one_smul, hval]
              _ = y := add_sub_cancel x₀ y
          have heqE := hy.2 ha hb hsegE
          ext
          have := congrArg (fun x => x - x₀) heqE
          simpa using this
        exact (hfin'.image _).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, extremePoints_empty]
      exact Set.finite_empty

-- Part 5: Weyl-Minkowski (closed finitely generated full-dimensional cone is polyhedral)

/-- Helper for Weyl-Minkowski: given a functional `f ≤ 0` on `F` with `f x > 0`, improve it to one
whose zero-set in `F` spans a hyperplane (dimension `finrank E - 1`). -/
private lemma exists_facet_functional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (_hd0 : Module.finrank ℝ E ≠ 0)
    (F : Finset E) (hFspan : Submodule.span ℝ (F : Set E) = ⊤)
    {x : E} {f₀ : E →ₗ[ℝ] ℝ} (hf₀F : ∀ v ∈ F, f₀ v ≤ 0) (hf₀x : 0 < f₀ x) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ v ∈ F, f v ≤ 0) ∧ 0 < f x ∧
      Module.finrank ℝ (Submodule.span ℝ ((F.filter fun v => f v = 0 : Finset E) : Set E)) =
        Module.finrank ℝ E - 1 := by
  classical
  let d := Module.finrank ℝ E
  let P_rank : ℕ → Prop := fun k =>
    ∃ f : E →ₗ[ℝ] ℝ, (∀ v ∈ F, f v ≤ 0) ∧ 0 < f x ∧
      Module.finrank ℝ (Submodule.span ℝ ((F.filter fun v => f v = 0 : Finset E) : Set E)) = k
  let S_ranks := (Finset.range (d + 1)).filter P_rank
  have hS_ne : S_ranks.Nonempty := by
    refine ⟨Module.finrank ℝ (Submodule.span ℝ ((F.filter fun v => f₀ v = 0 : Finset E) : Set E)), ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Submodule.finrank_le _), f₀, hf₀F, hf₀x, rfl⟩
  let kmax := S_ranks.max' hS_ne
  obtain ⟨f, hfF, hfx, hfrank⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_ranks hS_ne)).2
  let Z : Finset E := F.filter fun v => f v = 0
  have hZrank : Module.finrank ℝ (Submodule.span ℝ (Z : Set E)) = kmax := hfrank
  have hZ_lt_d : kmax < d := by
    by_contra hge
    have hZtop : Submodule.span ℝ (Z : Set E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
    have hker : ∀ y : E, f y = 0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (Z : Set E) := by rw [hZtop]; trivial
      refine Submodule.span_induction (p := fun z _ => f z = 0)
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (map_zero f) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hy
    linarith [hker x]
  have hkmax_eq : kmax = d - 1 := by
    by_contra hne
    have hklt : kmax + 1 < d := by omega
    let U := Submodule.span ℝ (Z : Set E) ⊔ Submodule.span ℝ ({x} : Set E)
    have hU_lt : Module.finrank ℝ U < d := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Z : Set E))
        (Submodule.span ℝ ({x} : Set E))
      have h2 := finrank_span_singleton_le_one x
      dsimp only [U]
      omega
    have hU_ne : U ≠ ⊤ := fun htop => by rw [htop, finrank_top] at hU_lt; exact lt_irrefl _ hU_lt
    have horth_ne : Uᗮ ≠ ⊥ := fun hbot => by
      have := Submodule.orthogonal_orthogonal U
      rw [hbot, Submodule.bot_orthogonal_eq_top] at this
      exact hU_ne this.symm
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let g₀ : E →ₗ[ℝ] ℝ := (innerSL ℝ w₀).toLinearMap
    have hg₀_Z : ∀ v ∈ Z, g₀ v = 0 := fun v hv => by
      change ⟪w₀, v⟫ = 0; rw [real_inner_comm]
      exact hw₀ v (Submodule.mem_sup_left (Submodule.subset_span hv))
    have hg₀_x : g₀ x = 0 := by
      change ⟪w₀, x⟫ = 0; rw [real_inner_comm]
      exact hw₀ x (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton x)))
    have hex_v0 : ∃ v₀ ∈ F, g₀ v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ y : E, g₀ y = 0 := fun y => by
        have hy : y ∈ Submodule.span ℝ (F : Set E) := by rw [hFspan]; trivial
        refine Submodule.span_induction (p := fun z _ => g₀ z = 0)
          (fun v hv => hall v hv)
          (map_zero g₀) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hy
      exact hw₀_ne (inner_self_eq_zero.mp (hzero w₀))
    rcases hex_v0 with ⟨v₀, hv₀F, hv₀ne⟩
    let g : E →ₗ[ℝ] ℝ := if 0 < g₀ v₀ then g₀ else -g₀
    have hg_Z : ∀ v ∈ Z, g v = 0 := fun v hv => by simp only [g]; split_ifs <;> simp [hg₀_Z v hv]
    have hg_x : g x = 0 := by simp only [g]; split_ifs <;> simp [hg₀_x]
    have hg_v0 : 0 < g v₀ := by
      simp only [g]; split_ifs with h
      · exact h
      · simp only [LinearMap.neg_apply]; push Not at h
        exact neg_pos.mpr (lt_of_le_of_ne h hv₀ne)
    let PosF := F.filter fun v => 0 < g v
    have hPosF_ne : PosF.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀F, hg_v0⟩⟩
    obtain ⟨vstar, hvstar_mem, hvstar_min⟩ :=
      Finset.exists_min_image PosF (fun v => -f v / g v) hPosF_ne
    have hvstarF : vstar ∈ F := (Finset.mem_filter.mp hvstar_mem).1
    have hvstar_gpos : 0 < g vstar := (Finset.mem_filter.mp hvstar_mem).2
    have hvstar_fneg : f vstar < 0 := by
      have hle := hfF vstar hvstarF
      have hne0 : f vstar ≠ 0 := fun h0 => by
        have := hg_Z vstar (Finset.mem_filter.mpr ⟨hvstarF, h0⟩); linarith
      exact lt_of_le_of_ne hle hne0
    let tstar : ℝ := -f vstar / g vstar
    have htstar_pos : 0 < tstar := div_pos (neg_pos.mpr hvstar_fneg) hvstar_gpos
    let f' : E →ₗ[ℝ] ℝ := f + tstar • g
    have hf'F : ∀ v ∈ F, f' v ≤ 0 := by
      intro v hv
      simp only [f', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hgv : 0 < g v
      · have hle := hvstar_min v (Finset.mem_filter.mpr ⟨hv, hgv⟩)
        have := (le_div_iff₀ hgv).mp hle
        linarith
      · push Not at hgv; have := hfF v hv; nlinarith
    have hf'x : 0 < f' x := by
      simp only [f', LinearMap.add_apply, LinearMap.smul_apply, hg_x, smul_zero, add_zero]
      exact hfx
    let Z' : Finset E := F.filter fun v => f' v = 0
    have hZ_sub : Z ⊆ Z' := fun v hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by
        simp only [f', LinearMap.add_apply, LinearMap.smul_apply, (Finset.mem_filter.mp hv).2,
          hg_Z v hv, smul_zero, add_zero]⟩
    have hvstar_Z' : vstar ∈ Z' := Finset.mem_filter.mpr ⟨hvstarF, by
      simp only [f', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, tstar]
      rw [div_mul_cancel₀ _ (ne_of_gt hvstar_gpos)]; ring⟩
    have hvstar_not_spanZ : vstar ∉ Submodule.span ℝ (Z : Set E) := fun hmem => by
      have h0 : g vstar = 0 := Submodule.span_induction (p := fun z _ => g z = 0)
        (fun v hv => hg_Z v hv) (map_zero g)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hmem
      linarith
    have hrank_gt : kmax < Module.finrank ℝ (Submodule.span ℝ (Z' : Set E)) := by
      have hsub : Submodule.span ℝ (Z : Set E) < Submodule.span ℝ (Z' : Set E) :=
        lt_of_le_of_ne (Submodule.span_mono (Finset.coe_subset.mpr hZ_sub)) fun heq =>
          hvstar_not_spanZ (heq ▸ Submodule.subset_span hvstar_Z')
      rw [← hZrank]
      exact Submodule.finrank_lt_finrank_of_lt hsub
    have hle_max : Module.finrank ℝ (Submodule.span ℝ (Z' : Set E)) ≤ kmax :=
      Finset.le_max' S_ranks _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), f', hf'F, hf'x, rfl⟩)
    omega
  exact ⟨f, hfF, hfx, hfrank.trans hkmax_eq⟩

private lemma isPolyCone_of_closed_finset_gen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsCone C) (hClosed : IsClosed C)
    (F : Finset E) (hFsub : (F : Set E) ⊆ C)
    (hFspan : Submodule.span ℝ (F : Set E) = ⊤)
    (hFgen : ∀ x ∈ C, ∀ f : E →ₗ[ℝ] ℝ, (∀ v ∈ F, f v ≤ 0) → f x ≤ 0) :
    IsPolyCone C := by
  classical
  let d := Module.finrank ℝ E
  by_cases hd0 : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    refine ⟨0, fun i => Fin.elim0 i, ?_⟩
    ext x
    simp [Subsingleton.elim x 0, hC.1]
  let goodSubsets : Finset (Finset E) :=
    F.powerset.filter fun S : Finset E => Module.finrank ℝ (Submodule.span ℝ (S : Set E)) = d - 1
  have hex_orth : ∀ S : Finset E, S ∈ goodSubsets →
      ∃ w : E, w ≠ 0 ∧ ∀ v ∈ S, ⟪w, v⟫ = 0 := by
    intro S hS
    simp only [goodSubsets, Finset.mem_filter, Finset.mem_powerset] at hS
    have hlt : Module.finrank ℝ (Submodule.span ℝ (S : Set E)) < d := by omega
    have hne : Submodule.span ℝ (S : Set E) ≠ ⊤ := fun htop => by
      rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
    have horth_ne : (Submodule.span ℝ (S : Set E))ᗮ ≠ ⊥ := fun hbot => by
      have := Submodule.orthogonal_orthogonal (Submodule.span ℝ (S : Set E))
      rw [hbot, Submodule.bot_orthogonal_eq_top] at this
      exact hne this.symm
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    refine ⟨w, hw0, fun v hv => ?_⟩
    rw [real_inner_comm]
    exact hw v (Submodule.subset_span hv)
  let candSet : Finset (E →ₗ[ℝ] ℝ) :=
    (goodSubsets.attach.biUnion fun ⟨S, hS⟩ =>
      let w := (hex_orth S hS).choose
      {(innerSL ℝ w).toLinearMap, -((innerSL ℝ w).toLinearMap)}).filter fun f =>
      ∀ v ∈ F, f v ≤ 0
  let e := candSet.equivFin
  refine ⟨candSet.card, fun i => (e.symm i).1, ?_⟩
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro hx i
    exact hFgen x hx (e.symm i).1 (Finset.mem_filter.mp (e.symm i).2).2
  · intro hx
    by_contra hxC
    obtain ⟨f₀, u, hf₀C, hf₀x⟩ := geometric_hahn_banach_closed_point (isCone_convex hC) hClosed hxC
    have hf₀_le : ∀ v ∈ C, f₀ v ≤ 0 := by
      intro v hv
      by_contra hpos
      push Not at hpos
      have hbig : ∃ t : ℝ, 0 ≤ t ∧ u < t * f₀ v := by
        refine ⟨max 0 (u / f₀ v + 1), le_max_left _ _, ?_⟩
        have h1 : u / f₀ v + 1 ≤ max 0 (u / f₀ v + 1) := le_max_right _ _
        have h2 : u < (u / f₀ v + 1) * f₀ v := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul]; linarith
        exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right h1 hpos.le)
      rcases hbig with ⟨t, ht, hlt⟩
      have htv := hf₀C (t • v) (hC.2.2 t ht v hv)
      rw [map_smul, smul_eq_mul] at htv
      linarith
    have hf₀x_pos : 0 < f₀ x := lt_trans (by simpa using hf₀C 0 hC.1) hf₀x
    obtain ⟨f, hfF, hfx, hfrank⟩ :=
      exists_facet_functional hd0 F hFspan (fun v hv => hf₀_le v (hFsub hv)) hf₀x_pos
    let Z : Finset E := F.filter fun v => f v = 0
    have hZ_good : Z ∈ goodSubsets := by
      simp only [goodSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ F, hfrank⟩
    let w := (hex_orth Z hZ_good).choose
    have hw_ne : w ≠ 0 := (hex_orth Z hZ_good).choose_spec.1
    have hw_orth : ∀ v ∈ Z, ⟪w, v⟫ = 0 := (hex_orth Z hZ_good).choose_spec.2
    have hw_not_span : w ∉ Submodule.span ℝ (Z : Set E) := fun hmem => by
      have h0 : ⟪w, w⟫ = 0 := Submodule.span_induction (p := fun z _ => ⟪w, z⟫ = 0)
        (fun v hv => hw_orth v hv) (inner_zero_right w)
        (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hmem
      exact hw_ne (inner_self_eq_zero.mp h0)
    have hsup_top : Submodule.span ℝ (Z : Set E) ⊔ Submodule.span ℝ ({w} : Set E) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hdisj : Disjoint (Submodule.span ℝ (Z : Set E)) (Submodule.span ℝ ({w} : Set E)) := by
        rw [Submodule.disjoint_span_singleton]
        intro hmem; exact absurd hmem hw_not_span
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Z : Set E))
        (Submodule.span ℝ ({w} : Set E))
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hw_ne, hfrank] at hsum
      omega
    let c := f w / ⟪w, w⟫
    have hww : ⟪w, w⟫ ≠ 0 := fun h0 => hw_ne (inner_self_eq_zero.mp h0)
    have hf_eq : f = c • (innerSL ℝ w).toLinearMap := by
      ext y
      have hy : y ∈ Submodule.span ℝ (Z : Set E) ⊔ Submodule.span ℝ ({w} : Set E) := by
        rw [hsup_top]; trivial
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      rw [Submodule.mem_span_singleton] at hz₂
      rcases hz₂ with ⟨a, rfl⟩
      have hf1 : f z₁ = 0 := Submodule.span_induction (p := fun z _ => f z = 0)
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (map_zero f) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hz₁
      have hw1 : ⟪w, z₁⟫ = 0 := Submodule.span_induction (p := fun z _ => ⟪w, z⟫ = 0)
        (fun v hv => hw_orth v hv)
        (inner_zero_right w) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
        (fun r a _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hz₁
      simp only [LinearMap.smul_apply, smul_eq_mul, map_add, map_smul, hf1, zero_add,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, hw1, mul_zero]
      simp only [c]
      field_simp [hww]
    have hc_ne : c ≠ 0 := fun hc0 => by
      rw [hc0, zero_smul] at hf_eq
      have : f x = 0 := by rw [hf_eq]; rfl
      linarith
    let fcand : E →ₗ[ℝ] ℝ := if 0 < c then (innerSL ℝ w).toLinearMap else -((innerSL ℝ w).toLinearMap)
    have hfcand_mem : fcand ∈ candSet := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_biUnion]
        refine ⟨⟨Z, hZ_good⟩, Finset.mem_attach _ _, ?_⟩
        simp only [fcand]; split_ifs <;> simp [w]
      · intro v hv
        have hfv := hfF v hv
        rw [hf_eq, LinearMap.smul_apply, smul_eq_mul] at hfv
        simp only [fcand]
        split_ifs with hpos
        · nlinarith
        · push Not at hpos
          have hcneg : c < 0 := lt_of_le_of_ne hpos hc_ne
          simp only [LinearMap.neg_apply]
          nlinarith
    have hfcand_x_pos : 0 < fcand x := by
      have hfx' := hfx
      rw [hf_eq, LinearMap.smul_apply, smul_eq_mul] at hfx'
      simp only [fcand]
      split_ifs with hpos
      · nlinarith
      · push Not at hpos
        have hcneg : c < 0 := lt_of_le_of_ne hpos hc_ne
        simp only [LinearMap.neg_apply]
        nlinarith
    have hle := hx (e ⟨fcand, hfcand_mem⟩)
    simp only [Equiv.symm_apply_apply] at hle
    linarith

-- Part 6: Assembly (strictly positive functional, pointed full-dim case, lineality reduction)

private lemma exists_strict_pos_functional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsCone C) (hClosed : IsClosed C)
    (hPointed : ∀ x ∈ C, -x ∈ C → x = 0) :
    ∃ u : E, ∀ x ∈ C, x ≠ 0 → 0 < ⟪u, x⟫ := by
  classical
  let S : Set E := C ∩ Metric.sphere 0 1
  have hScomp : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left hClosed
  have hex : ∀ x ∈ S, ∃ f : E →L[ℝ] ℝ, (∀ y ∈ C, f y ≤ 0) ∧ f x < 0 := by
    intro x hx
    have hnx : -x ∉ C := fun hmem => by
      have hx0 := hPointed x hx.1 hmem
      have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx.2
      rw [hx0, norm_zero] at hnorm; norm_num at hnorm
    obtain ⟨f, t, hfC, hfnx⟩ := geometric_hahn_banach_closed_point (isCone_convex hC) hClosed hnx
    have hf_le : ∀ y ∈ C, f y ≤ 0 := by
      intro y hy
      by_contra hpos
      push Not at hpos
      have hbig : ∃ r : ℝ, 0 ≤ r ∧ t < r * f y := by
        refine ⟨max 0 (t / f y + 1), le_max_left _ _, ?_⟩
        have h1 : t / f y + 1 ≤ max 0 (t / f y + 1) := le_max_right _ _
        have h2 : t < (t / f y + 1) * f y := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul]; linarith
        exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right h1 hpos.le)
      rcases hbig with ⟨r, hr, hlt⟩
      have hry := hfC (r • y) (hC.2.2 r hr y hy)
      rw [map_smul, smul_eq_mul] at hry; linarith
    have hfx_neg : f x < 0 := by
      have h0 : 0 < t := by simpa using hfC 0 hC.1
      have : 0 < f (-x) := lt_trans h0 hfnx
      rw [map_neg] at this; linarith
    exact ⟨f, hf_le, hfx_neg⟩
  choose f hfC hfx using hex
  have hcov : S ⊆ ⋃ x : S, {y : E | f x.1 x.2 y < 0} := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfx x hx⟩
  have hopen : ∀ x : S, IsOpen {y : E | f x.1 x.2 y < 0} := fun x =>
    isOpen_lt (f x.1 x.2).continuous continuous_const
  obtain ⟨T, hTcov⟩ := hScomp.elim_finite_subcover _ hopen hcov
  let Fsum : E →L[ℝ] ℝ := - ∑ x ∈ T, f x.1 x.2
  let u : E := (InnerProductSpace.toDual ℝ E).symm Fsum
  refine ⟨u, fun x hx hx0 => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let y : E := ‖x‖⁻¹ • x
  have hyS : y ∈ S := ⟨hC.2.2 _ (inv_nonneg.mpr hxn.le) x hx, by
    simp only [Metric.mem_sphere, dist_zero_right, y, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']⟩
  have hycov := hTcov hyS
  rw [Set.mem_iUnion₂] at hycov
  rcases hycov with ⟨x₀, hx₀T, hy_lt⟩
  have hFy_neg : (∑ t ∈ T, f t.1 t.2) y < 0 := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hlt0 : f x₀.1 x₀.2 y < 0 := hy_lt
    have hrest : ∑ t ∈ T.erase x₀, f t.1 t.2 y ≤ 0 :=
      Finset.sum_nonpos fun t _ => hfC t.1 t.2 y hyS.1
    have hsplit : ∑ t ∈ T, f t.1 t.2 y = f x₀.1 x₀.2 y + ∑ t ∈ T.erase x₀, f t.1 t.2 y :=
      (Finset.add_sum_erase _ _ hx₀T).symm
    linarith
  have hFy_pos : 0 < Fsum y := by
    change 0 < -(∑ t ∈ T, f t.1 t.2) y
    linarith
  have hux : ⟪u, x⟫ = Fsum x := by
    simp [u, InnerProductSpace.toDual_symm_apply]
  rw [hux]
  have hxy : x = ‖x‖ • y := by simp only [y, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  rw [hxy, map_smul, smul_eq_mul]
  exact mul_pos hxn hFy_pos

/-- Pointed, full-dimensional case: a pointed convex cone spanning `E` whose 2D affine sections
are all polyhedral is a polyhedral cone. -/
private lemma isPolyCone_pointed_full {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : IsCone C)
    (hPointed : ∀ x ∈ C, -x ∈ C → x = 0)
    (hSpan : Submodule.span ℝ C = ⊤)
    (h2d : ∀ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 → IsPoly (C ∩ (P : Set E))) :
    IsPolyCone C := by
  by_cases hE0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hE0
    refine ⟨0, fun i => Fin.elim0 i, ?_⟩
    ext x; simp [Subsingleton.elim x 0, hC.1]
  by_cases hE1 : Module.finrank ℝ E = 1
  · obtain ⟨e, he_ne⟩ : ∃ e : E, e ∈ C ∧ e ≠ 0 := by
      by_contra h; push Not at h
      have hsub : C ⊆ {0} := fun x hx => h x hx
      have hbot : Submodule.span ℝ C = ⊥ := eq_bot_iff.mpr (Submodule.span_le.mpr (by simpa using hsub))
      rw [hSpan] at hbot
      have := congrArg (fun M : Submodule ℝ E => Module.finrank ℝ M) hbot
      simp [hE1] at this
    refine ⟨1, fun _ => -((innerSL ℝ e).toLinearMap), ?_⟩
    ext x
    simp only [mem_iInter, mem_ofPred_eq, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, neg_nonpos]
    have hspan_e : Submodule.span ℝ ({e} : Set E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he_ne.2, hE1])
    have hx_span : x ∈ Submodule.span ℝ ({e} : Set E) := by rw [hspan_e]; trivial
    rw [Submodule.mem_span_singleton] at hx_span
    rcases hx_span with ⟨t, rfl⟩
    have hne0 : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he_ne.2)
    have hinner : ⟪e, t • e⟫ = t * ‖e‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    constructor
    · intro hx _
      rw [hinner]
      by_contra hneg; push Not at hneg
      have ht_neg : t < 0 := by nlinarith
      have hne_mem : -e ∈ C := by
        have hsc : (-t)⁻¹ * t = -1 := by field_simp [ne_of_lt ht_neg]
        have : -e = (-t)⁻¹ • (t • e) := by rw [smul_smul, hsc, neg_one_smul]
        rw [this]; exact hC.2.2 _ (inv_nonneg.mpr (by linarith)) _ hx
      exact he_ne.2 (hPointed e he_ne.1 hne_mem)
    · intro hpos
      have h0 := hpos 0
      rw [hinner] at h0
      exact hC.2.2 t (by nlinarith) e he_ne.1
  by_cases hE2 : Module.finrank ℝ E = 2
  · have hpoly : IsPoly C := by
      have hdir : Module.finrank ℝ (⊤ : AffineSubspace ℝ E).direction = 2 := by
        rw [AffineSubspace.direction_top, finrank_top]; exact hE2
      simpa using h2d ⊤ hdir
    exact (isPolyCone_iff_isPoly hC).mpr hpoly
  have hE3 : 3 ≤ Module.finrank ℝ E := by omega
  have hC_conv : Convex ℝ C := isCone_convex hC
  have hC_aff : affineSpan ℝ C = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Submodule.span ℝ C := by rw [hSpan]; trivial
    have h0 : (0 : E) ∈ affineSpan ℝ C := subset_affineSpan ℝ C hC.1
    have hdir : Submodule.span ℝ C ≤ (affineSpan ℝ C).direction := by
      rw [Submodule.span_le]
      intro v hv
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hv) h0
    have := AffineSubspace.vadd_mem_of_mem_direction (hdir hy) h0
    simpa [vadd_eq_add] using this
  have hC_int : (interior C).Nonempty :=
    hC_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hC_aff
  have hC_closed : IsClosed C :=
    isClosed_of_2d_poly_of_nonempty_interior hC_conv hC_int h2d (by omega)
  obtain ⟨u, hu_pos⟩ := exists_strict_pos_functional hC hC_closed hPointed
  have h0_not_int : (0 : E) ∉ interior C := by
    intro h0int
    have hne : Nontrivial E := by rw [← Module.finrank_pos_iff (R := ℝ)]; omega
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨ε, hε, hball⟩
    let w := (ε / (2 * ‖v‖)) • v
    have hw_norm : ‖w‖ = ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [norm_ne_zero_iff.mpr hv]
    have hw_ne : w ≠ 0 := fun h => by rw [h, norm_zero] at hw_norm; linarith
    exact hw_ne (hPointed w (hball (by simpa [Metric.mem_ball, hw_norm] using half_lt_self hε))
      (hball (by simpa [Metric.mem_ball, norm_neg, hw_norm] using half_lt_self hε)))
  have hu_ne : u ≠ 0 := by
    rcases hC_int with ⟨x₀, hx₀⟩
    have hx0_ne : x₀ ≠ 0 := fun h => h0_not_int (h ▸ hx₀)
    intro hu0
    have := hu_pos x₀ (interior_subset hx₀) hx0_ne
    rw [hu0, inner_zero_left] at this
    exact lt_irrefl 0 this
  let x₀_base : E := (‖u‖ ^ 2)⁻¹ • u
  have hx₀_inner : ⟪u, x₀_base⟫ = 1 := by
    simp only [x₀_base, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))
  let H : Submodule ℝ E := (Submodule.span ℝ ({u} : Set E))ᗮ
  let K : Set H := {z : H | x₀_base + (z : E) ∈ C}
  have hK_inner : ∀ z : H, ⟪u, x₀_base + (z : E)⟫ = 1 := fun z => by
    rw [inner_add_right, hx₀_inner, z.2 u (Submodule.subset_span (mem_singleton u)), add_zero]
  have hK_closed : IsClosed K :=
    hC_closed.preimage (continuous_const.add continuous_subtype_val)
  have hK_bdd : Bornology.IsBounded K := by
    let S : Set E := C ∩ Metric.sphere 0 1
    have hScomp : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left hC_closed
    by_cases hSne : S.Nonempty
    · obtain ⟨y₀, hy₀S, hy₀min⟩ :=
        hScomp.exists_isMinOn hSne ((continuous_const.inner continuous_id : Continuous (fun z : E => ⟪u, z⟫)).continuousOn)
      have hm : 0 < ⟪u, y₀⟫ := hu_pos y₀ hy₀S.1 (fun h => by
        have : ‖y₀‖ = 1 := by simpa [Metric.mem_sphere] using hy₀S.2
        rw [h, norm_zero] at this; norm_num at this)
      rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
      refine ⟨‖x₀_base‖ + ⟪u, y₀⟫⁻¹, fun z hz => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      let x : E := x₀_base + (z : E)
      have hx_ne : x ≠ 0 := fun h0 => by
        have := hK_inner z
        rw [show x₀_base + (z : E) = x from rfl, h0, inner_zero_right] at this
        norm_num at this
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hyS : ‖x‖⁻¹ • x ∈ S := ⟨hC.2.2 _ (inv_nonneg.mpr hx_norm_pos.le) x hz, by
        simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le), inv_mul_cancel₀ hx_norm_pos.ne']⟩
      have hmin : ⟪u, y₀⟫ ≤ ⟪u, ‖x‖⁻¹ • x⟫ := hy₀min hyS
      rw [real_inner_smul_right, show x = x₀_base + (z : E) from rfl, hK_inner z, mul_one] at hmin
      have hx_le : ‖x‖ ≤ ⟪u, y₀⟫⁻¹ := (le_inv_comm₀ hx_norm_pos hm).mpr hmin
      have hz_le : ‖(z : E)‖ ≤ ‖x‖ + ‖x₀_base‖ := by
        calc ‖(z : E)‖ = ‖x - x₀_base‖ := by simp [x]
          _ ≤ ‖x‖ + ‖x₀_base‖ := norm_sub_le _ _
      change ‖(z : E)‖ ≤ ‖x₀_base‖ + ⟪u, y₀⟫⁻¹
      linarith
    · have hKempty : K = ∅ := by
        ext z; simp only [mem_empty_iff_false, iff_false]
        intro hz
        let x : E := x₀_base + (z : E)
        have hx_ne : x ≠ 0 := fun h0 => by
          have := hK_inner z
          rw [show x₀_base + (z : E) = x from rfl, h0, inner_zero_right] at this
          norm_num at this
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        exact hSne ⟨‖x‖⁻¹ • x, hC.2.2 _ (inv_nonneg.mpr hx_pos.le) x hz, by
          simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']⟩
      rw [hKempty]; exact Bornology.isBounded_empty
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_conv : Convex ℝ K := add_smul_sub_convex hC_conv x₀_base
  have hH_rank : 2 ≤ Module.finrank ℝ H := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set E))
    rw [finrank_span_singleton hu_ne] at hsum
    change 2 ≤ Module.finrank ℝ (Submodule.span ℝ ({u} : Set E))ᗮ
    omega
  have hK_int : (interior K).Nonempty := by
    rcases hC_int with ⟨y, hy⟩
    have hy_ne : y ≠ 0 := fun h => h0_not_int (h ▸ hy)
    have huy : 0 < ⟪u, y⟫ := hu_pos y (interior_subset hy) hy_ne
    let y' : E := (⟪u, y⟫)⁻¹ • y
    have hy'_int : y' ∈ interior C := by
      have hopen : IsOpen ((fun z : E => (⟪u, y⟫)⁻¹ • z) '' interior C) :=
        (Homeomorph.smulOfNeZero (⟪u, y⟫)⁻¹ (inv_ne_zero huy.ne')).isOpenMap _ isOpen_interior
      have hsub : (fun z : E => (⟪u, y⟫)⁻¹ • z) '' interior C ⊆ C := by
        rintro _ ⟨z, hz, rfl⟩
        exact hC.2.2 _ (inv_nonneg.mpr huy.le) z (interior_subset hz)
      exact interior_maximal hsub hopen ⟨y, hy, rfl⟩
    have hy'_orth : y' - x₀_base ∈ H := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      rcases hw with ⟨a, rfl⟩
      rw [real_inner_smul_left, inner_sub_right, hx₀_inner,
        show y' = (⟪u, y⟫)⁻¹ • y from rfl, real_inner_smul_right,
        inv_mul_cancel₀ huy.ne', sub_self, mul_zero]
    refine ⟨⟨y' - x₀_base, hy'_orth⟩, ?_⟩
    have hopen : IsOpen ((fun z : H => x₀_base + (z : E)) ⁻¹' interior C) :=
      isOpen_interior.preimage (continuous_const.add continuous_subtype_val)
    have hsub : (fun z : H => x₀_base + (z : E)) ⁻¹' interior C ⊆ K :=
      fun _ hz => interior_subset (s := C) hz
    exact interior_maximal hsub hopen (by simpa [mem_preimage] using hy'_int)
  have hK_2d : ∀ P : AffineSubspace ℝ H, Module.finrank ℝ P.direction = 2 → IsPoly (K ∩ (P : Set H)) := by
    intro P hP
    let aff : H →ᵃ[ℝ] E := AffineMap.const ℝ H x₀_base + H.subtype.toAffineMap
    let P_E : AffineSubspace ℝ E := P.map aff
    have haff_lin : aff.linear = H.subtype := by ext z; simp [aff]
    have hP_E_dir : Module.finrank ℝ P_E.direction = 2 := by
      rw [AffineSubspace.map_direction, haff_lin, finrank_map_of_injective H.subtype Subtype.val_injective]
      exact hP
    have hpolyE := h2d P_E hP_E_dir
    have hpre : K ∩ (P : Set H) = (fun z : H => x₀_base + H.subtype z) ⁻¹' (C ∩ (P_E : Set E)) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, K, Submodule.coe_subtype, P_E,
        AffineSubspace.mem_map]
      constructor
      · rintro ⟨hzC, hzP⟩; exact ⟨hzC, z, hzP, rfl⟩
      · rintro ⟨hzC, z', hz'P, heq⟩
        have hval : x₀_base + (z' : E) = x₀_base + (z : E) := heq
        exact ⟨hzC, (Subtype.ext (add_left_cancel hval)) ▸ hz'P⟩
    rw [hpre]
    exact isPoly_preimage_add_linear hpolyE x₀_base H.subtype
  have hK_rad : ∀ p ∈ K, IsClosed (radialCone K p) := fun p hp =>
    isClosed_radialCone_of_2d_poly hK_conv hK_int hK_2d hH_rank hp
  have hK_ext_fin : (K.extremePoints ℝ).Finite :=
    finite_extremePoints_of_isClosed_radialCone (Module.finrank ℝ H) rfl K hK_comp hK_conv hK_rad
  have hK_hull : K = convexHull ℝ (K.extremePoints ℝ) := by
    have hkm := closure_convexHull_extremePoints hK_comp hK_conv
    rw [(hK_ext_fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hkm
    exact hkm.symm
  classical
  let F : Finset E := hK_ext_fin.toFinset.image fun z : H => x₀_base + (z : E)
  have hFsub : (F : Set E) ⊆ C := by
    rintro _ hx
    simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨z, hz, rfl⟩
    have hzK : z ∈ K := extremePoints_subset (hK_ext_fin.mem_toFinset.mp hz)
    exact hzK
  have hFgen_hull : ∀ x ∈ C, ∀ f : E →ₗ[ℝ] ℝ, (∀ v ∈ F, f v ≤ 0) → f x ≤ 0 := by
    intro x hx f hfF
    by_cases hx0 : x = 0
    · simp [hx0]
    have hux : 0 < ⟪u, x⟫ := hu_pos x hx hx0
    let y : E := (⟪u, x⟫)⁻¹ • x
    have hyC : y ∈ C := hC.2.2 _ (inv_nonneg.mpr hux.le) x hx
    have hy_orth : y - x₀_base ∈ H := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      rcases hw with ⟨a, rfl⟩
      rw [real_inner_smul_left, inner_sub_right, hx₀_inner,
        show y = (⟪u, x⟫)⁻¹ • x from rfl, real_inner_smul_right,
        inv_mul_cancel₀ hux.ne', sub_self, mul_zero]
    have hzK : (⟨y - x₀_base, hy_orth⟩ : H) ∈ K := by show x₀_base + (y - x₀_base) ∈ C; simpa using hyC
    rw [hK_hull] at hzK
    have hsub_le : convexHull ℝ (K.extremePoints ℝ) ⊆ {z : H | f (x₀_base + (z : E)) ≤ 0} := by
      apply convexHull_min
      · intro z hz
        exact hfF (x₀_base + (z : E)) (Finset.mem_image.mpr ⟨z, hK_ext_fin.mem_toFinset.mpr hz, rfl⟩)
      · intro a ha b hb s t hs ht hst
        show f (x₀_base + (s • a + t • b : H).1) ≤ 0
        have heq : x₀_base + (s • a + t • b : H).1 =
            s • (x₀_base + (a : E)) + t • (x₀_base + (b : E)) := by
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
          have hx0 : x₀_base = (s + t) • x₀_base := by rw [hst, one_smul]
          conv_lhs => rw [hx0]
          rw [add_smul, smul_add, smul_add]; abel
        rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ha' : f (x₀_base + (a : E)) ≤ 0 := ha
        have hb' : f (x₀_base + (b : E)) ≤ 0 := hb
        nlinarith
    have hfy : f y ≤ 0 := by simpa using hsub_le hzK
    have hxy : x = ⟪u, x⟫ • y := by simp only [y, smul_smul, mul_inv_cancel₀ hux.ne', one_smul]
    rw [hxy, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hux.le hfy
  have hFspan : Submodule.span ℝ (F : Set E) = ⊤ := by
    rw [← hSpan]
    refine le_antisymm (Submodule.span_mono hFsub) (Submodule.span_le.mpr fun x hx => ?_)
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hux : 0 < ⟪u, x⟫ := hu_pos x hx hx0
    let y : E := (⟪u, x⟫)⁻¹ • x
    have hyC : y ∈ C := hC.2.2 _ (inv_nonneg.mpr hux.le) x hx
    have hy_orth : y - x₀_base ∈ H := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      rcases hw with ⟨a, rfl⟩
      rw [real_inner_smul_left, inner_sub_right, hx₀_inner,
        show y = (⟪u, x⟫)⁻¹ • x from rfl, real_inner_smul_right,
        inv_mul_cancel₀ hux.ne', sub_self, mul_zero]
    have hzK : (⟨y - x₀_base, hy_orth⟩ : H) ∈ K := by show x₀_base + (y - x₀_base) ∈ C; simpa using hyC
    rw [hK_hull] at hzK
    have hsub_span : convexHull ℝ (K.extremePoints ℝ) ⊆ {z : H | x₀_base + (z : E) ∈ Submodule.span ℝ (F : Set E)} := by
      apply convexHull_min
      · intro z hz
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨z, hK_ext_fin.mem_toFinset.mpr hz, rfl⟩)
      · intro a ha b hb s t hs ht hst
        show x₀_base + (s • a + t • b : H).1 ∈ Submodule.span ℝ (F : Set E)
        have heq : x₀_base + (s • a + t • b : H).1 =
            s • (x₀_base + (a : E)) + t • (x₀_base + (b : E)) := by
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
          have hx0 : x₀_base = (s + t) • x₀_base := by rw [hst, one_smul]
          conv_lhs => rw [hx0]
          rw [add_smul, smul_add, smul_add]; abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ s ha) (Submodule.smul_mem _ t hb)
    have hy_span : y ∈ Submodule.span ℝ (F : Set E) := by simpa using hsub_span hzK
    have hxy : x = ⟪u, x⟫ • y := by simp only [y, smul_smul, mul_inv_cancel₀ hux.ne', one_smul]
    rw [hxy]
    exact Submodule.smul_mem _ _ hy_span
  exact isPolyCone_of_closed_finset_gen hC hC_closed F hFsub hFspan hFgen_hull

/-- Main general theorem: any convex cone in a finite-dimensional real inner product space whose
2D affine sections are all polyhedral is a polyhedral cone. -/
private lemma isPolyCone_of_2d_sections_poly {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsCone C)
    (h2d : ∀ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 → IsPoly (C ∩ (P : Set E))) :
    IsPolyCone C := by
  let L : Submodule ℝ E :=
    { carrier := {x | x ∈ C ∧ -x ∈ C}
      add_mem' := fun {a b} ha hb => ⟨hC.2.1 a ha.1 b hb.1, by rw [neg_add]; exact hC.2.1 _ ha.2 _ hb.2⟩
      zero_mem' := ⟨hC.1, by simpa using hC.1⟩
      smul_mem' := fun c {a} ha => by
        by_cases hc : 0 ≤ c
        · exact ⟨hC.2.2 c hc a ha.1, by rw [← smul_neg]; exact hC.2.2 c hc (-a) ha.2⟩
        · push Not at hc
          have hnc : 0 ≤ -c := by linarith
          refine ⟨?_, ?_⟩
          · have : c • a = (-c) • (-a) := by rw [smul_neg, neg_smul, neg_neg]
            rw [this]; exact hC.2.2 (-c) hnc (-a) ha.2
          · have : -(c • a) = (-c) • a := by rw [neg_smul]
            rw [this]; exact hC.2.2 (-c) hnc a ha.1 }
  let C₁ : Set (Lᗮ) := {x : Lᗮ | (x : E) ∈ C}
  have hC₁_cone : IsCone C₁ :=
    ⟨hC.1, fun x hx y hy => hC.2.1 x hx y hy, fun c hc x hx => hC.2.2 c hc x hx⟩
  have hC₁_pointed : ∀ x ∈ C₁, -x ∈ C₁ → x = 0 := fun x hx hnx =>
    Subtype.ext (inner_self_eq_zero.mp (x.2 (x : E) ⟨hx, hnx⟩))
  let W : Submodule ℝ (Lᗮ) := Submodule.span ℝ C₁
  let C₂ : Set W := {x : W | (x : Lᗮ) ∈ C₁}
  have hC₂_cone : IsCone C₂ :=
    ⟨hC₁_cone.1, fun x hx y hy => hC₁_cone.2.1 x hx y hy, fun c hc x hx => hC₁_cone.2.2 c hc x hx⟩
  have hC₂_pointed : ∀ x ∈ C₂, -x ∈ C₂ → x = 0 := fun x hx hnx =>
    Subtype.ext (hC₁_pointed x.1 hx hnx)
  have hC₂_span : Submodule.span ℝ C₂ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hmem : ∀ z : Lᗮ, z ∈ Submodule.span ℝ C₁ → ∀ hz : z ∈ W, (⟨z, hz⟩ : W) ∈ Submodule.span ℝ C₂ := by
      intro z hz
      refine Submodule.span_induction (fun v hv _ => Submodule.subset_span hv)
        (fun _ => Submodule.zero_mem _)
        (fun a b ha hb iha ihb _ => Submodule.add_mem _ (iha ha) (ihb hb))
        (fun c a ha iha _ => Submodule.smul_mem _ c (iha ha)) hz
    exact hmem y.1 y.2 y.2
  let ι : W →ₗ[ℝ] E := Lᗮ.subtype.comp W.subtype
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hC₂_2d : ∀ P : AffineSubspace ℝ W, Module.finrank ℝ P.direction = 2 → IsPoly (C₂ ∩ (P : Set W)) := by
    intro P hP
    let P_E : AffineSubspace ℝ E := P.map ι.toAffineMap
    have hP_E_dir : Module.finrank ℝ P_E.direction = 2 := by
      rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
        finrank_map_of_injective ι hι_inj]
      exact hP
    have hpolyE := h2d P_E hP_E_dir
    have hpre : C₂ ∩ (P : Set W) = (fun x : W => (0 : E) + ι x) ⁻¹' (C ∩ (P_E : Set E)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, zero_add, SetLike.mem_coe, C₂, C₁, ι,
        LinearMap.comp_apply, Submodule.coe_subtype, P_E, AffineSubspace.mem_map,
        LinearMap.coe_toAffineMap]
      constructor
      · rintro ⟨hxC, hxP⟩; exact ⟨hxC, x, hxP, rfl⟩
      · rintro ⟨hxC, y, hyP, hyx⟩; exact ⟨hxC, (hι_inj hyx) ▸ hyP⟩
    rw [hpre]
    exact isPoly_preimage_add_linear hpolyE 0 ι
  obtain ⟨m, f, hfC₂⟩ := isPolyCone_pointed_full hC₂_cone hC₂_pointed hC₂_span hC₂_2d
  let projL : E →ₗ[ℝ] Lᗮ := Lᗮ.orthogonalProjectionOnto.toLinearMap
  let projW : Lᗮ →ₗ[ℝ] W := W.orthogonalProjectionOnto.toLinearMap
  let bW := Module.finBasis ℝ (Wᗮ)
  let kW := Module.finrank ℝ (Wᗮ)
  let g₁ : Fin m → E →ₗ[ℝ] ℝ := fun i => (f i).comp (projW.comp projL)
  let g₂ : Fin kW → E →ₗ[ℝ] ℝ := fun j => ((innerSL ℝ (bW j : Lᗮ)).toLinearMap).comp projL
  let g₃ : Fin kW → E →ₗ[ℝ] ℝ := fun j => -(((innerSL ℝ (bW j : Lᗮ)).toLinearMap).comp projL)
  refine ⟨m + (kW + kW), Fin.append g₁ (Fin.append g₂ g₃), ?_⟩
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  have hprojL_eq : x ∈ C ↔ projL x ∈ C₁ := by
    have hdecomp : x = (L.orthogonalProjectionOnto x : E) + (Lᗮ.orthogonalProjectionOnto x : E) :=
      (L.starProjection_add_starProjection_orthogonal x).symm
    have hLmem : (L.orthogonalProjectionOnto x : E) ∈ C ∧ -(L.orthogonalProjectionOnto x : E) ∈ C :=
      (L.orthogonalProjectionOnto x).2
    constructor
    · intro hx
      show (Lᗮ.orthogonalProjectionOnto x : E) ∈ C
      have heq : (Lᗮ.orthogonalProjectionOnto x : E) = x + -(L.orthogonalProjectionOnto x : E) := by
        calc (Lᗮ.orthogonalProjectionOnto x : E)
            = ((L.orthogonalProjectionOnto x : E) + (Lᗮ.orthogonalProjectionOnto x : E)) +
              -(L.orthogonalProjectionOnto x : E) := by abel
          _ = x + -(L.orthogonalProjectionOnto x : E) := by rw [← hdecomp]
      rw [heq]; exact hC.2.1 x hx _ hLmem.2
    · intro hpx
      rw [hdecomp]; exact hC.2.1 _ hLmem.1 _ hpx
  rw [hprojL_eq]
  constructor
  · intro hx i
    have hxW : projL x ∈ W := Submodule.subset_span hx
    have hpxW : projW (projL x) = ⟨projL x, hxW⟩ := by
      simpa [projW] using Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨projL x, hxW⟩ : W)
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · change Fin.append g₁ (Fin.append g₂ g₃) (Fin.castAdd (kW + kW) i₁) x ≤ 0
      rw [Fin.append_left]
      simp only [g₁, LinearMap.comp_apply, hpxW]
      have hmem : (⟨projL x, hxW⟩ : W) ∈ C₂ := hx
      rw [hfC₂, mem_iInter] at hmem
      exact hmem i₁
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) i₂
      · change Fin.append g₁ (Fin.append g₂ g₃) (Fin.natAdd m (Fin.castAdd kW j₁)) x ≤ 0
        rw [Fin.append_right, Fin.append_left]
        simp only [g₂, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        have horth : ⟪(bW j₁ : Lᗮ), projL x⟫ = 0 := by rw [real_inner_comm]; exact (bW j₁).2 _ hxW
        linarith
      · change Fin.append g₁ (Fin.append g₂ g₃) (Fin.natAdd m (Fin.natAdd kW j₂)) x ≤ 0
        rw [Fin.append_right, Fin.append_right]
        simp only [g₃, LinearMap.neg_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]
        have horth : ⟪(bW j₂ : Lᗮ), projL x⟫ = 0 := by rw [real_inner_comm]; exact (bW j₂).2 _ hxW
        linarith
  · intro hall
    have hxW : projL x ∈ W := by
      rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
      intro w hw
      have hw_eq : w = ∑ j : Fin kW, (bW.repr ⟨w, hw⟩ j) • (bW j : Lᗮ) := by
        have hrepr : (∑ j : Fin kW, (bW.repr ⟨w, hw⟩ j) • bW j : Wᗮ) = ⟨w, hw⟩ := bW.sum_repr ⟨w, hw⟩
        have hval : ((∑ j : Fin kW, (bW.repr ⟨w, hw⟩ j) • bW j : Wᗮ) : Lᗮ) = w :=
          congrArg Subtype.val hrepr
        rw [AddSubmonoidClass.coe_finsetSum] at hval
        exact hval.symm
      rw [hw_eq, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_smul_left]
      have h1 : ⟪(bW j : Lᗮ), projL x⟫ ≤ 0 := by
        have := hall (Fin.natAdd m (Fin.castAdd kW j))
        rw [Fin.append_right, Fin.append_left] at this
        simpa [g₂] using this
      have h2 : -⟪(bW j : Lᗮ), projL x⟫ ≤ 0 := by
        have := hall (Fin.natAdd m (Fin.natAdd kW j))
        rw [Fin.append_right, Fin.append_right] at this
        simpa [g₃] using this
      have heq : ⟪(bW j : Lᗮ), projL x⟫ = 0 := by linarith
      rw [heq, mul_zero]
    have hpxW : projW (projL x) = ⟨projL x, hxW⟩ := by
      simpa [projW] using Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨projL x, hxW⟩ : W)
    have hmem : (⟨projL x, hxW⟩ : W) ∈ C₂ := by
      rw [hfC₂, mem_iInter]
      intro i₁
      have := hall (Fin.castAdd (kW + kW) i₁)
      rw [Fin.append_left] at this
      simpa [g₁, hpxW] using this
    exact hmem

end OMA.P_mo_196467

theorem OMA.solution : type_of% @OMA.S_mo_196467.main := by
  intro n C hC
  have hC' : OMA.P_mo_196467.IsCone C := hC
  constructor
  · intro hpoly P _
    exact OMA.P_mo_196467.isPolyCone_forward hpoly P
  · intro h2d
    exact OMA.P_mo_196467.isPolyCone_of_2d_sections_poly hC' h2d
