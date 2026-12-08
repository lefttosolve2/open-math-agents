import OMAStatements.S_mo_486646

namespace OMA.MO486646

open scoped Classical
open Filter Topology


/-- Indicator of a finset, real-valued. -/
noncomputable def ind {G : Type} (S : Finset G) (y : G) : ℝ := if y ∈ S then 1 else 0

/-- The Dirac function at `x`, as an element of `ℓ¹(G)`. -/
noncomputable def dirac {G : Type} (x : G) : lp (fun _ : G => ℝ) 1 := lp.single 1 x (1 : ℝ)

/-- The set of vectors `(δ_{g_i x} - δ_x)_i` in `ι → ℓ¹(G)`. -/
def diffSet {G : Type} [Group G] {ι : Type} (g : ι → G) : Set (ι → lp (fun _ : G => ℝ) 1) :=
  Set.range (fun x : G => fun i => dirac (g i * x) - dirac x)

/-- `v = (g_i φ - φ)_i` for a finitely supported probability density `φ`. -/
def IsTransDiff {G : Type} [Group G] {ι : Type} (g : ι → G) (v : ι → lp (fun _ : G => ℝ) 1) :
    Prop :=
  ∃ (S : Finset G) (φ : G → ℝ), (∀ x, 0 ≤ φ x) ∧ (∀ x, x ∉ S → φ x = 0) ∧ ∑ x ∈ S, φ x = 1 ∧
    ∀ i y, v i y = φ ((g i)⁻¹ * y) - φ y


lemma card_eq_sum_ind {G : Type} (F U : Finset G) (hF : F ⊆ U) :
    (F.card : ℝ) = ∑ y ∈ U, ind F y := by
  unfold ind
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF]

lemma ind_image_mul {G : Type} [Group G] (F : Finset G) (g y : G) :
    ind (F.image (g * ·)) y = ind F (g⁻¹ * y) := by
  unfold ind
  have h : y ∈ F.image (g * ·) ↔ g⁻¹ * y ∈ F := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨g⁻¹ * y, h, by simp⟩
  by_cases hy : g⁻¹ * y ∈ F
  · rw [if_pos (h.mpr hy), if_pos hy]
  · rw [if_neg (fun h' => hy (h.mp h')), if_neg hy]

lemma card_symmDiff_translate {G : Type} [Group G] (F U : Finset G) (g : G) (hF : F ⊆ U)
    (hgF : F.image (g * ·) ⊆ U) :
    ((symmDiff F (F.image (g * ·))).card : ℝ) = ∑ y ∈ U, |ind F (g⁻¹ * y) - ind F y| := by
  have hU : symmDiff F (F.image (g * ·)) ⊆ U := by
    intro y hy
    rw [Finset.mem_symmDiff] at hy
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hF h1
    · exact hgF h1
  rw [card_eq_sum_ind _ U hU]
  apply Finset.sum_congr rfl
  intro y _
  rw [← ind_image_mul F g y]
  unfold ind
  by_cases h1 : y ∈ F
  · by_cases h2 : g⁻¹ * y ∈ F
    · simp [Finset.mem_symmDiff, h1, h2]
    · simp [Finset.mem_symmDiff, h1, h2]
  · by_cases h2 : g⁻¹ * y ∈ F
    · simp [Finset.mem_symmDiff, h1, h2]
    · simp [Finset.mem_symmDiff, h1, h2]


namespace W1

/-- A bounded real function as an element of `ℓ^∞(G)`. -/
noncomputable def mk {G : Type} (f : G → ℝ) (K : ℝ) (hf : ∀ y, |f y| ≤ K) :
    lp (fun _ : G => ℝ) ⊤ :=
  ⟨f, memℓp_infty_iff.2 ⟨K, by
    rintro _ ⟨y, rfl⟩
    simpa [Real.norm_eq_abs] using hf y⟩⟩

lemma mk_apply {G : Type} (f : G → ℝ) (K : ℝ) (hf : ∀ y, |f y| ≤ K) (y : G) :
    (mk f K hf) y = f y := rfl

end W1

lemma mean_contra {G : Type} [Group G] (hG : OMA.S_mo_486646.IsAmenable G) {ι : Type} [Fintype ι]
    (g : ι → G) (ψ : ι → G → ℝ) (C : ℝ) (hψ : ∀ i y, |ψ i y| ≤ C) (u : ℝ) (hu : 0 < u)
    (h : ∀ y, u < ∑ i, (ψ i (g i * y) - ψ i y)) : False := by
  obtain ⟨m, h1, hpos, hinv⟩ := hG
  set a : ι → lp (fun _ : G => ℝ) ⊤ := fun i => W1.mk (ψ i) C (hψ i) with ha
  set b : ι → lp (fun _ : G => ℝ) ⊤ :=
    fun i => W1.mk (fun y => ψ i (g i * y)) C (fun y => hψ i _) with hb
  set one : lp (fun _ : G => ℝ) ⊤ := W1.mk (fun _ : G => (1 : ℝ)) 1 (fun _ => by simp) with hone_def
  have hab : ∀ i, m (b i) = m (a i) := by
    intro i
    symm
    apply hinv (g i) (b i) (a i)
    intro x
    show ψ i x = ψ i (g i * ((g i)⁻¹ * x))
    rw [mul_inv_cancel_left]
  have hone : m one = 1 := h1 one (fun x => rfl)
  set H : lp (fun _ : G => ℝ) ⊤ := (∑ i, (b i - a i)) - u • one with hH_def
  have hH : ∀ y, 0 ≤ H y := by
    intro y
    have hy : H y = ∑ i, (ψ i (g i * y) - ψ i y) - u := by
      rw [hH_def, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have hsum : ∀ i ∈ Finset.univ, (⇑(b i - a i)) y = ψ i (g i * y) - ψ i y := by
        intro i _
        rw [lp.coeFn_sub, Pi.sub_apply]
        rfl
      rw [Finset.sum_congr rfl hsum]
      have h1y : one y = 1 := rfl
      rw [h1y, mul_one]
    have := h y
    linarith
  have hmH := hpos H hH
  have hm : m H = -u := by
    rw [hH_def, map_sub, map_sum, map_smul, hone, smul_eq_mul, mul_one]
    have hz : ∀ i ∈ Finset.univ, m (b i - a i) = 0 := by
      intro i _
      rw [map_sub, hab i, sub_self]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, zero_sub]
  linarith


lemma zero_mem_closure {G : Type} [Group G] (hG : OMA.S_mo_486646.IsAmenable G) {ι : Type}
    [Fintype ι] (g : ι → G) :
    (0 : ι → lp (fun _ : G => ℝ) 1) ∈ closure (convexHull ℝ (diffSet g)) := by
  by_contra hz
  obtain ⟨f, u, hfu, hb⟩ := _root_.geometric_hahn_banach_point_closed
    ((convex_convexHull ℝ (diffSet g)).closure) isClosed_closure hz
  have hu : 0 < u := by simpa using hfu
  have hnorm : ∀ z : G, ‖dirac z‖ = 1 := by
    intro z
    unfold dirac
    rw [lp.norm_single (by norm_num)]
    simp
  refine mean_contra hG g (fun i z => f (Pi.single i (dirac z))) ‖f‖ ?_ u hu ?_
  · intro i z
    have h1 := f.le_opNorm (Pi.single i (dirac z))
    rw [Pi.norm_single, hnorm, mul_one, Real.norm_eq_abs] at h1
    exact h1
  · intro y
    have hmem : (fun i => dirac (g i * y) - dirac y) ∈ closure (convexHull ℝ (diffSet g)) :=
      subset_closure (subset_convexHull ℝ _ ⟨y, rfl⟩)
    have h2 := hb _ hmem
    have h3 : (fun i => dirac (g i * y) - dirac y) =
        ∑ i, Pi.single i (dirac (g i * y) - dirac y) :=
      (Finset.univ_sum_single _).symm
    rw [h3, map_sum] at h2
    simp only [Pi.single_sub, map_sub] at h2
    exact h2


namespace W3

lemma dirac_apply {G : Type} (x y : G) : (dirac x : G → ℝ) y = if y = x then 1 else 0 := by
  unfold dirac
  rw [lp.single_apply]
  simp [Pi.single_apply]

lemma convex_transDiff {G : Type} [Group G] {ι : Type} (g : ι → G) :
    Convex ℝ {v | IsTransDiff g v} := by
  intro v₁ h₁ v₂ h₂ a b ha hb hab
  have h₁' : IsTransDiff g v₁ := h₁
  have h₂' : IsTransDiff g v₂ := h₂
  obtain ⟨S₁, φ₁, hp₁, hz₁, hs₁, hv₁⟩ := h₁'
  obtain ⟨S₂, φ₂, hp₂, hz₂, hs₂, hv₂⟩ := h₂'
  show IsTransDiff g (a • v₁ + b • v₂)
  refine ⟨S₁ ∪ S₂, fun x => a * φ₁ x + b * φ₂ x, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hp₁ x
    have := hp₂ x
    positivity
  · intro x hx
    simp only [Finset.mem_union, not_or] at hx
    show a * φ₁ x + b * φ₂ x = 0
    rw [hz₁ x hx.1, hz₂ x hx.2]
    ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e1 : ∑ x ∈ S₁ ∪ S₂, φ₁ x = ∑ x ∈ S₁, φ₁ x := by
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro x _ hx
      exact hz₁ x hx
    have e2 : ∑ x ∈ S₁ ∪ S₂, φ₂ x = ∑ x ∈ S₂, φ₂ x := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ hx
      exact hz₂ x hx
    rw [e1, e2, hs₁, hs₂]
    linarith
  · intro i y
    simp only [Pi.add_apply, Pi.smul_apply, lp.coeFn_add, lp.coeFn_smul, smul_eq_mul]
    rw [hv₁ i y, hv₂ i y]
    ring

end W3

lemma convexHull_diffSet_subset {G : Type} [Group G] {ι : Type} (g : ι → G) :
    convexHull ℝ (diffSet g) ⊆ {v | IsTransDiff g v} := by
  apply convexHull_min _ (W3.convex_transDiff g)
  rintro v ⟨x, rfl⟩
  show IsTransDiff g _
  refine ⟨{x}, fun y => if y = x then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases h : y = x
    · simp [h]
    · simp [h]
  · intro y hy
    simp only [Finset.mem_singleton] at hy
    simp [hy]
  · simp
  · intro i y
    simp only [lp.coeFn_sub, Pi.sub_apply, W3.dirac_apply]
    rw [inv_mul_eq_iff_eq_mul]

lemma reiter {G : Type} [Group G] (hG : OMA.S_mo_486646.IsAmenable G) {ι : Type} [Fintype ι]
    (g : ι → G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset G) (φ : G → ℝ), (∀ x, 0 ≤ φ x) ∧ (∀ x, x ∉ S → φ x = 0) ∧
      ∑ x ∈ S, φ x = 1 ∧ ∀ i (U : Finset G), ∑ y ∈ U, |φ ((g i)⁻¹ * y) - φ y| < ε := by
  have h0 := zero_mem_closure hG g
  rw [Metric.mem_closure_iff] at h0
  obtain ⟨v, hv, hd⟩ := h0 ε hε
  have hv' : IsTransDiff g v := convexHull_diffSet_subset g hv
  obtain ⟨S, φ, hp, hz, hs, hφ⟩ := hv'
  refine ⟨S, φ, hp, hz, hs, ?_⟩
  intro i U
  rw [dist_zero_left] at hd
  have h1 := lp.sum_rpow_le_norm_rpow (p := 1) (by simp) (v i) U
  simp only [ENNReal.toReal_one, Real.rpow_one] at h1
  have key : ∑ y ∈ U, |φ ((g i)⁻¹ * y) - φ y| ≤ ‖v i‖ := by
    calc ∑ y ∈ U, |φ ((g i)⁻¹ * y) - φ y| = ∑ y ∈ U, ‖(v i) y‖ := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hφ i y, Real.norm_eq_abs]
      _ ≤ ‖v i‖ := h1
  have h2 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
  linarith


namespace W4

lemma ind_mem {G : Type} {S : Finset G} {y : G} (h : y ∈ S) : ind S y = 1 := by
  simp [ind, h]

lemma ind_out {G : Type} {S : Finset G} {y : G} (h : y ∉ S) : ind S y = 0 := by
  simp [ind, h]

lemma pt {G : Type} (S : Finset G) (φ : G → ℝ) (a : ℝ) (ha : 0 < a)
    (hle : ∀ x ∈ S, a ≤ φ x) (hzero : ∀ x, x ∉ S → φ x = 0) (u y : G) :
    |φ u - φ y| = a * |ind S u - ind S y| + |(φ u - a * ind S u) - (φ y - a * ind S y)| := by
  by_cases hu : u ∈ S
  · by_cases hy : y ∈ S
    · have h2 : |ind S u - ind S y| = 0 := by
        rw [ind_mem hu, ind_mem hy]
        norm_num
      have h3 : (φ u - a * ind S u) - (φ y - a * ind S y) = φ u - φ y := by
        rw [ind_mem hu, ind_mem hy]
        ring
      rw [h2, h3]
      ring
    · have hu' := hle u hu
      have hy' := hzero y hy
      have h1 : |φ u - φ y| = φ u - φ y := abs_of_nonneg (by linarith)
      have h2 : |ind S u - ind S y| = 1 := by
        rw [ind_mem hu, ind_out hy]
        norm_num
      have h3 : |(φ u - a * ind S u) - (φ y - a * ind S y)| =
          (φ u - a * ind S u) - (φ y - a * ind S y) := by
        apply abs_of_nonneg
        rw [ind_mem hu, ind_out hy]
        linarith
      rw [h1, h2, h3, ind_mem hu, ind_out hy]
      ring
  · by_cases hy : y ∈ S
    · have hu' := hzero u hu
      have hy' := hle y hy
      have h1 : |φ u - φ y| = -(φ u - φ y) := abs_of_nonpos (by linarith)
      have h2 : |ind S u - ind S y| = 1 := by
        rw [ind_out hu, ind_mem hy]
        norm_num
      have h3 : |(φ u - a * ind S u) - (φ y - a * ind S y)| =
          -((φ u - a * ind S u) - (φ y - a * ind S y)) := by
        apply abs_of_nonpos
        rw [ind_out hu, ind_mem hy]
        linarith
      rw [h1, h2, h3, ind_out hu, ind_mem hy]
      ring
    · rw [ind_out hu, ind_out hy, hzero u hu, hzero y hy]
      norm_num

lemma no_zero {G : Type} [Group G] {ι : Type} [Fintype ι] (g : ι → G) (U : Finset G) (δ : ℝ)
    (φ : G → ℝ) (h : ∀ x, φ x = 0)
    (hlt : ∑ i, ∑ y ∈ U, |φ ((g i)⁻¹ * y) - φ y| < δ * ∑ y ∈ U, φ y) : False := by
  simp [h] at hlt

end W4

lemma layer {G : Type} [Group G] {ι : Type} [Fintype ι] (g : ι → G) (U : Finset G) (δ : ℝ) :
    ∀ (n : ℕ) (S : Finset G) (φ : G → ℝ), S.card ≤ n → S ⊆ U → (∀ i, S.image (g i * ·) ⊆ U) →
      (∀ x ∈ S, 0 < φ x) → (∀ x, x ∉ S → φ x = 0) →
      ∑ i, ∑ y ∈ U, |φ ((g i)⁻¹ * y) - φ y| < δ * ∑ y ∈ U, φ y →
      ∃ F : Finset G, F.Nonempty ∧
        ∑ i, ((symmDiff F (F.image (g i * ·))).card : ℝ) < δ * F.card := by
  intro n
  induction n with
  | zero =>
    intro S φ hcard hSU hSg hpos hzero hlt
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact (W4.no_zero g U δ φ (fun x => hzero x (by simp [hS])) hlt).elim
  | succ n ih =>
    intro S φ hcard hSU hSg hpos hzero hlt
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact (W4.no_zero g U δ φ (fun x => hzero x (by simp [hS])) hlt).elim
    · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image S φ hS
      have ha : 0 < φ x₀ := hpos x₀ hx₀
      set a : ℝ := φ x₀ with ha_def
      have hpt : ∀ i y, |φ ((g i)⁻¹ * y) - φ y| =
          a * |ind S ((g i)⁻¹ * y) - ind S y| +
          |(φ ((g i)⁻¹ * y) - a * ind S ((g i)⁻¹ * y)) - (φ y - a * ind S y)| :=
        fun i y => W4.pt S φ a ha hmin hzero _ _
      have hL : ∑ i, ∑ y ∈ U, |φ ((g i)⁻¹ * y) - φ y| =
          a * (∑ i, ∑ y ∈ U, |ind S ((g i)⁻¹ * y) - ind S y|) +
          ∑ i, ∑ y ∈ U,
            |(φ ((g i)⁻¹ * y) - a * ind S ((g i)⁻¹ * y)) - (φ y - a * ind S y)| := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        exact hpt i y
      have hM : ∑ y ∈ U, φ y = a * (∑ y ∈ U, ind S y) + ∑ y ∈ U, (φ y - a * ind S y) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        ring
      rw [hL, hM] at hlt
      by_cases hc : ∑ i, ∑ y ∈ U, |ind S ((g i)⁻¹ * y) - ind S y| < δ * ∑ y ∈ U, ind S y
      · refine ⟨S, hS, ?_⟩
        have hsd : ∑ i, ((symmDiff S (S.image (g i * ·))).card : ℝ) =
            ∑ i, ∑ y ∈ U, |ind S ((g i)⁻¹ * y) - ind S y| :=
          Finset.sum_congr rfl (fun i _ => card_symmDiff_translate S U (g i) hSU (hSg i))
        rw [hsd, card_eq_sum_ind S U hSU]
        exact hc
      · have hc' := not_lt.mp hc
        have hm := mul_le_mul_of_nonneg_left hc' ha.le
        refine ih (S.filter (fun x => a < φ x)) (fun y => φ y - a * ind S y) ?_ ?_ ?_ ?_ ?_ ?_
        · have hss : S.filter (fun x => a < φ x) ⊂ S :=
            Finset.filter_ssubset.mpr ⟨x₀, hx₀, lt_irrefl _⟩
          have := Finset.card_lt_card hss
          omega
        · exact (Finset.filter_subset _ _).trans hSU
        · intro i
          exact (Finset.image_subset_image (Finset.filter_subset _ _)).trans (hSg i)
        · intro x hx
          rw [Finset.mem_filter] at hx
          show 0 < φ x - a * ind S x
          rw [W4.ind_mem hx.1]
          linarith [hx.2]
        · intro x hx
          show φ x - a * ind S x = 0
          by_cases hxS : x ∈ S
          · have h1 : ¬ a < φ x := fun h => hx (Finset.mem_filter.mpr ⟨hxS, h⟩)
            have h2 := hmin x hxS
            rw [W4.ind_mem hxS]
            linarith [not_lt.mp h1]
          · rw [W4.ind_out hxS, hzero x hxS]
            ring
        · show ∑ i, ∑ y ∈ U,
              |(φ ((g i)⁻¹ * y) - a * ind S ((g i)⁻¹ * y)) - (φ y - a * ind S y)| <
            δ * ∑ y ∈ U, (φ y - a * ind S y)
          have hexp : δ * (a * (∑ y ∈ U, ind S y) + ∑ y ∈ U, (φ y - a * ind S y)) =
              a * (δ * ∑ y ∈ U, ind S y) + δ * ∑ y ∈ U, (φ y - a * ind S y) := by
            ring
          rw [hexp] at hlt
          linarith


lemma folner_set {G : Type} [Group G] (hG : OMA.S_mo_486646.IsAmenable G) (T : Finset G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ T, ((symmDiff F (F.image (g * ·))).card : ℝ) < ε * F.card := by
  have hc : (0 : ℝ) < T.card + 1 := by positivity
  obtain ⟨S, φ, hφ0, hφS, hφ1, hφε⟩ :=
    reiter hG (fun t : T => (t : G)) (ε / (T.card + 1)) (div_pos hε hc)
  set Sp := S.filter (fun x => 0 < φ x) with hSp
  set U := Sp ∪ T.biUnion (fun t => Sp.image (t * ·)) with hU
  have hSpU : Sp ⊆ U := Finset.subset_union_left
  have himU : ∀ i : T, Sp.image ((i : G) * ·) ⊆ U := by
    intro i
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    exact Finset.subset_biUnion_of_mem (fun t => Sp.image (t * ·)) i.2
  have hpos : ∀ x ∈ Sp, 0 < φ x := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hzero : ∀ x, x ∉ Sp → φ x = 0 := by
    intro x hx
    by_cases hxS : x ∈ S
    · have hn : ¬ 0 < φ x := by
        intro h
        exact hx (Finset.mem_filter.mpr ⟨hxS, h⟩)
      exact le_antisymm (not_lt.mp hn) (hφ0 x)
    · exact hφS x hxS
  have hmass : ∑ y ∈ U, φ y = 1 := by
    have h1 : ∑ y ∈ Sp, φ y = ∑ y ∈ U, φ y := by
      apply Finset.sum_subset hSpU
      intro x _ hx
      exact hzero x hx
    have h2 : ∑ y ∈ Sp, φ y = ∑ y ∈ S, φ y := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      exact hzero x hx
    rw [← h1, h2, hφ1]
  have hmain : ∑ i : T, ∑ y ∈ U, |φ ((i : G)⁻¹ * y) - φ y| < ε * ∑ y ∈ U, φ y := by
    rw [hmass, mul_one]
    have hle : ∑ i : T, ∑ y ∈ U, |φ ((i : G)⁻¹ * y) - φ y| ≤ ∑ _i : T, ε / (T.card + 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_lt (hφε i U)
    have hconst : ∑ _i : T, ε / (T.card + 1) = T.card * (ε / (T.card + 1)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hlt : (T.card : ℝ) * (ε / (T.card + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hc]
      nlinarith
    linarith
  obtain ⟨F, hFne, hF⟩ :=
    layer (fun t : T => (t : G)) U ε Sp.card Sp φ le_rfl hSpU himU hpos hzero hmain
  refine ⟨F, hFne, ?_⟩
  intro g hg
  have hterm := Finset.single_le_sum
    (f := fun i : T => ((symmDiff F (F.image ((i : G) * ·))).card : ℝ))
    (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨g, hg⟩ : T))
  exact lt_of_le_of_lt hterm hF


theorem folner_net (G : Type) [Group G] (hG : OMA.S_mo_486646.IsAmenable G) :
    OMA.S_mo_486646.HasFolnerNet G := by
  have key : ∀ j : Finset G × ℕ, ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ j.1, ((symmDiff F (F.image (g * ·))).card : ℝ) < (1 / ((j.2 : ℝ) + 1)) * F.card :=
    fun j => folner_set hG j.1 _ (by positivity)
  choose F hFne hF using key
  refine ⟨Finset G × ℕ, inferInstance, inferInstance, inferInstance, F, hFne, ?_⟩
  intro g
  rw [tendsto_order]
  constructor
  · intro a ha
    refine Filter.Eventually.of_forall (fun j => ?_)
    have h0 : (0 : ℝ) ≤ ((symmDiff (F j) ((F j).image (g * ·))).card : ℝ) / ((F j).card : ℝ) := by
      positivity
    linarith
  · intro a ha
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
    filter_upwards [Filter.eventually_ge_atTop (({g}, N) : Finset G × ℕ)] with j hj
    have hj' := Prod.mk_le_mk.mp hj
    have hg : g ∈ j.1 := hj'.1 (Finset.mem_singleton_self g)
    have hn : (N : ℝ) ≤ j.2 := by exact_mod_cast hj'.2
    have hpos : (0 : ℝ) < (F j).card := by exact_mod_cast (hFne j).card_pos
    rw [div_lt_iff₀ hpos]
    have hle : (1 : ℝ) / ((j.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    calc ((symmDiff (F j) ((F j).image (g * ·))).card : ℝ)
        < (1 / ((j.2 : ℝ) + 1)) * (F j).card := hF j g hg
      _ ≤ a * (F j).card := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        linarith

end OMA.MO486646

theorem OMA.solution : type_of% @OMA.S_mo_486646.main := by
  intro G _ hG
  exact OMA.MO486646.folner_net G hG
