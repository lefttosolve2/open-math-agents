import OMAReductions.R_Erdos101_erdos_101_R32

/-!
# Intrinsic `(Ends, IntPts)` decomposition and strict quadratic potential convexity

On any four-point line `L` of `S`, write `F = S.filter (· ∈ L)` (`|F| = 4`) along an affine
parametrization `AffineMap.lineMap a b r` (`a ≠ b`), sort the four parameter values
`r₀ < r₁ < r₂ < r₃`, and take `Ends L = {p₀, p₃}` and `IntPts L = {p₁, p₂}`. Each interior point
`q ∈ {p₁, p₂}` satisfies `q = AffineMap.lineMap p₀ p₃ t` with `t = (r - r₀) / (r₃ - r₀) ∈ (0, 1)`.
By strict convexity of `x ↦ ‖x - c‖²`, every `q ∈ IntPts L` lies strictly below
`max ‖p₀ - c‖² ‖p₃ - c‖²` for every center `c ∈ ℝ²`.
-/

namespace EndpointInteriorSplit

open EuclideanGeometry Finset
open scoped Classical

lemma lineMap_coord (a b : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap a b t i = (1 - t) * a i + t * b i := by
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma quad_strict_convex {e₀ e₁ c : ℝ²} (hne : e₀ ≠ e₁) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q := AffineMap.lineMap e₀ e₁ t
    (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
      max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
          ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2) := by
  intro q
  have hdiff_pos : 0 < (e₀ 0 - e₁ 0) ^ 2 + (e₀ 1 - e₁ 1) ^ 2 := by
    by_contra hle
    have h0 : (e₀ 0 - e₁ 0) ^ 2 + (e₀ 1 - e₁ 1) ^ 2 = 0 := by nlinarith [sq_nonneg (e₀ 0 - e₁ 0), sq_nonneg (e₀ 1 - e₁ 1)]
    have hx : e₀ 0 = e₁ 0 := by
      have : (e₀ 0 - e₁ 0) ^ 2 = 0 := by nlinarith [sq_nonneg (e₀ 1 - e₁ 1)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hy : e₀ 1 = e₁ 1 := by
      have : (e₀ 1 - e₁ 1) ^ 2 = 0 := by nlinarith [sq_nonneg (e₀ 0 - e₁ 0)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    apply hne
    ext i
    fin_cases i
    · exact hx
    · exact hy
  have hq0 : q 0 = (1 - t) * e₀ 0 + t * e₁ 0 := lineMap_coord e₀ e₁ t 0
  have hq1 : q 1 = (1 - t) * e₀ 1 + t * e₁ 1 := lineMap_coord e₀ e₁ t 1
  have hid :
      (1 - t) * ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2) +
        t * ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2) -
        ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) =
        t * (1 - t) * ((e₀ 0 - e₁ 0) ^ 2 + (e₀ 1 - e₁ 1) ^ 2) := by
    rw [hq0, hq1]
    ring
  have hgap : 0 < t * (1 - t) * ((e₀ 0 - e₁ 0) ^ 2 + (e₀ 1 - e₁ 1) ^ 2) :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hdiff_pos
  set M := max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2) ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2)
  have hM0 : (e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2 ≤ M := le_max_left _ _
  have hM1 : (e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2 ≤ M := le_max_right _ _
  nlinarith

lemma line_split_exists {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ E I : Finset ℝ²,
      E.card = 2 ∧ I.card = 2 ∧ Disjoint E I ∧
      E ∪ I = S.filter (fun p => p ∈ L) ∧
      ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ E = {e₀, e₁} ∧
        (∀ q ∈ I, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) ∧
        (∀ c q : ℝ², q ∈ I →
          (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
            max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2)) := by
  have hF4 : (S.filter (fun p => p ∈ L)).card = 4 := OMA.R_Erdos101_erdos_101_R32.four_points hL
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  let F : Finset ℝ² := S.filter (fun p => p ∈ line[ℝ, a, b])
  have hcoord_ex : ∀ p ∈ F, ∃ r : ℝ, AffineMap.lineMap a b r = p := fun p hp =>
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2
  let coord : ℝ² → ℝ := fun p =>
    if h : ∃ r : ℝ, AffineMap.lineMap a b r = p then Classical.choose h else 0
  have hcoord_spec : ∀ p ∈ F, AffineMap.lineMap a b (coord p) = p := by
    intro p hp
    dsimp only [coord]
    rw [dif_pos (hcoord_ex p hp)]
    exact Classical.choose_spec (hcoord_ex p hp)
  have hcoord_inj : Set.InjOn coord (F : Set ℝ²) := by
    intro p hp q hq heq
    calc p = AffineMap.lineMap a b (coord p) := (hcoord_spec p hp).symm
      _ = AffineMap.lineMap a b (coord q) := by rw [heq]
      _ = q := hcoord_spec q hq
  let R : Finset ℝ := F.image coord
  have hR4 : R.card = 4 := (Finset.card_image_of_injOn hcoord_inj).trans hF4
  let emb : Fin 4 ↪o ℝ := R.orderEmbOfFin hR4
  let pt : Fin 4 → ℝ² := fun k =>
    Classical.choose (Finset.mem_image.mp (R.orderEmbOfFin_mem hR4 k))
  have hpt_F : ∀ k : Fin 4, pt k ∈ F := fun k =>
    (Classical.choose_spec (Finset.mem_image.mp (R.orderEmbOfFin_mem hR4 k))).1
  have hpt_coord : ∀ k : Fin 4, coord (pt k) = emb k := fun k =>
    (Classical.choose_spec (Finset.mem_image.mp (R.orderEmbOfFin_mem hR4 k))).2
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    apply emb.injective
    rw [← hpt_coord i, ← hpt_coord j, hij]
  let P4 : Finset ℝ² := Finset.univ.image pt
  have hP4_sub : P4 ⊆ F := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact hpt_F k
  have hP4_card : P4.card = 4 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  have hP4_eq : P4 = F := Finset.eq_of_subset_of_card_le hP4_sub (by rw [hP4_card, hF4])
  let E : Finset ℝ² := {pt 0, pt 3}
  let I : Finset ℝ² := {pt 1, pt 2}
  have h03 : pt 0 ≠ pt 3 := fun h => by have := hpt_inj h; exact (by decide : (0 : Fin 4) ≠ 3) this
  have h12 : pt 1 ≠ pt 2 := fun h => by have := hpt_inj h; exact (by decide : (1 : Fin 4) ≠ 2) this
  have hE2 : E.card = 2 := Finset.card_pair h03
  have hI2 : I.card = 2 := Finset.card_pair h12
  have hdisj : Disjoint E I := by
    refine Finset.disjoint_left.mpr fun p hpE hpI => ?_
    simp only [E, I, Finset.mem_insert, Finset.mem_singleton] at hpE hpI
    rcases hpE with rfl | rfl <;> rcases hpI with h | h <;> exact absurd (hpt_inj h) (by decide)
  have hunion : E ∪ I = F := by
    rw [← hP4_eq]
    ext p
    simp only [E, I, P4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr rfl)
  have hbetween : ∀ q ∈ I, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap (pt 0) (pt 3) t = q := by
    intro q hq
    have hk_eq : ∃ k : Fin 4, 0 < k ∧ k < 3 ∧ q = pt k := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact ⟨1, by decide, by decide, rfl⟩
      · exact ⟨2, by decide, by decide, rfl⟩
    obtain ⟨k, h0k, hk3, rfl⟩ := hk_eq
    have h0k_r : emb 0 < emb k := emb.strictMono h0k
    have hk3_r : emb k < emb 3 := emb.strictMono hk3
    have h03_r : emb 0 < emb 3 := h0k_r.trans hk3_r
    let t : ℝ := (emb k - emb 0) / (emb 3 - emb 0)
    have ht0 : 0 < t := div_pos (sub_pos.mpr h0k_r) (sub_pos.mpr h03_r)
    have ht1 : t < 1 := (div_lt_one (sub_pos.mpr h03_r)).mpr (sub_lt_sub_right hk3_r _)
    refine ⟨t, ht0, ht1, ?_⟩
    have hlm0 := (hcoord_spec (pt 0) (hpt_F 0)).symm
    have hlmk := (hcoord_spec (pt k) (hpt_F k)).symm
    have hlm3 := (hcoord_spec (pt 3) (hpt_F 3)).symm
    rw [hpt_coord 0] at hlm0
    rw [hpt_coord k] at hlmk
    rw [hpt_coord 3] at hlm3
    ext i
    have h0i : (pt 0) i = (1 - emb 0) * a i + emb 0 * b i := by
      simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v i) hlm0
    have hki : (pt k) i = (1 - emb k) * a i + emb k * b i := by
      simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v i) hlmk
    have h3i : (pt 3) i = (1 - emb 3) * a i + emb 3 * b i := by
      simpa only [lineMap_coord] using congrArg (fun v : ℝ² => v i) hlm3
    rw [lineMap_coord]
    simp only [h0i, hki, h3i, t]
    have hne0 : emb 3 - emb 0 ≠ 0 := sub_ne_zero.mpr h03_r.ne'
    field_simp [hne0]
    ring
  refine ⟨E, I, hE2, hI2, hdisj, hunion, pt 0, pt 3, h03, rfl, hbetween, fun c q hq => ?_⟩
  obtain ⟨t, ht0, ht1, rfl⟩ := hbetween q hq
  exact quad_strict_convex h03 ht0 ht1

end EndpointInteriorSplit

open EuclideanGeometry Finset EndpointInteriorSplit
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R32.H1 := by
  intro S B hB
  let Ends : AffineSubspace ℝ ℝ² → Finset ℝ² :=
    fun L => if h : L ∈ B then (line_split_exists (hB L h)).choose else ∅
  let IntPts : AffineSubspace ℝ ℝ² → Finset ℝ² :=
    fun L => if h : L ∈ B then (line_split_exists (hB L h)).choose_spec.choose else ∅
  refine ⟨Ends, IntPts, fun L hL => ?_⟩
  dsimp only [Ends, IntPts]
  simp only [dif_pos hL]
  exact (line_split_exists (hB L hL)).choose_spec.choose_spec
