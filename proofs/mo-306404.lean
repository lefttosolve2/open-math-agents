import OMAStatements.S_mo_306404

namespace S_mo_306404_Proof

open OMA.S_mo_306404

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def pt (a b c : ℝ) : R3 :=
  WithLp.toLp 2 ![a, b, c]

@[simp] private lemma pt_0 (a b c : ℝ) : pt a b c 0 = a := rfl
@[simp] private lemma pt_1 (a b c : ℝ) : pt a b c 1 = b := rfl
@[simp] private lemma pt_2 (a b c : ℝ) : pt a b c 2 = c := rfl

private lemma inner_R3 (x y : R3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_R3 (x : R3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_R3 (x : R3) :
    ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [← norm_sq_R3, Real.sqrt_sq (norm_nonneg x)]

private lemma abs_coord_le_norm (x : R3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_R3]
    match i with
    | 0 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    | 1 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    | 2 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]

private lemma norm_pt (a b c : ℝ) :
    ‖pt a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [norm_R3]
  simp

private noncomputable def e0 : R3 := pt 1 0 0
private noncomputable def e1 : R3 := pt 0 1 0
private noncomputable def e2 : R3 := pt 0 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0, norm_pt]
private lemma norm_e1 : ‖e1‖ = 1 := by simp [e1, norm_pt]
private lemma norm_e2 : ‖e2‖ = 1 := by simp [e2, norm_pt]

/-- Closed axis-aligned box in `ℝ³`. -/
private def box (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Set R3 :=
  {x | a₁ ≤ x 0 ∧ x 0 ≤ a₂ ∧ b₁ ≤ x 1 ∧ x 1 ≤ b₂ ∧ c₁ ≤ x 2 ∧ x 2 ≤ c₂}

private def B1 : Set R3 := box 0 1 0 4 0 1
private def B2 : Set R3 := box 0 4 0 1 0 1
private def B3 : Set R3 := box 3 4 0 4 0 1

/-- The U-shaped non-convex solid prism `U = Q × [0, 1]`. -/
private def U : Set R3 := B1 ∪ B2 ∪ B3

private def inQ (u v : ℝ) : Prop :=
  (0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 4) ∨
  (0 ≤ u ∧ u ≤ 4 ∧ 0 ≤ v ∧ v ≤ 1) ∨
  (3 ≤ u ∧ u ≤ 4 ∧ 0 ≤ v ∧ v ≤ 4)

private def inOpenQ (u v : ℝ) : Prop :=
  (0 < u ∧ u < 1 ∧ 0 < v ∧ v < 4) ∨
  (0 < u ∧ u < 4 ∧ 0 < v ∧ v < 1) ∨
  (3 < u ∧ u < 4 ∧ 0 < v ∧ v < 4)

private lemma mem_U_iff (x : R3) :
    x ∈ U ↔ inQ (x 0) (x 1) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
  simp only [U, B1, B2, B3, box, inQ, Set.mem_union, Set.mem_setOf_eq]
  tauto

private lemma box_isCompact (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    IsCompact (box a₁ a₂ b₁ b₂ c₁ c₂) := by
  have hS : IsCompact (Set.pi Set.univ
      (![Set.Icc a₁ a₂, Set.Icc b₁ b₂, Set.Icc c₁ c₂] : Fin 3 → Set ℝ)) := by
    apply isCompact_univ_pi
    intro i
    fin_cases i <;> exact isCompact_Icc
  have heq : box a₁ a₂ b₁ b₂ c₁ c₂ =
      WithLp.toLp 2 ''
        Set.pi Set.univ (![Set.Icc a₁ a₂, Set.Icc b₁ b₂, Set.Icc c₁ c₂] : Fin 3 → Set ℝ) := by
    ext x
    simp only [box, Set.mem_setOf_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h
      refine ⟨fun i => x i, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨h.1, h.2.1⟩
        · exact ⟨h.2.2.1, h.2.2.2.1⟩
        · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
      · ext i; rfl
    · rintro ⟨f, hf, rfl⟩
      have h0 := hf 0
      have h1 := hf 1
      have h2 := hf 2
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  rw [heq]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

private lemma U_isCompact : IsCompact U :=
  ((box_isCompact 0 1 0 4 0 1).union (box_isCompact 0 4 0 1 0 1)).union
    (box_isCompact 3 4 0 4 0 1)

private lemma box_convex (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Convex ℝ (box a₁ a₂ b₁ b₂ c₁ c₂) := by
  intro x hx y hy s t hs ht hst
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩
  have hlo : ∀ {c u v : ℝ}, c ≤ u → c ≤ v → c ≤ s * u + t * v := by
    intro c u v hu hv
    calc c = (s + t) * c := by rw [hst, one_mul]
      _ = s * c + t * c := by ring
      _ ≤ s * u + t * v :=
          add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
  have hhi : ∀ {c u v : ℝ}, u ≤ c → v ≤ c → s * u + t * v ≤ c := by
    intro c u v hu hv
    calc s * u + t * v ≤ s * c + t * c :=
          add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
      _ = (s + t) * c := by ring
      _ = c := by rw [hst, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · exact hlo hx0 hy0
  · exact hhi hx1 hy1
  · exact hlo hx2 hy2
  · exact hhi hx3 hy3
  · exact hlo hx4 hy4
  · exact hhi hx5 hy5

private lemma U_nonempty : U.Nonempty := by
  refine ⟨pt 0 0 0, ?_⟩
  rw [mem_U_iff]
  simp [inQ]

private lemma U_isConnected : IsConnected U := by
  have h1 : IsConnected B1 :=
    (box_convex 0 1 0 4 0 1).isConnected ⟨pt 0 0 0, by simp [B1, box]⟩
  have h2 : IsConnected B2 :=
    (box_convex 0 4 0 1 0 1).isConnected ⟨pt 0 0 0, by simp [B2, box]⟩
  have h3 : IsConnected B3 :=
    (box_convex 3 4 0 4 0 1).isConnected ⟨pt 3 0 0, by simp [B3, box]; norm_num⟩
  have h12 : IsConnected (B1 ∪ B2) :=
    ⟨h1.nonempty.mono Set.subset_union_left,
      h1.isPreconnected.union' ⟨pt 0 0 0, by simp [B1, box], by simp [B2, box]⟩ h2.isPreconnected⟩
  exact ⟨h12.nonempty.mono Set.subset_union_left,
    h12.isPreconnected.union'
      ⟨pt 3 0 0, Or.inr (by simp [B2, box]; norm_num), by simp [B3, box]; norm_num⟩
      h3.isPreconnected⟩

private lemma open_box_subset_interior {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {x : R3}
    (h0l : a₁ < x 0) (h0r : x 0 < a₂)
    (h1l : b₁ < x 1) (h1r : x 1 < b₂)
    (h2l : c₁ < x 2) (h2r : x 2 < c₂) :
    x ∈ interior (box a₁ a₂ b₁ b₂ c₁ c₂) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  let r := min (min (x 0 - a₁) (a₂ - x 0))
    (min (min (x 1 - b₁) (b₂ - x 1)) (min (x 2 - c₁) (c₂ - x 2)))
  have hr : 0 < r := by
    simp only [r, lt_min_iff]
    refine ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  refine ⟨r, hr, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h0 : |y 0 - x 0| < r := lt_of_le_of_lt (abs_coord_le_norm (y - x) 0) hy
  have h1 : |y 1 - x 1| < r := lt_of_le_of_lt (abs_coord_le_norm (y - x) 1) hy
  have h2 : |y 2 - x 2| < r := lt_of_le_of_lt (abs_coord_le_norm (y - x) 2) hy
  have hr0l : r ≤ x 0 - a₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr0r : r ≤ a₂ - x 0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr1l : r ≤ x 1 - b₁ := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr1r : r ≤ b₂ - x 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr2l : r ≤ x 2 - c₁ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr2r : r ≤ c₂ - x 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [abs_lt] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma box_subset_closure_interior {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hc : c₁ < c₂) :
    box a₁ a₂ b₁ b₂ c₁ c₂ ⊆ closure (interior (box a₁ a₂ b₁ b₂ c₁ c₂)) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let m : R3 := pt ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) ((c₁ + c₂) / 2)
  let t : ℝ := min (1 / 2) (ε / (2 * (‖m - x‖ + 1)))
  have ht0 : 0 < t := by
    apply lt_min (by norm_num)
    exact div_pos hε (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : R3 := (1 - t) • x + t • m
  refine ⟨y, ?_, ?_⟩
  · apply open_box_subset_interior <;>
      simp only [y, m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_0, pt_1, pt_2] <;>
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  · rw [dist_eq_norm]
    have hxy : x - y = (-t) • (m - x) := by
      simp only [y]
      module
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    have ht2 : t ≤ ε / (2 * (‖m - x‖ + 1)) := min_le_right _ _
    have hpos : 0 < ‖m - x‖ + 1 := by positivity
    calc t * ‖m - x‖ ≤ (ε / (2 * (‖m - x‖ + 1))) * ‖m - x‖ := by gcongr
      _ < (ε / (2 * (‖m - x‖ + 1))) * (2 * (‖m - x‖ + 1)) := by
          apply mul_lt_mul_of_pos_left _ (div_pos hε (by positivity))
          linarith [norm_nonneg (m - x)]
      _ = ε := by field_simp

private lemma U_regularClosed : closure (interior U) = U := by
  apply Set.Subset.antisymm
  · exact U_isCompact.isClosed.closure_subset_iff.mpr interior_subset
  · intro x hx
    rcases hx with (hx | hx) | hx
    · exact closure_mono (interior_mono (fun _ h => Or.inl (Or.inl h)))
        (box_subset_closure_interior (by norm_num) (by norm_num) (by norm_num) hx)
    · exact closure_mono (interior_mono (fun _ h => Or.inl (Or.inr h)))
        (box_subset_closure_interior (by norm_num) (by norm_num) (by norm_num) hx)
    · exact closure_mono (interior_mono (fun _ h => Or.inr h))
        (box_subset_closure_interior (by norm_num) (by norm_num) (by norm_num) hx)

private lemma U_not_convex : ¬ Convex ℝ U := by
  intro hconv
  have ha : pt 0 4 0 ∈ U := by rw [mem_U_iff]; simp [inQ]
  have hb : pt 4 4 0 ∈ U := by rw [mem_U_iff]; simp [inQ]; norm_num
  have hm := hconv ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [mem_U_iff] at hm
  simp only [inQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_0, pt_1] at hm
  rcases hm.1 with h | h | h <;> linarith

/-- The 8 vertices of the 2D U-shaped polygon `Q`. -/
private def v2 : Fin 8 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (4, 4)
  | 3 => (3, 4)
  | 4 => (3, 1)
  | 5 => (1, 1)
  | 6 => (1, 4)
  | 7 => (0, 4)

private def next8 : Fin 8 → Fin 8
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 0

private noncomputable def vertAt (b : Bool) (k : Fin 8) : R3 :=
  pt (v2 k).1 (v2 k).2 (if b then 1 else 0)

private noncomputable def U_verts : Finset R3 :=
  Finset.univ.image (fun p : Bool × Fin 8 => vertAt p.1 p.2)

private noncomputable def edgeAt : Fin 8 ⊕ Fin 8 ⊕ Fin 8 → Edge3D
  | Sum.inl k =>
      ⟨vertAt false k, vertAt true k,
        if k = 4 ∨ k = 5 then 3 * Real.pi / 2 else Real.pi / 2⟩
  | Sum.inr (Sum.inl k) =>
      ⟨vertAt false k, vertAt false (next8 k), Real.pi / 2⟩
  | Sum.inr (Sum.inr k) =>
      ⟨vertAt true k, vertAt true (next8 k), Real.pi / 2⟩

private noncomputable def U_edges : Finset Edge3D :=
  letI := Classical.decEq Edge3D
  Finset.univ.image edgeAt

private lemma v2_injective : Function.Injective v2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [v2] at hij ⊢

private lemma edgeAt_injective : Function.Injective edgeAt := by
  intro a b hab
  rcases a with k | (k | k) <;> rcases b with j | (j | j)
  · have hp : (edgeAt (Sum.inl k)).p = (edgeAt (Sum.inl j)).p := congrArg Edge3D.p hab
    have h0 : (v2 k).1 = (v2 j).1 := by simpa [edgeAt, vertAt] using congrArg (fun x : R3 => x 0) hp
    have h1 : (v2 k).2 = (v2 j).2 := by simpa [edgeAt, vertAt] using congrArg (fun x : R3 => x 1) hp
    exact congrArg Sum.inl (v2_injective (Prod.ext h0 h1))
  · have hq := congrArg (fun e : Edge3D => e.q 2) hab
    simp [edgeAt, vertAt] at hq
  · have hp := congrArg (fun e : Edge3D => e.p 2) hab
    simp [edgeAt, vertAt] at hp
  · have hq := congrArg (fun e : Edge3D => e.q 2) hab
    simp [edgeAt, vertAt] at hq
  · have hp : (edgeAt (Sum.inr (Sum.inl k))).p = (edgeAt (Sum.inr (Sum.inl j))).p :=
      congrArg Edge3D.p hab
    have h0 : (v2 k).1 = (v2 j).1 := by simpa [edgeAt, vertAt] using congrArg (fun x : R3 => x 0) hp
    have h1 : (v2 k).2 = (v2 j).2 := by simpa [edgeAt, vertAt] using congrArg (fun x : R3 => x 1) hp
    exact congrArg (Sum.inr ∘ Sum.inl) (v2_injective (Prod.ext h0 h1))
  · have hp := congrArg (fun e : Edge3D => e.p 2) hab
    simp [edgeAt, vertAt] at hp
  · have hp := congrArg (fun e : Edge3D => e.p 2) hab
    simp [edgeAt, vertAt] at hp
  · have hp := congrArg (fun e : Edge3D => e.p 2) hab
    simp [edgeAt, vertAt] at hp
  · have hp : (edgeAt (Sum.inr (Sum.inr k))).p = (edgeAt (Sum.inr (Sum.inr j))).p :=
      congrArg Edge3D.p hab
    have h0 : (v2 k).1 = (v2 j).1 := by simpa [edgeAt, vertAt] using congrArg (fun x : R3 => x 0) hp
    have h1 : (v2 k).2 = (v2 j).2 := by simpa [edgeAt, vertAt] using congrArg (fun x : R3 => x 1) hp
    exact congrArg (Sum.inr ∘ Sum.inr) (v2_injective (Prod.ext h0 h1))

private lemma vertAt_mem_U (b : Bool) (k : Fin 8) : vertAt b k ∈ U := by
  rw [mem_U_iff]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases k <;> (simp [vertAt, v2, inQ]; try norm_num)
  · cases b <;> simp [vertAt]
  · cases b <;> simp [vertAt]

private lemma vertAt_mem_frontier (b : Bool) (k : Fin 8) : vertAt b k ∈ frontier U := by
  rw [frontier, U_isCompact.isClosed.closure_eq]
  refine ⟨vertAt_mem_U b k, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨r, hr, hball⟩
  cases b
  · let y : R3 := pt (v2 k).1 (v2 k).2 (-(r / 2))
    have hyb : y ∈ Metric.ball (vertAt false k) r := by
      rw [Metric.mem_ball, dist_eq_norm, norm_R3]
      simp only [y, vertAt, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, pt_0, pt_1, pt_2]
      have hsq : (-(r / 2) - 0) ^ 2 = (r / 2) ^ 2 := by ring
      rw [sub_self, sub_self, zero_pow two_ne_zero, zero_add, zero_add, hsq,
        Real.sqrt_sq (by linarith)]
      linarith
    have hyU := hball hyb
    rw [mem_U_iff] at hyU
    simp only [y, pt_2] at hyU
    linarith
  · let y : R3 := pt (v2 k).1 (v2 k).2 (1 + r / 2)
    have hyb : y ∈ Metric.ball (vertAt true k) r := by
      rw [Metric.mem_ball, dist_eq_norm, norm_R3]
      simp only [y, vertAt, ↓reduceIte, PiLp.sub_apply, pt_0, pt_1, pt_2]
      have hsq : (1 + r / 2 - 1) ^ 2 = (r / 2) ^ 2 := by ring
      rw [sub_self, sub_self, zero_pow two_ne_zero, zero_add, zero_add, hsq,
        Real.sqrt_sq (by linarith)]
      linarith
    have hyU := hball hyb
    rw [mem_U_iff] at hyU
    simp only [y, pt_2] at hyU
    linarith

private lemma mem_openSegment_iff_R3 {p q x : R3} :
    x ∈ openSegment ℝ p q ↔
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        x 0 = (1 - s) * p 0 + s * q 0 ∧
        x 1 = (1 - s) * p 1 + s * q 1 ∧
        x 2 = (1 - s) * p 2 + s * q 2 := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨s, hs0, hs1, ?_, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply_module]
  · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [AffineMap.lineMap_apply_module] using h0.symm
    · simpa [AffineMap.lineMap_apply_module] using h1.symm
    · simpa [AffineMap.lineMap_apply_module] using h2.symm

/-- Open 2D edge `k` of the polygon `Q`. -/
private def inOpenEdge2D (k : Fin 8) (u v : ℝ) : Prop :=
  match k with
  | 0 => 0 < u ∧ u < 4 ∧ v = 0
  | 1 => u = 4 ∧ 0 < v ∧ v < 4
  | 2 => 3 < u ∧ u < 4 ∧ v = 4
  | 3 => u = 3 ∧ 1 < v ∧ v < 4
  | 4 => 1 < u ∧ u < 3 ∧ v = 1
  | 5 => u = 1 ∧ 1 < v ∧ v < 4
  | 6 => 0 < u ∧ u < 1 ∧ v = 4
  | 7 => u = 0 ∧ 0 < v ∧ v < 4

private lemma openEdge_horiz_iff (b : Bool) (k : Fin 8) (x : R3) :
    x ∈ openSegment ℝ (vertAt b k) (vertAt b (next8 k)) ↔
      inOpenEdge2D k (x 0) (x 1) ∧ x 2 = if b then 1 else 0 := by
  rw [mem_openSegment_iff_R3]
  match k with
  | 0 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu0, hu4, hv⟩, hz⟩
      exact ⟨x 0 / 4, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 1 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu, hv0, hv4⟩, hz⟩
      exact ⟨x 1 / 4, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 2 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu3, hu4, hv⟩, hz⟩
      exact ⟨4 - x 0, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 3 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu, hv1, hv4⟩, hz⟩
      exact ⟨(4 - x 1) / 3, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 4 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu1, hu3, hv⟩, hz⟩
      exact ⟨(3 - x 0) / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 5 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu, hv1, hv4⟩, hz⟩
      exact ⟨(x 1 - 1) / 3, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 6 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu0, hu1, hv⟩, hz⟩
      exact ⟨1 - x 0, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | 7 =>
    simp only [vertAt, next8, v2, inOpenEdge2D, pt_0, pt_1, pt_2]
    constructor
    · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hu, hv0, hv4⟩, hz⟩
      exact ⟨(4 - x 1) / 4, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma openEdge_vert_iff (k : Fin 8) (x : R3) :
    x ∈ openSegment ℝ (vertAt false k) (vertAt true k) ↔
      x 0 = (v2 k).1 ∧ x 1 = (v2 k).2 ∧ 0 < x 2 ∧ x 2 < 1 := by
  rw [mem_openSegment_iff_R3]
  simp only [vertAt, Bool.false_eq_true, ↓reduceIte, pt_0, pt_1, pt_2]
  constructor
  · rintro ⟨s, hs0, hs1, h0, h1, h2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, hz0, hz1⟩
    exact ⟨x 2, hz0, hz1, by linarith, by linarith, by linarith⟩

private lemma openEdge2D_disjoint_vert (k j : Fin 8) :
    ¬ inOpenEdge2D k (v2 j).1 (v2 j).2 := by
  fin_cases k <;> fin_cases j <;> simp [inOpenEdge2D, v2] <;> linarith

private lemma openEdge2D_pairwise_disjoint {k j : Fin 8} (h : k ≠ j) {u v : ℝ}
    (hk : inOpenEdge2D k u v) (hj : inOpenEdge2D j u v) : False := by
  fin_cases k <;> fin_cases j <;>
    first | exact absurd rfl h | (dsimp only [inOpenEdge2D] at hk hj; rcases hk with ⟨_, _, _⟩; rcases hj with ⟨_, _, _⟩; linarith)

private lemma U_edge_disjoint_vertices :
    ∀ e ∈ U_edges, ∀ v ∈ U_verts, v ∉ openSegment ℝ e.p e.q := by
  intro e he v hv hmem
  simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and] at he
  simp only [U_verts, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases he with ⟨idx, rfl⟩
  rcases hv with ⟨⟨b, j⟩, rfl⟩
  rcases idx with k | (k | k)
  · simp only [edgeAt] at hmem
    rw [openEdge_vert_iff] at hmem
    cases b <;> simp [vertAt] at hmem
  · simp only [edgeAt] at hmem
    rw [openEdge_horiz_iff] at hmem
    exact openEdge2D_disjoint_vert k j (by simpa [vertAt] using hmem.1)
  · simp only [edgeAt] at hmem
    rw [openEdge_horiz_iff] at hmem
    exact openEdge2D_disjoint_vert k j (by simpa [vertAt] using hmem.1)

private lemma U_edges_pairwise_disjoint :
    ∀ e₁ ∈ U_edges, ∀ e₂ ∈ U_edges, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ e₁.p e₁.q) (openSegment ℝ e₂.p e₂.q) := by
  intro e₁ he₁ e₂ he₂ hne
  simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨idx₁, rfl⟩
  rcases he₂ with ⟨idx₂, rfl⟩
  have hidx : idx₁ ≠ idx₂ := fun h => hne (congrArg edgeAt h)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases idx₁ with k₁ | (k₁ | k₁) <;> rcases idx₂ with k₂ | (k₂ | k₂)
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_vert_iff] at hx₁ hx₂
    have hk : k₁ = k₂ := v2_injective (Prod.ext (by linarith) (by linarith))
    exact hidx (congrArg Sum.inl hk)
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_vert_iff] at hx₁
    rw [openEdge_horiz_iff] at hx₂
    simp at hx₂; linarith
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_vert_iff] at hx₁
    rw [openEdge_horiz_iff] at hx₂
    simp at hx₂; linarith
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_horiz_iff] at hx₁
    rw [openEdge_vert_iff] at hx₂
    simp at hx₁; linarith
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_horiz_iff] at hx₁ hx₂
    exact openEdge2D_pairwise_disjoint (fun h => hidx (congrArg (Sum.inr ∘ Sum.inl) h)) hx₁.1 hx₂.1
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_horiz_iff] at hx₁ hx₂
    simp at hx₁ hx₂; linarith
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_horiz_iff] at hx₁
    rw [openEdge_vert_iff] at hx₂
    simp at hx₁; linarith
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_horiz_iff] at hx₁ hx₂
    simp at hx₁ hx₂; linarith
  · simp only [edgeAt] at hx₁ hx₂
    rw [openEdge_horiz_iff] at hx₁ hx₂
    exact openEdge2D_pairwise_disjoint (fun h => hidx (congrArg (Sum.inr ∘ Sum.inr) h)) hx₁.1 hx₂.1

/-- Trigonometric characterization for a convex 90-degree dihedral wedge. -/
private lemma trig_pi_div_two {r α : ℝ} (hr : 0 ≤ r) (hα0 : 0 ≤ α) (hα2 : α < 2 * Real.pi) :
    (0 ≤ r * Real.cos α ∧ 0 ≤ r * Real.sin α) ↔ r = 0 ∨ α ≤ Real.pi / 2 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · simp only [ne_of_gt hrpos, false_or, mul_nonneg_iff_of_pos_left hrpos]
    constructor
    · rintro ⟨hc, hs⟩
      by_contra hgt
      push Not at hgt
      by_cases hpi : α ≤ Real.pi
      · have hneg : Real.cos α < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
        linarith
      · push Not at hpi
        have hpos : 0 < Real.sin (α - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos
        linarith
    · intro hle
      refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩,
        Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])⟩

/-- Trigonometric characterization for a concave (reflex) 270-degree dihedral wedge. -/
private lemma trig_three_pi_div_two {r α : ℝ} (hr : 0 ≤ r) (hα0 : 0 ≤ α) (hα2 : α < 2 * Real.pi) :
    (r * Real.cos α ≤ 0 ∨ 0 ≤ r * Real.sin α) ↔ r = 0 ∨ α ≤ 3 * Real.pi / 2 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · simp only [ne_of_gt hrpos, false_or, mul_nonpos_iff, mul_nonneg_iff_of_pos_left hrpos]
    have hmul : (0 ≤ r ∧ Real.cos α ≤ 0 ∨ r ≤ 0 ∧ 0 ≤ Real.cos α) ↔ Real.cos α ≤ 0 := by
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
      · intro h; exact Or.inl ⟨le_of_lt hrpos, h⟩
    rw [hmul]
    constructor
    · intro h
      by_contra hgt
      push Not at hgt
      have hsn : Real.sin α < 0 := by
        have hpos : 0 < Real.sin (α - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [Real.sin_sub_pi] at hpos
        linarith
      have hcp : 0 < Real.cos α := by
        have heq : Real.cos α = Real.cos (2 * Real.pi - α) := by
          rw [Real.cos_two_pi_sub]
        rw [heq]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rcases h with hc | hs <;> linarith
    · intro hle
      by_cases hpi : α ≤ Real.pi
      · exact Or.inr (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hpi)
      · push Not at hpi
        left
        have heq : Real.cos α = -Real.cos (α - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [heq]
        have hcn : 0 ≤ Real.cos (α - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        linarith

private lemma abs_bounds_of_sq_add_sq {t r r₀ α : ℝ} (hr : 0 ≤ r) (hr₀ : 0 < r₀)
    (htr : t ^ 2 + r ^ 2 < r₀ ^ 2) :
    |t| < r₀ ∧ |r * Real.cos α| < r₀ ∧ |r * Real.sin α| < r₀ := by
  have ht2 : t ^ 2 < r₀ ^ 2 := by nlinarith [sq_nonneg r]
  have hr2 : r ^ 2 < r₀ ^ 2 := by nlinarith [sq_nonneg t]
  have htabs : |t| < r₀ := by nlinarith [sq_abs t, abs_nonneg t]
  have hrlt : r < r₀ := by nlinarith
  have hrc : |r * Real.cos α| < r₀ := by
    rw [abs_mul, abs_of_nonneg hr]
    calc r * |Real.cos α| ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) hr
      _ = r := mul_one r
      _ < r₀ := hrlt
  have hrs : |r * Real.sin α| < r₀ := by
    rw [abs_mul, abs_of_nonneg hr]
    calc r * |Real.sin α| ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one α) hr
      _ = r := mul_one r
      _ < r₀ := hrlt
  exact ⟨htabs, hrc, hrs⟩

/-- General helper for proving `IsDihedralEdgeAt` at a convex 90-degree edge. -/
private lemma dihedral_convex {p q v₁ v₂ : R3}
    (hpq : p ≠ q) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv12 : inner ℝ v₁ v₂ = 0) (hv1d : inner ℝ v₁ (q - p) = 0) (hv2d : inner ℝ v₂ (q - p) = 0)
    (hloc : ∀ x ∈ openSegment ℝ p q,
      ∃ r₀ > 0, ∀ t c₁ c₂ : ℝ,
        |t| < r₀ → |c₁| < r₀ → |c₂| < r₀ →
        (x + t • (‖q - p‖⁻¹ • (q - p)) + (c₁ • v₁ + c₂ • v₂) ∈ U ↔ 0 ≤ c₁ ∧ 0 ≤ c₂)) :
    IsDihedralEdgeAt U p q (Real.pi / 2) := by
  refine ⟨hpq, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], v₁, v₂, hv₁, hv₂, hv12, hv1d, hv2d, ?_⟩
  intro x hx
  rcases hloc x hx with ⟨r₀, hr₀, h⟩
  refine ⟨r₀, hr₀, ?_⟩
  intro t r α hr hα0 hα2 htr
  rcases abs_bounds_of_sq_add_sq hr hr₀ htr with ⟨ht, hc, hs⟩
  have hsmul : r • (Real.cos α • v₁ + Real.sin α • v₂) =
      (r * Real.cos α) • v₁ + (r * Real.sin α) • v₂ := by
    rw [smul_add, smul_smul, smul_smul]
  rw [hsmul, h t (r * Real.cos α) (r * Real.sin α) ht hc hs]
  exact trig_pi_div_two hr hα0 hα2

/-- General helper for proving `IsDihedralEdgeAt` at a concave 270-degree edge. -/
private lemma dihedral_concave {p q v₁ v₂ : R3}
    (hpq : p ≠ q) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv12 : inner ℝ v₁ v₂ = 0) (hv1d : inner ℝ v₁ (q - p) = 0) (hv2d : inner ℝ v₂ (q - p) = 0)
    (hloc : ∀ x ∈ openSegment ℝ p q,
      ∃ r₀ > 0, ∀ t c₁ c₂ : ℝ,
        |t| < r₀ → |c₁| < r₀ → |c₂| < r₀ →
        (x + t • (‖q - p‖⁻¹ • (q - p)) + (c₁ • v₁ + c₂ • v₂) ∈ U ↔ c₁ ≤ 0 ∨ 0 ≤ c₂)) :
    IsDihedralEdgeAt U p q (3 * Real.pi / 2) := by
  refine ⟨hpq, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], v₁, v₂, hv₁, hv₂, hv12, hv1d, hv2d, ?_⟩
  intro x hx
  rcases hloc x hx with ⟨r₀, hr₀, h⟩
  refine ⟨r₀, hr₀, ?_⟩
  intro t r α hr hα0 hα2 htr
  rcases abs_bounds_of_sq_add_sq hr hr₀ htr with ⟨ht, hc, hs⟩
  have hsmul : r • (Real.cos α • v₁ + Real.sin α • v₂) =
      (r * Real.cos α) • v₁ + (r * Real.sin α) • v₂ := by
    rw [smul_add, smul_smul, smul_smul]
  rw [hsmul, h t (r * Real.cos α) (r * Real.sin α) ht hc hs]
  exact trig_three_pi_div_two hr hα0 hα2

private lemma vert_edge_dihedral (k : Fin 8) :
    IsDihedralEdgeAt U (vertAt false k) (vertAt true k)
      (if k = 4 ∨ k = 5 then 3 * Real.pi / 2 else Real.pi / 2) := by
  have hqp : ∀ j : Fin 8, vertAt true j - vertAt false j = e2 := by
    intro j; ext i; fin_cases i <;> simp [vertAt, e2]
  have hne : ∀ j : Fin 8, vertAt false j ≠ vertAt true j := by
    intro j h
    have h2 := congrArg (fun x : R3 => x 2) h
    simp [vertAt] at h2
  have hnorm : ∀ j : Fin 8, ‖vertAt true j - vertAt false j‖ = 1 := by
    intro j; rw [hqp j, norm_e2]
  fin_cases k
  · -- k = 0: (0, 0), convex, v1 = e0, v2 = e1
    change IsDihedralEdgeAt U (vertAt false 0) (vertAt true 0) (Real.pi / 2)
    refine dihedral_convex (hne 0) norm_e0 norm_e1 (by simp [inner_R3, e0, e1])
      (by rw [hqp 0]; simp [inner_R3, e0, e2]) (by rw [hqp 0]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 0, inv_one, one_smul, hqp 0]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1, e2, pt_0, pt_1, pt_2,
      mul_one, mul_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩, ht0, ht2⟩
  · -- k = 1: (4, 0), convex, v1 = -e0, v2 = e1
    change IsDihedralEdgeAt U (vertAt false 1) (vertAt true 1) (Real.pi / 2)
    refine dihedral_convex (hne 1) (by rw [norm_neg, norm_e0]) norm_e1 (by simp [inner_R3, e0, e1])
      (by rw [hqp 1]; simp [inner_R3, e0, e2]) (by rw [hqp 1]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 1, inv_one, one_smul, hqp 1]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, mul_neg, neg_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩), ht0, ht2⟩
  · -- k = 2: (4, 4), convex, v1 = -e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt false 2) (vertAt true 2) (Real.pi / 2)
    refine dihedral_convex (hne 2) (by rw [norm_neg, norm_e0]) (by rw [norm_neg, norm_e1])
      (by simp [inner_R3, e0, e1])
      (by rw [hqp 2]; simp [inner_R3, e0, e2]) (by rw [hqp 2]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 2, inv_one, one_smul, hqp 2]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, mul_neg, neg_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩), ht0, ht2⟩
  · -- k = 3: (3, 4), convex, v1 = e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt false 3) (vertAt true 3) (Real.pi / 2)
    refine dihedral_convex (hne 3) norm_e0 (by rw [norm_neg, norm_e1])
      (by simp [inner_R3, e0, e1])
      (by rw [hqp 3]; simp [inner_R3, e0, e2]) (by rw [hqp 3]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 3, inv_one, one_smul, hqp 3]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, mul_neg, neg_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩), ht0, ht2⟩
  · -- k = 4: (3, 1), CONCAVE, v1 = e1, v2 = e0 (c1 ≤ 0 ∨ 0 ≤ c2 ↔ y1 ≤ 1 ∨ y0 ≥ 3)
    change IsDihedralEdgeAt U (vertAt false 4) (vertAt true 4) (3 * Real.pi / 2)
    refine dihedral_concave (hne 4) norm_e1 norm_e0 (by simp [inner_R3, e0, e1])
      (by rw [hqp 4]; simp [inner_R3, e1, e2]) (by rw [hqp 4]; simp [inner_R3, e0, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 4, inv_one, one_smul, hqp 4]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩
      · linarith
      · left; linarith
      · right; linarith
    · rintro (h1 | h2)
      · exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩), ht0, ht2⟩
      · exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩), ht0, ht2⟩
  · -- k = 5: (1, 1), CONCAVE, v1 = e0, v2 = -e1 (c1 ≤ 0 ∨ 0 ≤ c2 ↔ y0 ≤ 1 ∨ y1 ≤ 1)
    change IsDihedralEdgeAt U (vertAt false 5) (vertAt true 5) (3 * Real.pi / 2)
    refine dihedral_concave (hne 5) norm_e0 (by rw [norm_neg, norm_e1])
      (by simp [inner_R3, e0, e1])
      (by rw [hqp 5]; simp [inner_R3, e0, e2]) (by rw [hqp 5]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 5, inv_one, one_smul, hqp 5]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, mul_neg, neg_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩
      · left; linarith
      · right; linarith
      · linarith
    · rintro (h1 | h2)
      · exact ⟨Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩, ht0, ht2⟩
      · exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩), ht0, ht2⟩
  · -- k = 6: (1, 4), convex, v1 = -e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt false 6) (vertAt true 6) (Real.pi / 2)
    refine dihedral_convex (hne 6) (by rw [norm_neg, norm_e0]) (by rw [norm_neg, norm_e1])
      (by simp [inner_R3, e0, e1])
      (by rw [hqp 6]; simp [inner_R3, e0, e2]) (by rw [hqp 6]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 6, inv_one, one_smul, hqp 6]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, mul_neg, neg_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩, ht0, ht2⟩
  · -- k = 7: (0, 4), convex, v1 = e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt false 7) (vertAt true 7) (Real.pi / 2)
    refine dihedral_convex (hne 7) norm_e0 (by rw [norm_neg, norm_e1])
      (by simp [inner_R3, e0, e1])
      (by rw [hqp 7]; simp [inner_R3, e0, e2]) (by rw [hqp 7]; simp [inner_R3, e1, e2]) ?_
    intro x hx
    rw [openEdge_vert_iff] at hx
    rcases hx with ⟨hx0, hx1, hz0, hz1⟩
    simp only [v2] at hx0 hx1
    refine ⟨min (min (x 2) (1 - x 2)) (1 / 2), lt_min (lt_min hz0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht1 : |t| < min (x 2) (1 - x 2) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht1 hc1' hc2'
    rw [mem_U_iff, hnorm 7, inv_one, one_smul, hqp 7]
    simp only [inQ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e0, e1, e2,
      pt_0, pt_1, pt_2, mul_one, mul_zero, mul_neg, neg_zero, add_zero, zero_add]
    have ht0 : x 2 + t ≥ 0 := by linarith [min_le_left (x 2) (1 - x 2)]
    have ht2 : x 2 + t ≤ 1 := by linarith [min_le_right (x 2) (1 - x 2)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩, ht0, ht2⟩

private lemma horiz_edge_dihedral (b : Bool) (k : Fin 8) :
    IsDihedralEdgeAt U (vertAt b k) (vertAt b (next8 k)) (Real.pi / 2) := by
  let vz : R3 := if b then -e2 else e2
  have hvz : ‖vz‖ = 1 := by cases b <;> simp [vz, norm_e2]
  have hz_cond : ∀ (c₁ : ℝ), |c₁| < 1 / 2 →
      (0 ≤ (if b then (1 : ℝ) else 0) + c₁ * vz 2 ∧
        (if b then (1 : ℝ) else 0) + c₁ * vz 2 ≤ 1 ↔ 0 ≤ c₁) := by
    intro c₁ hc₁
    rw [abs_lt] at hc₁
    cases b <;> simp only [vz, Bool.false_eq_true, ↓reduceIte, PiLp.neg_apply, e2, pt_2] <;>
      constructor <;> intro h <;> first | linarith | exact ⟨by linarith, by linarith⟩
  fin_cases k
  · -- k = 0: (0,0) -> (4,0), d̂ = e0, v2 = e1
    change IsDihedralEdgeAt U (vertAt b 0) (vertAt b (next8 0)) (Real.pi / 2)
    have hqp : vertAt b (next8 0) - vertAt b 0 = (4 : ℝ) • e0 := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e0]
    have hne : vertAt b 0 ≠ vertAt b (next8 0) := by
      intro h; have h0 := congrArg (fun x : R3 => x 0) h; simp [vertAt, next8, v2] at h0
    have hd : ‖vertAt b (next8 0) - vertAt b 0‖⁻¹ • (vertAt b (next8 0) - vertAt b 0) = e0 := by
      rw [hqp, norm_smul, norm_e0, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_one,
        smul_smul]; norm_num
    refine dihedral_convex hne hvz norm_e1
      (by cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu0, hu4, hv⟩, hz⟩
    refine ⟨min (min (x 0) (4 - x 0)) (1 / 2), lt_min (lt_min hu0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 0) (4 - x 0) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • e0 + (c₁ • vz + c₂ • e1)) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • e0 + (c₁ • vz + c₂ • e1)) 0 = x 0 + t := by
      cases b <;> simp [vz, e0, e1, e2]
    have hy_eq : (x + t • e0 + (c₁ • vz + c₂ • e1)) 1 = c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hv]
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hxlo : 0 ≤ x 0 + t := by linarith [min_le_left (x 0) (4 - x 0)]
    have hxhi : x 0 + t ≤ 4 := by linarith [min_le_right (x 0) (4 - x 0)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inr (Or.inl ⟨hxlo, hxhi, hc2, by linarith⟩), hc1⟩
  · -- k = 1: (4,0) -> (4,4), d̂ = e1, v2 = -e0
    change IsDihedralEdgeAt U (vertAt b 1) (vertAt b (next8 1)) (Real.pi / 2)
    have hqp : vertAt b (next8 1) - vertAt b 1 = (4 : ℝ) • e1 := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e1]
    have hne : vertAt b 1 ≠ vertAt b (next8 1) := by
      intro h; have h1 := congrArg (fun x : R3 => x 1) h; simp [vertAt, next8, v2] at h1
    have hd : ‖vertAt b (next8 1) - vertAt b 1‖⁻¹ • (vertAt b (next8 1) - vertAt b 1) = e1 := by
      rw [hqp, norm_smul, norm_e1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_one,
        smul_smul]; norm_num
    refine dihedral_convex hne hvz (by rw [norm_neg, norm_e0])
      (by cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu, hv0, hv4⟩, hz⟩
    refine ⟨min (min (x 1) (4 - x 1)) (1 / 2), lt_min (lt_min hv0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 1) (4 - x 1) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • e1 + (c₁ • vz + c₂ • (-e0))) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • e1 + (c₁ • vz + c₂ • (-e0))) 0 = 4 - c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hu]; ring; ring
    have hy_eq : (x + t • e1 + (c₁ • vz + c₂ • (-e0))) 1 = x 1 + t := by
      cases b <;> simp [vz, e0, e1, e2]
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hylo : 0 ≤ x 1 + t := by linarith [min_le_left (x 1) (4 - x 1)]
    have hyhi : x 1 + t ≤ 4 := by linarith [min_le_right (x 1) (4 - x 1)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, hylo, hyhi⟩), hc1⟩
  · -- k = 2: (4,4) -> (3,4), d̂ = -e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt b 2) (vertAt b (next8 2)) (Real.pi / 2)
    have hqp : vertAt b (next8 2) - vertAt b 2 = (-e0) := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e0]; norm_num
    have hne : vertAt b 2 ≠ vertAt b (next8 2) := by
      intro h; have h0 := congrArg (fun x : R3 => x 0) h; simp [vertAt, next8, v2] at h0
    have hd : ‖vertAt b (next8 2) - vertAt b 2‖⁻¹ • (vertAt b (next8 2) - vertAt b 2) = -e0 := by
      rw [hqp, norm_neg, norm_e0, inv_one, one_smul]
    refine dihedral_convex hne hvz (by rw [norm_neg, norm_e1])
      (by cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu3, hu4, hv⟩, hz⟩
    refine ⟨min (min (x 0 - 3) (4 - x 0)) (1 / 2), lt_min (lt_min (by linarith) (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 0 - 3) (4 - x 0) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 0 = x 0 - t := by
      cases b <;> simp [vz, e0, e1, e2]; ring; ring
    have hy_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 1 = 4 - c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hv]; ring; ring
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hxlo : 3 ≤ x 0 - t := by linarith [min_le_left (x 0 - 3) (4 - x 0)]
    have hxhi : x 0 - t ≤ 4 := by linarith [min_le_right (x 0 - 3) (4 - x 0)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inr (Or.inr ⟨hxlo, hxhi, by linarith, by linarith⟩), hc1⟩
  · -- k = 3: (3,4) -> (3,1), d̂ = -e1, v2 = e0
    change IsDihedralEdgeAt U (vertAt b 3) (vertAt b (next8 3)) (Real.pi / 2)
    have hqp : vertAt b (next8 3) - vertAt b 3 = (3 : ℝ) • (-e1) := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e1]; norm_num
    have hne : vertAt b 3 ≠ vertAt b (next8 3) := by
      intro h; have h1 := congrArg (fun x : R3 => x 1) h; simp [vertAt, next8, v2] at h1
    have hd : ‖vertAt b (next8 3) - vertAt b 3‖⁻¹ • (vertAt b (next8 3) - vertAt b 3) = -e1 := by
      rw [hqp, norm_smul, norm_neg, norm_e1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        mul_one, smul_smul]; norm_num
    refine dihedral_convex hne hvz norm_e0
      (by cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu, hv1, hv4⟩, hz⟩
    refine ⟨min (min (x 1 - 1) (4 - x 1)) (1 / 2), lt_min (lt_min (by linarith) (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 1 - 1) (4 - x 1) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • (-e1) + (c₁ • vz + c₂ • e0)) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • (-e1) + (c₁ • vz + c₂ • e0)) 0 = 3 + c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hu]
    have hy_eq : (x + t • (-e1) + (c₁ • vz + c₂ • e0)) 1 = x 1 - t := by
      cases b <;> simp [vz, e0, e1, e2]; ring; ring
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hylo : 1 < x 1 - t := by linarith [min_le_left (x 1 - 1) (4 - x 1)]
    have hyhi : x 1 - t ≤ 4 := by linarith [min_le_right (x 1 - 1) (4 - x 1)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, hyhi⟩), hc1⟩
  · -- k = 4: (3,1) -> (1,1), d̂ = -e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt b 4) (vertAt b (next8 4)) (Real.pi / 2)
    have hqp : vertAt b (next8 4) - vertAt b 4 = (2 : ℝ) • (-e0) := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e0]; norm_num
    have hne : vertAt b 4 ≠ vertAt b (next8 4) := by
      intro h; have h0 := congrArg (fun x : R3 => x 0) h; simp [vertAt, next8, v2] at h0
    have hd : ‖vertAt b (next8 4) - vertAt b 4‖⁻¹ • (vertAt b (next8 4) - vertAt b 4) = -e0 := by
      rw [hqp, norm_smul, norm_neg, norm_e0, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        mul_one, smul_smul]; norm_num
    refine dihedral_convex hne hvz (by rw [norm_neg, norm_e1])
      (by cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu1, hu3, hv⟩, hz⟩
    refine ⟨min (min (x 0 - 1) (3 - x 0)) (1 / 2), lt_min (lt_min (by linarith) (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 0 - 1) (3 - x 0) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 0 = x 0 - t := by
      cases b <;> simp [vz, e0, e1, e2]; ring; ring
    have hy_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 1 = 1 - c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hv]; ring; ring
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hxlo : 1 < x 0 - t := by linarith [min_le_left (x 0 - 1) (3 - x 0)]
    have hxhi : x 0 - t < 3 := by linarith [min_le_right (x 0 - 1) (3 - x 0)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩), hc1⟩
  · -- k = 5: (1,1) -> (1,4), d̂ = e1, v2 = -e0
    change IsDihedralEdgeAt U (vertAt b 5) (vertAt b (next8 5)) (Real.pi / 2)
    have hqp : vertAt b (next8 5) - vertAt b 5 = (3 : ℝ) • e1 := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e1]; norm_num
    have hne : vertAt b 5 ≠ vertAt b (next8 5) := by
      intro h; have h1 := congrArg (fun x : R3 => x 1) h; simp [vertAt, next8, v2] at h1
    have hd : ‖vertAt b (next8 5) - vertAt b 5‖⁻¹ • (vertAt b (next8 5) - vertAt b 5) = e1 := by
      rw [hqp, norm_smul, norm_e1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        mul_one, smul_smul]; norm_num
    refine dihedral_convex hne hvz (by rw [norm_neg, norm_e0])
      (by cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu, hv1, hv4⟩, hz⟩
    refine ⟨min (min (x 1 - 1) (4 - x 1)) (1 / 2), lt_min (lt_min (by linarith) (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 1 - 1) (4 - x 1) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • e1 + (c₁ • vz + c₂ • (-e0))) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • e1 + (c₁ • vz + c₂ • (-e0))) 0 = 1 - c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hu]; ring; ring
    have hy_eq : (x + t • e1 + (c₁ • vz + c₂ • (-e0))) 1 = x 1 + t := by
      cases b <;> simp [vz, e0, e1, e2]
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hylo : 1 < x 1 + t := by linarith [min_le_left (x 1 - 1) (4 - x 1)]
    have hyhi : x 1 + t ≤ 4 := by linarith [min_le_right (x 1 - 1) (4 - x 1)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inl ⟨by linarith, by linarith, by linarith, hyhi⟩, hc1⟩
  · -- k = 6: (1,4) -> (0,4), d̂ = -e0, v2 = -e1
    change IsDihedralEdgeAt U (vertAt b 6) (vertAt b (next8 6)) (Real.pi / 2)
    have hqp : vertAt b (next8 6) - vertAt b 6 = (-e0) := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e0]
    have hne : vertAt b 6 ≠ vertAt b (next8 6) := by
      intro h; have h0 := congrArg (fun x : R3 => x 0) h; simp [vertAt, next8, v2] at h0
    have hd : ‖vertAt b (next8 6) - vertAt b 6‖⁻¹ • (vertAt b (next8 6) - vertAt b 6) = -e0 := by
      rw [hqp, norm_neg, norm_e0, inv_one, one_smul]
    refine dihedral_convex hne hvz (by rw [norm_neg, norm_e1])
      (by cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu0, hu1, hv⟩, hz⟩
    refine ⟨min (min (x 0) (1 - x 0)) (1 / 2), lt_min (lt_min hu0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 0) (1 - x 0) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 0 = x 0 - t := by
      cases b <;> simp [vz, e0, e1, e2]; ring; ring
    have hy_eq : (x + t • (-e0) + (c₁ • vz + c₂ • (-e1))) 1 = 4 - c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hv]; ring; ring
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hxlo : 0 ≤ x 0 - t := by linarith [min_le_left (x 0) (1 - x 0)]
    have hxhi : x 0 - t ≤ 1 := by linarith [min_le_right (x 0) (1 - x 0)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inl ⟨hxlo, hxhi, by linarith, by linarith⟩, hc1⟩
  · -- k = 7: (0,4) -> (0,0), d̂ = -e1, v2 = e0
    change IsDihedralEdgeAt U (vertAt b 7) (vertAt b (next8 7)) (Real.pi / 2)
    have hqp : vertAt b (next8 7) - vertAt b 7 = (4 : ℝ) • (-e1) := by
      ext i; fin_cases i <;> simp [vertAt, next8, v2, e1]
    have hne : vertAt b 7 ≠ vertAt b (next8 7) := by
      intro h; have h1 := congrArg (fun x : R3 => x 1) h; simp [vertAt, next8, v2] at h1
    have hd : ‖vertAt b (next8 7) - vertAt b 7‖⁻¹ • (vertAt b (next8 7) - vertAt b 7) = -e1 := by
      rw [hqp, norm_smul, norm_neg, norm_e1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        mul_one, smul_smul]; norm_num
    refine dihedral_convex hne hvz norm_e0
      (by cases b <;> simp [vz, inner_R3, e0, e2])
      (by rw [hqp]; cases b <;> simp [vz, inner_R3, e1, e2])
      (by rw [hqp]; simp [inner_R3, e0, e1]) ?_
    intro x hx
    rw [openEdge_horiz_iff] at hx
    rcases hx with ⟨⟨hu, hv0, hv4⟩, hz⟩
    refine ⟨min (min (x 1) (4 - x 1)) (1 / 2), lt_min (lt_min hv0 (by linarith)) (by norm_num), ?_⟩
    intro t c₁ c₂ ht hc₁ hc₂
    have ht' : |t| < min (x 1) (4 - x 1) := lt_of_lt_of_le ht (min_le_left _ _)
    have hc1' : |c₁| < 1 / 2 := lt_of_lt_of_le hc₁ (min_le_right _ _)
    have hc2' : |c₂| < 1 / 2 := lt_of_lt_of_le hc₂ (min_le_right _ _)
    rw [abs_lt] at ht' hc2'
    rw [mem_U_iff, hd]
    have hz_eq : (x + t • (-e1) + (c₁ • vz + c₂ • e0)) 2 = (if b then (1 : ℝ) else 0) + c₁ * vz 2 := by
      simp [hz, e0, e1]
    have hx_eq : (x + t • (-e1) + (c₁ • vz + c₂ • e0)) 0 = c₂ := by
      cases b <;> simp [vz, e0, e1, e2, hu]
    have hy_eq : (x + t • (-e1) + (c₁ • vz + c₂ • e0)) 1 = x 1 - t := by
      cases b <;> simp [vz, e0, e1, e2]; ring; ring
    rw [hz_eq, hx_eq, hy_eq, hz_cond c₁ hc1']
    have hylo : 0 ≤ x 1 - t := by linarith [min_le_left (x 1) (4 - x 1)]
    have hyhi : x 1 - t ≤ 4 := by linarith [min_le_right (x 1) (4 - x 1)]
    simp only [inQ]
    constructor
    · rintro ⟨h | h | h, hc1⟩ <;> exact ⟨hc1, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨Or.inl ⟨hc2, by linarith, hylo, hyhi⟩, hc1⟩

private lemma U_edge_dihedral : ∀ e ∈ U_edges, IsDihedralEdgeAt U e.p e.q e.dihedralAngle := by
  intro e he
  simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ⟨idx, rfl⟩
  rcases idx with k | (k | k)
  · exact vert_edge_dihedral k
  · exact horiz_edge_dihedral false k
  · exact horiz_edge_dihedral true k

/-- Decomposition of the 2D U-shaped polygon `Q`. -/
private lemma Q_decomp (u v : ℝ) (h : inQ u v) :
    inOpenQ u v ∨ (∃ k : Fin 8, u = (v2 k).1 ∧ v = (v2 k).2) ∨ (∃ k : Fin 8, inOpenEdge2D k u v) := by
  by_cases hop : inOpenQ u v
  · exact Or.inl hop
  · right
    simp only [inOpenQ, not_or, not_and, not_lt] at hop
    rcases hop with ⟨ho1, ho2, ho3⟩
    rcases h with ⟨hu0, hu1, hv0, hv4⟩ | ⟨hu0, hu4, hv0, hv1⟩ | ⟨hu3, hu4, hv0, hv4⟩
    · rcases eq_or_lt_of_le hu0 with rfl | hu0'
      · rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · exact Or.inl ⟨0, rfl, rfl⟩
        · rcases eq_or_lt_of_le hv4 with rfl | hv4'
          · exact Or.inl ⟨7, rfl, rfl⟩
          · exact Or.inr ⟨7, rfl, hv0', hv4'⟩
      · rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · exact Or.inr ⟨0, hu0', by linarith, rfl⟩
        · rcases eq_or_lt_of_le hv4 with rfl | hv4'
          · rcases eq_or_lt_of_le hu1 with rfl | hu1'
            · exact Or.inl ⟨6, rfl, rfl⟩
            · exact Or.inr ⟨6, hu0', hu1', rfl⟩
          · rcases eq_or_lt_of_le hu1 with rfl | hu1'
            · have hvge1 : 1 ≤ v := ho2 (by norm_num) (by norm_num) hv0'
              rcases eq_or_lt_of_le hvge1 with rfl | hv1'
              · exact Or.inl ⟨5, rfl, rfl⟩
              · exact Or.inr ⟨5, rfl, hv1', hv4'⟩
            · exact absurd (ho1 hu0' hu1' hv0') (by linarith)
    · rcases eq_or_lt_of_le hv0 with rfl | hv0'
      · rcases eq_or_lt_of_le hu0 with rfl | hu0'
        · exact Or.inl ⟨0, rfl, rfl⟩
        · rcases eq_or_lt_of_le hu4 with rfl | hu4'
          · exact Or.inl ⟨1, rfl, rfl⟩
          · exact Or.inr ⟨0, hu0', hu4', rfl⟩
      · rcases eq_or_lt_of_le hu0 with rfl | hu0'
        · exact Or.inr ⟨7, rfl, hv0', by linarith⟩
        · rcases eq_or_lt_of_le hu4 with rfl | hu4'
          · exact Or.inr ⟨1, rfl, hv0', by linarith⟩
          · have hv1eq : v = 1 := le_antisymm hv1 (ho2 hu0' hu4' hv0')
            subst hv1eq
            by_cases h1 : u < 1
            · exact absurd (ho1 hu0' h1 (by norm_num)) (by norm_num)
            · by_cases h3 : 3 < u
              · exact absurd (ho3 h3 hu4' (by norm_num)) (by norm_num)
              · push Not at h1 h3
                rcases eq_or_lt_of_le h1 with rfl | hu1'
                · exact Or.inl ⟨5, rfl, rfl⟩
                · rcases eq_or_lt_of_le h3 with rfl | hu3'
                  · exact Or.inl ⟨4, rfl, rfl⟩
                  · exact Or.inr ⟨4, hu1', hu3', rfl⟩
    · rcases eq_or_lt_of_le hu4 with rfl | hu4'
      · rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · exact Or.inl ⟨1, rfl, rfl⟩
        · rcases eq_or_lt_of_le hv4 with rfl | hv4'
          · exact Or.inl ⟨2, rfl, rfl⟩
          · exact Or.inr ⟨1, rfl, hv0', hv4'⟩
      · rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · exact Or.inr ⟨0, by linarith, hu4', rfl⟩
        · rcases eq_or_lt_of_le hv4 with rfl | hv4'
          · rcases eq_or_lt_of_le hu3 with rfl | hu3'
            · exact Or.inl ⟨3, rfl, rfl⟩
            · exact Or.inr ⟨2, hu3', hu4', rfl⟩
          · rcases eq_or_lt_of_le hu3 with rfl | hu3'
            · have hvge1 : 1 ≤ v := ho2 (by norm_num) (by norm_num) hv0'
              rcases eq_or_lt_of_le hvge1 with rfl | hv1'
              · exact Or.inl ⟨4, rfl, rfl⟩
              · exact Or.inr ⟨3, rfl, hv1', hv4'⟩
            · exact absurd (ho3 hu3' hu4' hv0') (by linarith)

private lemma openQ_open_ball {u v : ℝ} (h : inOpenQ u v) :
    ∃ r > 0, ∀ u' v' : ℝ, |u' - u| < r → |v' - v| < r → inQ u' v' := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨min (min u (1 - u)) (min v (4 - v)),
      lt_min (lt_min h1 (by linarith)) (lt_min h3 (by linarith)), ?_⟩
    intro u' v' hu hv
    have hu' : |u' - u| < min u (1 - u) := lt_of_lt_of_le hu (min_le_left _ _)
    have hv' : |v' - v| < min v (4 - v) := lt_of_lt_of_le hv (min_le_right _ _)
    rw [abs_lt] at hu' hv'
    exact Or.inl ⟨by linarith [min_le_left u (1 - u)], by linarith [min_le_right u (1 - u)],
      by linarith [min_le_left v (4 - v)], by linarith [min_le_right v (4 - v)]⟩
  · refine ⟨min (min u (4 - u)) (min v (1 - v)),
      lt_min (lt_min h1 (by linarith)) (lt_min h3 (by linarith)), ?_⟩
    intro u' v' hu hv
    have hu' : |u' - u| < min u (4 - u) := lt_of_lt_of_le hu (min_le_left _ _)
    have hv' : |v' - v| < min v (1 - v) := lt_of_lt_of_le hv (min_le_right _ _)
    rw [abs_lt] at hu' hv'
    exact Or.inr (Or.inl ⟨by linarith [min_le_left u (4 - u)], by linarith [min_le_right u (4 - u)],
      by linarith [min_le_left v (1 - v)], by linarith [min_le_right v (1 - v)]⟩)
  · refine ⟨min (min (u - 3) (4 - u)) (min v (4 - v)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min h3 (by linarith)), ?_⟩
    intro u' v' hu hv
    have hu' : |u' - u| < min (u - 3) (4 - u) := lt_of_lt_of_le hu (min_le_left _ _)
    have hv' : |v' - v| < min v (4 - v) := lt_of_lt_of_le hv (min_le_right _ _)
    rw [abs_lt] at hu' hv'
    exact Or.inr (Or.inr ⟨by linarith [min_le_left (u - 3) (4 - u)],
      by linarith [min_le_right (u - 3) (4 - u)],
      by linarith [min_le_left v (4 - v)], by linarith [min_le_right v (4 - v)]⟩)

private lemma flat_face_horiz (b : Bool) {x : R3} (hq : inOpenQ (x 0) (x 1))
    (hz : x 2 = if b then 1 else 0) : IsFlatFacePoint U x := by
  rcases openQ_open_ball hq with ⟨rq, hrq, hball⟩
  refine ⟨if b then e2 else -e2, by cases b <;> simp [norm_e2], min rq (1 / 2),
    lt_min hrq (by norm_num), ?_⟩
  intro y hy
  have h0 : |y 0 - x 0| < rq := lt_of_le_of_lt (abs_coord_le_norm (y - x) 0) (lt_of_lt_of_le hy (min_le_left _ _))
  have h1 : |y 1 - x 1| < rq := lt_of_le_of_lt (abs_coord_le_norm (y - x) 1) (lt_of_lt_of_le hy (min_le_left _ _))
  have h2 : |y 2 - x 2| < 1 / 2 := lt_of_le_of_lt (abs_coord_le_norm (y - x) 2) (lt_of_lt_of_le hy (min_le_right _ _))
  rw [abs_lt] at h2
  rw [mem_U_iff]
  have hyQ : inQ (y 0) (y 1) := hball (y 0) (y 1) h0 h1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, inner_R3, PiLp.sub_apply, PiLp.neg_apply,
    e2, pt_0, pt_1, pt_2, mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add] at hz ⊢
  · constructor
    · rintro ⟨_, hy0, _⟩; linarith
    · intro h; exact ⟨hyQ, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, hy1⟩; linarith
    · intro h; exact ⟨hyQ, by linarith, by linarith⟩

private lemma flat_face_vert (k : Fin 8) {x : R3} (hk : inOpenEdge2D k (x 0) (x 1))
    (hz0 : 0 < x 2) (hz1 : x 2 < 1) : IsFlatFacePoint U x := by
  have hz_ok : ∀ (r : ℝ), r ≤ min (x 2) (1 - x 2) → ∀ y : R3, ‖y - x‖ < r →
      0 ≤ y 2 ∧ y 2 ≤ 1 := by
    intro r hr y hy
    have h2 : |y 2 - x 2| < min (x 2) (1 - x 2) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 2) (lt_of_lt_of_le hy hr)
    rw [abs_lt] at h2
    exact ⟨by linarith [min_le_left (x 2) (1 - x 2)], by linarith [min_le_right (x 2) (1 - x 2)]⟩
  fin_cases k
  · -- k = 0: y = 0, x ∈ (0,4), n = -e1
    rcases hk with ⟨hu0, hu4, hv⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 0) (4 - x 0)) (1 / 2))
    refine ⟨-e1, by rw [norm_neg, norm_e1], r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min hu0 (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h0 : |y 0 - x 0| < min (x 0) (4 - x 0) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : |y 1 - x 1| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, PiLp.neg_apply, e1, pt_0, pt_1, pt_2,
      mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add, hv]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inr (Or.inl ⟨by linarith [min_le_left (x 0) (4 - x 0)],
        by linarith [min_le_right (x 0) (4 - x 0)], by linarith, by linarith⟩), hyz⟩
  · -- k = 1: x = 4, y ∈ (0,4), n = e0
    rcases hk with ⟨hu, hv0, hv4⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 1) (4 - x 1)) (1 / 2))
    refine ⟨e0, norm_e0, r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min hv0 (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h1 : |y 1 - x 1| < min (x 1) (4 - x 1) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h0 : |y 0 - x 0| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, e0, pt_0, pt_1, pt_2, mul_zero, mul_one, add_zero, hu]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith,
        by linarith [min_le_left (x 1) (4 - x 1)], by linarith [min_le_right (x 1) (4 - x 1)]⟩), hyz⟩
  · -- k = 2: y = 4, x ∈ (3,4), n = e1
    rcases hk with ⟨hu3, hu4, hv⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 0 - 3) (4 - x 0)) (1 / 2))
    refine ⟨e1, norm_e1, r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h0 : |y 0 - x 0| < min (x 0 - 3) (4 - x 0) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : |y 1 - x 1| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, e1, pt_0, pt_1, pt_2, mul_zero, mul_one, add_zero, zero_add, hv]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inr (Or.inr ⟨by linarith [min_le_left (x 0 - 3) (4 - x 0)],
        by linarith [min_le_right (x 0 - 3) (4 - x 0)], by linarith, by linarith⟩), hyz⟩
  · -- k = 3: x = 3, y ∈ (1,4), n = -e0
    rcases hk with ⟨hu, hv1, hv4⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 1 - 1) (4 - x 1)) (1 / 2))
    refine ⟨-e0, by rw [norm_neg, norm_e0], r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h1 : |y 1 - x 1| < min (x 1 - 1) (4 - x 1) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h0 : |y 0 - x 0| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, PiLp.neg_apply, e0, pt_0, pt_1, pt_2,
      mul_zero, mul_one, mul_neg, neg_zero, add_zero, hu]
    have hy1gt : 1 < y 1 := by linarith [min_le_left (x 1 - 1) (4 - x 1)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        by linarith [min_le_right (x 1 - 1) (4 - x 1)]⟩), hyz⟩
  · -- k = 4: y = 1, x ∈ (1,3), n = e1
    rcases hk with ⟨hu1, hu3, hv⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 0 - 1) (3 - x 0)) (1 / 2))
    refine ⟨e1, norm_e1, r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h0 : |y 0 - x 0| < min (x 0 - 1) (3 - x 0) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : |y 1 - x 1| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, e1, pt_0, pt_1, pt_2, mul_zero, mul_one, add_zero, zero_add, hv]
    have hy0gt : 1 < y 0 := by linarith [min_le_left (x 0 - 1) (3 - x 0)]
    have hy0lt : y 0 < 3 := by linarith [min_le_right (x 0 - 1) (3 - x 0)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩), hyz⟩
  · -- k = 5: x = 1, y ∈ (1,4), n = e0
    rcases hk with ⟨hu, hv1, hv4⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 1 - 1) (4 - x 1)) (1 / 2))
    refine ⟨e0, norm_e0, r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h1 : |y 1 - x 1| < min (x 1 - 1) (4 - x 1) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h0 : |y 0 - x 0| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, e0, pt_0, pt_1, pt_2, mul_zero, mul_one, add_zero, hu]
    have hy1gt : 1 < y 1 := by linarith [min_le_left (x 1 - 1) (4 - x 1)]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inl ⟨by linarith, by linarith, by linarith,
        by linarith [min_le_right (x 1 - 1) (4 - x 1)]⟩, hyz⟩
  · -- k = 6: y = 4, x ∈ (0,1), n = e1
    rcases hk with ⟨hu0, hu1, hv⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 0) (1 - x 0)) (1 / 2))
    refine ⟨e1, norm_e1, r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min hu0 (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h0 : |y 0 - x 0| < min (x 0) (1 - x 0) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : |y 1 - x 1| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, e1, pt_0, pt_1, pt_2, mul_zero, mul_one, add_zero, zero_add, hv]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inl ⟨by linarith [min_le_left (x 0) (1 - x 0)],
        by linarith [min_le_right (x 0) (1 - x 0)], by linarith, by linarith⟩, hyz⟩
  · -- k = 7: x = 0, y ∈ (0,4), n = -e0
    rcases hk with ⟨hu, hv0, hv4⟩
    let r := min (min (x 2) (1 - x 2)) (min (min (x 1) (4 - x 1)) (1 / 2))
    refine ⟨-e0, by rw [norm_neg, norm_e0], r,
      lt_min (lt_min hz0 (by linarith)) (lt_min (lt_min hv0 (by linarith)) (by norm_num)), ?_⟩
    intro y hy
    have hyz := hz_ok r (min_le_left _ _) y hy
    have h1 : |y 1 - x 1| < min (x 1) (4 - x 1) :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 1)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h0 : |y 0 - x 0| < 1 / 2 :=
      lt_of_le_of_lt (abs_coord_le_norm (y - x) 0)
        (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [abs_lt] at h0 h1
    rw [mem_U_iff, inner_R3]
    simp only [inQ, PiLp.sub_apply, PiLp.neg_apply, e0, pt_0, pt_1, pt_2,
      mul_zero, mul_one, mul_neg, neg_zero, add_zero, hu]
    constructor
    · rintro ⟨h | h | h, _, _⟩ <;> linarith
    · intro h
      exact ⟨Or.inl ⟨by linarith, by linarith,
        by linarith [min_le_left (x 1) (4 - x 1)], by linarith [min_le_right (x 1) (4 - x 1)]⟩, hyz⟩

private lemma U_frontier_decomp :
    ∀ x ∈ frontier U,
      x ∈ U_verts ∨
      (∃ e ∈ U_edges, x ∈ openSegment ℝ e.p e.q) ∨
      IsFlatFacePoint U x := by
  intro x hx
  rw [frontier, U_isCompact.isClosed.closure_eq] at hx
  rcases hx with ⟨hxU, hxnotint⟩
  rw [mem_U_iff] at hxU
  rcases hxU with ⟨hxQ, hz0, hz1⟩
  rcases Q_decomp (x 0) (x 1) hxQ with hopen | ⟨k, hk0, hk1⟩ | ⟨k, hk⟩
  · rcases eq_or_lt_of_le hz0 with hz0eq | hz0lt
    · exact Or.inr (Or.inr (flat_face_horiz false hopen hz0eq.symm))
    · rcases eq_or_lt_of_le hz1 with hz1eq | hz1lt
      · exact Or.inr (Or.inr (flat_face_horiz true hopen hz1eq))
      · exfalso
        apply hxnotint
        rcases hopen with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact interior_mono (fun _ h => Or.inl (Or.inl h))
            (open_box_subset_interior h1 h2 h3 h4 hz0lt hz1lt)
        · exact interior_mono (fun _ h => Or.inl (Or.inr h))
            (open_box_subset_interior h1 h2 h3 h4 hz0lt hz1lt)
        · exact interior_mono (fun _ h => Or.inr h)
            (open_box_subset_interior h1 h2 h3 h4 hz0lt hz1lt)
  · rcases eq_or_lt_of_le hz0 with hz0eq | hz0lt
    · left
      simp only [U_verts, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(false, k), ?_⟩
      ext i; fin_cases i
      · exact hk0.symm
      · exact hk1.symm
      · simpa [vertAt] using hz0eq
    · rcases eq_or_lt_of_le hz1 with hz1eq | hz1lt
      · left
        simp only [U_verts, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨(true, k), ?_⟩
        ext i; fin_cases i
        · exact hk0.symm
        · exact hk1.symm
        · simpa [vertAt] using hz1eq.symm
      · right; left
        refine ⟨edgeAt (Sum.inl k), ?_, ?_⟩
        · simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨Sum.inl k, rfl⟩
        · rw [edgeAt, openEdge_vert_iff]
          exact ⟨hk0, hk1, hz0lt, hz1lt⟩
  · rcases eq_or_lt_of_le hz0 with hz0eq | hz0lt
    · right; left
      refine ⟨edgeAt (Sum.inr (Sum.inl k)), ?_, ?_⟩
      · simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨Sum.inr (Sum.inl k), rfl⟩
      · rw [edgeAt, openEdge_horiz_iff]
        exact ⟨hk, by simpa using hz0eq.symm⟩
    · rcases eq_or_lt_of_le hz1 with hz1eq | hz1lt
      · right; left
        refine ⟨edgeAt (Sum.inr (Sum.inr k)), ?_, ?_⟩
        · simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨Sum.inr (Sum.inr k), rfl⟩
        · rw [edgeAt, openEdge_horiz_iff]
          exact ⟨hk, by simpa using hz1eq⟩
      · exact Or.inr (Or.inr (flat_face_vert k hk hz0lt hz1lt))

/-- The constructed non-convex polyhedron `P_U`. -/
private noncomputable def P_U : Polyhedron3D where
  carrier := U
  isCompact := U_isCompact
  nonempty := U_nonempty
  isConnected := U_isConnected
  regularClosed := U_regularClosed
  vertices := U_verts
  edges := U_edges
  vertices_subset_frontier := by
    intro v hv
    simp only [U_verts, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨b, k⟩, rfl⟩
    exact vertAt_mem_frontier b k
  edge_endpoints_mem := by
    intro e he
    simp only [U_edges, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨idx, rfl⟩
    simp only [U_verts, Finset.mem_image, Finset.mem_univ, true_and]
    rcases idx with k | (k | k)
    · exact ⟨⟨(false, k), rfl⟩, ⟨(true, k), rfl⟩⟩
    · exact ⟨⟨(false, k), rfl⟩, ⟨(false, next8 k), rfl⟩⟩
    · exact ⟨⟨(true, k), rfl⟩, ⟨(true, next8 k), rfl⟩⟩
  edge_disjoint_vertices := U_edge_disjoint_vertices
  edges_pairwise_disjoint := U_edges_pairwise_disjoint
  edge_dihedral := U_edge_dihedral
  frontier_decomp := U_frontier_decomp

/-- Exact evaluation of the caliper formula for `P_U`: it equals `6`. -/
private lemma P_U_formula_eq_six :
    (∑ e ∈ P_U.edges, ‖e.q - e.p‖ * (Real.pi - e.dihedralAngle)) / (4 * Real.pi) = 6 := by
  classical
  have hsum : ∑ e ∈ P_U.edges, ‖e.q - e.p‖ * (Real.pi - e.dihedralAngle) = 24 * Real.pi := by
    change ∑ e ∈ U_edges, ‖e.q - e.p‖ * (Real.pi - e.dihedralAngle) = 24 * Real.pi
    rw [U_edges, Finset.sum_image (fun a _ b _ h => edgeAt_injective h)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hvert : ∀ k : Fin 8, ‖(edgeAt (Sum.inl k)).q - (edgeAt (Sum.inl k)).p‖ = 1 := by
      intro k
      rw [edgeAt, norm_R3]
      simp [vertAt]
    have hhor : ∀ (b : Bool) (k : Fin 8),
        ‖vertAt b (next8 k) - vertAt b k‖ =
          match k with
          | 0 => 4 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 1 | 7 => 4 := by
      intro b k
      fin_cases k <;> rw [norm_R3] <;> simp [vertAt, next8, v2] <;> norm_num
    have h1 : ∑ k : Fin 8, ‖(edgeAt (Sum.inl k)).q - (edgeAt (Sum.inl k)).p‖ *
        (Real.pi - (edgeAt (Sum.inl k)).dihedralAngle) = 2 * Real.pi := by
      simp_rw [hvert, one_mul, edgeAt]
      rw [Fin.sum_univ_eight]
      simp only [Fin.isValue, Fin.reduceEq, or_self, true_or, or_true, ↓reduceIte]
      ring
    have h2 : ∑ k : Fin 8, ‖(edgeAt (Sum.inr (Sum.inl k))).q - (edgeAt (Sum.inr (Sum.inl k))).p‖ *
        (Real.pi - (edgeAt (Sum.inr (Sum.inl k))).dihedralAngle) = 11 * Real.pi := by
      simp only [edgeAt]
      simp_rw [hhor false]
      rw [Fin.sum_univ_eight]
      ring
    have h3 : ∑ k : Fin 8, ‖(edgeAt (Sum.inr (Sum.inr k))).q - (edgeAt (Sum.inr (Sum.inr k))).p‖ *
        (Real.pi - (edgeAt (Sum.inr (Sum.inr k))).dihedralAngle) = 11 * Real.pi := by
      simp only [edgeAt]
      simp_rw [hhor true]
      rw [Fin.sum_univ_eight]
      ring
    rw [h1, h2, h3]
    ring
  rw [hsum]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma norm_unitVec (θ φ : ℝ) : ‖unitVec θ φ‖ = 1 := by
  rw [norm_R3]
  simp only [unitVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 : (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + (Real.cos θ) ^ 2 = 1 := by
    have hφ := Real.sin_sq_add_cos_sq φ
    have hθ := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [h1, Real.sqrt_one]

private lemma U_diam_bound {x y : R3} (hx : x ∈ U) (hy : y ∈ U) :
    ‖x - y‖ ≤ Real.sqrt 33 := by
  rw [mem_U_iff] at hx hy
  have hxb : 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
    rcases hx.1 with h | h | h <;> exact ⟨by linarith, by linarith, by linarith, by linarith, hx.2.1, hx.2.2⟩
  have hyb : 0 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4 ∧ 0 ≤ y 2 ∧ y 2 ≤ 1 := by
    rcases hy.1 with h | h | h <;> exact ⟨by linarith, by linarith, by linarith, by linarith, hy.2.1, hy.2.2⟩
  rw [norm_R3]
  apply Real.sqrt_le_sqrt
  simp only [PiLp.sub_apply]
  nlinarith

private lemma U_norm_bound {x : R3} (hx : x ∈ U) : ‖x‖ ≤ Real.sqrt 33 := by
  have h0 : pt 0 0 0 ∈ U := by rw [mem_U_iff]; simp [inQ]
  have h := U_diam_bound hx h0
  have heq : x - pt 0 0 0 = x := by ext i; fin_cases i <;> simp
  rwa [heq] at h

private lemma U_image_bdd (u : R3) :
    BddAbove ((fun x => inner ℝ x u) '' U) ∧ BddBelow ((fun x => inner ℝ x u) '' U) := by
  constructor
  · refine ⟨Real.sqrt 33 * ‖u‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc inner ℝ x u ≤ |inner ℝ x u| := le_abs_self _
      _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      _ ≤ Real.sqrt 33 * ‖u‖ := mul_le_mul_of_nonneg_right (U_norm_bound hx) (norm_nonneg u)
  · refine ⟨-(Real.sqrt 33 * ‖u‖), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h : |inner ℝ x u| ≤ Real.sqrt 33 * ‖u‖ :=
      le_trans (abs_real_inner_le_norm x u)
        (mul_le_mul_of_nonneg_right (U_norm_bound hx) (norm_nonneg u))
    linarith [neg_abs_le (inner ℝ x u)]

private lemma caliperDiam_U_le (θ φ : ℝ) :
    caliperDiam U (unitVec θ φ) ≤ Real.sqrt 33 := by
  set u := unitVec θ φ
  have hne : ((fun x => inner ℝ x u) '' U).Nonempty := U_nonempty.image _
  have hbdd := U_image_bdd u
  rw [caliperDiam]
  have hle : sSup ((fun x => inner ℝ x u) '' U) - Real.sqrt 33 ≤
      sInf ((fun x => inner ℝ x u) '' U) := by
    apply le_csInf hne
    rintro _ ⟨y, hy, rfl⟩
    have hsup : sSup ((fun x => inner ℝ x u) '' U) ≤ inner ℝ y u + Real.sqrt 33 := by
      apply csSup_le hne
      rintro _ ⟨x, hx, rfl⟩
      have hdiff : inner ℝ x u - inner ℝ y u ≤ Real.sqrt 33 := by
        rw [← inner_sub_left]
        calc inner ℝ (x - y) u ≤ |inner ℝ (x - y) u| := le_abs_self _
          _ ≤ ‖x - y‖ * ‖u‖ := abs_real_inner_le_norm (x - y) u
          _ = ‖x - y‖ := by rw [norm_unitVec, mul_one]
          _ ≤ Real.sqrt 33 := U_diam_bound hx hy
      linarith
    linarith
  linarith

private lemma continuous_caliperDiam_U : Continuous (fun u : R3 => caliperDiam U u) := by
  have hsup_lip : ∀ u v : R3,
      |sSup ((fun x => inner ℝ x u) '' U) - sSup ((fun x => inner ℝ x v) '' U)| ≤
        Real.sqrt 33 * ‖u - v‖ := by
    have h1 : ∀ u v : R3,
        sSup ((fun x => inner ℝ x u) '' U) - sSup ((fun x => inner ℝ x v) '' U) ≤
          Real.sqrt 33 * ‖u - v‖ := by
      intro u v
      have hne : ((fun x => inner ℝ x u) '' U).Nonempty := U_nonempty.image _
      have hsup : sSup ((fun x => inner ℝ x u) '' U) ≤
          sSup ((fun x => inner ℝ x v) '' U) + Real.sqrt 33 * ‖u - v‖ := by
        apply csSup_le hne
        rintro _ ⟨x, hx, rfl⟩
        have hxle : inner ℝ x v ≤ sSup ((fun x => inner ℝ x v) '' U) :=
          le_csSup (U_image_bdd v).1 ⟨x, hx, rfl⟩
        have hdiff : inner ℝ x u - inner ℝ x v ≤ Real.sqrt 33 * ‖u - v‖ := by
          rw [← inner_sub_right]
          calc inner ℝ x (u - v) ≤ |inner ℝ x (u - v)| := le_abs_self _
            _ ≤ ‖x‖ * ‖u - v‖ := abs_real_inner_le_norm x (u - v)
            _ ≤ Real.sqrt 33 * ‖u - v‖ :=
              mul_le_mul_of_nonneg_right (U_norm_bound hx) (norm_nonneg _)
        linarith
      linarith
    intro u v
    rw [abs_le]
    refine ⟨?_, h1 u v⟩
    have h2 := h1 v u
    rw [norm_sub_rev] at h2
    linarith
  have hinf_lip : ∀ u v : R3,
      |sInf ((fun x => inner ℝ x u) '' U) - sInf ((fun x => inner ℝ x v) '' U)| ≤
        Real.sqrt 33 * ‖u - v‖ := by
    have h1 : ∀ u v : R3,
        sInf ((fun x => inner ℝ x u) '' U) - sInf ((fun x => inner ℝ x v) '' U) ≤
          Real.sqrt 33 * ‖u - v‖ := by
      intro u v
      have hne : ((fun x => inner ℝ x v) '' U).Nonempty := U_nonempty.image _
      have hinf : sInf ((fun x => inner ℝ x u) '' U) - Real.sqrt 33 * ‖u - v‖ ≤
          sInf ((fun x => inner ℝ x v) '' U) := by
        apply le_csInf hne
        rintro _ ⟨x, hx, rfl⟩
        have hxge : sInf ((fun x => inner ℝ x u) '' U) ≤ inner ℝ x u :=
          csInf_le (U_image_bdd u).2 ⟨x, hx, rfl⟩
        have hdiff : inner ℝ x u - inner ℝ x v ≤ Real.sqrt 33 * ‖u - v‖ := by
          rw [← inner_sub_right]
          calc inner ℝ x (u - v) ≤ |inner ℝ x (u - v)| := le_abs_self _
            _ ≤ ‖x‖ * ‖u - v‖ := abs_real_inner_le_norm x (u - v)
            _ ≤ Real.sqrt 33 * ‖u - v‖ :=
              mul_le_mul_of_nonneg_right (U_norm_bound hx) (norm_nonneg _)
        linarith
      linarith
    intro u v
    rw [abs_le]
    refine ⟨?_, h1 u v⟩
    have h2 := h1 v u
    rw [norm_sub_rev] at h2
    linarith
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (2 * (Real.sqrt 33 + 1)), div_pos hε (by positivity), ?_⟩
  intro v hv
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq]
  simp only [caliperDiam]
  have htri :
      |(sSup ((fun x => inner ℝ x v) '' U) - sInf ((fun x => inner ℝ x v) '' U)) -
        (sSup ((fun x => inner ℝ x u) '' U) - sInf ((fun x => inner ℝ x u) '' U))| ≤
        |sSup ((fun x => inner ℝ x v) '' U) - sSup ((fun x => inner ℝ x u) '' U)| +
        |sInf ((fun x => inner ℝ x v) '' U) - sInf ((fun x => inner ℝ x u) '' U)| := by
    have heq :
        (sSup ((fun x => inner ℝ x v) '' U) - sInf ((fun x => inner ℝ x v) '' U)) -
          (sSup ((fun x => inner ℝ x u) '' U) - sInf ((fun x => inner ℝ x u) '' U)) =
        (sSup ((fun x => inner ℝ x v) '' U) - sSup ((fun x => inner ℝ x u) '' U)) -
          (sInf ((fun x => inner ℝ x v) '' U) - sInf ((fun x => inner ℝ x u) '' U)) := by ring
    rw [heq]
    exact abs_sub _ _
  calc _ ≤ Real.sqrt 33 * ‖v - u‖ + Real.sqrt 33 * ‖v - u‖ :=
          le_trans htri (add_le_add (hsup_lip v u) (hinf_lip v u))
    _ = 2 * Real.sqrt 33 * ‖v - u‖ := by ring
    _ ≤ 2 * (Real.sqrt 33 + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
    _ < 2 * (Real.sqrt 33 + 1) * (ε / (2 * (Real.sqrt 33 + 1))) :=
          mul_lt_mul_of_pos_left hv (by positivity)
    _ = ε := by field_simp

private lemma continuous_unitVec : Continuous (fun p : ℝ × ℝ => unitVec p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ =>
      (![Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2, Real.cos p.1] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
    · exact Real.continuous_cos.comp continuous_fst
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1

private lemma avgCaliperDiam_U_lt_six : avgCaliperDiam U < 6 := by
  have hcont_f : Continuous (fun p : ℝ × ℝ => caliperDiam U (unitVec p.1 p.2) * Real.sin p.1) :=
    (continuous_caliperDiam_U.comp continuous_unitVec).mul
      (Real.continuous_sin.comp continuous_fst)
  have hinner_le : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), caliperDiam U (unitVec θ φ) * Real.sin θ) ≤
        2 * Real.pi * Real.sqrt 33 * Real.sin θ := by
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hint1 : IntervalIntegrable (fun φ => caliperDiam U (unitVec θ φ) * Real.sin θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcont_f.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ => Real.sqrt 33 * Real.sin θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint1 hint2
      (fun φ _ => mul_le_mul_of_nonneg_right (caliperDiam_U_le θ φ) hsin)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  have hcont_outer : Continuous (fun θ : ℝ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), caliperDiam U (unitVec θ φ) * Real.sin θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => caliperDiam U (unitVec θ φ) * Real.sin θ) hcont_f 0 (2 * Real.pi)
  have houter_le :
      (∫ θ in (0 : ℝ)..Real.pi,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), caliperDiam U (unitVec θ φ) * Real.sin θ) ≤
      4 * Real.pi * Real.sqrt 33 := by
    have hint1 : IntervalIntegrable
        (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), caliperDiam U (unitVec θ φ) * Real.sin θ)
        MeasureTheory.volume 0 Real.pi :=
      hcont_outer.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ => 2 * Real.pi * Real.sqrt 33 * Real.sin θ)
        MeasureTheory.volume 0 Real.pi :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on (le_of_lt Real.pi_pos) hint1 hint2 hinner_le
    have hconst : (∫ θ in (0 : ℝ)..Real.pi, 2 * Real.pi * Real.sqrt 33 * Real.sin θ) =
        4 * Real.pi * Real.sqrt 33 := by
      rw [intervalIntegral.integral_const_mul, integral_sin]
      simp only [Real.cos_pi, Real.cos_zero]
      ring
    linarith
  have havg_le : avgCaliperDiam U ≤ Real.sqrt 33 := by
    rw [avgCaliperDiam]
    have hpos : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
    calc (1 / (4 * Real.pi)) *
          (∫ θ in (0 : ℝ)..Real.pi,
            ∫ φ in (0 : ℝ)..(2 * Real.pi), caliperDiam U (unitVec θ φ) * Real.sin θ)
        ≤ (1 / (4 * Real.pi)) * (4 * Real.pi * Real.sqrt 33) :=
          mul_le_mul_of_nonneg_left houter_le (le_of_lt hpos)
      _ = Real.sqrt 33 := by
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          field_simp
  have hsqrt : Real.sqrt 33 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end S_mo_306404_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306404.main) := by
  intro h
  have heq := h S_mo_306404_Proof.P_U S_mo_306404_Proof.U_not_convex
  rw [S_mo_306404_Proof.P_U_formula_eq_six] at heq
  exact ne_of_lt S_mo_306404_Proof.avgCaliperDiam_U_lt_six heq
