import OMAStatements.S_mo_418655

open OMA.S_mo_418655

lemma hull_compact {k : ℕ} {S : Set (Fin k → ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp
  let G : (Fin (k+1) → ℝ) × (Fin (k+1) → Fin k → ℝ) → (Fin k → ℝ) :=
    fun p => ∑ i, p.1 i • p.2 i
  have hG : Continuous G := by
    unfold G; fun_prop
  have hD : IsCompact (stdSimplex ℝ (Fin (k+1)) ×ˢ
      Set.pi Set.univ (fun _ : Fin (k+1) => S)) :=
    IsCompact.prod (isCompact_stdSimplex ℝ (Fin (k+1))) (isCompact_univ_pi fun _ => hS)
  have key : convexHull ℝ S = G '' (stdSimplex ℝ (Fin (k+1)) ×ˢ
      Set.pi Set.univ (fun _ : Fin (k+1) => S)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ k + 1 := by
        have h1 := hai.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ k := by
          simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (α := ι) (β := Fin (k+1)) (by simpa using hcard)
      have hew : ∀ i, Function.extend e w 0 (e i) = w i := fun i => e.injective.extend_apply _ _ _
      have hez : ∀ i, Function.extend e z (fun _ => s0) (e i) = z i :=
        fun i => e.injective.extend_apply _ _ _
      have hout : ∀ j, j ∉ Set.range e → Function.extend e w 0 j = 0 := by
        intro j hj
        rw [Function.extend_apply' _ _ _ (by simpa using hj)]
        rfl
      refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => s0)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        show 0 ≤ Function.extend e w 0 j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hew]; exact (hw i).le
        · rw [hout j hj]
      · show ∑ j, Function.extend e w 0 j = 1
        rw [← hsum]
        exact (Fintype.sum_of_injective e e.injective _ _ hout (fun i => (hew i).symm)).symm
      · intro j _
        show Function.extend e z (fun _ => s0) j ∈ S
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hez]; exact hz ⟨i, rfl⟩
        · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
          exact hs0
      · show ∑ j, Function.extend e w 0 j • Function.extend e z (fun _ => s0) j = x
        rw [← hx]
        refine (Fintype.sum_of_injective e e.injective _ _ ?_ (fun i => ?_)).symm
        · intro j hj
          simp [hout j hj]
        · rw [hew, hez]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      refine (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2 ?_
      intro i _
      exact subset_convexHull ℝ S (hz i (Set.mem_univ i))
  rw [key]
  exact hD.image hG

lemma pointed_convex {k : ℕ} (C : Set (Fin k → ℝ)) (hconv : Convex ℝ C)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) (hpt : ∀ x, x ∈ C → -x ∈ C → x = 0) :
    Convex ℝ {y : Fin k → ℝ | y ∈ C ∧ y ≠ 0} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxC, hx0⟩ := hx
  obtain ⟨hyC, hy0⟩ := hy
  refine ⟨hconv hxC hyC ha hb hab, ?_⟩
  intro h0
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    apply hy0
    simpa using h0
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    apply hx0
    simpa using h0
  apply hx0
  apply hpt x hxC
  have hxe : -x = (b / a) • y := by
    have h1 : a • x = -(b • y) := eq_neg_of_add_eq_zero_left h0
    have h2 : x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
    rw [h2, h1, smul_neg, smul_smul, neg_neg, div_eq_inv_mul]
  rw [hxe]
  exact hcone _ (div_nonneg hb ha) y hyC

lemma exists_sep {k : ℕ} (C : Set (Fin k → ℝ)) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) (hpt : ∀ x, x ∈ C → -x ∈ C → x = 0) :
    ∃ g : Fin k → ℚ, ∀ x ∈ C, ∀ i, |x i| ≤ ∑ j, (g j : ℝ) * x j := by
  set S : Set (Fin k → ℝ) := C ∩ Metric.sphere (0 : Fin k → ℝ) 1 with hS
  have hSc : IsCompact S := (isCompact_sphere (0 : Fin k → ℝ) 1).inter_left hcl
  have hK : IsCompact (convexHull ℝ S) := hull_compact hSc
  have hsub : convexHull ℝ S ⊆ {y : Fin k → ℝ | y ∈ C ∧ y ≠ 0} := by
    apply convexHull_min _ (pointed_convex C hconv hcone hpt)
    intro y hy
    refine ⟨hy.1, ?_⟩
    rintro rfl
    simpa using hy.2
  have hdisj : Disjoint ({0} : Set (Fin k → ℝ)) (convexHull ℝ S) := by
    rw [Set.disjoint_singleton_left]
    intro h
    exact (hsub h).2 rfl
  obtain ⟨f, u, v, hf1, huv, hf2⟩ := geometric_hahn_banach_compact_closed (convex_singleton 0)
    isCompact_singleton (convex_convexHull ℝ S) hK.isClosed hdisj
  have hf0 : f 0 = 0 := map_zero f
  have hu : 0 < u := by have := hf1 0 rfl; rw [hf0] at this; linarith
  have hv : 0 < v := by linarith
  have hfx : ∀ x ∈ C, v * ‖x‖ ≤ f x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hy : ‖x‖⁻¹ • x ∈ S := by
      refine ⟨hcone _ (inv_nonneg.mpr hn.le) x hx, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have := hf2 _ (subset_convexHull ℝ S hy)
    rw [map_smul, smul_eq_mul] at this
    have h3 : v * ‖x‖ < f x := by
      have := mul_lt_mul_of_pos_left this hn
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
      linarith
    exact h3.le
  have hrep : ∀ x : Fin k → ℝ, f x = ∑ j, x j * f (Pi.single j 1) := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) x
    refine this.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [h1, smul_eq_mul]
    rfl
  set gr : Fin k → ℝ := fun j => (2 / v) * f (Pi.single j 1) with hgr
  have hgx : ∀ x, ∑ j, gr j * x j = (2 / v) * f x := by
    intro x
    rw [hrep x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hgr]; ring
  have hδ : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hq : ∀ j, ∃ q : ℚ, gr j < q ∧ (q : ℝ) < gr j + 1 / (k + 1) := fun j =>
    exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  refine ⟨q, fun x hx i => ?_⟩
  have hxn : 0 ≤ ‖x‖ := norm_nonneg x
  have hxi : |x i| ≤ ‖x‖ := by simpa using norm_le_pi_norm x i
  have hmain : 2 * ‖x‖ ≤ ∑ j, gr j * x j := by
    rw [hgx x]
    have := hfx x hx
    have h2 : 2 * ‖x‖ = (2 / v) * (v * ‖x‖) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have herr : ∀ j, -(1 / ((k : ℝ) + 1)) * ‖x‖ ≤ ((q j : ℝ) - gr j) * x j := by
    intro j
    have hxj : |x j| ≤ ‖x‖ := by simpa using norm_le_pi_norm x j
    have hd0 : 0 ≤ (q j : ℝ) - gr j := by linarith [hq1 j]
    have hd1 : (q j : ℝ) - gr j ≤ 1 / ((k : ℝ) + 1) := by linarith [hq2 j]
    have h1 : -‖x‖ ≤ x j := by linarith [neg_abs_le (x j)]
    nlinarith [mul_le_mul_of_nonneg_right hd1 hxn, mul_le_mul_of_nonneg_left h1 hd0]
  have hsum : ∑ j, (q j : ℝ) * x j = ∑ j, gr j * x j + ∑ j, ((q j : ℝ) - gr j) * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have herr' : -‖x‖ ≤ ∑ j, ((q j : ℝ) - gr j) * x j := by
    have h1 : ∑ _j : Fin k, (-(1 / ((k : ℝ) + 1)) * ‖x‖) ≤
        ∑ j, ((q j : ℝ) - gr j) * x j := Finset.sum_le_sum fun j _ => herr j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (k : ℝ) * (-(1 / ((k : ℝ) + 1)) * ‖x‖) ≥ -‖x‖ := by
      have hk : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have : (k : ℝ) * (-(1 / ((k : ℝ) + 1)) * ‖x‖) = -((k : ℝ) / ((k : ℝ) + 1)) * ‖x‖ := by
        field_simp
      rw [this]
      nlinarith
    linarith
  calc |x i| ≤ ‖x‖ := hxi
    _ ≤ ∑ j, (q j : ℝ) * x j := by rw [hsum]; linarith

lemma build {k : ℕ} (C : Set (Fin k → ℝ)) (f : Fin k → ℚ)
    (hf : ∀ x ∈ C, ∀ i, |x i| ≤ ∑ j, (f j : ℝ) * x j) (ht : (1 : ℚ) + ∑ j, f j ≠ 0) :
    ∃ b : Fin k → (Fin k → ℝ), LinearIndependent ℝ b ∧ (∀ i j, ∃ q : ℚ, b i j = q) ∧
      ∀ x ∈ C, ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i := by
  classical
  set r : ℚ := 1 + ∑ j, f j with hr
  have hr' : (r : ℝ) = 1 + ∑ j, (f j : ℝ) := by simp [hr]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast ht
  let b : Fin k → (Fin k → ℝ) := fun j i => (if i = j then 1 else 0) - ((f j / r : ℚ) : ℝ)
  have hid : ∀ x : Fin k → ℝ, x = ∑ i, ((∑ j, (f j : ℝ) * x j) + x i) • b i := by
    intro x
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b]
    set F : ℝ := ∑ j, (f j : ℝ) * x j with hF
    have e1 : ∑ i, (F + x i) * ((if m = i then (1 : ℝ) else 0) - ((f i / r : ℚ) : ℝ))
        = (F + x m) - (F * ∑ i, (f i : ℝ) / r + (∑ i, (f i : ℝ) * x i) / r) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1]
    have e2 : ∑ i, (f i : ℝ) / r = (r - 1) / r := by
      rw [← Finset.sum_div, hr']; ring_nf
    rw [e2, ← hF]
    field_simp
    ring
  refine ⟨b, ?_, ?_, ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · intro x _
      rw [hid x]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp
  · intro i j
    refine ⟨(if j = i then 1 else 0) - f i / r, ?_⟩
    simp only [b]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · intro x hx
    refine ⟨fun i => (∑ j, (f j : ℝ) * x j) + x i, fun i => ?_, hid x⟩
    have := hf x hx i
    have := neg_abs_le (x i)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_418655.main := by
  intro k C hcl hconv hcone hpt
  obtain ⟨g, hg⟩ := exists_sep C hcl hconv hcone hpt
  by_cases h : (1 : ℚ) + ∑ j, g j = 0
  · refine build C (fun j => 2 * g j) (fun x hx i => ?_) ?_
    · have h1 := hg x hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      have : ∑ j, ((2 * g j : ℚ) : ℝ) * x j = 2 * ∑ j, (g j : ℝ) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [this]
      linarith
    · rw [← Finset.mul_sum]
      have : ∑ j, g j = -1 := by linarith
      rw [this]; norm_num
  · exact build C g hg h
