import OMAStatements.S_arxiv_2311_18050

-- Problem: Refined Harder-Narasimhan filtrations in moduli theory
-- Upstream: formal-conjectures statements/arxiv-2311.18050.lean:0 (declaration OMA.S_arxiv_2311_18050.main)
-- Credit: @elinalise-dragonroad (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  classical
  intro N _ _ _ B _ hpos S hne γ hγ
  obtain ⟨x₀, hx₀⟩ := hne
  have hγne : γ ≠ 0 := by
    intro h; rw [h] at hγ; simpa using hγ x₀ hx₀
  have hB : 0 < B γ γ := hpos γ hγne
  have hB0 : (B γ γ) ≠ 0 := ne_of_gt hB
  set d : ℚ := (B γ γ)⁻¹ with hd_def
  set v : N := -d • γ with hv_def
  constructor
  · -- forward: 0 in the shifted hull forces γ into the cone over S
    intro hmem
    obtain ⟨ι, hFi, w, z, hw₀, hw₁, hz, hx⟩ := mem_convexHull_iff_exists_fintype.mp hmem
    choose x hxS hvx using fun i => Set.mem_vadd_set.mp (hz i)
    simp only [vadd_eq_add] at hvx
    obtain ⟨H, hHy⟩ : ∃ H : N → N, ∀ y, H y = (∑ i, if x i = y then w i else 0) • y :=
      ⟨fun y => (∑ i, if x i = y then w i else 0) • y, fun _ => rfl⟩
    refine ⟨fun y => B γ γ * ∑ i, if x i = y then w i else 0, ?_, ?_⟩
    · intro y hy
      refine mul_nonneg hB.le ?_
      exact Finset.sum_nonneg (fun i _ => by
        by_cases hxy : x i = y <;> simp [hxy, hw₀ i])
    · have hA : ∑ y ∈ S, H y = ∑ i, w i • x i := by
        have e1 : ∑ y ∈ S, H y = ∑ y ∈ S, ∑ i, (if x i = y then w i else 0) • y :=
          Finset.sum_congr rfl (fun y _ => by rw [hHy]; exact Finset.sum_smul)
        have e2 : ∑ y ∈ S, ∑ i, (if x i = y then w i else 0) • y
            = ∑ i, ∑ y ∈ S, (if x i = y then w i else 0) • y := Finset.sum_comm
        have hpt : ∀ (i : ι) (y : N), y ∈ S →
            ((if x i = y then w i else 0) • y = if x i = y then w i • y else 0) := by
          intro i y _
          by_cases hxy : x i = y
          · simp only [if_pos hxy]
          · simp only [if_neg hxy, zero_smul]
        have e3 : ∑ i, ∑ y ∈ S, (if x i = y then w i else 0) • y = ∑ i, w i • x i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine (Finset.sum_congr rfl (fun y hy => hpt i y hy)).trans ?_
          rw [Finset.sum_ite_eq S (x i) (fun y => w i • y),
            if_pos (Finset.mem_coe.mp (hxS i))]
        exact e1.trans (e2.trans e3)
      have hxX : ∑ i, w i • x i = -v := by
        have h1 : ∑ i, w i • z i = 0 := hx
        simp only [← hvx, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw₁, one_smul] at h1
        rw [eq_neg_iff_add_eq_zero, add_comm, h1]
      have hfactor : ∑ y ∈ S, (B γ γ * ∑ i, if x i = y then w i else 0) • y
          = B γ γ • ∑ i, w i • x i := by
        refine (Finset.sum_congr rfl (fun y _ => mul_smul (B γ γ)
          (∑ i, if x i = y then w i else 0) y)).trans ?_
        refine (Finset.sum_congr rfl (fun y _ => by rw [← hHy])).trans ?_
        rw [← Finset.smul_sum, hA]
      rw [hfactor, hxX, hv_def, ← neg_smul, neg_neg, smul_smul, hd_def,
        mul_inv_cancel₀ hB0, one_smul]
  · -- reverse: cone coefficients renormalize to simplex weights
    rintro ⟨c, hc₀, hc₁⟩
    obtain ⟨F, hFy⟩ : ∃ F : N → ℚ, ∀ y, F y = c y * d := ⟨fun y => c y * d, fun _ => rfl⟩
    obtain ⟨G, hGy⟩ : ∃ G : N → N, ∀ y, G y = c y • y := ⟨fun y => c y • y, fun _ => rfl⟩
    have hsumc : ∑ y ∈ S, c y = B γ γ := by
      have h2 : B γ (∑ y ∈ S, c y • y) = ∑ y ∈ S, c y := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [map_smul, smul_eq_mul, hγ y hy, mul_one]
      rw [← h2, hc₁]
    have hcoS : ∑ y ∈ S, F y = B γ γ * d := by
      rw [Finset.sum_congr rfl (fun y _ => hFy y), ← Finset.sum_mul S c d, hsumc]
    have hco : ∑ i : ↥S, F (i : N) = ∑ y ∈ S, F y := by
      rw [Finset.univ_eq_attach S]; exact Finset.sum_attach S F
    have hw₁ : ∑ i : ↥S, F (i : N) = 1 := by
      rw [hco, hcoS, hd_def]; exact mul_inv_cancel₀ hB0
    have hz : ∀ i : ↥S, v + (i : N) ∈ v +ᵥ (S : Set N) := fun i =>
      Set.mem_vadd_set.mpr ⟨(i : N), i.property, by rw [vadd_eq_add]⟩
    have hterm : ∀ y : N, F y • y = d • G y := by
      intro y; rw [hFy, hGy, mul_smul, smul_comm]
    have hc₁G : ∑ y ∈ S, G y = γ := by
      rw [Finset.sum_congr rfl (fun y _ => hGy y)]; exact hc₁
    have hx : ∑ i : ↥S, F (i : N) • (v + (i : N)) = 0 := by
      have hsplit : ∑ i : ↥S, F (i : N) • (v + (i : N))
          = (∑ i : ↥S, F (i : N) • v) + ∑ i : ↥S, F (i : N) • (i : N) := by
        refine (Finset.sum_congr rfl (fun (i : ↥S) (_ : i ∈ Finset.univ) =>
          smul_add (F (i : N)) v (i : N))).trans ?_
        exact Finset.sum_add_distrib (f := fun i : ↥S => F (i : N) • v)
          (g := fun i : ↥S => F (i : N) • (i : N))
      have hsecond : ∑ i : ↥S, F (i : N) • (i : N) = d • γ := by
        have e1 : ∑ i : ↥S, F (i : N) • (i : N) = ∑ i : ↥S, d • G (i : N) :=
          Finset.sum_congr rfl (fun i _ => hterm (i : N))
        have e2 : ∑ i : ↥S, d • G (i : N) = d • ∑ i : ↥S, G (i : N) := by
          rw [← Finset.smul_sum]
        rw [e1, e2, Finset.univ_eq_attach S, Finset.sum_attach S G, hc₁G]
      rw [hsplit, ← Finset.sum_smul, hw₁, one_smul, hsecond, hv_def, neg_smul,
        neg_add_cancel]
    have hFpos : ∀ i : ↥S, 0 ≤ F (i : N) := by
      intro i
      rw [hFy]
      exact mul_nonneg (hc₀ (i : N) i.property) (le_of_lt (inv_pos.mpr hB))
    exact mem_convexHull_of_exists_fintype (fun i : ↥S => F (i : N))
      (fun i : ↥S => v + (i : N)) hFpos hw₁ hz hx
