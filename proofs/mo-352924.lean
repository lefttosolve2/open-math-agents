import OMAStatements.S_mo_352924

namespace OMA.S_mo_352924.Helper

open scoped NNReal

lemma latticeVector_ne_zero {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    latticeVector v ≠ 0 := by
  intro h
  apply hv
  ext i
  exact Int.cast_eq_zero.mp (congrFun h i)

lemma eq_zero_of_add_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : PointedCone ℝ E) (hC : ∀ v ∈ C, -v ∈ C → v = 0)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) (huv : u + v = 0) : u = 0 := by
  apply hC u hu
  have : -u = v := neg_eq_of_add_eq_zero_right huv
  simpa [this] using hv

lemma mem_hull_finset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Finset E) (x : E) :
    x ∈ PointedCone.hull ℝ (T : Set E) ↔
      ∃ f : E → ℝ, (∀ t ∈ T, 0 ≤ f t) ∧ ∑ t ∈ T, f t • t = x := by
  rw [PointedCone.hull, Submodule.mem_span_finset]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ⟨fun t => (f t : ℝ), fun t _ => (f t).2, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    classical
    refine ⟨fun t => if h : t ∈ T then ⟨f t, hf t h⟩ else 0, ?_, ?_⟩
    · intro t ht
      simp only [Function.mem_support, ne_eq, dite_eq_right_iff, not_forall] at ht
      exact ht.1
    · apply Finset.sum_congr rfl
      intro t ht
      simp [ht]

lemma smul_mem_hull_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g x : E} : x ∈ PointedCone.hull ℝ ({g} : Set E) ↔ ∃ c : ℝ, 0 ≤ c ∧ c • g = x := by
  rw [PointedCone.hull, Submodule.mem_span_singleton]
  exact ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

lemma nonneg_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : PointedCone ℝ E} {c : ℝ} {x : E} (hc : 0 ≤ c) (hx : x ∈ C) : c • x ∈ C :=
  C.smul_mem hc hx

lemma sum_nonneg_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : PointedCone ℝ E} (T : Finset E) (hT : ∀ t ∈ T, t ∈ C)
    (f : E → ℝ) (hf : ∀ t ∈ T, 0 ≤ f t) : (∑ t ∈ T, f t • t) ∈ C := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [C.zero_mem]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact C.add_mem
      (nonneg_smul_mem (hf a (Finset.mem_insert_self a s)) (hT a (Finset.mem_insert_self a s)))
      (ih (fun t ht => hT t (Finset.mem_insert_of_mem ht))
          (fun t ht => hf t (Finset.mem_insert_of_mem ht)))

lemma not_mem_hull_erase_of_minimal {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (C : PointedCone ℝ E) (T : Finset E) (hTC : PointedCone.hull ℝ (T : Set E) = C)
    (hmin : ∀ T' ⊆ T, PointedCone.hull ℝ (T' : Set E) = C → T.card ≤ T'.card)
    {t : E} (ht : t ∈ T) :
    t ∉ PointedCone.hull ℝ ((T.erase t : Finset E) : Set E) := by
  intro ht_hull
  have hcard : T.card ≤ (T.erase t).card := by
    apply hmin (T.erase t) (Finset.erase_subset t T)
    apply le_antisymm
    · exact (Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset t T))).trans_eq hTC
    · rw [← hTC]
      apply Submodule.span_le.mpr
      intro s hs
      rcases eq_or_ne s t with rfl | hne
      · exact ht_hull
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hs⟩))
  have hlt : (T.erase t).card < T.card := Finset.card_erase_lt_of_mem ht
  omega

lemma isFaceOf_hull_singleton_of_minimal {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (C : PointedCone ℝ E) (hC : ∀ v ∈ C, -v ∈ C → v = 0)
    (T : Finset E) (hTC : PointedCone.hull ℝ (T : Set E) = C)
    (hmin : ∀ T' ⊆ T, PointedCone.hull ℝ (T' : Set E) = C → T.card ≤ T'.card)
    {g : E} (hg : g ∈ T) :
    g ≠ 0 ∧ (PointedCone.hull ℝ ({g} : Set E)).IsFaceOf C := by
  have hne_of_mem : ∀ {t : E}, t ∈ T → t ≠ 0 := by
    intro t ht h0
    subst h0
    exact not_mem_hull_erase_of_minimal C T hTC hmin ht (Submodule.zero_mem _)
  have hg_ne : g ≠ 0 := hne_of_mem hg
  refine ⟨hg_ne, ?_⟩
  have hgC : g ∈ C := hTC ▸ Submodule.subset_span (Finset.mem_coe.mpr hg)
  have hF_le : PointedCone.hull ℝ ({g} : Set E) ≤ C :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgC)
  refine ⟨hF_le, ?_⟩
  intro x y a hx hy ha hxy
  rw [← hTC, mem_hull_finset_iff] at hx hy
  rcases hx with ⟨α, hα, rfl⟩
  rcases hy with ⟨β, hβ, rfl⟩
  rcases smul_mem_hull_singleton.mp hxy with ⟨c, _, hcg⟩
  have hT_sub : ∀ t ∈ T, t ∈ C := fun t ht => hTC ▸ Submodule.subset_span (Finset.mem_coe.mpr ht)
  let γ : E → ℝ := fun t => a * α t + β t
  have hγ : ∀ t ∈ T, 0 ≤ γ t := fun t ht =>
    add_nonneg (mul_nonneg ha.le (hα t ht)) (hβ t ht)
  have hsum : ∑ t ∈ T, γ t • t = c • g := by
    rw [hcg, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp [γ, add_smul, smul_smul]
  rw [← Finset.add_sum_erase T (fun t => γ t • t) hg] at hsum
  have hdiff : (c - γ g) • g = ∑ t ∈ T.erase g, γ t • t := by
    rw [sub_smul]
    exact (eq_sub_iff_add_eq'.mpr hsum).symm
  have hrest_mem : (∑ t ∈ T.erase g, γ t • t) ∈ C :=
    sum_nonneg_smul_mem (T.erase g) (fun t ht => hT_sub t (Finset.erase_subset _ _ ht))
      γ (fun t ht => hγ t (Finset.erase_subset _ _ ht))
  rcases lt_trichotomy (c - γ g) 0 with hlt | heq | hgt
  · have hpos : 0 < -(c - γ g) := neg_pos.mpr hlt
    have hzero : (-(c - γ g)) • g + ∑ t ∈ T.erase g, γ t • t = 0 := by
      rw [neg_smul, ← hdiff, neg_add_cancel]
    have hsmul0 : (-(c - γ g)) • g = 0 :=
      eq_zero_of_add_eq_zero C hC (nonneg_smul_mem hpos.le hgC) hrest_mem hzero
    rcases smul_eq_zero.mp hsmul0 with hc0 | hg0
    · linarith
    · exact absurd hg0 hg_ne
  · have hzero : ∑ t ∈ T.erase g, γ t • t = 0 := by
      rw [← hdiff, heq, zero_smul]
    have hγ0 : ∀ t ∈ T.erase g, γ t = 0 := by
      intro t ht
      have hsplit := Finset.add_sum_erase (T.erase g) (fun s => γ s • s) ht
      rw [hzero] at hsplit
      have ht_mem : γ t • t ∈ C :=
        nonneg_smul_mem (hγ t (Finset.erase_subset _ _ ht))
          (hT_sub t (Finset.erase_subset _ _ ht))
      have hrest2_mem : (∑ s ∈ (T.erase g).erase t, γ s • s) ∈ C :=
        sum_nonneg_smul_mem ((T.erase g).erase t)
          (fun s hs => hT_sub s (Finset.erase_subset _ _ (Finset.erase_subset _ _ hs)))
          γ (fun s hs => hγ s (Finset.erase_subset _ _ (Finset.erase_subset _ _ hs)))
      have hterm0 : γ t • t = 0 := eq_zero_of_add_eq_zero C hC ht_mem hrest2_mem hsplit
      rcases smul_eq_zero.mp hterm0 with h1 | h2
      · exact h1
      · exact absurd h2 (hne_of_mem (Finset.erase_subset _ _ ht))
    have hα0 : ∀ t ∈ T.erase g, α t = 0 := by
      intro t ht
      have h1 := hγ0 t ht
      have h2 := hα t (Finset.erase_subset _ _ ht)
      have h3 := hβ t (Finset.erase_subset _ _ ht)
      dsimp [γ] at h1
      nlinarith
    rw [smul_mem_hull_singleton]
    refine ⟨α g, hα g hg, ?_⟩
    rw [← Finset.add_sum_erase T (fun t => α t • t) hg]
    have : ∑ t ∈ T.erase g, α t • t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      rw [hα0 t ht, zero_smul]
    rw [this, add_zero]
  · have hg_hull : g ∈ PointedCone.hull ℝ ((T.erase g : Finset E) : Set E) := by
      rw [mem_hull_finset_iff]
      refine ⟨fun t => (c - γ g)⁻¹ * γ t, ?_, ?_⟩
      · intro t ht
        exact mul_nonneg (inv_nonneg.mpr hgt.le) (hγ t (Finset.erase_subset _ _ ht))
      · calc ∑ t ∈ T.erase g, ((c - γ g)⁻¹ * γ t) • t
            = ∑ t ∈ T.erase g, (c - γ g)⁻¹ • (γ t • t) := by
                apply Finset.sum_congr rfl; intro t _; rw [mul_smul]
          _ = (c - γ g)⁻¹ • ∑ t ∈ T.erase g, γ t • t := (Finset.smul_sum).symm
          _ = (c - γ g)⁻¹ • ((c - γ g) • g) := by rw [hdiff]
          _ = g := by rw [← mul_smul, inv_mul_cancel₀ hgt.ne', one_smul]
    exact absurd hg_hull (not_mem_hull_erase_of_minimal C T hTC hmin hg)

end OMA.S_mo_352924.Helper

theorem OMA.solution : type_of% @OMA.S_mo_352924.main := by
  intro n fan σ ⟨hσ_mem, v, hv0, hvσ, _⟩
  classical
  obtain ⟨generators, hgen⟩ := fan.integral_generators σ hσ_mem
  let S : Finset (Fin n → ℝ) := generators.image OMA.S_mo_352924.latticeVector
  have hS : PointedCone.hull ℝ (S : Set (Fin n → ℝ)) = σ := by
    rw [hgen, Finset.coe_image]
  let valid : Finset (Finset (Fin n → ℝ)) :=
    S.powerset.filter (fun T => PointedCone.hull ℝ (T : Set (Fin n → ℝ)) = σ)
  have hS_valid : S ∈ valid := by
    simp [valid, hS]
  obtain ⟨T, hT_valid, hT_min⟩ := Finset.exists_min_image valid Finset.card ⟨S, hS_valid⟩
  simp only [valid, Finset.mem_filter, Finset.mem_powerset] at hT_valid
  obtain ⟨hTS, hT_hull⟩ := hT_valid
  have hmin : ∀ T' ⊆ T, PointedCone.hull ℝ (T' : Set (Fin n → ℝ)) = σ → T.card ≤ T'.card := by
    intro T' hT'T hT'σ
    apply hT_min T'
    simp [valid, Finset.Subset.trans hT'T hTS, hT'σ]
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hT_empty
    rw [hT_empty, Finset.coe_empty, PointedCone.hull, Submodule.span_empty] at hT_hull
    rw [← hT_hull] at hvσ
    exact OMA.S_mo_352924.Helper.latticeVector_ne_zero hv0 (by simpa using hvσ)
  let divisors : Finset (OMA.S_mo_352924.Cone n) :=
    T.image (fun g => PointedCone.hull ℝ ({g} : Set (Fin n → ℝ)))
  refine ⟨divisors, hT_ne.image _, ?_, ?_⟩
  · intro ρ hρ
    rw [Finset.mem_image] at hρ
    rcases hρ with ⟨g, hgT, rfl⟩
    obtain ⟨hg_ne, hg_face⟩ :=
      OMA.S_mo_352924.Helper.isFaceOf_hull_singleton_of_minimal
        σ (fan.strongly_convex σ hσ_mem) T hT_hull hmin hgT
    exact ⟨fan.faces_mem hσ_mem hg_face, g, hg_ne, rfl⟩
  · refine ⟨hσ_mem, ?_, ?_⟩
    · intro ρ hρ
      rw [Finset.mem_image] at hρ
      rcases hρ with ⟨g, hgT, rfl⟩
      exact (OMA.S_mo_352924.Helper.isFaceOf_hull_singleton_of_minimal
        σ (fan.strongly_convex σ hσ_mem) T hT_hull hmin hgT).2.le
    · intro τ _ hτσ hdivτ
      apply le_antisymm hτσ
      rw [← hT_hull]
      apply Submodule.span_le.mpr
      intro g hg
      have hρ_mem : PointedCone.hull ℝ ({g} : Set (Fin n → ℝ)) ∈ divisors :=
        Finset.mem_image.mpr ⟨g, Finset.mem_coe.mp hg, rfl⟩
      exact hdivτ _ hρ_mem (Submodule.subset_span (Set.mem_singleton g))
