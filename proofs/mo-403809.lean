import OMAStatements.S_mo_403809

open Tropical Filter Topology OMA.S_mo_403809

private def mkHom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
    [Semiring S] (f : A → S) (hf : Admissible f) : Tropical (WithTop A) →+* S where
  toFun x := match untrop x with
    | ⊤ => 0
    | (a : A) => f a
  map_zero' := rfl
  map_one' := hf.1
  map_mul' x y := by
    cases hx : untrop x with
    | top =>
      have : untrop (x * y) = ⊤ := by simp [hx]
      simp [this]
    | coe a =>
      cases hy : untrop y with
      | top =>
        have : untrop (x * y) = ⊤ := by simp [hy]
        simp [this]
      | coe b =>
        have : untrop (x * y) = ((a + b : A) : WithTop A) := by simp [hx, hy]
        simp only [this]
        exact hf.2.1 a b
  map_add' x y := by
    cases hx : untrop x with
    | top =>
      cases hy : untrop y with
      | top =>
        have : untrop (x + y) = ⊤ := by simp [hx, hy]
        simp [this]
      | coe b =>
        have : untrop (x + y) = (b : WithTop A) := by simp [hx, hy]
        simp [this]
    | coe a =>
      cases hy : untrop y with
      | top =>
        have : untrop (x + y) = (a : WithTop A) := by simp [hx, hy]
        simp [this]
      | coe b =>
        have : untrop (x + y) = ((min a b : A) : WithTop A) := by
          simp [hx, hy]
        simp only [this]
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, hf.2.2 a b hab]
        · rw [min_eq_right hba, add_comm, hf.2.2 b a hba]

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  have hpart1 : Admissible f ↔
      ∃! F : Tropical (WithTop A) →+* S, ∀ a : A, F (trop (a : WithTop A)) = f a := by
    constructor
    · intro hf
      refine ⟨mkHom f hf, fun a => rfl, fun G hG => ?_⟩
      ext x
      cases hx : untrop x with
      | top =>
        have hx0 : x = 0 := by rw [← trop_untrop x, hx]; rfl
        rw [hx0, map_zero, map_zero]
      | coe a =>
        have hxa : x = trop (a : WithTop A) := by rw [← trop_untrop x, hx]
        rw [hxa, hG a]; rfl
    · rintro ⟨F, hF, _⟩
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hF 0
        have h0 : trop ((0 : A) : WithTop A) = 1 := rfl
        rw [h0, map_one] at h1
        exact h1.symm
      · intro a b
        have hmul : trop (((a + b : A) : WithTop A)) = trop (a : WithTop A) * trop (b : WithTop A) := rfl
        rw [← hF (a + b), hmul, map_mul, hF a, hF b]
      · intro a b hab
        have hadd : trop (a : WithTop A) + trop (b : WithTop A) = trop (a : WithTop A) := by
          change trop (min (a : WithTop A) (b : WithTop A)) = trop (a : WithTop A)
          rw [min_eq_left (WithTop.coe_le_coe.mpr hab)]
        rw [← hF a, ← hF b, ← map_add, hadd]
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨hf, hcont, htend⟩
    obtain ⟨F, hF, huniq⟩ := hpart1.mp hf
    have hFtop : F (trop (⊤ : WithTop A)) = 0 := map_zero F
    have hFcont : Continuous (fun x : WithTop A => F (trop x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      cases x with
      | top =>
        rw [ContinuousAt, hFtop, tendsto_def]
        intro U hU
        have hpre : f ⁻¹' U ∈ atTop := htend hU
        rw [Filter.mem_atTop_sets] at hpre
        obtain ⟨a, ha⟩ := hpre
        have hIoi : Set.Ioi (a : WithTop A) ∈ 𝓝 (⊤ : WithTop A) :=
          Ioi_mem_nhds (WithTop.coe_lt_top a)
        refine Filter.mem_of_superset hIoi ?_
        intro y hy
        cases y with
        | top =>
          change F (trop (⊤ : WithTop A)) ∈ U
          rw [hFtop]
          exact mem_of_mem_nhds hU
        | coe b =>
          change F (trop (b : WithTop A)) ∈ U
          rw [hF b]
          exact ha b (WithTop.coe_lt_coe.mp hy).le
      | coe a =>
        rw [ContinuousAt, hF a, tendsto_def]
        intro U hU
        have hmem_a : f ⁻¹' U ∈ 𝓝 a := hcont.continuousAt hU
        have hcoe_nhds : ((↑) : A → WithTop A) '' (f ⁻¹' U) ∈ 𝓝 (a : WithTop A) := by
          obtain ⟨V, hVsub, hVopen, haV⟩ := mem_nhds_iff.mp hmem_a
          refine mem_nhds_iff.mpr ⟨((↑) : A → WithTop A) '' V, Set.image_mono hVsub, ?_,
            Set.mem_image_of_mem _ haV⟩
          exact WithTop.isOpenEmbedding_coe.isOpenMap V hVopen
        refine Filter.mem_of_superset hcoe_nhds ?_
        rintro _ ⟨b, hb, rfl⟩
        change F (trop (b : WithTop A)) ∈ U
        rw [hF b]
        exact hb
    exact ⟨F, ⟨hF, hFcont⟩, fun G hG => huniq G hG.1⟩
  · rintro ⟨F, ⟨hF, hFcont⟩, _⟩
    have hf : Admissible f := hpart1.mpr ⟨F, hF, fun G hG => by
      ext x
      cases hx : untrop x with
      | top =>
        have hx0 : x = 0 := by rw [← trop_untrop x, hx]; rfl
        rw [hx0, map_zero, map_zero]
      | coe a =>
        have hxa : x = trop (a : WithTop A) := by rw [← trop_untrop x, hx]
        rw [hxa, hG a, hF a]⟩
    have hcont : Continuous f := by
      have hcomp : f = (fun x : WithTop A => F (trop x)) ∘ ((↑) : A → WithTop A) := by
        funext a; exact (hF a).symm
      rw [hcomp]
      exact hFcont.comp WithTop.continuous_coe
    have htend : Tendsto f atTop (𝓝 0) := by
      have hFtop : F (trop (⊤ : WithTop A)) = 0 := map_zero F
      have hAt : Tendsto (fun x : WithTop A => F (trop x)) (𝓝 (⊤ : WithTop A)) (𝓝 0) := by
        simpa [hFtop] using (hFcont.continuousAt (x := (⊤ : WithTop A))).tendsto
      have hcoe_top : Tendsto ((↑) : A → WithTop A) atTop (𝓝 (⊤ : WithTop A)) := by
        rw [nhds_top_order, tendsto_iInf]
        intro x
        rw [tendsto_iInf]
        intro hx
        cases x with
        | top => exact (lt_irrefl _ hx).elim
        | coe a =>
          rw [tendsto_principal]
          filter_upwards [eventually_gt_atTop a] with b hb
          exact WithTop.coe_lt_coe.mpr hb
      have hcomp : f = (fun x : WithTop A => F (trop x)) ∘ ((↑) : A → WithTop A) := by
        funext a; exact (hF a).symm
      rw [hcomp]
      exact hAt.comp hcoe_top
    exact ⟨hf, hcont, htend⟩
