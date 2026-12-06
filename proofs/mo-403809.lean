import OMAStatements.S_mo_403809
import Mathlib

namespace OMA.P_mo_403809

open Tropical Filter Topology Set

private noncomputable def extendHom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S)
    (hf : OMA.S_mo_403809.Admissible f) : Tropical (WithTop A) →+* S where
  toFun x := match x.untrop with
    | ⊤ => 0
    | (a : A) => f a
  map_one' := by
    change (match (1 : Tropical (WithTop A)).untrop with | ⊤ => 0 | (a : A) => f a) = 1
    simp [Tropical.untrop_one, hf.1]
  map_mul' x y := by
    change (match (x * y).untrop with | ⊤ => 0 | (a : A) => f a) =
      (match x.untrop with | ⊤ => 0 | (a : A) => f a) *
        (match y.untrop with | ⊤ => 0 | (a : A) => f a)
    rw [Tropical.untrop_mul]
    cases x.untrop with
    | top => simp
    | coe a =>
      cases y.untrop with
      | top => simp
      | coe b =>
        change f (a + b) = f a * f b
        exact hf.2.1 a b
  map_zero' := by
    change (match (0 : Tropical (WithTop A)).untrop with | ⊤ => 0 | (a : A) => f a) = 0
    simp [Tropical.untrop_zero]
  map_add' x y := by
    change (match (x + y).untrop with | ⊤ => 0 | (a : A) => f a) =
      (match x.untrop with | ⊤ => 0 | (a : A) => f a) +
        (match y.untrop with | ⊤ => 0 | (a : A) => f a)
    rw [Tropical.untrop_add]
    cases x.untrop with
    | top =>
      cases y.untrop with
      | top => simp
      | coe b =>
        change (match (min (⊤ : WithTop A) (b : WithTop A)) with | ⊤ => 0 | (c : A) => f c) = 0 + f b
        simp
    | coe a =>
      cases y.untrop with
      | top =>
        change (match (min (a : WithTop A) (⊤ : WithTop A)) with | ⊤ => 0 | (c : A) => f c) = f a + 0
        simp
      | coe b =>
        change (match (min (a : WithTop A) (b : WithTop A)) with | ⊤ => 0 | (c : A) => f c) = f a + f b
        rcases le_total a b with hab | hba
        · have hm : min (a : WithTop A) (b : WithTop A) = (a : WithTop A) :=
            min_eq_left (WithTop.coe_le_coe.mpr hab)
          rw [hm]
          exact (hf.2.2 a b hab).symm
        · have hm : min (a : WithTop A) (b : WithTop A) = (b : WithTop A) :=
            min_eq_right (WithTop.coe_le_coe.mpr hba)
          rw [hm, add_comm]
          exact (hf.2.2 b a hba).symm

private lemma extendHom_unique {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S)
    (F G : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a)
    (hG : ∀ a : A, G (trop (a : WithTop A)) = f a) : F = G := by
  ext x
  rw [← Tropical.trop_untrop x]
  cases x.untrop with
  | top =>
    change F 0 = G 0
    simp
  | coe a =>
    rw [hF a, hG a]

private lemma admissible_of_hom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S)
    (F : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) :
    OMA.S_mo_403809.Admissible f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF 0]
    change F 1 = 1
    exact F.map_one
  · intro a b
    rw [← hF (a + b), ← hF a, ← hF b]
    have hmul : trop ((a + b : A) : WithTop A) = trop (a : WithTop A) * trop (b : WithTop A) := by
      rw [WithTop.coe_add, Tropical.trop_add]
    rw [hmul, F.map_mul]
  · intro a b hab
    rw [← hF a, ← hF b]
    have hadd : trop (a : WithTop A) + trop (b : WithTop A) = trop (a : WithTop A) := by
      rw [← Tropical.trop_min]
      congr 1
      exact min_eq_left (WithTop.coe_le_coe.mpr hab)
    rw [← F.map_add, hadd]

private lemma generateOpen_withTop_top {A : Type*} [LinearOrder A] [Zero A]
    {W : Set (WithTop A)}
    (hW : TopologicalSpace.GenerateOpen {s : Set (WithTop A) | ∃ b, s = Ioi b ∨ s = Iio b} W)
    (htop : (⊤ : WithTop A) ∈ W) :
    ∃ a : A, Ioi (a : WithTop A) ⊆ W := by
  induction hW with
  | basic s hs =>
    rcases hs with ⟨b, rfl | rfl⟩
    · cases b with
      | top => simp at htop
      | coe a => exact ⟨a, Subset.rfl⟩
    · simp at htop
  | univ =>
    exact ⟨0, subset_univ _⟩
  | inter s t _ _ ihs iht =>
    rcases ihs htop.1 with ⟨a₁, ha₁⟩
    rcases iht htop.2 with ⟨a₂, ha₂⟩
    refine ⟨max a₁ a₂, fun x hx => ⟨ha₁ ?_, ha₂ ?_⟩⟩
    · exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_left _ _)) (mem_Ioi.mp hx)
    · exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_max_right _ _)) (mem_Ioi.mp hx)
  | sUnion S _ ih =>
    rcases htop with ⟨s, hsS, htops⟩
    rcases ih s hsS htops with ⟨a, ha⟩
    exact ⟨a, Subset.trans ha (subset_sUnion_of_mem hsS)⟩

private lemma isOpenEmbedding_withTop_coe {A : Type*} [LinearOrder A]
    [TopologicalSpace A] [OrderTopology A] :
    IsOpenEmbedding (WithTop.some : A → WithTop A) := by
  haveI : OrderTopology (WithTop A) := inferInstance
  have hcont : Continuous (WithTop.some : A → WithTop A) := by
    rw [continuous_def]
    intro s hs
    rw [OrderTopology.topology_eq_generate_intervals (α := WithTop A)] at hs
    change TopologicalSpace.GenerateOpen {u : Set (WithTop A) | ∃ b, u = Ioi b ∨ u = Iio b} s at hs
    induction hs with
    | basic u hu =>
      rcases hu with ⟨b, rfl | rfl⟩
      · cases b with
        | top => simpa using isOpen_empty
        | coe c => simpa using isOpen_Ioi
      · cases b with
        | top => simpa using isOpen_univ
        | coe c => simpa using isOpen_Iio
    | univ => simpa using isOpen_univ
    | inter _ _ _ _ ih1 ih2 => simpa [Set.preimage_inter] using ih1.inter ih2
    | sUnion S _ ih =>
      rw [Set.preimage_sUnion]
      exact isOpen_biUnion (fun u hu => ih u hu)
  have hopen_map : IsOpenMap (WithTop.some : A → WithTop A) := by
    intro U hU
    rw [OrderTopology.topology_eq_generate_intervals (α := A)] at hU
    change TopologicalSpace.GenerateOpen {s : Set A | ∃ b, s = Ioi b ∨ s = Iio b} U at hU
    induction hU with
    | basic s hs =>
      rcases hs with ⟨b, rfl | rfl⟩
      · have himg : (WithTop.some : A → WithTop A) '' Ioi b = Ioo (b : WithTop A) ⊤ := by
          ext x
          cases x with
          | top => simp
          | coe a => simp
        rw [himg]
        exact isOpen_Ioo
      · have himg : (WithTop.some : A → WithTop A) '' Iio b = Iio (b : WithTop A) := by
          ext x
          cases x with
          | top => simp
          | coe a => simp
        rw [himg]
        exact isOpen_Iio
    | univ =>
      have himg : (WithTop.some : A → WithTop A) '' univ = Iio (⊤ : WithTop A) := by
        ext x
        cases x with
        | top => simp
        | coe a => simp
      rw [himg]
      exact isOpen_Iio
    | inter s t _ _ ih1 ih2 =>
      rw [Set.image_inter WithTop.coe_injective]
      exact ih1.inter ih2
    | sUnion S _ ih =>
      rw [Set.image_sUnion]
      refine isOpen_sUnion ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ih s hs
  refine ⟨⟨⟨?_⟩, WithTop.coe_injective⟩, ?_⟩
  · refine le_antisymm (continuous_iff_le_induced.mp hcont) ?_
    intro U hU
    rw [isOpen_induced_iff]
    exact ⟨WithTop.some '' U, hopen_map U hU, Set.preimage_image_eq U WithTop.coe_injective⟩
  · simpa [Set.image_univ] using hopen_map univ isOpen_univ

private lemma continuous_extend_iff {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A]
    [Semiring S] [TopologicalSpace S] (f : A → S)
    (F : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) :
    Continuous (fun x : WithTop A => F (trop x)) ↔ Continuous f ∧ Tendsto f atTop (𝓝 0) := by
  haveI : OrderTopology (WithTop A) := inferInstance
  have hcoe : IsOpenEmbedding (WithTop.some : A → WithTop A) := isOpenEmbedding_withTop_coe
  have hcomp : (fun x : WithTop A => F (trop x)) ∘ WithTop.some = f := by
    ext a; exact hF a
  have htop : F (trop (⊤ : WithTop A)) = 0 := by
    change F 0 = 0
    exact F.map_zero
  constructor
  · intro hcont
    refine ⟨?_, ?_⟩
    · rw [← hcomp]
      exact hcont.comp hcoe.continuous
    · have hcat : Tendsto (fun x : WithTop A => F (trop x)) (𝓝 ⊤) (𝓝 0) := by
        have hc := hcont.continuousAt (x := (⊤ : WithTop A))
        rwa [ContinuousAt, htop] at hc
      rw [tendsto_iff_forall_eventually_mem]
      intro U hU
      have hmem : (fun x : WithTop A => F (trop x)) ⁻¹' U ∈ 𝓝 (⊤ : WithTop A) := hcat hU
      rcases mem_nhds_iff.mp hmem with ⟨W, hWU, hWopen, htopW⟩
      rw [OrderTopology.topology_eq_generate_intervals (α := WithTop A)] at hWopen
      rcases generateOpen_withTop_top hWopen htopW with ⟨a, ha⟩
      rcases exists_gt a with ⟨c, hac⟩
      rw [eventually_atTop]
      refine ⟨c, fun b hcb => ?_⟩
      rw [← hF b]
      exact hWU (ha (WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hac hcb)))
  · rintro ⟨hcontf, htend⟩
    rw [continuous_iff_continuousAt]
    intro x
    cases x with
    | top =>
      rw [ContinuousAt, htop, tendsto_nhds]
      intro U hU h0U
      have hmem : f ⁻¹' U ∈ atTop := htend (hU.mem_nhds h0U)
      rcases eventually_atTop.mp hmem with ⟨a, ha⟩
      refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds (WithTop.coe_lt_top a)) ?_
      intro y hy
      cases y with
      | top => simpa [htop] using h0U
      | coe b =>
        rw [Set.mem_preimage, hF b]
        exact ha b (WithTop.coe_lt_coe.mp hy).le
    | coe a =>
      have hc : ContinuousAt f a := hcontf.continuousAt
      rw [← hcomp] at hc
      exact (hcoe.continuousAt_iff).mp hc

theorem main_proof : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  constructor
  · constructor
    · intro hf
      refine ⟨extendHom f hf, fun a => rfl, fun G hG => extendHom_unique f G (extendHom f hf) hG (fun _ => rfl)⟩
    · rintro ⟨F, hF, _⟩
      exact admissible_of_hom f F hF
  · constructor
    · rintro ⟨hf, hcont, htend⟩
      have hFcont : Continuous (fun x : WithTop A => (extendHom f hf) (trop x)) :=
        (continuous_extend_iff f (extendHom f hf) (fun _ => rfl)).mpr ⟨hcont, htend⟩
      refine ⟨extendHom f hf, ⟨fun _ => rfl, hFcont⟩, ?_⟩
      rintro G ⟨hG, _⟩
      exact extendHom_unique f G (extendHom f hf) hG (fun _ => rfl)
    · rintro ⟨F, ⟨hF, hFcont⟩, _⟩
      have hadm := admissible_of_hom f F hF
      have hct := (continuous_extend_iff f F hF).mp hFcont
      exact ⟨hadm, hct.1, hct.2⟩

end OMA.P_mo_403809

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := OMA.P_mo_403809.main_proof
