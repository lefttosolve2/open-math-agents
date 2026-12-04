import OMAStatements.S_mo_403809

namespace OMA.P_mo_403809

open OMA.S_mo_403809
open Tropical Filter Topology

private def tropLift {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
    [Semiring S] (f : A → S) (hf : Admissible f) : Tropical (WithTop A) →+* S where
  toFun x := match untrop x with
    | ⊤ => 0
    | (a : A) => f a
  map_one' := hf.1
  map_mul' x y := by
    cases hx : untrop x with
    | top =>
      have h : untrop (x * y) = ⊤ := by simp [untrop_mul, hx]
      rw [h]; simp
    | coe a =>
      cases hy : untrop y with
      | top =>
        have h : untrop (x * y) = ⊤ := by simp [untrop_mul, hy]
        rw [h]; simp
      | coe b =>
        have h : untrop (x * y) = ((a + b : A) : WithTop A) := by
          rw [untrop_mul, hx, hy, ← WithTop.coe_add]
        rw [h]
        exact hf.2.1 a b
  map_zero' := rfl
  map_add' x y := by
    cases hx : untrop x with
    | top =>
      have h : untrop (x + y) = untrop y := by simp [untrop_add, hx]
      rw [h]; simp
    | coe a =>
      cases hy : untrop y with
      | top =>
        have h : untrop (x + y) = (a : WithTop A) := by simp [untrop_add, hx, hy]
        rw [h]; simp
      | coe b =>
        have h : untrop (x + y) = ((min a b : A) : WithTop A) := by
          rw [untrop_add, hx, hy, ← WithTop.coe_min]
        rw [h]
        dsimp only
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, hf.2.2 a b hab]
        · rw [min_eq_right hba, add_comm, hf.2.2 b a hba]

private lemma tropLift_apply {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S) (hf : Admissible f) (a : A) :
    tropLift f hf (trop (a : WithTop A)) = f a := rfl

private lemma tropLift_unique {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S) (hf : Admissible f)
    (F : Tropical (WithTop A) →+* S) (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) :
    F = tropLift f hf := by
  ext x
  cases hx : untrop x with
  | top =>
    have hx0 : x = 0 := by
      apply untrop_injective
      exact hx
    rw [hx0, map_zero, map_zero]
  | coe a =>
    have hxa : x = trop (a : WithTop A) := by
      apply untrop_injective
      simpa using hx
    rw [hxa, hF a, tropLift_apply]

theorem solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  have hpart1 : Admissible f ↔
      ∃! F : Tropical (WithTop A) →+* S, ∀ a : A, F (trop (a : WithTop A)) = f a := by
    constructor
    · intro hf
      exact ⟨tropLift f hf, tropLift_apply f hf, fun F hF => tropLift_unique f hf F hF⟩
    · rintro ⟨F, hF, _⟩
      refine ⟨?_, ?_, ?_⟩
      · have h1 : trop ((0 : A) : WithTop A) = (1 : Tropical (WithTop A)) := rfl
        rw [← hF 0, h1, map_one]
      · intro a b
        have hmul : trop ((a + b : A) : WithTop A) =
            trop (a : WithTop A) * trop (b : WithTop A) := by
          apply untrop_injective
          simp [untrop_mul, WithTop.coe_add]
        rw [← hF (a + b), hmul, map_mul, hF a, hF b]
      · intro a b hab
        have hadd : trop (a : WithTop A) + trop (b : WithTop A) = trop (a : WithTop A) := by
          apply untrop_injective
          simp [untrop_add, ← WithTop.coe_min, min_eq_left hab]
        rw [← hF a, ← hF b, ← map_add, hadd]
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨hf, hcont, htend⟩
    refine ⟨tropLift f hf, ⟨tropLift_apply f hf, ?_⟩, fun F ⟨hF, _⟩ => tropLift_unique f hf F hF⟩
    rw [continuous_iff_continuousAt]
    intro x
    cases x with
    | top =>
      rw [ContinuousAt]
      have h0 : tropLift f hf (trop (⊤ : WithTop A)) = 0 := map_zero _
      rw [h0]
      rw [Filter.tendsto_def]
      intro U hU
      have hpre := htend hU
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hpre
      rcases hpre with ⟨a, ha⟩
      have hIoi : Set.Ioi (a : WithTop A) ∈ 𝓝 (⊤ : WithTop A) :=
        Ioi_mem_nhds (WithTop.coe_lt_top a)
      filter_upwards [hIoi] with y hy
      cases y with
      | top =>
        simpa [h0] using mem_of_mem_nhds hU
      | coe b =>
        have hab : a < b := WithTop.coe_lt_coe.mp hy
        exact ha b (le_of_lt hab)
    | coe a =>
      rw [ContinuousAt]
      have hfa : tropLift f hf (trop (a : WithTop A)) = f a := rfl
      rw [hfa]
      -- The coercion (· : A → WithTop A) is an open embedding (its image is Iio ⊤)
      have hcont_at : ContinuousAt f a := hcont.continuousAt
      unfold ContinuousAt at hcont_at
      rw [Filter.tendsto_def] at hcont_at ⊢
      intro U hU
      have hV : f ⁻¹' U ∈ 𝓝 a := hcont_at U hU
      have hopen : IsOpenEmbedding ((↑) : A → WithTop A) := WithTop.isOpenEmbedding_coe
      have hnhds : ((↑) : A → WithTop A) '' (f ⁻¹' U) ∈ 𝓝 (a : WithTop A) :=
        hopen.isOpenMap.image_mem_nhds hV
      filter_upwards [hnhds] with y hy
      rcases hy with ⟨b, hb, rfl⟩
      exact hb
  · rintro ⟨F, ⟨hF, hcontF⟩, _⟩
    have hf : Admissible f := hpart1.mpr ⟨F, hF, fun G hG => ?_⟩
    · refine ⟨hf, ?_, ?_⟩
      · have hcomp : f = (fun x : WithTop A => F (trop x)) ∘ ((↑) : A → WithTop A) := by
          ext a; exact (hF a).symm
        rw [hcomp]
        exact hcontF.comp WithTop.continuous_coe
      · have h0 : F (trop (⊤ : WithTop A)) = 0 := map_zero F
        have htop : Tendsto (fun x : WithTop A => F (trop x)) (𝓝 (⊤ : WithTop A)) (𝓝 0) := by
          rw [← h0]; exact hcontF.continuousAt
        have hcoe : Tendsto ((↑) : A → WithTop A) atTop (𝓝 (⊤ : WithTop A)) := by
          refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => (not_top_lt hb).elim⟩
          cases b with
          | top => exact (lt_irrefl _ hb).elim
          | coe a =>
            filter_upwards [Filter.eventually_gt_atTop a] with x hx
            exact WithTop.coe_lt_coe.mpr hx
        have hcomp := htop.comp hcoe
        simpa [Function.comp_def, hF] using hcomp
    · have hf' : Admissible f := by
        refine ⟨?_, ?_, ?_⟩
        · have h1 : trop ((0 : A) : WithTop A) = (1 : Tropical (WithTop A)) := rfl
          rw [← hF 0, h1, map_one]
        · intro a b
          have hmul : trop ((a + b : A) : WithTop A) =
              trop (a : WithTop A) * trop (b : WithTop A) := by
            apply untrop_injective; simp [untrop_mul, WithTop.coe_add]
          rw [← hF (a + b), hmul, map_mul, hF a, hF b]
        · intro a b hab
          have hadd : trop (a : WithTop A) + trop (b : WithTop A) = trop (a : WithTop A) := by
            apply untrop_injective; simp [untrop_add, ← WithTop.coe_min, min_eq_left hab]
          rw [← hF a, ← hF b, ← map_add, hadd]
      rw [tropLift_unique f hf' G hG, tropLift_unique f hf' F hF]

end OMA.P_mo_403809

theorem OMA.solution : type_of% @OMA.S_mo_403809.main :=
  OMA.P_mo_403809.solution
