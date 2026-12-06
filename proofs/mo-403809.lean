import OMAStatements.S_mo_403809

open Tropical Filter Topology OMA.S_mo_403809

namespace OMA.P_mo_403809

private def extHom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
    [Semiring S] {f : A → S} (hf : Admissible f) : Tropical (WithTop A) →+* S where
  toFun x := WithTop.recTopCoe 0 f (untrop x)
  map_zero' := by
    simp only [untrop_zero]
    rfl
  map_one' := by
    simp only [untrop_one]
    exact hf.1
  map_mul' x y := by
    simp only [untrop_mul]
    cases untrop x with
    | top => simp
    | coe a =>
      cases untrop y with
      | top => simp
      | coe b => exact hf.2.1 a b
  map_add' x y := by
    simp only [untrop_add]
    cases untrop x with
    | top => simp
    | coe a =>
      cases untrop y with
      | top => simp
      | coe b =>
        rcases le_total a b with hab | hba
        · rw [min_eq_left (WithTop.coe_le_coe.mpr hab)]
          exact (hf.2.2 a b hab).symm
        · rw [min_eq_right (WithTop.coe_le_coe.mpr hba), add_comm]
          exact (hf.2.2 b a hba).symm

private lemma extHom_apply_coe {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] {f : A → S} (hf : Admissible f) (a : A) :
    extHom hf (trop (a : WithTop A)) = f a := rfl

private lemma trop_top_eq_zero {A : Type*} :
    trop (⊤ : WithTop A) = (0 : Tropical (WithTop A)) := by
  apply untrop_injective
  simp

private lemma extHom_unique {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] {f : A → S} (hf : Admissible f)
    (G : Tropical (WithTop A) →+* S) (hG : ∀ a : A, G (trop (a : WithTop A)) = f a) :
    G = extHom hf := by
  ext x
  rw [← trop_untrop x]
  cases untrop x with
  | top =>
    rw [trop_top_eq_zero, map_zero, map_zero]
  | coe a =>
    rw [hG a, extHom_apply_coe]

private lemma admissible_of_hom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] {f : A → S}
    (F : Tropical (WithTop A) →+* S) (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) :
    Admissible f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF 0]
    have h1 : trop ((0 : A) : WithTop A) = (1 : Tropical (WithTop A)) := by
      apply untrop_injective
      simp
    rw [h1, map_one]
  · intro a b
    rw [← hF (a + b), ← hF a, ← hF b, ← map_mul]
    congr 1
  · intro a b hab
    rw [← hF a, ← hF b, ← map_add]
    congr 1
    apply untrop_injective
    simp
    exact hab

private lemma continuous_extHom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A]
    [Semiring S] [TopologicalSpace S] {f : A → S} (hf : Admissible f)
    (hcont : Continuous f) (htend : Tendsto f atTop (𝓝 0)) :
    Continuous (fun x : WithTop A => extHom hf (trop x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | coe a =>
    rw [ContinuousAt, WithTop.nhds_coe, Filter.tendsto_map'_iff]
    exact hcont.continuousAt
  | top =>
    rw [ContinuousAt, trop_top_eq_zero, map_zero]
    intro U hU
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp (htend hU)
    have h0U : (0 : S) ∈ U := mem_of_mem_nhds hU
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Ioi_mem_nhds (WithTop.coe_lt_top a)) ?_
    intro y hy
    cases y with
    | top =>
      rw [Set.mem_preimage, trop_top_eq_zero, map_zero]
      exact h0U
    | coe b =>
      exact ha b (le_of_lt (WithTop.coe_lt_coe.mp hy))

private theorem proof_main
    {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
    [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A]
    [Semiring S] [TopologicalSpace S] (f : A → S) :
    (Admissible f ↔
      ∃! F : Tropical (WithTop A) →+* S, ∀ a : A, F (trop (a : WithTop A)) = f a) ∧
    (Admissible f ∧ Continuous f ∧ Tendsto f atTop (𝓝 0) ↔
      ∃! F : Tropical (WithTop A) →+* S,
        (∀ a : A, F (trop (a : WithTop A)) = f a) ∧
          Continuous (fun x : WithTop A => F (trop x))) := by
  constructor
  · constructor
    · intro hf
      exact ⟨extHom hf, extHom_apply_coe hf, fun G hG => extHom_unique hf G hG⟩
    · rintro ⟨F, hF, -⟩
      exact admissible_of_hom F hF
  · constructor
    · rintro ⟨hf, hcont, htend⟩
      refine ⟨extHom hf, ⟨extHom_apply_coe hf, continuous_extHom hf hcont htend⟩, ?_⟩
      rintro G ⟨hG, -⟩
      exact extHom_unique hf G hG
    · rintro ⟨F, ⟨hF, hcont⟩, -⟩
      refine ⟨admissible_of_hom F hF, ?_, ?_⟩
      · have hcomp : f = (fun x : WithTop A => F (trop x)) ∘ ((↑) : A → WithTop A) := by
          funext a
          exact (hF a).symm
        rw [hcomp]
        exact hcont.comp WithTop.continuous_coe
      · have hcomp : f = (fun x : WithTop A => F (trop x)) ∘ ((↑) : A → WithTop A) := by
          funext a
          exact (hF a).symm
        have htop : Tendsto (fun x : WithTop A => F (trop x)) (𝓝 ⊤) (𝓝 0) := by
          have h0 : F (trop (⊤ : WithTop A)) = 0 := by
            rw [trop_top_eq_zero, map_zero]
          rw [← h0]
          exact hcont.continuousAt
        rw [hcomp]
        exact htop.comp WithTop.tendsto_coe_atTop

end OMA.P_mo_403809

theorem OMA.solution : type_of% @OMA.S_mo_403809.main :=
  fun f => OMA.P_mo_403809.proof_main f
