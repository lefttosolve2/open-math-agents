import OMAStatements.S_mo_54348
import Mathlib

/-!
# Proof of normal-space open-cover quotient property (`mo-54348`)

For any non-compact `T4Space X`, choose an open cover `{U i}_{i : I}` of `X`
with no finite subcover. For each `i : I`, let `Q i` be the quotient of `X`
collapsing the closed complement `(U i)ᶜ` to a single point. Then each `Q i` is
a `T4Space` (`T1Space` and `NormalSpace`), the quotient maps `q i` separate all
points of `X` and are injective on the open neighborhood `U i` of each `x ∈ U i`,
while for any finite `s : Finset I`, choosing `x ∉ ⋃ i ∈ s, U i`, picking `j`
with `x ∈ U j`, and choosing `y ∉ ⋃ i ∈ insert j s, U i` yields `x ≠ y`
collapsed together by every `q i` (`i ∈ s`).
-/

namespace OMA.P_mo_54348

open Set Topology

private def collapseRel {X : Type} (U : Set X) (x y : X) : Prop :=
  x = y ∨ (x ∉ U ∧ y ∉ U)

private def collapseSetoid {X : Type} (U : Set X) : Setoid X where
  r := collapseRel U
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun
        | Or.inl h => Or.inl h.symm
        | Or.inr ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩
      trans := fun
        | Or.inl h1, Or.inl h2 => Or.inl (h1.trans h2)
        | Or.inl h1, Or.inr ⟨hy, hz⟩ => Or.inr ⟨h1 ▸ hy, hz⟩
        | Or.inr ⟨hx, hy⟩, Or.inl h2 => Or.inr ⟨hx, h2 ▸ hy⟩
        | Or.inr ⟨hx, _⟩, Or.inr ⟨_, hz⟩ => Or.inr ⟨hx, hz⟩ }

private lemma preimage_image_of_subset {X : Type} {U W : Set X} (hWU : W ⊆ U) :
    let q : X → Quotient (collapseSetoid U) := Quotient.mk (collapseSetoid U)
    q ⁻¹' (q '' W) = W := by
  intro q
  ext x
  constructor
  · rintro ⟨y, hyW, hyx⟩
    rcases Quotient.exact hyx with rfl | ⟨hyU, _⟩
    · exact hyW
    · exact absurd (hWU hyW) hyU
  · intro hxW
    exact ⟨x, hxW, rfl⟩

private lemma preimage_image_of_compl_subset {X : Type} {U W : Set X} (hUW : Uᶜ ⊆ W) :
    let q : X → Quotient (collapseSetoid U) := Quotient.mk (collapseSetoid U)
    q ⁻¹' (q '' W) = W := by
  intro q
  ext x
  constructor
  · rintro ⟨y, hyW, hyx⟩
    rcases Quotient.exact hyx with rfl | ⟨_, hxU⟩
    · exact hyW
    · exact hUW hxU
  · intro hxW
    exact ⟨x, hxW, rfl⟩

private lemma collapse_T4 {X : Type} [TopologicalSpace X] [T4Space X]
    {U : Set X} (hU : IsOpen U) :
    T4Space (Quotient (collapseSetoid U)) := by
  let S := collapseSetoid U
  let Q := Quotient S
  let q : X → Q := Quotient.mk S
  have hq : IsQuotientMap q := by
    constructor <;> first
      | exact Quotient.mk_surjective
      | exact ⟨rfl⟩
      | exact ⟨fun _ => Iff.rfl⟩
  have hcont : Continuous q := hq.continuous
  let _hT1 : T1Space Q := ⟨fun z => Quotient.inductionOn z fun x => by
    rw [← hq.isClosed_preimage]
    by_cases hx : x ∈ U
    · have hpre : q ⁻¹' {q x} = ({x} : Set X) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hyx
          rcases Quotient.exact hyx with rfl | ⟨_, hxU⟩
          · rfl
          · exact absurd hx hxU
        · rintro rfl
          rfl
      rw [hpre]
      exact isClosed_singleton
    · have hpre : q ⁻¹' {q x} = Uᶜ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
        constructor
        · intro hyx
          rcases Quotient.exact hyx with rfl | ⟨hyU, _⟩
          · exact hx
          · exact hyU
        · intro hy
          exact Quotient.sound (Or.inr ⟨hy, hx⟩)
      rw [hpre]
      exact hU.isClosed_compl⟩
  have hsep :
      ∀ A B : Set Q, IsClosed A → IsClosed B → Disjoint A B →
        ∃ W_A W_B : Set Q, IsOpen W_A ∧ IsOpen W_B ∧ A ⊆ W_A ∧ B ⊆ W_B ∧ Disjoint W_A W_B := by
    intro A B hA hB hAB
    let A' := q ⁻¹' A
    let B' := q ⁻¹' B
    have hA' : IsClosed A' := hA.preimage hcont
    have hB' : IsClosed B' := hB.preimage hcont
    have hAB' : Disjoint A' B' := hAB.preimage q
    have hF : IsClosed Uᶜ := hU.isClosed_compl
    have image_open_of_pre :
        ∀ W : Set X, IsOpen W → q ⁻¹' (q '' W) = W → IsOpen (q '' W) := by
      intro W hW hpre
      rw [← hq.isOpen_preimage, hpre]
      exact hW
    have disjoint_images :
        ∀ W₁ W₂ : Set X, Disjoint W₁ W₂ → q ⁻¹' (q '' W₂) = W₂ →
          Disjoint (q '' W₁) (q '' W₂) := by
      intro W₁ W₂ hdisj hpre
      rw [Set.disjoint_iff_inter_eq_empty]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨x, hx₁, rfl⟩ ⟨y, hy₂, hyx⟩
      have hx₂ : x ∈ q ⁻¹' (q '' W₂) := ⟨y, hy₂, hyx⟩
      rw [hpre] at hx₂
      exact hdisj.le_bot ⟨hx₁, hx₂⟩
    have subset_image_of_pre :
        ∀ C : Set Q, ∀ W : Set X, q ⁻¹' C ⊆ W → C ⊆ q '' W := by
      intro C W hCW z hz
      rcases Quotient.mk_surjective (s := S) z with ⟨x, rfl⟩
      exact ⟨x, hCW hz, rfl⟩
    by_cases hFA : ∃ x, x ∈ Uᶜ ∧ x ∈ A'
    · rcases hFA with ⟨x₀, hx₀F, hx₀A⟩
      have hFA' : Uᶜ ⊆ A' := by
        intro y hy
        have hqy : q y = q x₀ := Quotient.sound (Or.inr ⟨hy, hx₀F⟩)
        change q y ∈ A
        rw [hqy]
        exact hx₀A
      rcases normal_separation hA' hB' hAB' with ⟨W₁, W₂, hW₁, hW₂, hAW₁, hBW₂, hW₁₂⟩
      have hUW₁ : Uᶜ ⊆ W₁ := hFA'.trans hAW₁
      have hW₂U : W₂ ⊆ U := by
        intro y hy₂
        by_contra hyU
        exact hW₁₂.le_bot ⟨hUW₁ hyU, hy₂⟩
      have hpre₁ : q ⁻¹' (q '' W₁) = W₁ := preimage_image_of_compl_subset hUW₁
      have hpre₂ : q ⁻¹' (q '' W₂) = W₂ := preimage_image_of_subset hW₂U
      exact ⟨q '' W₁, q '' W₂, image_open_of_pre W₁ hW₁ hpre₁, image_open_of_pre W₂ hW₂ hpre₂,
        subset_image_of_pre A W₁ hAW₁, subset_image_of_pre B W₂ hBW₂,
        disjoint_images W₁ W₂ hW₁₂ hpre₂⟩
    · by_cases hFB : ∃ x, x ∈ Uᶜ ∧ x ∈ B'
      · rcases hFB with ⟨x₀, hx₀F, hx₀B⟩
        have hFB' : Uᶜ ⊆ B' := by
          intro y hy
          have hqy : q y = q x₀ := Quotient.sound (Or.inr ⟨hy, hx₀F⟩)
          change q y ∈ B
          rw [hqy]
          exact hx₀B
        rcases normal_separation hA' hB' hAB' with ⟨W₁, W₂, hW₁, hW₂, hAW₁, hBW₂, hW₁₂⟩
        have hUW₂ : Uᶜ ⊆ W₂ := hFB'.trans hBW₂
        have hW₁U : W₁ ⊆ U := by
          intro y hy₁
          by_contra hyU
          exact hW₁₂.le_bot ⟨hy₁, hUW₂ hyU⟩
        have hpre₁ : q ⁻¹' (q '' W₁) = W₁ := preimage_image_of_subset hW₁U
        have hpre₂ : q ⁻¹' (q '' W₂) = W₂ := preimage_image_of_compl_subset hUW₂
        exact ⟨q '' W₁, q '' W₂, image_open_of_pre W₁ hW₁ hpre₁, image_open_of_pre W₂ hW₂ hpre₂,
          subset_image_of_pre A W₁ hAW₁, subset_image_of_pre B W₂ hBW₂,
          disjoint_images W₁ W₂ hW₁₂ hpre₂⟩
      · have hdisjFA : Disjoint A' Uᶜ :=
          Set.disjoint_left.mpr fun x hxA hxF => hFA ⟨x, hxF, hxA⟩
        have hdisjFB : Disjoint B' Uᶜ :=
          Set.disjoint_left.mpr fun x hxB hxF => hFB ⟨x, hxF, hxB⟩
        have hdisj₁ : Disjoint A' (B' ∪ Uᶜ) := hAB'.sup_right hdisjFA
        have hdisj₂ : Disjoint B' (A' ∪ Uᶜ) := hAB'.symm.sup_right hdisjFB
        rcases normal_separation hA' (hB'.union hF) hdisj₁ with
          ⟨u₁, v₁, hu₁, hv₁, hAu₁, hBFv₁, huv₁⟩
        rcases normal_separation hB' (hA'.union hF) hdisj₂ with
          ⟨u₂, v₂, hu₂, hv₂, hBu₂, hAFv₂, huv₂⟩
        let W₁ := u₁ ∩ v₂
        let W₂ := u₂ ∩ v₁
        have hW₁ : IsOpen W₁ := hu₁.inter hv₂
        have hW₂ : IsOpen W₂ := hu₂.inter hv₁
        have hAW₁ : A' ⊆ W₁ := fun x hx => ⟨hAu₁ hx, hAFv₂ (Or.inl hx)⟩
        have hBW₂ : B' ⊆ W₂ := fun x hx => ⟨hBu₂ hx, hBFv₁ (Or.inl hx)⟩
        have hW₁₂ : Disjoint W₁ W₂ :=
          Set.disjoint_left.mpr fun x hx₁ hx₂ => huv₁.le_bot ⟨hx₁.1, hx₂.2⟩
        have hW₁U : W₁ ⊆ U := by
          intro x hx₁
          by_contra hxU
          exact huv₁.le_bot ⟨hx₁.1, hBFv₁ (Or.inr hxU)⟩
        have hW₂U : W₂ ⊆ U := by
          intro x hx₂
          by_contra hxU
          exact huv₂.le_bot ⟨hx₂.1, hAFv₂ (Or.inr hxU)⟩
        have hpre₁ : q ⁻¹' (q '' W₁) = W₁ := preimage_image_of_subset hW₁U
        have hpre₂ : q ⁻¹' (q '' W₂) = W₂ := preimage_image_of_subset hW₂U
        exact ⟨q '' W₁, q '' W₂, image_open_of_pre W₁ hW₁ hpre₁, image_open_of_pre W₂ hW₂ hpre₂,
          subset_image_of_pre A W₁ hAW₁, subset_image_of_pre B W₂ hBW₂,
          disjoint_images W₁ W₂ hW₁₂ hpre₂⟩
  let _hNorm : NormalSpace Q := ⟨hsep⟩
  exact {}

private lemma solve_main :
    ∀ (X : Type) [TopologicalSpace X] [T4Space X], ¬ IsCompact (univ : Set X) →
      ∃ (I : Type) (Q : I → Type) (top : ∀ i, TopologicalSpace (Q i))
        (_ : ∀ i, @T4Space (Q i) (top i)) (q : ∀ i, X → Q i),
        (∀ i, IsQuotientMap (q i)) ∧
        Function.Injective (fun x i => q i x) ∧
        (∀ x, ∃ (i : I) (V : Set X), IsOpen V ∧ x ∈ V ∧ InjOn (q i) V) ∧
        ∀ s : Finset I, ¬ Function.Injective (fun x (i : s) => q i x) := by
  intro X _ _ hnc
  have hcov :
      ∃ (I : Type) (U : I → Set X),
        (∀ i, IsOpen (U i)) ∧ (univ ⊆ ⋃ i, U i) ∧ ¬ ∃ s : Finset I, univ ⊆ ⋃ i ∈ s, U i := by
    by_contra h
    push Not at h
    exact hnc (isCompact_iff_finite_subcover.{0}.mpr fun {I} => h I)
  rcases hcov with ⟨I, U, hopen, hcover, hnofin⟩
  classical
  refine ⟨I, fun i => Quotient (collapseSetoid (U i)),
    fun i => inferInstance, fun i => collapse_T4 (hopen i),
    fun i => Quotient.mk (collapseSetoid (U i)), ?_, ?_, ?_, ?_⟩
  · intro i
    constructor <;> first
      | exact Quotient.mk_surjective
      | exact ⟨rfl⟩
      | exact ⟨fun _ => Iff.rfl⟩
  · intro x y hxy
    have hx_cov : x ∈ ⋃ i, U i := hcover (mem_univ x)
    rcases mem_iUnion.mp hx_cov with ⟨i, hi⟩
    have hqi : Quotient.mk (collapseSetoid (U i)) x = Quotient.mk (collapseSetoid (U i)) y :=
      congrFun hxy i
    rcases Quotient.exact hqi with rfl | ⟨hxU, _⟩
    · rfl
    · exact absurd hi hxU
  · intro x
    have hx_cov : x ∈ ⋃ i, U i := hcover (mem_univ x)
    rcases mem_iUnion.mp hx_cov with ⟨i, hi⟩
    refine ⟨i, U i, hopen i, hi, fun a ha b hb hab => ?_⟩
    rcases Quotient.exact hab with rfl | ⟨haU, _⟩
    · rfl
    · exact absurd ha haU
  · intro s hinj
    have hnot_s : ¬ univ ⊆ ⋃ i ∈ s, U i := fun hs => hnofin ⟨s, hs⟩
    rw [not_subset] at hnot_s
    rcases hnot_s with ⟨x, _, hx_not⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and] at hx_not
    have hx_cov : x ∈ ⋃ i, U i := hcover (mem_univ x)
    rcases mem_iUnion.mp hx_cov with ⟨j, hj⟩
    have hnot_js : ¬ univ ⊆ ⋃ i ∈ insert j s, U i := fun hjs => hnofin ⟨insert j s, hjs⟩
    rw [not_subset] at hnot_js
    rcases hnot_js with ⟨y, _, hy_not⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and] at hy_not
    have hxy : x ≠ y := by
      rintro rfl
      exact hy_not j (Finset.mem_insert_self j s) hj
    have heq :
        (fun z (i : s) => Quotient.mk (collapseSetoid (U i.1)) z) x =
          (fun z (i : s) => Quotient.mk (collapseSetoid (U i.1)) z) y := by
      ext ⟨i, his⟩
      exact Quotient.sound (Or.inr ⟨hx_not i his, hy_not i (Finset.mem_insert_of_mem his)⟩)
    exact hxy (hinj heq)

end OMA.P_mo_54348

theorem OMA.solution : type_of% @OMA.S_mo_54348.main :=
  OMA.P_mo_54348.solve_main
