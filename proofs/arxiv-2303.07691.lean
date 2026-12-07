import OMAStatements.S_arxiv_2303_07691
import Mathlib

open Set
open scoped Pointwise

namespace P2303

open OMA.S_arxiv_2303_07691 (intermediate)

section
variable {X : Type*} [AddCommGroup X] (α β : Set X → Set X)

lemma mem_translate (a c : X) (S : Set X) : c ∈ OMA.S_arxiv_2303_07691.translate a S ↔ -a + c ∈ S := by
  simp only [OMA.S_arxiv_2303_07691.translate, mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; simpa using hs
  · intro h; exact ⟨-a + c, h, by abel⟩

lemma translate_iUnion (a : X) (S : ℕ → Set X) :
    OMA.S_arxiv_2303_07691.translate a (⋃ n, S n) = ⋃ n, OMA.S_arxiv_2303_07691.translate a (S n) := by
  simp only [OMA.S_arxiv_2303_07691.translate, image_iUnion]

lemma shift_core (hβUnion : ∀ A B, β (A ∪ B) = β A ∪ β B)
    (hαTr : ∀ x A, α (OMA.S_arxiv_2303_07691.translate x A) = OMA.S_arxiv_2303_07691.translate x (α A))
    (hβTr : ∀ x A, β (OMA.S_arxiv_2303_07691.translate x A) = OMA.S_arxiv_2303_07691.translate x (β A))
    (hαMono : Monotone α)
    (U V : Set X) (a : X) (hUV : ∀ u ∈ U, a + u ∈ V) (finite : Bool) (y : X)
    (hy : y ∈ intermediate α β finite U) : a + y ∈ intermediate α β finite V := by
  have hβmono : ∀ S T, S ⊆ T → β S ⊆ β T := by
    intro S T hST
    have : β T = β S ∪ β T := by rw [← hβUnion, union_eq_self_of_subset_left hST]
    rw [this]; exact subset_union_left
  intro D hD hfin
  let D' : ℕ → Set X := fun n => OMA.S_arxiv_2303_07691.translate (-a) (D n) ∩ U
  have hD' : (⋃ n, D' n) = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => inter_subset_right
    · intro u hu
      have : a + u ∈ ⋃ n, D n := by rw [hD]; exact hUV u hu
      obtain ⟨n, hn⟩ := mem_iUnion.1 this
      refine mem_iUnion.2 ⟨n, ?_, hu⟩
      rw [mem_translate]
      simpa using hn
  have hfin' : finite = true → ∃ N : ℕ, ∀ n ≥ N, D' n = ∅ := by
    intro hf
    obtain ⟨N, hN⟩ := hfin hf
    refine ⟨N, fun n hn => ?_⟩
    simp only [D', hN n hn]
    simp [OMA.S_arxiv_2303_07691.translate]
  have h1 := hy D' hD' hfin'
  have h2 : (⋃ n, α (D' n)) ⊆ ⋃ n, α (OMA.S_arxiv_2303_07691.translate (-a) (D n)) :=
    iUnion_mono fun n => hαMono inter_subset_left
  have h3 := hβmono _ _ h2 h1
  have h4 : (⋃ n, α (OMA.S_arxiv_2303_07691.translate (-a) (D n))) = OMA.S_arxiv_2303_07691.translate (-a) (⋃ n, α (D n)) := by
    rw [translate_iUnion]
    exact iUnion_congr fun n => hαTr _ _
  rw [h4, hβTr, mem_translate] at h3
  simpa using h3

end

end P2303

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_07691.main := by
  intro 𝕜 X _ _ _ α β hαEmpty hβEmpty hαExt hβExt hαMono hβUnion hβα hαTr hβTr finite A B
  rintro z ⟨x, hx, y, hy, rfl⟩
  have step1 : ∀ a ∈ A, y + a ∈ OMA.S_arxiv_2303_07691.intermediate α β finite (A + B) := by
    intro a ha
    have := P2303.shift_core α β hβUnion hαTr hβTr hαMono B (A + B) a
      (fun u hu => Set.add_mem_add ha hu) finite y hy
    rw [show a + y = y + a from add_comm a y] at this
    exact this
  have := P2303.shift_core α β hβUnion hαTr hβTr hαMono A _ y step1 finite x hx
  rw [show y + x = x + y from add_comm y x] at this
  exact this
