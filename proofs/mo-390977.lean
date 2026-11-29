import OMAStatements.S_mo_390977
import Mathlib

open OMA.S_mo_390977

theorem OMA.solution : type_of% @OMA.S_mo_390977.main := by
  intro weights n
  suffices h : ∀ (as : List ℕ) (U : Finset ℕ) (s : ℕ), ∃ T : Finset (List ℕ),
      (∀ xs, xs ∈ T ↔ valid as xs U s) ∧ T.card = count as U s from h weights _ n
  intro as
  induction as with
  | nil =>
    intro U s
    by_cases hs : s = 0
    · subst s
      refine ⟨{[]}, ?_, by simp [count]⟩
      intro xs
      cases xs <;> simp [valid]
    · refine ⟨∅, ?_, by simp [count, hs]⟩
      intro xs
      cases xs <;> simp [valid, Ne.symm hs]
  | cons a as ih =>
    intro U s
    choose T hT hcard using fun x => ih (U.erase x) (s-x)
    let choices := U.filter (fun x => a ∣ x ∧ x ≤ s)
    let pieces := fun x => (T x).image (List.cons x)
    refine ⟨choices.biUnion pieces, ?_, ?_⟩
    · intro xs
      cases xs with
      | nil => simp [pieces, valid, List.forall₂_nil_right_iff]
      | cons x xs =>
        have hm : x::xs ∈ choices.biUnion pieces ↔ x ∈ choices ∧ xs ∈ T x := by
          simp [Finset.mem_biUnion, pieces, Finset.mem_image]
        rw [hm, hT]
        simp only [choices, Finset.mem_filter, valid, List.forall₂_cons, List.nodup_cons,
          List.forall_mem_cons, Finset.mem_erase, List.sum_cons]
        constructor
        · rintro ⟨⟨hx,hd,hle⟩,hw,hn,hp,hs⟩
          exact ⟨⟨hd,hw⟩, ⟨fun h => (hp x h).1 rfl, hn⟩, ⟨hx,fun z hz => (hp z hz).2⟩, by omega⟩
        · rintro ⟨⟨hd,hw⟩,⟨hx,hn⟩,⟨hu,hp⟩,hs⟩
          refine ⟨⟨hu,hd,by omega⟩,hw,hn,?_,by omega⟩
          intro z hz
          exact ⟨fun h => hx (h ▸ hz), hp z hz⟩
    · have dis : (choices : Set ℕ).PairwiseDisjoint pieces := by
        intro x _ y _ hxy
        change Disjoint ((T x).image (List.cons x)) ((T y).image (List.cons y))
        rw [Finset.disjoint_left]
        rintro z hz hz'
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz'
        exact hxy (List.cons.inj he).1.symm
      rw [Finset.card_biUnion dis]
      simp [count, pieces, choices, Finset.card_image_of_injective _ List.cons_injective, hcard]
