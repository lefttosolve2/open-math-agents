import OMAStatements.S_mo_114805
import Mathlib

/-!
Centering every letter of a word w gives a word whose product equals the product of w plus the
signed sum of the proper terms (key identity, by induction on w). Freeness kills the value of the
functional on the centered word, which gives the recursive formula. Proper terms are shorter by
induction, and merging two adjacent letters does not change the product by associativity.
-/

open OMA.S_mo_114805 in
theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S h1 hfree
  have hW0 : wordProduct ([] : Word A) = 1 := by simp [wordProduct]
  have hW : ∀ (x : Fin 2 × A) (xs : Word A), wordProduct (x :: xs) = x.2 * wordProduct xs :=
    fun _ _ => by simp [wordProduct]
  have hPT0 : properTerms φ ([] : Word A) = [] := rfl
  have hPT : ∀ (x : Fin 2 × A) (xs : Word A), properTerms φ (x :: xs) =
      (properTerms φ xs).map (fun p => (p.1, x :: p.2)) ++
        ((1, xs) :: properTerms φ xs).map (fun p => (-φ x.2 * p.1, p.2)) := fun _ _ => rfl
  have H1 : ∀ (a : A) (l : List (ℂ × Word A)),
      a * (l.map (fun p => p.1 • wordProduct p.2)).sum
        = (l.map (fun p => p.1 • (a * wordProduct p.2))).sum := by
    intro a l
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, mul_smul_comm]
  have H2 : ∀ (c : ℂ) (l : List (ℂ × Word A)),
      c • (l.map (fun p => p.1 • wordProduct p.2)).sum
        = (l.map (fun p => (c * p.1) • wordProduct p.2)).sum := by
    intro c l
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, smul_add, ih, mul_smul]
  have K : ∀ w : Word A, wordProduct (w.map (fun x => (x.1, x.2 - φ x.2 • (1 : A))))
      = wordProduct w + ((properTerms φ w).map (fun p => p.1 • wordProduct p.2)).sum := by
    intro w
    induction w with
    | nil => simp [hW0, hPT0]
    | cons x xs ih =>
      rw [List.map_cons, hW, ih, hPT]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, hW]
      rw [← H1 x.2, ← H2 (-φ x.2)]
      simp only [sub_mul, mul_add, smul_mul_assoc, one_mul, mul_one, neg_smul]
      abel
  have P1 : ∀ w : Word A, w ≠ [] → w.IsChain (fun x y => x.1 ≠ y.1) →
        (∀ p ∈ w, p.2 ∈ S p.1) →
        φ (wordProduct w) =
          -((properTerms φ w).map (fun p => p.1 * φ (wordProduct p.2))).sum := by
    intro w hne hchain hmem
    have h0 := hfree (w.map (fun x => (x.1, x.2 - φ x.2 • (1 : A)))) (by simpa using hne)
      ((List.isChain_map _).mpr hchain) (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        refine ⟨(S x.1).sub_mem (hmem x hx) ((S x.1).smul_mem (S x.1).one_mem _), ?_⟩
        simp only [map_sub, map_smul, smul_eq_mul, h1, mul_one, sub_self])
    rw [K, map_add, map_list_sum, List.map_map] at h0
    have e : (properTerms φ w).map (φ ∘ fun p => p.1 • wordProduct p.2)
        = (properTerms φ w).map (fun p => p.1 * φ (wordProduct p.2)) := by
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, map_smul, smul_eq_mul]
    rw [e] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have P2 : ∀ (w : Word A) p, p ∈ properTerms φ w → p.2.length < w.length := by
    intro w
    induction w with
    | nil => intro p hp; simp [hPT0] at hp
    | cons x xs ih =>
      intro p hp
      rw [hPT] at hp
      simp only [List.mem_append, List.mem_map, List.mem_cons] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq | hq, rfl⟩
      · have := ih q hq
        simp only [List.length_cons]
        omega
      · subst hq
        simp
      · have := ih q hq
        simp only [List.length_cons]
        omega
  have P3 : ∀ (u v : Word A) (i : Fin 2) (x y : A),
        φ (wordProduct (u ++ (i, x) :: (i, y) :: v)) =
          φ (wordProduct (u ++ (i, x * y) :: v)) := by
    intro u v i x y
    simp only [wordProduct, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      mul_assoc]
  exact ⟨P1, P2, P3⟩
