import OMAReductions.R_mo_114646_R3
import Mathlib

/-!
# Disjoint exposures of witness diagonals

Credit: @tyagishubham177
Problem: https://mathoverflow.net/questions/114646
Related restricted intersections: Leader and Tan, arXiv:2610.39116.

Use a minimal set D of diagonals meeting every pairwise intersection.
For a dissection without triangular faces, four disjoint histories
should fit within one unit of conditional inclusion probability.
Propagating this inequality gives the stronger quarter bound.
-/

namespace OMA.R_mo_114646_R3_H2_R1

open OMA.S_mo_114646
open Finset
open scoped Classical

/-- Backwards propagation of the sum of four conditional densities.
Only disjoint histories need to obey the joint probability budget. -/
def H1 : Prop :=
  ∀ (D : Finset (ℕ × ℕ)) (u : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) → ℚ)
    (p : Finset (ℕ × ℕ) → ℕ × ℕ → Finset (ℕ × ℕ) → ℚ),
    (∀ E ⊆ D, ∀ d ∈ D, d ∉ E → ∀ X ⊆ E,
      0 ≤ p E d X ∧ u E X = u (insert d E) X +
        p E d X * (u (insert d E) (insert d X) - u (insert d E) X)) →
    (∀ E ⊆ D, ∀ d ∈ D, d ∉ E → ∀ X : Fin 4 → Finset (ℕ × ℕ),
      (∀ i, X i ⊆ E) → (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      ∑ i, p E d (X i) ≤ 1) →
    (∀ X : Fin 4 → Finset (ℕ × ℕ), (∀ i, X i ⊆ D) →
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) → ∑ i, u D (X i) ≤ 1) →
    4 * u ∅ ∅ ≤ 1

/-- The polygon step. The last inequality concerns a single diagonal,
with the four histories prescribed on any subset of the others.
The intended W is the set of all triangulations. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ D : Finset (ℕ × ℕ),
    (∀ d ∈ D, IsDiagonal n d) →
    (∀ d ∈ D, ∀ e ∈ D, ¬ Cross d e) →
    (let edge := fun a b : ℕ => b = a + 1 ∨ (a = 0 ∧ b + 1 = n) ∨ (a,b) ∈ D
     ¬ ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n ∧ edge a b ∧ edge b c ∧ edge a c) →
    ∃ W : Finset (Finset (ℕ × ℕ)),
      (∀ T, IsTriangulation n T → T ∈ W) ∧ W.card ≤ 4 * catalan (n - 3) ∧
      let w := fun E X : Finset (ℕ × ℕ) => ((W.filter (fun T => T ∩ E = X)).card : ℚ)
      (∀ E ⊆ D, ∀ X ⊆ E, 0 < w E X) ∧
      ∀ E ⊆ D, ∀ d ∈ D, d ∉ E → ∀ X : Fin 4 → Finset (ℕ × ℕ),
        (∀ i, X i ⊆ E) → (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
        ∑ i, w (insert d E) (insert d (X i)) / w E (X i) ≤ 1

/-- Residual geometry. Each witness has a private pair, and the witness
graph with boundary edges contains a crossing or a triangle. -/
def H3 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∀ T, IsTriangulation n T → (∀ U ∈ S, (T ∩ U).Nonempty) → T ∈ S) →
    (¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) →
    ∀ D : Finset (ℕ × ℕ),
    (∀ d ∈ D, IsDiagonal n d) →
    (∀ T ∈ S, ∀ U ∈ S, ∃ d ∈ D, d ∈ T ∧ d ∈ U) →
    (∀ d ∈ D, ∃ T ∈ S, ∃ U ∈ S, ∀ e ∈ D, e ∈ T → e ∈ U → e = d) →
    ((∃ d ∈ D, ∃ e ∈ D, Cross d e) ∨
      (let edge := fun a b : ℕ => b = a + 1 ∨ (a = 0 ∧ b + 1 = n) ∨ (a,b) ∈ D
       ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n ∧ edge a b ∧ edge b c ∧ edge a c)) →
    S.card ≤ catalan (n - 3)

section

private lemma split_card_by_chord (A : Finset (Finset (ℕ × ℕ))) (E X : Finset (ℕ × ℕ))
    (d : ℕ × ℕ) (hd : d ∉ E) (hx : X ⊆ E) :
    ((A.filter (fun T => T ∩ E = X)).card : ℚ) =
      ((A.filter (fun T => T ∩ insert d E = X)).card : ℚ) +
      ((A.filter (fun T => T ∩ insert d E = insert d X)).card : ℚ) := by
  have hn : d ∉ X := fun h => hd (hx h)
  have neq : X ≠ insert d X := fun h => hn (h.symm ▸ mem_insert_self d X)
  have dis : Disjoint (A.filter (fun T => T ∩ insert d E = X))
      (A.filter (fun T => T ∩ insert d E = insert d X)) := by
    exact disjoint_left.mpr (fun ⦃T⦄ h k => neq ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
  have part : A.filter (fun T => T ∩ E = X) =
      A.filter (fun T => T ∩ insert d E = X) ∪
      A.filter (fun T => T ∩ insert d E = insert d X) := by
    ext T
    simp only [mem_filter, mem_union]
    have ht : d ∉ T ∩ E := fun h => hd (mem_inter.mp h).2
    by_cases h : d ∈ T
    · rw [inter_insert_of_mem h]
      have bad : insert d (T ∩ E) ≠ X := fun e => hn (e ▸ mem_insert_self _ _)
      have iff' : insert d (T ∩ E) = insert d X ↔ T ∩ E = X := by
        constructor
        · intro eq
          simpa only [erase_insert ht, erase_insert hn] using
            congrArg (fun s : Finset (ℕ × ℕ) => s.erase d) eq
        · intro eq
          rw [eq]
      simp only [bad, iff', and_false, false_or]
    · rw [inter_insert_of_notMem h]
      have bad : T ∩ E ≠ insert d X := fun e => ht (e.symm ▸ mem_insert_self _ _)
      simp only [bad, and_false, or_false]
  rw [part, card_union_of_disjoint dis, Nat.cast_add]

private lemma divide_mass (a b x y : ℚ) (hx : 0 < x) (hy : 0 < y) :
    (a + b) / (x + y) = a / x + y / (x + y) * (b / y - a / x) := by
  have hxy := add_pos hx hy
  field_simp <;> ring

end

theorem main : H1 → H2 → H3 → OMA.R_mo_114646_R3.H2 := by
  intro couple poly hard n hn S valid inter hmax noStar
  let V := S.biUnion (fun T => T)
  let covers := fun D : Finset (ℕ × ℕ) =>
    ∀ T ∈ S, ∀ U ∈ S, ∃ d ∈ D, d ∈ T ∧ d ∈ U
  have hV : covers V := by
    intro T ht U hu
    obtain ⟨d, hd⟩ := inter T ht U hu
    exact ⟨d, mem_biUnion.mpr ⟨T, ht, (mem_inter.mp hd).1⟩, mem_inter.mp hd⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image (V.powerset.filter covers) card
    ⟨V, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hV⟩⟩
  have sub := mem_powerset.mp (mem_filter.mp hD).1
  have hit : covers D := (mem_filter.mp hD).2
  have diag : ∀ d ∈ D, IsDiagonal n d := by
    intro d hd
    obtain ⟨T, ht, hdt⟩ := mem_biUnion.mp (sub hd)
    exact (valid T ht).2.1 d hdt
  have priv : ∀ d ∈ D, ∃ T ∈ S, ∃ U ∈ S, ∀ e ∈ D, e ∈ T → e ∈ U → e = d := by
    intro d hd
    by_contra! h
    have hc : covers (D.erase d) := by
      intro T ht U hu
      obtain ⟨e, he, het, heu, ne⟩ := h T ht U hu
      exact ⟨e, mem_erase.mpr ⟨ne, he⟩, het, heu⟩
    exact (not_le.mpr (card_erase_lt_of_mem hd))
      (hmin (D.erase d) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), hc⟩))
  have finish := hard n hn S valid hmax noStar D diag hit priv
  by_cases cross : ∃ d ∈ D, ∃ e ∈ D, Cross d e
  · exact finish (Or.inl cross)
  have nc : ∀ d ∈ D, ∀ e ∈ D, ¬ Cross d e :=
    fun d hd e he h => cross ⟨d, hd, e, he, h⟩
  let edge := fun a b : ℕ => b = a + 1 ∨ (a = 0 ∧ b + 1 = n) ∨ (a,b) ∈ D
  by_cases tri : ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n ∧ edge a b ∧ edge b c ∧ edge a c
  · exact finish (Or.inr tri)
  obtain ⟨W, hw, size, positive, budget⟩ := poly n hn D diag nc tri
  let cnt := fun (A : Finset (Finset (ℕ × ℕ))) (E X : Finset (ℕ × ℕ)) =>
    ((A.filter (fun T => T ∩ E = X)).card : ℚ)
  let u := fun (E X : Finset (ℕ × ℕ)) => cnt S E X / cnt W E X
  let p := fun (E : Finset (ℕ × ℕ)) (d : ℕ × ℕ) (X : Finset (ℕ × ℕ)) => cnt W (insert d E) (insert d X) / cnt W E X
  have pos : ∀ E ⊆ D, ∀ X ⊆ E, 0 < cnt W E X := positive
  have estimate : 4 * u ∅ ∅ ≤ 1 := by
    refine couple D u p ?_ budget ?_
    · intro E he d hd hde X hx
      have he' : insert d E ⊆ D := insert_subset_iff.mpr ⟨hd, he⟩
      have hx' : X ⊆ insert d E := hx.trans (subset_insert _ _)
      have hp := pos _ he' (insert d X) (insert_subset_iff.mpr ⟨mem_insert_self d E, hx'⟩)
      refine ⟨div_nonneg hp.le (pos E he X hx).le, ?_⟩
      have sp (A : Finset (Finset (ℕ × ℕ))) :
          cnt A E X = cnt A (insert d E) X + cnt A (insert d E) (insert d X) :=
        split_card_by_chord A E X d hde hx
      dsimp only [u, p]
      rw [sp S, sp W]
      exact divide_mass _ _ _ _ (pos _ he' X hx') hp
    · intro X hx hd
      let B := fun i : Fin 4 => S.filter (fun T => T ∩ D = X i)
      by_cases anyHit : ∃ i, (B i).Nonempty
      · obtain ⟨i, T, ht⟩ := anyHit
        have zero (j : Fin 4) (_ : j ∈ univ) (ne : j ≠ i) : u D (X j) = 0 := by
          have empty : B j = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro U hu
            obtain ⟨d, hdD, hdt, hdu⟩ := hit T (mem_filter.mp ht).1 U (mem_filter.mp hu).1
            have hj : d ∈ X j := by
              rw [← (mem_filter.mp hu).2]
              exact mem_inter.mpr ⟨hdu, hdD⟩
            have hi : d ∈ X i := by
              rw [← (mem_filter.mp ht).2]
              exact mem_inter.mpr ⟨hdt, hdD⟩
            exact disjoint_left.mp (hd j i ne) hj hi
          change ((B j).card : ℚ) / cnt W D (X j) = 0
          rw [empty, card_empty, Nat.cast_zero, zero_div]
        rw [sum_eq_single_of_mem i (mem_univ _) zero]
        apply (div_le_iff₀ (pos D Subset.rfl _ (hx i))).mpr
        rw [one_mul]
        unfold cnt
        apply Nat.cast_le.mpr
        apply card_le_card
        intro U hu
        exact mem_filter.mpr ⟨hw U (valid U (mem_filter.mp hu).1), (mem_filter.mp hu).2⟩
      · have emp (i : Fin 4) : B i = ∅ := not_nonempty_iff_eq_empty.mp (fun h => anyHit ⟨i, h⟩)
        have zero (i : Fin 4) : u D (X i) = 0 := by
          change ((B i).card : ℚ) / cnt W D (X i) = 0
          rw [emp i, card_empty, Nat.cast_zero, zero_div]
        simp [zero]
  have root (A : Finset (Finset (ℕ × ℕ))) : cnt A ∅ ∅ = A.card := by simp [cnt]
  have hwpos := pos ∅ (empty_subset _) ∅ Subset.rfl
  dsimp only [u] at estimate
  rw [root S, root W, ← mul_div_assoc] at estimate
  rw [root W] at hwpos
  have h := (div_le_iff₀ hwpos).mp estimate
  rw [one_mul] at h
  have h' : 4 * S.card ≤ W.card := by exact_mod_cast h
  omega

end OMA.R_mo_114646_R3_H2_R1
