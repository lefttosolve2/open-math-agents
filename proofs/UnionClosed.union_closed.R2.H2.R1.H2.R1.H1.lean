import OMAReductions.R_UnionClosed_union_closed_R2_H2_R1_H2_R1

-- Step UnionClosed.union_closed.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction UnionClosed.union_closed.R2.H2.R1.H2.R1
-- Credit: @bravehon8690
-- H1 := (∀ (m : ℕ), 6 ≤ m → ∀ (A : Finset (Finset (Fin m))), A ≠ {∅} →     UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →     (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →     (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),       (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →       (X ∈ A ↔ Y ∈ A)) →     (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →     ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card) →   (∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →     UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →     (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),       (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →       (X ∈ A ↔ Y ∈ A)) →     (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →     ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card)

open Finset
namespace AbundantMember

variable {m : ℕ} {A : Finset (Finset (Fin m))}

-- Sarvate–Renaud's doubleton injection, as suggested by @Oceanswave
-- in the parent reduction. Taking i = j includes singletons.
lemma pair (hu : UnionClosed.IsUnionClosed A) {i j : Fin m}
    (h : ({i,j} : Finset (Fin m)) ∈ A) :
    ∃ k : Fin m, A.card ≤ 2 * (A.filter (fun X => k ∈ X)).card := by
  let B := A.filter (fun X => i ∈ X)
  let C := A.filter (fun X => j ∈ X)
  have sub : B ∪ C ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have inj : (A \ (B ∪ C)).card ≤ (B ∩ C).card := by
    apply card_le_card_of_injOn (fun X => X ∪ {i,j})
    · intro X hX
      have e := hu X (mem_sdiff.mp hX).1 {i,j} h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨e,by simp⟩,mem_filter.mpr ⟨e,by simp⟩⟩
    · intro X hX Y hY he
      have disj (Z : Finset (Fin m)) (hz : Z ∈ A \ (B ∪ C)) : i ∉ Z ∧ j ∉ Z := by
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
        simpa [B,C,ha] using hb
      obtain ⟨xi,xj⟩ := disj X hX
      obtain ⟨yi,yj⟩ := disj Y hY
      change X ∪ {i,j} = Y ∪ {i,j} at he
      ext k
      by_cases ki : k = i
      · simp [ki,xi,yi]
      by_cases kj : k = j
      · simp [kj,xj,yj]
      simpa [ki,kj] using (show k ∈ X ∪ {i,j} ↔ k ∈ Y ∪ {i,j} by rw [he])
  rw [card_sdiff_of_subset sub] at inj
  have := card_union_add_card_inter B C
  by_cases e : A.card ≤ 2 * B.card
  · exact ⟨i,e⟩
  · exact ⟨j,show A.card ≤ 2 * C.card by omega⟩

lemma small (hm : m < 6) (hc : 1 < A.card)
    (hs : ∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) :
    ∃ k : Fin m, A.card ≤ 2 * (A.filter (fun X => k ∈ X)).card := by
  by_contra! h
  have lower : 3 * (A.card - 1) ≤ ∑ X ∈ A, X.card := calc
    _ ≤ ∑ _X ∈ A.erase ∅, 3 := by
      rw [sum_const,smul_eq_mul,mul_comm]
      apply Nat.mul_le_mul_right
      by_cases he : (∅ : Finset (Fin m)) ∈ A
      · rw [card_erase_of_mem he]
      · rw [erase_eq_of_notMem he]; omega
    _ ≤ ∑ X ∈ A.erase ∅, X.card := by
      apply sum_le_sum
      intro X hx
      obtain ⟨e,f⟩ := mem_erase.mp hx
      have := hs X f
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      omega
    _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  have count : (∑ X ∈ A, X.card) = ∑ k : Fin m, (A.filter (fun X => k ∈ X)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  have upper : 2 * (∑ k : Fin m, (A.filter (fun X => k ∈ X)).card) ≤ 5*(A.card-1) := calc
    _ = ∑ k : Fin m, 2*(A.filter (fun X => k ∈ X)).card := mul_sum _ _ _
    _ ≤ ∑ _k : Fin m, (A.card-1) := sum_le_sum (fun k _ => by have := h k; omega)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (by omega)
  rw [count] at lower
  omega

end AbundantMember

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1.H1 := by
  intro core m A ha hu hw hn hi
  suffices ∃ k : Fin m, A.card ≤ 2 * (A.filter (fun X => k ∈ X)).card by
    obtain ⟨k,hk⟩ := this
    refine ⟨k,?_⟩
    have h : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => k ∈ X)).card : ℚ) := by exact_mod_cast hk
    linarith
  by_cases hs : ∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2
  · by_cases hm : 6 ≤ m
    · exact core m hm A ha hu hw hs hn hi
    · apply AbundantMember.small (by omega) _ hs
      obtain ⟨X,hX,Y,hY,hbad⟩ := hi
      by_contra! h
      have e := card_le_one.mp h X hX Y hY
      exact hbad (by simpa [e] using hY)
  · push Not at hs
    obtain ⟨X,hX,h⟩ := hs
    by_cases one : X.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      exact AbundantMember.pair (i := i) (j := i) hu (by simpa using hX)
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (h one)
      exact AbundantMember.pair hu hX
