import OMAStatements.S_mo_359378
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
open OMA.S_mo_359378 Submodule
namespace Wide
variable {m n : ℕ} {A : Fin n → Fin m → ℝ} {y : Fin m → ℝ}
lemma replace {s : Set (Fin m → ℝ)} {a b : Fin m → ℝ}
    (h : a ∈ span ℝ (insert b s)) (ha : a ∉ span ℝ s) :
    span ℝ (insert a s) = span ℝ (insert b s) := by
  have e := mem_span_insert_exchange h ha
  rw [← span_insert_eq_span h, Set.insert_comm, span_insert_eq_span e]

-- If every representative pair fails, each bucket sits in the span of
-- its representative and the prefix. A successful pair forces equal keys.
lemma test {r : Finset (Fin n) → Fin n → Fin n} (hr : Reps A y r)
    (s : Finset (Fin n)) (i j : Fin n) (h : covers A y (insert i (insert j s))) :
    ∃ a, covers A y (insert a (insert (r s a) s)) := by
  simp only [covers, Finset.coe_insert, Set.image_insert_eq] at *
  let B := A '' (s : Set (Fin n))
  by_contra! bad
  have miss (a : Fin n) : y ∉ span ℝ (insert (A a) B) := by
    intro hy
    exact bad a ((span_mono (R := ℝ) (Set.insert_subset_insert (Set.subset_insert _ _))) hy)
  have top : key A y s i = key A y s j := by
    unfold key
    have hi := replace h (miss j)
    rw [Set.insert_comm] at h
    have hj := replace h (miss i)
    exact hj.trans ((congrArg (span ℝ) (Set.insert_comm _ _ _)).trans hi.symm)
  have cont (a : Fin n) : A a ∈ span ℝ (insert (A (r s a)) B) := by
    have g : A a ∈ key A y s (r s a) := by
      rw [(hr s).1 a]
      exact subset_span (by simp)
    by_contra hn
    exact bad a (mem_span_insert_exchange g hn)
  have le (a : Fin n) : span ℝ (insert (A a) B) ≤ span ℝ (insert (A (r s a)) B) :=
    span_le.mpr (Set.insert_subset (cont a)
      (fun _ hx => subset_span (Set.mem_insert_of_mem _ hx)))
  have hi := cont i
  rw [(hr s).2 i j top] at hi
  exact miss (r s j) ((span_le.mpr (Set.insert_subset hi
    (fun _ hx => le j (subset_span hx)))) h)


end Wide

theorem OMA.solution : type_of% @OMA.S_mo_359378.main := by
  classical
  intro m n A y
  refine ⟨?_, ?_, ?_⟩
  · cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨fun _ i => i, fun _ => ⟨fun _ => rfl, fun i => isEmptyElim i⟩⟩
    | inr h =>
      refine ⟨fun s i => Function.invFun (key A y s) (key A y s i), fun s => ⟨?_, ?_⟩⟩
      · exact fun i => Function.invFun_eq ⟨i,rfl⟩
      · exact fun i j e => congrArg (Function.invFun (key A y s)) e
  · intro r hr t
    constructor
    · rintro ⟨u,hu,h⟩
      by_cases e : u.card ≤ t
      · exact ⟨u,e,Or.inl h⟩
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
      have ci := Finset.card_erase_of_mem hi
      rw [← Finset.insert_erase hi] at h
      by_cases e' : (u.erase i).card ≤ t
      · refine ⟨u.erase i,e',Or.inr (Wide.test hr _ i i ?_)⟩
        rwa [Finset.insert_idem]
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (u.erase i).card by omega)
      have cj := Finset.card_erase_of_mem hj
      rw [← Finset.insert_erase hj] at h
      exact ⟨_,by omega,Or.inr (Wide.test hr _ i j h)⟩
    · rintro ⟨s,hs,h|⟨i,h⟩⟩
      · exact ⟨s,by omega,h⟩
      · refine ⟨_,?_,h⟩
        exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
          ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hs)))
  · obtain ⟨κ,f,hf,he,hl⟩ := exists_linearIndependent' ℝ A
    let := Fintype.ofInjective f hf
    refine ⟨Finset.univ.image f,?_,?_⟩
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
      simpa using hl.fintype_card_le_finrank
    · intro z
      refine ⟨fun h => ⟨_,h⟩, ?_⟩
      rintro ⟨u,hu⟩
      unfold covers
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp, he]
      exact span_mono (R := ℝ) (Set.image_subset_range _ _) hu
