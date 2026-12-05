import OMAStatements.S_mo_408227
import Mathlib

/-!
# Proof of `OMA.S_mo_408227.main`

We verify all parts of `OMA.S_mo_408227.main`:
1. Two-sided multiplicatively absorbing sets in a ring `R` coincide with unions of sets of
   two-sided multiples `multiples b`, and their `AddSubgroup.closure` is closed under left and
   right multiplication by `R`.
2. In a `K`-algebra `R`, the `K`-linear span of a two-sided absorbing set coincides with its
   additive subgroup closure.
3. In `ℚ × ℚ`, the union of the two coordinate axes is a proper two-sided absorbing set whose
   `ℚ`-linear span is `⊤`.
-/

namespace OMA.P_mo_408227

private lemma absorbing_mul_closure {R : Type*} [Ring R] (B : Set R)
    (hB : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B)
    (r x : R) (hx : x ∈ AddSubgroup.closure B) :
    r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  let S_left : AddSubgroup R :=
    { carrier := {y | r * y ∈ AddSubgroup.closure B}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        dsimp at ha hb ⊢
        rw [mul_add]
        exact AddSubgroup.add_mem _ ha hb
      neg_mem' := fun {a} ha => by
        dsimp at ha ⊢
        rw [mul_neg]
        exact AddSubgroup.neg_mem _ ha }
  let S_right : AddSubgroup R :=
    { carrier := {y | y * r ∈ AddSubgroup.closure B}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        dsimp at ha hb ⊢
        rw [add_mul]
        exact AddSubgroup.add_mem _ ha hb
      neg_mem' := fun {a} ha => by
        dsimp at ha ⊢
        rw [neg_mul]
        exact AddSubgroup.neg_mem _ ha }
  have hL : AddSubgroup.closure B ≤ S_left :=
    (AddSubgroup.closure_le S_left).mpr (fun b hb => AddSubgroup.subset_closure (hB r b hb).1)
  have hR : AddSubgroup.closure B ≤ S_right :=
    (AddSubgroup.closure_le S_right).mpr (fun b hb => AddSubgroup.subset_closure (hB r b hb).2)
  exact ⟨hL hx, hR hx⟩

private lemma solution_aux : type_of% @OMA.S_mo_408227.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ B
    refine ⟨?_, fun hB r x hx => absorbing_mul_closure B hB r x hx⟩
    constructor
    · intro hB
      refine ⟨B, ?_⟩
      ext x
      constructor
      · intro hx
        refine Set.mem_iUnion₂.mpr ⟨x, hx, 1, 1, by simp⟩
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, r, s, rfl⟩
        exact (hB s (r * b) (hB r b hb).1).2
    · rintro ⟨C, rfl⟩ r b hb
      rcases Set.mem_iUnion₂.mp hb with ⟨c, hc, u, v, rfl⟩
      constructor
      · exact Set.mem_iUnion₂.mpr ⟨c, hc, r * u, v, by simp [mul_assoc]⟩
      · exact Set.mem_iUnion₂.mpr ⟨c, hc, u, v * r, by simp [mul_assoc]⟩
  · intro K R _ _ _ B hB
    let M : Submodule K R :=
      { carrier := (AddSubgroup.closure B : Set R)
        zero_mem' := AddSubgroup.zero_mem _
        add_mem' := fun {a b} ha hb => AddSubgroup.add_mem _ ha hb
        smul_mem' := fun k x hx => by
          rw [SetLike.mem_coe, Algebra.smul_def]
          exact (absorbing_mul_closure B hB (algebraMap K R k) x hx).1 }
    ext x
    constructor
    · intro hx
      exact (Submodule.span_le.mpr (fun b hb => AddSubgroup.subset_closure hb) :
        Submodule.span K B ≤ M) hx
    · intro hx
      exact ((AddSubgroup.closure_le (Submodule.span K B).toAddSubgroup).mpr
        (fun b hb => Submodule.subset_span hb)) hx
  · let B : Set (ℚ × ℚ) := {x | x.1 = 0 ∨ x.2 = 0}
    refine ⟨B, ?_, ?_, ?_⟩
    · intro r b hb
      rcases hb with hb1 | hb2
      · exact ⟨Or.inl (by simp [hb1]), Or.inl (by simp [hb1])⟩
      · exact ⟨Or.inr (by simp [hb2]), Or.inr (by simp [hb2])⟩
    · rw [eq_top_iff]
      intro x _
      have h1 : (x.1, (0 : ℚ)) ∈ B := Or.inr rfl
      have h2 : ((0 : ℚ), x.2) ∈ B := Or.inl rfl
      have hadd : x = (x.1, (0 : ℚ)) + ((0 : ℚ), x.2) := by ext <;> simp
      rw [hadd]
      exact Submodule.add_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
    · intro h
      have hmem : ((1 : ℚ), (1 : ℚ)) ∈ B := by
        rw [h]
        trivial
      rcases hmem with h1 | h1 <;> norm_num at h1

end OMA.P_mo_408227

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := OMA.P_mo_408227.solution_aux
