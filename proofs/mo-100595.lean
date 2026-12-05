import OMAStatements.S_mo_100595
import Mathlib

/-!
Interleave countably many reductions: the point `x` is sent to the sequence whose `n`-th slice
records a tag (0 when `f n` reduces `A n` to `R`, 1 when it reduces it to the complement) followed by
`f n x`. The universal set `U` asks for some slice that is in `R` with tag 0 or outside `R` with a
nonzero tag. Binary unions are the special case of the sequence `A, B, B, ...`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_100595.main := by
  classical
  intro R
  let U : Set OMA.S_mo_100595.Baire := {z | ∃ n, (z (Nat.pair n 0) = 0 ∧
    (fun k => z (Nat.pair n (k + 1))) ∈ R) ∨ (z (Nat.pair n 0) ≠ 0 ∧
    (fun k => z (Nat.pair n (k + 1))) ∉ R)}
  have key : ∀ A : ℕ → Set OMA.S_mo_100595.Baire, (∀ n, OMA.S_mo_100595.WEq (A n) R) →
      OMA.S_mo_100595.WRed (⋃ n, A n) U := by
    intro A hA
    have hA' : ∀ n, ∃ f : OMA.S_mo_100595.Baire → OMA.S_mo_100595.Baire,
        Continuous f ∧ (f ⁻¹' R = A n ∨ f ⁻¹' Rᶜ = A n) := fun n => (hA n).1
    choose f hf hfA using hA'
    let t : ℕ → ℕ := fun n => if f n ⁻¹' R = A n then 0 else 1
    let h : OMA.S_mo_100595.Baire → OMA.S_mo_100595.Baire := fun x m =>
      if (Nat.unpair m).2 = 0 then t (Nat.unpair m).1 else f (Nat.unpair m).1 x ((Nat.unpair m).2 - 1)
    have hcont : Continuous h := by
      refine continuous_pi fun m => ?_
      by_cases hm : (Nat.unpair m).2 = 0
      · simp only [h, if_pos hm]
        exact continuous_const
      · simp only [h, if_neg hm]
        exact (continuous_apply ((Nat.unpair m).2 - 1)).comp (hf (Nat.unpair m).1)
    have hdec : ∀ x n, h x (Nat.pair n 0) = t n ∧ (fun k => h x (Nat.pair n (k + 1))) = f n x := by
      intro x n
      exact ⟨by simp [h], funext fun k => by simp [h]⟩
    have hmem : ∀ x n, x ∈ A n ↔ (t n = 0 ∧ f n x ∈ R) ∨ (t n ≠ 0 ∧ f n x ∉ R) := by
      intro x n
      by_cases hE : f n ⁻¹' R = A n
      · have ht : t n = 0 := if_pos hE
        rw [ht, ← hE, Set.mem_preimage]
        simp
      · have ht : t n = 1 := if_neg hE
        have hE' : f n ⁻¹' Rᶜ = A n := (hfA n).resolve_left hE
        rw [ht, ← hE', Set.mem_preimage, Set.mem_compl_iff]
        simp
    have hU : ∀ x, h x ∈ U ↔ ∃ n, (t n = 0 ∧ f n x ∈ R) ∨ (t n ≠ 0 ∧ f n x ∉ R) := by
      intro x
      show (∃ n, _) ↔ _
      refine exists_congr fun n => ?_
      rw [(hdec x n).1, (hdec x n).2]
    refine ⟨h, hcont, Or.inl (Set.ext fun x => ?_)⟩
    rw [Set.mem_preimage, hU, Set.mem_iUnion]
    exact exists_congr fun n => (hmem x n).symm
  refine ⟨⟨U, fun A B hA hB => ?_⟩, ⟨U, key⟩⟩
  have hAB : (⋃ n : ℕ, (if n = 0 then A else B)) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · rw [if_pos h0] at hn
        exact Or.inl hn
      · rw [if_neg h0] at hn
        exact Or.inr hn
    · rintro (hx | hx)
      · exact ⟨0, by rw [if_pos (rfl : (0 : ℕ) = 0)]; exact hx⟩
      · exact ⟨1, by rw [if_neg (one_ne_zero : (1 : ℕ) ≠ 0)]; exact hx⟩
  rw [← hAB]
  refine key _ fun n => ?_
  by_cases h0 : n = 0
  · rw [if_pos h0]
    exact hA
  · rw [if_neg h0]
    exact hB
