import OMAStatements.S_arxiv_2611_29110

/-!
# arxiv-2611.29110, Lemma 2.5(b): the diagonal quotient `(C₂ × W) / ⟨(−1, z)⟩ ≅ W`

For any group `W` and central `z` with `z² = 1`, let `ψ : C₂ → W` send the generator to `z`.
Then `φ (c, w) = ψ c · w` is a surjective homomorphism (centrality of `ψ c`), and its kernel is
`{1, (−1, z)}`, which is exactly the normal closure of `(−1, z)`. So the quotient is `≅ W`.
The all-negative signed permutation is central of order two in `W(C_n)` (permuting the constant
sign vector does nothing), and so is its restriction to `W(D_n)` for even `n`.
-/

-- Problem: arXiv 2611.29110, Lemma 2.5(b) (diagonal quotients of Weyl groups of types C and D)
-- Credit: @SulkBash

open OMA.S_arxiv_2611_29110

namespace ARX29110

lemma C2_cases (c : C₂) : c = 1 ∨ c = neg := by
  unfold neg
  revert c
  decide

lemma neg_ne_one : neg ≠ (1 : C₂) := by unfold neg; decide

lemma neg_mul_neg : neg * neg = (1 : C₂) := by unfold neg; decide

lemma quot_iso {W : Type} [Group W] (z : W) (hz : ∀ w, z * w = w * z) (hz2 : z * z = 1) :
    Nonempty (((C₂ × W) ⧸ diagonal z) ≃* W) := by
  classical
  let ψ : C₂ → W := fun c => if c = 1 then 1 else z
  have hψ1 : ψ 1 = 1 := if_pos rfl
  have hψn : ψ neg = z := if_neg neg_ne_one
  have hψc : ∀ c w, ψ c * w = w * ψ c := by
    intro c w
    rcases C2_cases c with rfl | rfl
    · rw [hψ1, one_mul, mul_one]
    · rw [hψn]; exact hz w
  have hψm : ∀ a b, ψ (a * b) = ψ a * ψ b := by
    intro a b
    rcases C2_cases a with rfl | rfl <;> rcases C2_cases b with rfl | rfl
    · simp [hψ1]
    · simp [hψ1]
    · simp [hψ1]
    · rw [neg_mul_neg, hψ1, hψn, hz2]
  let φ : C₂ × W →* W :=
    { toFun := fun p => ψ p.1 * p.2
      map_one' := by simp [hψ1]
      map_mul' := by
        intro p q
        simp only [Prod.fst_mul, Prod.snd_mul, hψm]
        rw [mul_assoc, mul_assoc, ← mul_assoc (ψ q.1) p.2 q.2, hψc q.1 p.2, mul_assoc] }
  have hφ : ∀ p, φ p = ψ p.1 * p.2 := fun p => rfl
  have hsurj : Function.Surjective φ := fun w => ⟨(1, w), by rw [hφ, hψ1, one_mul]⟩
  have hker : diagonal z = φ.ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rw [Set.singleton_subset_iff]
      show φ (neg, z) = 1
      rw [hφ, hψn, hz2]
    · intro p hp
      rw [MonoidHom.mem_ker, hφ] at hp
      obtain ⟨c, w⟩ := p
      rcases C2_cases c with rfl | rfl
      · rw [hψ1, one_mul] at hp
        simp only at hp
        rw [hp]
        exact Subgroup.one_mem _
      · rw [hψn] at hp
        simp only at hp
        have hw : w = z := by
          calc w = z * (z * w) := by rw [← mul_assoc, hz2, one_mul]
            _ = z := by rw [hp, mul_one]
        rw [hw]
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩

lemma central_C (n : ℕ) (w : WeylC n) : allNegC n * w = w * allNegC n := by
  ext i
  · simp only [SemidirectProduct.mul_left, allNegC, map_one, MulAut.one_apply]
    rw [mul_comm]
    rfl
  · simp [allNegC]

lemma sq_C (n : ℕ) : allNegC n * allNegC n = 1 := by
  ext i
  · simp only [SemidirectProduct.mul_left, allNegC, map_one, MulAut.one_apply,
      SemidirectProduct.one_left]
    show (1 : ZMod 2) + 1 = 0
    decide
  · simp [allNegC]

end ARX29110

open ARX29110 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29110.main := by
  intro n _
  refine ⟨quot_iso (allNegC n) (central_C n) (sq_C n), fun h => ?_⟩
  apply quot_iso
  · intro w
    exact Subtype.ext (central_C n w.1)
  · exact Subtype.ext (sq_C n)
