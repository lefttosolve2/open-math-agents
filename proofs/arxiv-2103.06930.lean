import OMAStatements.S_arxiv_2103_06930
import Mathlib.Tactic

/-!
# Proof for arXiv 2103.06930 (Kropholler–Vidussi–Walsh Lemma 2.2)

For any `k ∈ K`, since `U` has finite index in `G`, the cosets `(k ^ n : G ⧸ U)` cannot all be
distinct, so some positive power `k ^ m` (`0 < m`) lies in `K ⊓ U`. In `ℚ ⊗[ℤ] Additive (Abelianization G)`,
`classOf (k ^ m) = (m : ℚ) • classOf k`, so `classOf k = (m : ℚ)⁻¹ • classOf (k ^ m)` lies in the
`ℚ`-span of `classOf '' (K ⊓ U)`.
-/

/-- Proves `OMA.S_arxiv_2103_06930.main`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  refine le_antisymm (Submodule.span_mono (Set.image_mono inf_le_left)) ?_
  rw [Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  change OMA.S_arxiv_2103_06930.classOf k ∈
    Submodule.span ℚ (OMA.S_arxiv_2103_06930.classOf '' (↑(K ⊓ U) : Set G))
  have hm_exists : ∃ m : ℕ, 0 < m ∧ k ^ m ∈ K ⊓ U := by
    have : Finite (G ⧸ U) := inferInstance
    obtain ⟨i, j, hij, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (QuotientGroup.mk (k ^ n) : G ⧸ U))
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hij
    have hpow : ∀ a b : ℕ, a < b → (QuotientGroup.mk (k ^ a) : G ⧸ U) = QuotientGroup.mk (k ^ b) →
        ∃ m : ℕ, 0 < m ∧ k ^ m ∈ K ⊓ U := by
      intro a b hab hq
      refine ⟨b - a, Nat.sub_pos_of_lt hab, K.pow_mem hk (b - a), ?_⟩
      have hmem : (k ^ a)⁻¹ * k ^ b ∈ U := QuotientGroup.eq.mp hq
      have hmul : (k ^ a)⁻¹ * k ^ b = k ^ (b - a) := by
        have hadd : k ^ b = k ^ a * k ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_of_le hab.le]
        rw [hadd, inv_mul_cancel_left]
      rwa [← hmul]
    rcases hlt_or with h | h
    · exact hpow i j h heq
    · exact hpow j i h heq.symm
  rcases hm_exists with ⟨m, hmpos, hmKU⟩
  have hmem : OMA.S_arxiv_2103_06930.classOf (k ^ m) ∈
      Submodule.span ℚ (OMA.S_arxiv_2103_06930.classOf '' (↑(K ⊓ U) : Set G)) :=
    Submodule.subset_span ⟨k ^ m, hmKU, rfl⟩
  have hscale : OMA.S_arxiv_2103_06930.classOf (k ^ m) =
      (m : ℚ) • OMA.S_arxiv_2103_06930.classOf k := by
    have hnsmul : ∀ (n : ℕ) (v : OMA.S_arxiv_2103_06930.H₁ G), n • v = (n : ℚ) • v := by
      intro n v
      induction n with
      | zero => simp
      | succ n ih => simp [succ_nsmul, add_smul, ih]
    unfold OMA.S_arxiv_2103_06930.classOf
    rw [map_pow, ofMul_pow, ← natCast_zsmul, TensorProduct.tmul_smul, natCast_zsmul, hnsmul]
  have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hinv := Submodule.smul_mem _ (m : ℚ)⁻¹ hmem
  rwa [hscale, smul_smul, inv_mul_cancel₀ hmne, one_smul] at hinv
