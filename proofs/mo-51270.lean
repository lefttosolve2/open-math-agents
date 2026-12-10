import OMAStatements.S_mo_51270
import Mathlib

/-!
Disproof. If a closed subspace `V` had exactly the finite and cofinite supports, then for each
`n` some `v ∈ V` has support `{n}`, so `V` contains every `lp.single 2 n c`. A closed subspace
containing all of these contains every element of `ℓ²` (its partial sums converge), in
particular the vector equal to `(1/2)^n` at even `n` and `0` at odd `n`, whose support (the
even numbers) is neither finite nor cofinite.
-/

namespace OMA.P51270

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

noncomputable def evenVec : ℕ → ℝ := fun n => if Even n then (1 / 2 : ℝ) ^ n else 0

lemma evenVec_mem : Memℓp evenVec 2 := by
  apply memℓp_gen
  have h2 : ((2 : ENNReal).toReal) = 2 := by norm_num
  rw [h2]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_geometric_two
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  unfold evenVec
  split_ifs
  · exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  · simp

lemma support_evenVec : Function.support evenVec = {n | Even n} := by
  ext n
  simp only [Function.mem_support, Set.mem_ofPred_eq, evenVec]
  constructor
  · intro h
    by_contra he
    exact h (if_neg he)
  · intro he
    rw [if_pos he]
    positivity

lemma evens_not_finite : ¬ ({n : ℕ | Even n}).Finite := by
  intro h
  obtain ⟨M, hM⟩ := h.bddAbove
  have : 2 * M + 2 ∈ {n : ℕ | Even n} := ⟨M + 1, by ring⟩
  have := hM this
  omega

lemma evens_compl_not_finite : ¬ ({n : ℕ | Even n}ᶜ).Finite := by
  intro h
  obtain ⟨M, hM⟩ := h.bddAbove
  have : 2 * M + 1 ∈ ({n : ℕ | Even n}ᶜ) := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.not_even_iff_odd]
    exact ⟨M, rfl⟩
  have := hM this
  omega

theorem disproof_aux (V : Submodule ℝ L2) (hVc : IsClosed (V : Set L2))
    (hS : {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} =
      {A : Set ℕ | A.Finite ∨ Aᶜ.Finite}) : False := by
  have hsingle : ∀ (n : ℕ) (c : ℝ), lp.single 2 n c ∈ V := by
    intro n c
    have hn : ({n} : Set ℕ) ∈ {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} := by
      rw [hS]
      exact Or.inl (Set.finite_singleton n)
    obtain ⟨v, hv, hsupp⟩ := hn
    have hvn : (v : ℕ → ℝ) n ≠ 0 := by
      have : n ∈ Function.support (v : ℕ → ℝ) := by rw [hsupp]; rfl
      exact this
    have hvi : ∀ i, i ≠ n → (v : ℕ → ℝ) i = 0 := by
      intro i hi
      by_contra h
      have : i ∈ Function.support (v : ℕ → ℝ) := h
      rw [hsupp] at this
      exact hi this
    have heq : lp.single 2 n c = (c / (v : ℕ → ℝ) n) • v := by
      ext i
      rw [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = n
      · subst hi
        rw [Pi.single_eq_same]
        field_simp
      · rw [Pi.single_eq_of_ne hi, hvi i hi, mul_zero]
    rw [heq]
    exact V.smul_mem _ hv
  let g : L2 := ⟨evenVec, evenVec_mem⟩
  have hg : g ∈ V := by
    have hs := (lp.hasSum_single (p := (2 : ENNReal)) (by norm_num) g).tendsto_sum_nat
    refine hVc.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
    exact V.sum_mem fun i _ => hsingle i _
  have hmem : Function.support (g : ℕ → ℝ) ∈
      {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} := ⟨g, hg, rfl⟩
  rw [hS] at hmem
  have hsg : Function.support (g : ℕ → ℝ) = {n | Even n} := support_evenVec
  rw [Set.mem_ofPred_eq, hsg] at hmem
  rcases hmem with h | h
  · exact evens_not_finite h
  · exact evens_compl_not_finite h

end OMA.P51270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51270.main) := by
  rintro ⟨V, hVc, hS⟩
  exact OMA.P51270.disproof_aux V hVc hS
