import OMAStatements.S_arxiv_2503_18827
import Mathlib

private lemma pow_p_sub_eq_zero_iff (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharP L p]
    [Algebra (ZMod p) L] (γ : L) (hγ : γ ^ p - γ = 0) :
    ∃ z : ZMod p, γ = algebraMap (ZMod p) L z := by
  classical
  let P : Polynomial L := Polynomial.X ^ p - Polynomial.X
  have hp : p.Prime := Fact.out
  have hdeg : P.natDegree = p := by
    have hlt : (Polynomial.X : Polynomial L).degree < (Polynomial.X ^ p : Polynomial L).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast hp.one_lt
    have hdeg_eq : P.degree = (Polynomial.X ^ p : Polynomial L).degree :=
      Polynomial.degree_sub_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_X_pow] at hdeg_eq
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact hp.ne_zero hdeg.symm
  let S : Finset L := Finset.univ.image (algebraMap (ZMod p) L)
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← map_pow, ZMod.pow_card, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ p := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p := hdeg
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hγ_mem : γ ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simpa [P] using hγ
  rw [← hSeq] at hγ_mem
  rcases Finset.mem_image.mp hγ_mem with ⟨z, _, hz⟩
  exact ⟨z, hz.symm⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α hα
  have hAS : ∀ c : ι → ZMod p,
      (∑ i, c i • α i) ^ p - (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
    intro c
    have hpow : (∑ i, c i • α i) ^ p = ∑ i, (c i • α i) ^ p :=
      sum_pow_char p _ _
    rw [hpow, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ZMod.pow_card, ← smul_sub, hα i, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
  constructor
  · intro hL c ⟨x, hx⟩
    apply hL c
    have hγ : (∑ i, c i • α i - algebraMap K L x) ^ p -
        (∑ i, c i • α i - algebraMap K L x) = 0 := by
      rw [sub_pow_char]
      have h1 : (∑ i, c i • α i) ^ p - (∑ i, c i • α i) =
          algebraMap K L (x ^ p - x) := by rw [hAS c, ← hx]
      rw [map_sub, map_pow] at h1
      linear_combination h1
    obtain ⟨z, hz⟩ := pow_p_sub_eq_zero_iff p L _ hγ
    refine ⟨x + algebraMap (ZMod p) K z, ?_⟩
    rw [map_add, ← IsScalarTower.algebraMap_apply]
    linear_combination -hz
  · intro hK c ⟨x, hx⟩
    apply hK c
    refine ⟨x, ?_⟩
    apply RingHom.injective (algebraMap K L)
    rw [← hAS c, ← hx, map_sub, map_pow]
