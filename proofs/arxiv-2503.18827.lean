import OMAStatements.S_arxiv_2503_18827

namespace OMA.P_arxiv_2503_18827

open OMA.S_arxiv_2503_18827
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p hp K L ι _ _ _ _ _ _ _ _ _ a α hα
  have hp_prime : p.Prime := hp.out
  have has_lin : ∀ c : ι → ZMod p,
      (∑ i, c i • α i) ^ p - (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
    intro c
    have hsum_pow : (∑ i, c i • α i) ^ p = ∑ i, (c i • α i) ^ p := by
      have h := map_sum (frobenius L p) (fun i => c i • α i) Finset.univ
      simpa only [frobenius_def] using h
    rw [hsum_pow, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card,
      ← mul_sub, hα i, map_mul, IsScalarTower.algebraMap_apply (ZMod p) K L]
  have hroot_mem : ∀ z : L, z ^ p - z = 0 → z ∈ Set.range (algebraMap (ZMod p) L) := by
    classical
    intro z hz
    let P : Polynomial L := Polynomial.X ^ p - Polynomial.X
    have hP_deg : P.natDegree = p := by
      have hlt : (Polynomial.X : Polynomial L).natDegree < (Polynomial.X ^ p : Polynomial L).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hp_prime.one_lt
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      exact hp_prime.ne_zero hP_deg.symm
    let S : Finset L := Finset.univ.image (algebraMap (ZMod p) L)
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, ← map_pow, ZMod.pow_card]
    have hroots_le : P.roots.toFinset.card ≤ p := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = p := hP_deg
    have hEq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simpa [P] using hz
    rw [← hEq] at hz_mem
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hz_mem
    exact ⟨m, hm⟩
  constructor
  · intro hL c ⟨x, hx⟩
    apply hL c
    let z : L := (∑ i, c i • α i) - algebraMap K L x
    have hz : z ^ p - z = 0 := by
      have hzp : z ^ p = (∑ i, c i • α i) ^ p - (algebraMap K L x) ^ p := by
        have h := map_sub (frobenius L p) (∑ i, c i • α i) (algebraMap K L x)
        simpa only [frobenius_def, z] using h
      rw [hzp]
      have h1 : (∑ i, c i • α i) ^ p - (algebraMap K L x) ^ p - ((∑ i, c i • α i) - algebraMap K L x) =
          ((∑ i, c i • α i) ^ p - (∑ i, c i • α i)) - ((algebraMap K L x) ^ p - algebraMap K L x) := by
        ring
      dsimp only at hx
      rw [h1, has_lin c, ← map_pow, ← map_sub, hx, sub_self]
    obtain ⟨m, hm⟩ := hroot_mem z hz
    refine ⟨x + algebraMap (ZMod p) K m, ?_⟩
    rw [map_add, ← IsScalarTower.algebraMap_apply (ZMod p) K L m, hm]
    simp [z]
  · intro hK c ⟨x, hx⟩
    apply hK c
    refine ⟨x, ?_⟩
    apply RingHom.injective (algebraMap K L)
    rw [map_sub, map_pow, hx, ← has_lin c]

end OMA.P_arxiv_2503_18827

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main :=
  OMA.P_arxiv_2503_18827.solution
