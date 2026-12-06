import OMAStatements.S_mo_132005
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132005.main) := by
  intro h
  let R := MvPolynomial (Fin 4) ℚ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 4) ℚ
  letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have h0 : 𝒜 0 = LinearMap.range (Algebra.linearMap ℚ R) := by
    ext p
    simp [𝒜, R, Algebra.linearMap_apply, algebraMap_eq]
  have hX_mem : ∀ i : Fin 4, (X i : R) ∈ 𝒜 1 := fun i =>
    (mem_homogeneousSubmodule 1 (X i : R)).mpr (isHomogeneous_X ℚ i)
  have hex1 : ∀ t : Fin 4 →₀ ℕ, (∑ i : Fin 4, t i = 1) → ∃ i : Fin 4, t = Finsupp.single i 1 := by
    intro t hsum
    have hle : ∀ i : Fin 4, t i ≤ 1 := fun i => by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => t k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨i, _, hi_pos⟩ : ∃ i ∈ Finset.univ, 0 < t i := by
      by_contra hnone
      push_neg at hnone
      have : ∑ i : Fin 4, t i = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hnone i (Finset.mem_univ i))
      omega
    have hi1 : t i = 1 := Nat.le_antisymm (hle i) hi_pos
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hij : j = i
    · subst hij; simp [hi1]
    · simp only [Finsupp.single_eq_of_ne hij]
      have hsub : t i + t j ≤ ∑ k : Fin 4, t k := by
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) t (Finset.mem_univ i)
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
        have := Finset.single_le_sum (f := fun k => t k) (fun _ _ => Nat.zero_le _) hjmem
        omega
      omega
  let g : (Fin 4 → ℚ) →ₗ[ℚ] R :=
    { toFun := fun c => ∑ i : Fin 4, c i • (X i : R)
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [smul_smul, Finset.smul_sum] }
  have h1_eq : 𝒜 1 = LinearMap.range g := by
    apply le_antisymm
    · intro p hp
      rw [mem_homogeneousSubmodule] at hp
      rw [p.as_sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      have hw : (Finsupp.weight 1) s = 1 := hp (mem_support_iff.mp hs)
      have hdeg : Finsupp.degree s = 1 :=
        (DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans hw
      have hsum : ∑ i : Fin 4, s i = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ s.support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        exact hdeg
      rcases hex1 s hsum with ⟨i, rfl⟩
      rw [monomial_eq, Finsupp.prod_single_index (by simp), pow_one, ← smul_eq_C_mul]
      refine ⟨Pi.single i (p.coeff (Finsupp.single i 1)), ?_⟩
      simp [g, Pi.single_apply]
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hX_mem i)
  have hfin1 : Module.Finite ℚ (𝒜 1) := by
    rw [h1_eq]
    exact Module.Finite.range g
  let g2 : (Fin 4 × Fin 4 → ℚ) →ₗ[ℚ] R :=
    { toFun := fun c => ∑ p : Fin 4 × Fin 4, c p • ((X p.1 : R) * X p.2)
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [smul_smul, Finset.smul_sum] }
  have h2_eq : 𝒜 2 = LinearMap.range g2 := by
    apply le_antisymm
    · intro p hp
      rw [mem_homogeneousSubmodule] at hp
      rw [p.as_sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      have hw : (Finsupp.weight 1) s = 2 := hp (mem_support_iff.mp hs)
      have hdeg : Finsupp.degree s = 2 :=
        (DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans hw
      have hsum : ∑ i : Fin 4, s i = 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ s.support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        exact hdeg
      obtain ⟨i, _, hi_pos⟩ : ∃ i ∈ Finset.univ, 0 < s i := by
        by_contra hnone
        push_neg at hnone
        have : ∑ i : Fin 4, s i = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hnone i (Finset.mem_univ i))
        omega
      let t : Fin 4 →₀ ℕ := s - Finsupp.single i 1
      have hs_eq : s = Finsupp.single i 1 + t := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [t]; omega
        · simp [t, hki]
      have htsum : ∑ k : Fin 4, t k = 1 := by
        have hadd : ∑ k : Fin 4, s k = ∑ k : Fin 4, (Finsupp.single i 1 k + t k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact DFunLike.congr_fun hs_eq k
        rw [hsum, Finset.sum_add_distrib] at hadd
        have h1 : ∑ k : Fin 4, Finsupp.single i 1 k = 1 := by simp
        omega
      rcases hex1 t htsum with ⟨j, hj⟩
      have hs_ij : s = Finsupp.single i 1 + Finsupp.single j 1 := by
        rw [hs_eq, hj]
      refine ⟨Pi.single (i, j) (p.coeff s), ?_⟩
      have hmon : monomial s (p.coeff s) = p.coeff s • ((X i : R) * X j) := by
        rw [hs_ij, X, X, monomial_mul, one_mul, smul_monomial, smul_eq_mul, mul_one]
      rw [hmon]
      simp [g2, Pi.single_apply]
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun (q : Fin 4 × Fin 4) _ =>
        Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hX_mem q.1) (hX_mem q.2))
  haveI hfin2 : Module.Finite ℚ (𝒜 2) := by
    rw [h2_eq]
    exact Module.Finite.range g2
  have hadj : Algebra.adjoin ℚ (𝒜 1 : Set R) = ⊤ := by
    have hmem : ∀ p : R, p ∈ Algebra.adjoin ℚ (𝒜 1 : Set R) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← algebraMap_eq]
        exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => exact add_mem hp hq
      | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (hX_mem i))
    exact eq_top_iff.mpr fun p _ => hmem p
  have hnzd : ∃ x ∈ 𝒜 1, x ∈ nonZeroDivisors R :=
    ⟨X 0, hX_mem 0, mem_nonZeroDivisors_of_ne_zero (X_ne_zero 0)⟩
  let f : R →ₗ[ℚ] R := LinearMap.mulLeft ℚ (X 0 : R)
  let V : Submodule ℚ R := (𝒜 1).map f
  have hV_le : V ≤ 𝒜 2 := by
    rintro _ ⟨y, hy, rfl⟩
    change (X 0 : R) * y ∈ 𝒜 (1 + 1)
    exact SetLike.mul_mem_graded (hX_mem 0) hy
  have hdim1 : Module.finrank ℚ (𝒜 1) ≤ 4 := by
    rw [h1_eq]
    exact (LinearMap.finrank_range_le g).trans_eq (Module.finrank_fin_fun ℚ)
  have hdimV : Module.finrank ℚ V ≤ 4 :=
    (Submodule.finrank_map_le f (𝒜 1)).trans hdim1
  let pairs : Fin 9 → Fin 4 × Fin 4 :=
    ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)]
  let s : Fin 9 → (Fin 4 →₀ ℕ) := fun k =>
    Finsupp.single (pairs k).1 1 + Finsupp.single (pairs k).2 1
  have hs_eval : ∀ k t, s k t =
      (if (pairs k).1 = t then 1 else 0) + (if (pairs k).2 = t then 1 else 0) := by
    intro k t
    by_cases h1 : (pairs k).1 = t <;> by_cases h2 : (pairs k).2 = t <;>
      simp [s, Finsupp.add_apply, h1, h2, Finsupp.single_eq_of_ne']
  have hs_inj : Function.Injective s := by
    intro j k hjk
    have hval : ∀ t : Fin 4,
        (if (pairs j).1 = t then 1 else 0) + (if (pairs j).2 = t then 1 else 0) =
        (if (pairs k).1 = t then 1 else 0) + (if (pairs k).2 = t then 1 else 0) := fun t => by
      rw [← hs_eval j t, ← hs_eval k t]
      exact congr_fun (congr_arg DFunLike.coe hjk) t
    have hdec : ∀ j k : Fin 9,
        (∀ t : Fin 4,
          (if ((![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)] : Fin 9 → Fin 4 × Fin 4) j).1 = t then 1 else 0) +
          (if ((![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)] : Fin 9 → Fin 4 × Fin 4) j).2 = t then 1 else 0) =
          (if ((![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)] : Fin 9 → Fin 4 × Fin 4) k).1 = t then 1 else 0) +
          (if ((![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)] : Fin 9 → Fin 4 × Fin 4) k).2 = t then 1 else 0)) →
        j = k := by decide
    dsimp [pairs] at hval
    exact hdec j k hval
  let m : Fin 9 → 𝒜 2 := fun k =>
    ⟨X (pairs k).1 * X (pairs k).2,
      SetLike.mul_mem_graded (hX_mem (pairs k).1) (hX_mem (pairs k).2)⟩
  have hm_eq : ∀ k : Fin 9, (m k : R) = monomial (s k) (1 : ℚ) := fun k => by
    dsimp [m, s]
    rw [X, X, monomial_mul, one_mul]
  have hm_li : LinearIndependent ℚ m := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcR : (∑ j : Fin 9, c j • (m j : R)) = 0 := by
      simpa using congr_arg Subtype.val hc
    have hcoeff := congr_arg (MvPolynomial.coeff (s k)) hcR
    simp only [coeff_zero, coeff_sum, coeff_smul, smul_eq_mul, hm_eq, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single k] at hcoeff
    · simpa using hcoeff
    · intro j _ hjk
      have : s j ≠ s k := fun h => hjk (hs_inj h)
      simp [this]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hdim2 : 9 ≤ Module.finrank ℚ (𝒜 2) := by
    calc 9 = Fintype.card (Fin 9) := (Fintype.card_fin 9).symm
      _ ≤ Module.finrank ℚ (𝒜 2) := hm_li.fintype_card_le_finrank
  have hlt : Module.finrank ℚ V + Module.finrank ℚ (𝒜 (2 - 1)) < Module.finrank ℚ (𝒜 2) := by
    change Module.finrank ℚ V + Module.finrank ℚ (𝒜 1) < Module.finrank ℚ (𝒜 2)
    omega
  obtain ⟨x, hx1, hxnzd, hxavoid⟩ := h ℚ R 𝒜 h0 hfin1 hadj hnzd 2 (by omega) V hV_le hlt
  have hmemV : x * (X 0 : R) ∈ V := by
    rw [mul_comm]
    exact ⟨x, hx1, rfl⟩
  have hzero : x * (X 0 : R) = 0 := hxavoid (X 0) (hX_mem 0) hmemV
  have hX0_zero : (X 0 : R) = 0 := (mem_nonZeroDivisors_iff.mp hxnzd).1 (X 0) hzero
  exact X_ne_zero 0 hX0_zero
