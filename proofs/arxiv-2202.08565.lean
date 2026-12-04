import OMAStatements.S_arxiv_2202_08565
import Mathlib

-- Proof of pending statement arxiv-2202.08565 (pull request 145636), verified faithful against
-- Stefano Canino and Enrico Carlini, Complete intersections on Veronese surfaces,
-- homogeneous-piece equality in Lemma 2.3(2).

open OMA.S_arxiv_2202_08565 MvPolynomial

namespace Arxiv220208565Proof

lemma deg_add {σ : Type*} (a b : σ →₀ ℕ) : (a + b).degree = a.degree + b.degree := by
  change (a + b).sum (fun _ n => n) = a.sum (fun _ n => n) + b.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma deg_single {σ : Type*} (i : σ) (k : ℕ) : (Finsupp.single i k).degree = k := by
  change (Finsupp.single i k).sum (fun _ n => n) = k
  exact Finsupp.sum_single_index rfl

lemma weight_one_eq_degree {σ : Type*} (a : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) a = a.degree := by
  change ∑ i ∈ a.support, a i • (1 : ℕ) = ∑ i ∈ a.support, a i
  simp

lemma deg_eq_zero {σ : Type*} {a : σ →₀ ℕ} (h : a.degree = 0) : a = 0 := by
  ext i
  change ∑ j ∈ a.support, a j = 0 at h
  rw [Finset.sum_eq_zero_iff] at h
  by_cases hi : i ∈ a.support
  · exact h i hi
  · exact Finsupp.notMem_support_iff.mp hi

lemma exists_sub_degree_eq {n : ℕ} (α : Fin (n + 1) →₀ ℕ) :
    ∀ d : ℕ, d ≤ α.degree → ∃ β : Fin (n + 1) →₀ ℕ, β ≤ α ∧ β.degree = d
  | 0, _ => ⟨0, zero_le, by simp⟩
  | d + 1, hd => by
    obtain ⟨β, hβα, hβd⟩ := exists_sub_degree_eq α d (Nat.le_of_succ_le hd)
    have hne : β ≠ α := by
      intro h; rw [h] at hβd; omega
    have hex : ∃ i : Fin (n + 1), β i < α i := by
      by_contra hall; push Not at hall
      apply hne
      ext i
      exact le_antisymm (hβα i) (hall i)
    obtain ⟨i, hi⟩ := hex
    refine ⟨β + Finsupp.single i 1, ?_, ?_⟩
    · intro j
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; omega
      · rw [add_zero]; exact hβα j
    · rw [deg_add, hβd, deg_single]

lemma monomial_mem_image {K : Type*} [Field K] (n d : ℕ) :
    ∀ (t : ℕ) (α : Fin (n + 1) →₀ ℕ), α.degree = t * d →
      (monomial α (1 : K)) ∈
        (homogeneousSubmodule (VeroneseVariables n d) K t).map (substitution K n d).toLinearMap
  | 0, α, hα => by
    have hα0 : α = 0 := by
      rw [zero_mul] at hα
      exact deg_eq_zero hα
    subst hα0
    refine ⟨1, ?_, by simp [substitution]⟩
    simp only [SetLike.mem_coe, mem_homogeneousSubmodule]
    exact isHomogeneous_one _ _
  | t + 1, α, hα => by
    have hd_le : d ≤ α.degree := by rw [hα, Nat.add_mul, one_mul]; omega
    obtain ⟨β, hβα, hβd⟩ := exists_sub_degree_eq α d hd_le
    let γ : Fin (n + 1) →₀ ℕ := α - β
    have hγβ : γ + β = α := tsub_add_cancel_of_le hβα
    have hγd : γ.degree = t * d := by
      have hadd : γ.degree + β.degree = α.degree := by rw [← deg_add, hγβ]
      rw [hβd, hα, Nat.add_mul, one_mul] at hadd
      omega
    obtain ⟨p, hp_hom, hp_eq⟩ := monomial_mem_image (K := K) n d t γ hγd
    refine ⟨p * X ⟨β, hβd⟩, ?_, ?_⟩
    · simp only [SetLike.mem_coe, mem_homogeneousSubmodule] at hp_hom ⊢
      have hX_hom : (X (⟨β, hβd⟩ : VeroneseVariables n d) :
          MvPolynomial (VeroneseVariables n d) K).IsHomogeneous 1 := by
        intro m hm
        rw [coeff_X'] at hm
        split_ifs at hm with h
        · subst h; rw [weight_one_eq_degree, deg_single]
        · exact absurd rfl hm
      exact hp_hom.mul hX_hom
    · rw [AlgHom.toLinearMap_apply] at hp_eq ⊢
      rw [map_mul, hp_eq]
      have hX : substitution K n d (X ⟨β, hβd⟩) = monomial β (1 : K) :=
        aeval_X (fun a : VeroneseVariables n d => monomial a.val (1 : K)) ⟨β, hβd⟩
      rw [hX, monomial_mul, mul_one, hγβ]

lemma substitution_isHomogeneous {K : Type*} [Field K] {n d t : ℕ}
    {p : MvPolynomial (VeroneseVariables n d) K}
    (hp : p.IsHomogeneous t) :
    (substitution K n d p).IsHomogeneous (t * d) := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hm_deg : m.degree = t := by
    have h := hp (mem_support_iff.mp hm)
    rwa [weight_one_eq_degree] at h
  have hmon : (substitution K n d) (monomial m (coeff m p)) =
      C (coeff m p) * ∏ a ∈ m.support, (monomial a.val (1 : K)) ^ m a := by
    unfold substitution
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Finsupp.prod]
    simp [smul_eq_C_mul]
  rw [hmon]
  have hprod_hom : (∏ a ∈ m.support, (monomial a.val (1 : K)) ^ m a).IsHomogeneous
      (∑ a ∈ m.support, m a * d) := by
    have hgen : ∀ s : Finset (VeroneseVariables n d),
        (∏ a ∈ s, (monomial a.val (1 : K)) ^ m a).IsHomogeneous (∑ a ∈ s, m a * d) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simpa using isHomogeneous_one (Fin (n + 1)) K
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_hom : ((monomial a.val (1 : K)) ^ m a).IsHomogeneous (m a * d) := by
          have h1 : (monomial a.val (1 : K)).IsHomogeneous d := by
            intro k hk
            rw [coeff_monomial] at hk
            split_ifs at hk with h
            · rw [weight_one_eq_degree]; exact h ▸ a.2
            · exact absurd rfl hk
          simpa [mul_comm] using h1.pow (m a)
        exact ha_hom.mul ih
    exact hgen m.support
  have hsum_eq : ∑ a ∈ m.support, m a * d = t * d := by
    rw [← Finset.sum_mul]
    exact congrArg (· * d) hm_deg
  rw [hsum_eq] at hprod_hom
  exact hprod_hom.C_mul (coeff m p)

end Arxiv220208565Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    simp only [SetLike.mem_coe, mem_homogeneousSubmodule] at hp ⊢
    exact Arxiv220208565Proof.substitution_isHomogeneous hp
  · intro q hq
    rw [mem_homogeneousSubmodule] at hq
    rw [q.as_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hdeg : α.degree = t * d := by
      have h := hq (mem_support_iff.mp hα)
      rwa [Arxiv220208565Proof.weight_one_eq_degree] at h
    have hsm : monomial α (coeff α q) = coeff α q • monomial α (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Arxiv220208565Proof.monomial_mem_image n d t α hdeg)
