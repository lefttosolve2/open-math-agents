import OMAStatements.S_mo_279670
import Mathlib

open MeasureTheory Set Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace MO279670Proof

open OMA.S_mo_279670

lemma profile_strictAntiOn {K : ℕ} (hK : 2 ≤ K) :
    StrictAntiOn (profile K) (Ici 0) := by
  intro x hx y hy hxy
  unfold profile
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hx2 : x ^ 2 < y ^ 2 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
  have hden1 : 0 < (K : ℝ) * (1 + x ^ 2) := by positivity
  have hden2 : 0 < (K : ℝ) * (1 + y ^ 2) := by positivity
  have hden_lt : (K : ℝ) * (1 + x ^ 2) < (K : ℝ) * (1 + y ^ 2) := by nlinarith
  have hdiv : 1 / ((K : ℝ) * (1 + y ^ 2)) < 1 / ((K : ℝ) * (1 + x ^ 2)) :=
    one_div_lt_one_div_of_lt hden1 hden_lt
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

lemma exists_gram_embedding {N M K : ℕ} (hK : 2 ≤ K) (hKM : K ≤ M) (p : Fin K → Space N) :
    ∃ q : Fin K → Space M,
      ∀ i j : Fin K, i ≠ j → dist (q i) (q j) = profile K (dist (p i) (p j)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let A : Matrix (Fin K) (Fin K) ℝ := fun i j =>
    if i = j then (1 / 2 : ℝ)
    else -(1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2)))
  have hAherm : A.IsHermitian := by
    ext i j
    change A j i = A i j
    dsimp only [A]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      rw [if_neg hji, if_neg hij, dist_comm]
  have hApsd : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAherm fun x => ?_
    simp only [star_trivial, dotProduct, mulVec]
    have hdiag : ∀ i : Fin K,
        x i * (∑ j : Fin K, A i j * x j) =
          (1 / 2 : ℝ) * (x i) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, A i j * (x i * x j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
      congr 1
      · simp only [A, ↓reduceIte]; ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hdiag]
    rw [Finset.sum_add_distrib]
    have hoff : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
        -((x i ^ 2 + x j ^ 2) / (4 * (K : ℝ))) ≤ A i j * (x i * x j) := by
      intro i j hj
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      have hAij : A i j = -(1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2))) := by
        simp [A, hij]
      have hc_nonneg : 0 ≤ 1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2)) := by positivity
      have hc_le : 1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2)) ≤ 1 / (2 * (K : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hd : 0 ≤ dist (p i) (p j) ^ 2 := sq_nonneg _
        nlinarith
      have hxy : x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2 := by nlinarith [sq_nonneg (x i - x j)]
      have hsum_nn : 0 ≤ (x i ^ 2 + x j ^ 2) / 2 := by positivity
      rw [hAij]
      have h1 : (1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2))) * (x i * x j) ≤
          (1 / (2 * (K : ℝ))) * ((x i ^ 2 + x j ^ 2) / 2) := by
        calc (1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2))) * (x i * x j)
            ≤ (1 / (2 * (K : ℝ) * (1 + dist (p i) (p j) ^ 2))) * ((x i ^ 2 + x j ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hxy hc_nonneg
          _ ≤ (1 / (2 * (K : ℝ))) * ((x i ^ 2 + x j ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right hc_le hsum_nn
      have h2 : (1 / (2 * (K : ℝ))) * ((x i ^ 2 + x j ^ 2) / 2) =
          (x i ^ 2 + x j ^ 2) / (4 * (K : ℝ)) := by ring
      linarith
    have hsum_off :
        (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, -((x i ^ 2 + x j ^ 2) / (4 * (K : ℝ)))) ≤
          ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, A i j * (x i * x j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hoff i j hj
    have hbound :
        (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ((x i ^ 2 + x j ^ 2) / (4 * (K : ℝ)))) =
          ((K - 1 : ℕ) : ℝ) / (2 * (K : ℝ)) * ∑ i : Fin K, x i ^ 2 := by
      have hsplit : ∀ i : Fin K,
          (∑ j ∈ Finset.univ.erase i, ((x i ^ 2 + x j ^ 2) / (4 * (K : ℝ)))) =
            ((K - 1 : ℕ) : ℝ) / (4 * (K : ℝ)) * x i ^ 2 +
              (∑ j ∈ Finset.univ.erase i, x j ^ 2) / (4 * (K : ℝ)) := by
        intro i
        have hcard : (Finset.univ.erase i).card = K - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
          ← Finset.sum_div]
        ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      have hdouble : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, x j ^ 2) =
          ((K - 1 : ℕ) : ℝ) * ∑ j : Fin K, x j ^ 2 := by
        have h1 : ∀ i : Fin K, (∑ j ∈ Finset.univ.erase i, x j ^ 2) =
            (∑ j : Fin K, x j ^ 2) - x i ^ 2 := fun i => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          ring
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hKcast]
        ring
      rw [hdouble]
      ring
    have hKle : ((K - 1 : ℕ) : ℝ) / (2 * (K : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      rw [hKcast]
      linarith
    have hsum_sq_nn : 0 ≤ ∑ i : Fin K, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ i : Fin K, (1 / 2 : ℝ) * x i ^ 2 = (1 / 2 : ℝ) * ∑ i : Fin K, x i ^ 2 := by
      rw [← Finset.mul_sum]
    have h2 : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, -((x i ^ 2 + x j ^ 2) / (4 * (K : ℝ))) =
        -(∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ((x i ^ 2 + x j ^ 2) / (4 * (K : ℝ)))) := by
      simp [Finset.sum_neg_distrib]
    rw [h1]
    rw [h2, hbound] at hsum_off
    have h3 : ((K - 1 : ℕ) : ℝ) / (2 * (K : ℝ)) * ∑ i : Fin K, x i ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin K, x i ^ 2 :=
      mul_le_mul_of_nonneg_right hKle hsum_sq_nn
    linarith
  let U : Matrix (Fin K) (Fin K) ℝ := (hAherm.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  let D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k => Real.sqrt (hAherm.eigenvalues k))
  let B : Matrix (Fin K) (Fin K) ℝ := D * Uᵀ
  have hBtB : Bᵀ * B = A := by
    have hD2 : D * D = Matrix.diagonal (RCLike.ofReal ∘ hAherm.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext k
      simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
      exact Real.mul_self_sqrt (hApsd.eigenvalues_nonneg k)
    have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hAherm.eigenvalues) * Uᵀ := by
      have h1 := hAherm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h1
      have hstar : (star (hAherm.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)) = Uᵀ :=
        Matrix.conjTranspose_eq_transpose_of_trivial U
      simpa only [U, hstar] using h1
    have hDT : Dᵀ = D := Matrix.diagonal_transpose _
    calc Bᵀ * B = (U * Dᵀ) * (D * Uᵀ) := by simp [B, Matrix.transpose_mul]
      _ = U * (D * D) * Uᵀ := by rw [hDT]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hAherm.eigenvalues) * Uᵀ := by rw [hD2]
      _ = A := hspec.symm
  let q : Fin K → Space M := fun i =>
    WithLp.toLp 2 (fun m : Fin M => if h : m.val < K then B ⟨m.val, h⟩ i else 0)
  refine ⟨q, fun i j hij => ?_⟩
  have hinner : ∀ a b : Fin K, ⟪q a, q b⟫_ℝ = A a b := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, q]
    have hsum : (∑ m : Fin M, (if h : m.val < K then B ⟨m.val, h⟩ b else 0) *
        (if h : m.val < K then B ⟨m.val, h⟩ a else 0)) =
        ∑ k : Fin K, B k a * B k b := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hKM)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun x _ y _ h => Fin.castLE_injective hKM h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.coe_castLE, k.isLt, ↓reduceDIte, Fin.eta]
        ring
      · intro m _ hm
        have hnot : ¬ m.val < K := by
          intro hlt
          apply hm
          refine Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
    rw [hsum]
    have hmul : (Bᵀ * B) a b = ∑ k : Fin K, B k a * B k b := by
      simp [Matrix.mul_apply]
    rw [← hmul, hBtB]
  have hdist_sq : dist (q i) (q j) ^ 2 = profile K (dist (p i) (p j)) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner i i, hinner i j, hinner j j]
    dsimp only [A, profile]
    rw [if_pos rfl, if_pos rfl, if_neg hij]
    have hpos_arg : 0 ≤ 1 + 1 / ((K : ℝ) * (1 + dist (p i) (p j) ^ 2)) := by positivity
    rw [Real.sq_sqrt hpos_arg]
    have hden : (K : ℝ) * (1 + dist (p i) (p j) ^ 2) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hlhs : 0 ≤ dist (q i) (q j) := dist_nonneg
  have hrhs : 0 ≤ profile K (dist (p i) (p j)) := Real.sqrt_nonneg _
  nlinarith

lemma exists_linearMap_of_linearIndependent {N M : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Space N) (hv : LinearIndependent ℝ v) (w : ι → Space M) :
    ∃ T : Space N →ₗ[ℝ] Space M, ∀ i, T (v i) = w i := by
  let S : Submodule ℝ (Space N) := Submodule.span ℝ (Set.range v)
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  let proj : Space N →ₗ[ℝ] S := S.linearProjOfIsCompl S' hcompl
  let b : Module.Basis ι ℝ S := Module.Basis.span hv
  let f : S →ₗ[ℝ] Space M := b.constr ℝ w
  refine ⟨f.comp proj, fun i => ?_⟩
  have hmem : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hproj : proj (v i) = ⟨v i, hmem⟩ := Submodule.projectionOnto_apply_left hcompl ⟨v i, hmem⟩
  have hbi : b i = ⟨v i, hmem⟩ := Module.Basis.span_apply hv i
  simp only [LinearMap.comp_apply, hproj, ← hbi, f, Module.Basis.constr_basis]

lemma realizes_of_affineIndependent {N M K : ℕ} (hK : 2 ≤ K) (hKM : K ≤ M)
    (p : Fin K → Space N) (hp : AffineIndependent ℝ p) :
    realizes M p (profile K) := by
  obtain ⟨q, hq⟩ := exists_gram_embedding hK hKM p
  by_cases hli : LinearIndependent ℝ p
  · obtain ⟨T, hT⟩ := exists_linearMap_of_linearIndependent p hli q
    exact ⟨T, fun i j hij => by rw [hT i, hT j]; exact hq i j hij⟩
  · rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    rcases hli with ⟨c, hcsum, i₁, hi₁⟩
    have hcsum_ne : ∑ i : Fin K, c i ≠ 0 := by
      intro hzero
      have hall := (affineIndependent_iff.mp hp) Finset.univ c hzero hcsum
      exact hi₁ (hall i₁ (Finset.mem_univ i₁))
    let S : ℝ := ∑ i : Fin K, c i
    let w : Fin K → ℝ := fun i => c i / S
    have hw_sum : ∑ i : Fin K, w i = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hcsum_ne
    have hw_comb : ∑ i : Fin K, w i • p i = 0 := by
      have h1 : (∑ i : Fin K, w i • p i) = S⁻¹ • ∑ i : Fin K, c i • p i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w, div_eq_inv_mul, mul_smul]
      rw [h1, hcsum, smul_zero]
    have hex_nz : ∃ i₀ : Fin K, w i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin K, w i = 0 := Finset.sum_eq_zero fun i _ => hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_nz
    let a : Space M := ∑ i : Fin K, w i • q i
    let q' : Fin K → Space M := fun i => q i - a
    have hq'_comb : ∑ i : Fin K, w i • q' i = 0 := by
      simp only [q', smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, a,
        sub_self]
    have hli_sub : LinearIndependent ℝ (fun i : {i : Fin K // i ≠ i₀} => p i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      let d' : Fin K → ℝ := fun i => if h : i = i₀ then 0 else d ⟨i, h⟩
      have hd'_comb : ∑ i : Fin K, d' i • p i = 0 := by
        have h1 : (∑ i : Fin K, d' i • p i) = ∑ i ∈ Finset.univ.erase i₀, d' i • p i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp [d']
        rw [h1]
        have h2 : (∑ i ∈ Finset.univ.erase i₀, d' i • p i) =
            ∑ i : {i : Fin K // i ≠ i₀}, d i • p i.1 := by
          refine Finset.sum_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, by ext; rfl⟩)
            (fun i hi => by simp [d', Finset.ne_of_mem_erase hi])
        rw [h2, hd]
      have hd'_sum : ∑ i : Fin K, d' i = 0 := by
        by_contra hS'
        let T' : ℝ := ∑ i : Fin K, d' i
        let u : Fin K → ℝ := fun i => d' i / T' - w i
        have hu_sum : ∑ i : Fin K, u i = 0 := by
          simp only [u, Finset.sum_sub_distrib, ← Finset.sum_div, hw_sum]
          have hTT : (∑ i : Fin K, d' i) / T' = 1 := div_self hS'
          linarith
        have hu_comb : ∑ i : Fin K, u i • p i = 0 := by
          simp only [u, sub_smul, Finset.sum_sub_distrib]
          have h1 : (∑ i : Fin K, (d' i / T') • p i) = T'⁻¹ • ∑ i : Fin K, d' i • p i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by simp [div_eq_inv_mul, mul_smul]
          rw [h1, hd'_comb, smul_zero, hw_comb, sub_self]
        have hall := (affineIndependent_iff.mp hp) Finset.univ u hu_sum hu_comb
        have hi0_eq := hall i₀ (Finset.mem_univ i₀)
        simp only [u, d', ↓reduceDIte, zero_div, zero_sub, neg_eq_zero] at hi0_eq
        exact hi₀ hi0_eq
      have hall := (affineIndependent_iff.mp hp) Finset.univ d' hd'_sum hd'_comb
      intro j
      have hj := hall j.1 (Finset.mem_univ j.1)
      simpa [d', j.2] using hj
    obtain ⟨T, hT⟩ := exists_linearMap_of_linearIndependent
      (fun i : {i : Fin K // i ≠ i₀} => p i.1) hli_sub
      (fun i : {i : Fin K // i ≠ i₀} => q' i.1)
    have hT_all : ∀ i : Fin K, T (p i) = q' i := by
      intro i
      by_cases hi : i = i₀
      · rw [hi]
        have hTp : ∑ j : Fin K, w j • T (p j) = 0 := by
          calc ∑ j : Fin K, w j • T (p j)
              = ∑ j : Fin K, T (w j • p j) :=
                Finset.sum_congr rfl fun j _ => (map_smul T (w j) (p j)).symm
            _ = T (∑ j : Fin K, w j • p j) := (map_sum T _ _).symm
            _ = 0 := by rw [hw_comb, map_zero]
        have hrest : ∀ j ∈ Finset.univ.erase i₀, w j • T (p j) = w j • q' j := fun j hj => by
          rw [hT ⟨j, Finset.ne_of_mem_erase hj⟩]
        have hsum_eq : w i₀ • T (p i₀) + ∑ j ∈ Finset.univ.erase i₀, w j • q' j = 0 := by
          rw [← Finset.sum_congr rfl hrest,
            Finset.add_sum_erase Finset.univ (fun j => w j • T (p j)) (Finset.mem_univ i₀)]
          exact hTp
        have hsum_eq' : w i₀ • q' i₀ + ∑ j ∈ Finset.univ.erase i₀, w j • q' j = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => w j • q' j) (Finset.mem_univ i₀)]
          exact hq'_comb
        have hsmul_eq : w i₀ • T (p i₀) = w i₀ • q' i₀ := by
          have hsub : w i₀ • T (p i₀) - w i₀ • q' i₀ = 0 := by
            calc w i₀ • T (p i₀) - w i₀ • q' i₀
                = (w i₀ • T (p i₀) + ∑ j ∈ Finset.univ.erase i₀, w j • q' j) -
                  (w i₀ • q' i₀ + ∑ j ∈ Finset.univ.erase i₀, w j • q' j) := by abel
              _ = 0 - 0 := by rw [hsum_eq, hsum_eq']
              _ = 0 := sub_self 0
          exact sub_eq_zero.mp hsub
        exact smul_right_injective (Space M) hi₀ hsmul_eq
      · exact hT ⟨i, hi⟩
    refine ⟨T, fun i j hij => ?_⟩
    rw [hT_all i, hT_all j]
    simp only [q', dist_sub_right]
    exact hq i j hij

lemma det_ne_zero_iff_ker_eq_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    G.det ≠ 0 ↔ ∀ c : Fin n → ℝ, G *ᵥ c = 0 → c = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj c hc
    exact hinj (hc.trans (Matrix.mulVec_zero G).symm)
  · intro h c₁ c₂ heq
    have hsub : G *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    exact sub_eq_zero.mp (h (c₁ - c₂) hsub)

lemma affineIndependent_iff_gram_det_ne_zero {N K : ℕ} (hK : 2 ≤ K) (p : Fin K → Space N) :
    AffineIndependent ℝ p ↔
      Matrix.det (fun i j : Fin (K - 1) =>
        ⟪p ⟨i.val + 1, by omega⟩ - p ⟨0, by omega⟩,
         p ⟨j.val + 1, by omega⟩ - p ⟨0, by omega⟩⟫_ℝ) ≠ 0 := by
  let i0 : Fin K := ⟨0, by omega⟩
  let v : Fin (K - 1) → Space N := fun i => p ⟨i.val + 1, by omega⟩ - p i0
  let G : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ := fun i j => ⟪v i, v j⟫_ℝ
  have hiff1 : AffineIndependent ℝ p ↔ LinearIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p i0]
    let e : Fin (K - 1) ≃ {i : Fin K // i ≠ i0} :=
      { toFun := fun i => ⟨⟨i.val + 1, by omega⟩, by
          intro h; have := congr_arg Fin.val h; simp [i0] at this⟩
        invFun := fun j => ⟨j.1.val - 1, by
          have hj : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h)
          omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun j => by
          apply Subtype.ext; apply Fin.ext
          have hj : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h)
          simp; omega }
    have hcomp : v = (fun j : {i : Fin K // i ≠ i0} => p j.1 -ᵥ p i0) ∘ e := by
      ext i; rfl
    rw [hcomp]
    exact (linearIndependent_equiv e).symm
  rw [hiff1]
  change LinearIndependent ℝ v ↔ G.det ≠ 0
  have hker : ∀ c : Fin (K - 1) → ℝ, G *ᵥ c = 0 ↔ ∑ i : Fin (K - 1), c i • v i = 0 := by
    intro c
    constructor
    · intro hc
      have hsq : ‖∑ i : Fin (K - 1), c i • v i‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have h1 : ∀ i : Fin (K - 1),
            ⟪c i • v i, ∑ j : Fin (K - 1), c j • v j⟫_ℝ = c i * (G *ᵥ c) i := by
          intro i
          rw [inner_smul_left, inner_sum]
          simp only [conj_trivial, mulVec, dotProduct, G]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_right]
          ring
        simp_rw [h1, hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hc
      ext i
      simp only [mulVec, dotProduct, G, Pi.zero_apply]
      have h1 : (∑ j : Fin (K - 1), ⟪v i, v j⟫_ℝ * c j) =
          ⟪v i, ∑ j : Fin (K - 1), c j • v j⟫_ℝ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; ring
      rw [h1, hc, inner_zero_right]
  rw [Fintype.linearIndependent_iff, det_ne_zero_iff_ker_eq_zero]
  constructor
  · intro h c hc
    ext i
    exact h c ((hker c).mp hc) i
  · intro h c hc i
    exact congr_fun (h c ((hker c).mpr hc)) i

lemma isOpen_affineIndependent {N K : ℕ} (hK : 2 ≤ K) :
    IsOpen {p : Fin K → Space N | AffineIndependent ℝ p} := by
  have heq : {p : Fin K → Space N | AffineIndependent ℝ p} =
      (fun p : Fin K → Space N =>
        Matrix.det (fun i j : Fin (K - 1) =>
          ⟪p ⟨i.val + 1, by omega⟩ - p ⟨0, by omega⟩,
           p ⟨j.val + 1, by omega⟩ - p ⟨0, by omega⟩⟫_ℝ)) ⁻¹' ({0}ᶜ) := by
    ext p
    simp [affineIndependent_iff_gram_det_ne_zero hK]
  rw [heq]
  refine isOpen_compl_singleton.preimage ?_
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((continuous_apply (⟨i.val + 1, by omega⟩ : Fin K)).sub
      (continuous_apply (⟨0, by omega⟩ : Fin K))).inner
    ((continuous_apply (⟨j.val + 1, by omega⟩ : Fin K)).sub
      (continuous_apply (⟨0, by omega⟩ : Fin K)))

lemma affineIndependent_fin_cons {N K : ℕ} (x : Fin N → ℝ) (q : Fin K → Fin N → ℝ)
    (hq : AffineIndependent ℝ q) (hx : x ∉ affineSpan ℝ (Set.range q)) :
    AffineIndependent ℝ (Fin.cons x q) := by
  rw [affineIndependent_iff]
  intro s w hw hcomb
  have hcons0 : Fin.cons (α := fun _ => Fin N → ℝ) x q 0 = x := rfl
  have hconss : ∀ i : Fin K, Fin.cons (α := fun _ => Fin N → ℝ) x q i.succ = q i :=
    fun _ => rfl
  by_cases h0 : (0 : Fin (K + 1)) ∈ s
  · have hw0 : w 0 = 0 := by
      by_contra hne
      let s' : Finset (Fin K) := (s.erase 0).preimage Fin.succ (fun a _ b _ h => Fin.succ_injective _ h)
      let w' : Fin K → ℝ := fun i => -(w i.succ / w 0)
      have hsum_s' : ∑ i ∈ s', w i.succ = -w 0 := by
        have h1 : ∑ i ∈ s', w i.succ = ∑ j ∈ s.erase 0, w j := by
          refine Finset.sum_bij (fun i _ => i.succ)
            (fun i hi => Finset.mem_preimage.mp hi)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun j hj => ?_)
            (fun _ _ => rfl)
          have hjne : j ≠ 0 := Finset.ne_of_mem_erase hj
          refine ⟨j.pred hjne, ?_, Fin.succ_pred j hjne⟩
          exact Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj)
        rw [h1]
        have h2 := Finset.add_sum_erase s w h0
        linarith
      have hw'_sum : ∑ i ∈ s', w' i = 1 := by
        simp only [w', Finset.sum_neg_distrib, ← Finset.sum_div, hsum_s']
        field_simp [hne]
      have hsum_vec : ∑ i ∈ s', w i.succ • q i = -(w 0 • x) := by
        have h1 : ∑ i ∈ s', w i.succ • q i = ∑ j ∈ s.erase 0, w j • Fin.cons x q j := by
          refine Finset.sum_bij (fun i _ => i.succ)
            (fun i hi => Finset.mem_preimage.mp hi)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun j hj => ?_)
            (fun i _ => by rw [hconss])
          have hjne : j ≠ 0 := Finset.ne_of_mem_erase hj
          refine ⟨j.pred hjne, ?_, Fin.succ_pred j hjne⟩
          exact Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj)
        rw [h1]
        have h2 := Finset.add_sum_erase s (fun j => w j • Fin.cons (α := fun _ => Fin N → ℝ) x q j) h0
        rw [hcons0] at h2
        have h3 : w 0 • x + ∑ j ∈ s.erase 0, w j • Fin.cons (α := fun _ => Fin N → ℝ) x q j = 0 := h2.trans hcomb
        exact eq_neg_of_add_eq_zero_right h3
      have hx_eq : x = s'.affineCombination ℝ q w' := by
        rw [Finset.affineCombination_eq_linear_combination s' q w' hw'_sum]
        have h1 : ∑ i ∈ s', w' i • q i = -(w 0)⁻¹ • ∑ i ∈ s', w i.succ • q i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hwi : w' i = -(w 0)⁻¹ * w i.succ := by
            dsimp only [w']; ring
          rw [hwi, mul_smul]
        rw [h1, hsum_vec, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have hx_mem : x ∈ affineSpan ℝ (Set.range q) := by
        rw [hx_eq]
        exact affineCombination_mem_affineSpan hw'_sum q
      exact hx hx_mem
    let s' : Finset (Fin K) := (s.erase 0).preimage Fin.succ (fun a _ b _ h => Fin.succ_injective _ h)
    have hsum_s' : ∑ i ∈ s', w i.succ = 0 := by
      have h1 : ∑ i ∈ s', w i.succ = ∑ j ∈ s.erase 0, w j := by
        refine Finset.sum_bij (fun i _ => i.succ)
          (fun i hi => Finset.mem_preimage.mp hi)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun j hj => ?_)
          (fun _ _ => rfl)
        have hjne : j ≠ 0 := Finset.ne_of_mem_erase hj
        refine ⟨j.pred hjne, Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj),
          Fin.succ_pred j hjne⟩
      rw [h1]
      have h2 := Finset.add_sum_erase s w h0
      linarith
    have hcomb_s' : ∑ i ∈ s', w i.succ • q i = 0 := by
      have h1 : ∑ i ∈ s', w i.succ • q i = ∑ j ∈ s.erase 0, w j • Fin.cons x q j := by
        refine Finset.sum_bij (fun i _ => i.succ)
          (fun i hi => Finset.mem_preimage.mp hi)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun j hj => ?_)
          (fun i _ => by rw [hconss])
        have hjne : j ≠ 0 := Finset.ne_of_mem_erase hj
        refine ⟨j.pred hjne, Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj),
          Fin.succ_pred j hjne⟩
      rw [h1]
      have h2 := Finset.add_sum_erase s (fun j => w j • Fin.cons (α := fun _ => Fin N → ℝ) x q j) h0
      rw [hw0, zero_smul, zero_add] at h2
      exact h2.trans hcomb
    have hall := (affineIndependent_iff.mp hq) s' (fun i => w i.succ) hsum_s' hcomb_s'
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact hw0
    · have hjmem : j.pred hj0 ∈ s' :=
        Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, by simpa [Fin.succ_pred] using hj⟩)
      simpa [Fin.succ_pred] using hall (j.pred hj0) hjmem
  · let s' : Finset (Fin K) := s.preimage Fin.succ (fun a _ b _ h => Fin.succ_injective _ h)
    have hsum_s' : ∑ i ∈ s', w i.succ = 0 := by
      have h1 : ∑ i ∈ s', w i.succ = ∑ j ∈ s, w j := by
        refine Finset.sum_bij (fun i _ => i.succ)
          (fun i hi => Finset.mem_preimage.mp hi)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun j hj => ?_)
          (fun _ _ => rfl)
        have hjne : j ≠ 0 := fun h => h0 (h ▸ hj)
        refine ⟨j.pred hjne, Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj),
          Fin.succ_pred j hjne⟩
      rw [h1, hw]
    have hcomb_s' : ∑ i ∈ s', w i.succ • q i = 0 := by
      have h1 : ∑ i ∈ s', w i.succ • q i = ∑ j ∈ s, w j • Fin.cons x q j := by
        refine Finset.sum_bij (fun i _ => i.succ)
          (fun i hi => Finset.mem_preimage.mp hi)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun j hj => ?_)
          (fun i _ => by rw [hconss])
        have hjne : j ≠ 0 := fun h => h0 (h ▸ hj)
        refine ⟨j.pred hjne, Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj),
          Fin.succ_pred j hjne⟩
      rw [h1, hcomb]
    have hall := (affineIndependent_iff.mp hq) s' (fun i => w i.succ) hsum_s' hcomb_s'
    intro j hj
    have hjne : j ≠ 0 := fun h => h0 (h ▸ hj)
    have hjmem : j.pred hjne ∈ s' :=
      Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hj)
    simpa [Fin.succ_pred] using hall (j.pred hjne) hjmem

lemma affineSpan_range_ne_top {N K : ℕ} (hN : 0 < N) (hKN : K ≤ N) (q : Fin K → Fin N → ℝ) :
    affineSpan ℝ (Set.range q) ≠ ⊤ := by
  by_cases hK0 : K = 0
  · subst hK0
    intro h
    have hbot : affineSpan ℝ (Set.range q) = ⊥ := by
      apply le_antisymm _ bot_le
      rw [affineSpan_le, Set.range_eq_empty]
      exact Set.empty_subset _
    rw [hbot] at h
    have h0 : (0 : Fin N → ℝ) ∈ (⊥ : AffineSubspace ℝ (Fin N → ℝ)) := by rw [h]; trivial
    exact h0
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
    let i0 : Fin K := ⟨0, hKpos⟩
    intro htop
    have hdir : (affineSpan ℝ (Set.range q)).direction = ⊤ := by
      rw [htop, AffineSubspace.direction_top]
    let f : Fin (K - 1) → Fin N → ℝ := fun i => q ⟨i.val + 1, by omega⟩ - q i0
    have hdir_le : (affineSpan ℝ (Set.range q)).direction ≤
        LinearMap.range (Fintype.linearCombination ℝ f) := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have hmem : ∀ c : Fin K, q c - q i0 ∈ LinearMap.range (Fintype.linearCombination ℝ f) := by
        intro c
        by_cases hc : c.val = 0
        · have hce : c = i0 := Fin.ext hc
          rw [hce, sub_self]
          exact Submodule.zero_mem _
        · let j : Fin (K - 1) := ⟨c.val - 1, by omega⟩
          refine ⟨Pi.single j (1 : ℝ), ?_⟩
          have hce : (⟨j.val + 1, by omega⟩ : Fin K) = c := Fin.ext (by simp [j]; omega)
          simp [Fintype.linearCombination_apply, f, hce]
      have hdiff : q a -ᵥ q b = (q a - q i0) - (q b - q i0) := by
        simp only [vsub_eq_sub]; abel
      dsimp only
      rw [hdiff]
      exact Submodule.sub_mem _ (hmem a) (hmem b)
    have hrank_le : Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction ≤ K - 1 := by
      calc Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction
          ≤ Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ f)) :=
            Submodule.finrank_mono hdir_le
        _ ≤ Module.finrank ℝ (Fin (K - 1) → ℝ) := LinearMap.finrank_range_le _
        _ = K - 1 := Module.finrank_fin_fun ℝ
    have hrank_top : Module.finrank ℝ (affineSpan ℝ (Set.range q)).direction = N := by
      rw [hdir, finrank_top, Module.finrank_fin_fun ℝ]
    omega

lemma affineIndependent_toLp_iff {N K : ℕ} (p : Fin K → Fin N → ℝ) :
    AffineIndependent ℝ (fun i => (WithLp.toLp 2 (p i) : Space N)) ↔ AffineIndependent ℝ p := by
  let e : (Fin N → ℝ) ≃ₗ[ℝ] Space N := (EuclideanSpace.equiv (Fin N) ℝ).symm
  have hcomp : (fun i => (WithLp.toLp 2 (p i) : Space N)) = e.toAffineEquiv ∘ p := rfl
  rw [hcomp]
  exact e.toAffineEquiv.affineIndependent_iff

lemma ae_affineIndependent {N : ℕ} (hN : 0 < N) :
    ∀ K : ℕ, K ≤ N + 1 → ∀ᵐ p : Fin K → Fin N → ℝ, AffineIndependent ℝ p := by
  intro K
  induction K with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun p => affineIndependent_of_subsingleton ℝ p
  | succ K ih =>
    intro hK
    by_cases hK0 : K = 0
    · subst hK0
      haveI : Subsingleton (Fin (0 + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
      exact Filter.Eventually.of_forall fun p => affineIndependent_of_subsingleton ℝ p
    · have hKge : 2 ≤ K + 1 := by omega
      have hopen_space : IsOpen {p : Fin (K + 1) → Space N | AffineIndependent ℝ p} :=
        isOpen_affineIndependent hKge
      let eLp : (Fin (K + 1) → Fin N → ℝ) ≃ₜ (Fin (K + 1) → Space N) :=
        Homeomorph.piCongrRight fun _ => (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.symm
      have heLp_eq : ∀ p : Fin (K + 1) → Fin N → ℝ,
          eLp p = fun i => (WithLp.toLp 2 (p i) : Space N) := fun _ => rfl
      have hopen : IsOpen {p : Fin (K + 1) → Fin N → ℝ | AffineIndependent ℝ p} := by
        have hpre : {p : Fin (K + 1) → Fin N → ℝ | AffineIndependent ℝ p} =
            eLp ⁻¹' {p : Fin (K + 1) → Space N | AffineIndependent ℝ p} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_setOf_eq, heLp_eq, affineIndependent_toLp_iff]
        rw [hpre]
        exact hopen_space.preimage eLp.continuous
      let e1 : (Fin (K + 1) → Fin N → ℝ) ≃ᵐ (Fin N → ℝ) × (Fin K → Fin N → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin N → ℝ) 0
      let e : (Fin (K + 1) → Fin N → ℝ) ≃ᵐ (Fin K → Fin N → ℝ) × (Fin N → ℝ) :=
        e1.trans MeasurableEquiv.prodComm
      have hmp1 : MeasurePreserving e1 volume (volume.prod volume) := by
        simpa only [Measure.volume_eq_prod] using
          volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) => Fin N → ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp hmp1
      have hmeas : MeasurableSet (e.symm ⁻¹' {p : Fin (K + 1) → Fin N → ℝ | AffineIndependent ℝ p}) :=
        hopen.measurableSet.preimage e.symm.measurable
      have hae_prod : ∀ᵐ z : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ∂(volume.prod volume),
          e.symm z ∈ {p : Fin (K + 1) → Fin N → ℝ | AffineIndependent ℝ p} := by
        rw [Measure.ae_prod_iff_ae_ae hmeas]
        filter_upwards [ih (by omega)] with q hq
        have hne_top : affineSpan ℝ (Set.range q) ≠ ⊤ := affineSpan_range_ne_top hN (by omega) q
        have hzero : volume (affineSpan ℝ (Set.range q) : Set (Fin N → ℝ)) = 0 :=
          Measure.addHaar_affineSubspace volume (affineSpan ℝ (Set.range q)) hne_top
        have hae_x : ∀ᵐ x : Fin N → ℝ, x ∉ affineSpan ℝ (Set.range q) := by
          rw [ae_iff]
          convert hzero using 2
          ext x
          simp
        filter_upwards [hae_x] with x hx
        show AffineIndependent ℝ (e.symm (q, x))
        have he_symm : e.symm (q, x) = Fin.cons x q := by
          ext i
          cases i using Fin.cases with
          | zero => simp [e, e1, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
          | succ j => simp [e, e1, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
        rw [he_symm]
        exact affineIndependent_fin_cons x q hq hx
      have hpull := hmp.quasiMeasurePreserving.ae hae_prod
      filter_upwards [hpull] with p hp
      simpa using hp

lemma dense_affineIndependent {N K : ℕ} (hN : 0 < N) (hK : K ≤ N + 1) :
    Dense {p : Fin K → Space N | AffineIndependent ℝ p} := by
  let eLp : (Fin K → Fin N → ℝ) ≃ₜ (Fin K → Space N) :=
    Homeomorph.piCongrRight fun _ => (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.symm
  rw [dense_iff_inter_open]
  intro U hU hUne
  let V : Set (Fin K → Fin N → ℝ) := eLp ⁻¹' U
  have hVopen : IsOpen V := hU.preimage eLp.continuous
  have hVne : V.Nonempty := by
    rcases hUne with ⟨q, hq⟩
    exact ⟨eLp.symm q, by simpa [V] using hq⟩
  have hVinter : (V ∩ {p : Fin K → Fin N → ℝ | AffineIndependent ℝ p}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : V ⊆ {p : Fin K → Fin N → ℝ | ¬ AffineIndependent ℝ p} := by
      intro p hp haff
      have : p ∈ V ∩ {p | AffineIndependent ℝ p} := ⟨hp, haff⟩
      rw [hemp] at this
      exact this
    have hzero : volume {p : Fin K → Fin N → ℝ | ¬ AffineIndependent ℝ p} = 0 := by
      rw [← ae_iff]
      exact ae_affineIndependent hN K hK
    have hV0 : volume V = 0 := measure_mono_null hsub hzero
    exact hVopen.measure_ne_zero volume hVne hV0
  rcases hVinter with ⟨p, hpV, hpaff⟩
  exact ⟨eLp p, hpV, (affineIndependent_toLp_iff p).mpr hpaff⟩

lemma exists_obstruction {N M K : ℕ} (hN : 0 < N) (hNK : N + 2 ≤ K) (R : ℝ) (hR : 0 < R) :
    ∃ U : Set (Fin K → Space N),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, Function.Injective p ∧
        (∀ i, ‖p i‖ < R) ∧ ∀ f : ℝ → ℝ, StrictAntiOn f (Ici 0) → ¬ realizes M p f := by
  let r : ℝ := R / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < R := by dsimp [r]; linarith
  have h2r_lt : 2 * r < R := by dsimp [r]; linarith
  let idx0 : Fin K := ⟨0, by omega⟩
  let idxN1 : Fin K := ⟨N + 1, by omega⟩
  let idxSucc : Fin N → Fin K := fun j => ⟨j.val + 1, by omega⟩
  let idxSimp : Fin (N + 1) → Fin K := fun a => ⟨a.val, by omega⟩
  let Pmat : (Fin K → Space N) → Matrix (Fin N) (Fin N) ℝ := fun p i j =>
    (p (idxSucc j) - p idx0).ofLp i
  let vdiff : (Fin K → Space N) → (Fin N → ℝ) := fun p i =>
    (p idxN1 - p idx0).ofLp i
  let numVec : (Fin K → Space N) → (Fin N → ℝ) := fun p =>
    (Pmat p).adjugate *ᵥ vdiff p
  let U : Set (Fin K → Space N) :=
    {p | (∀ i : Fin K, ‖p i‖ < R) ∧
         (∀ i j : Fin K, i ≠ j → p i ≠ p j) ∧
         (0 < (Pmat p).det) ∧
         (∀ j : Fin N, 0 < numVec p j) ∧
         (∑ j : Fin N, numVec p j < (Pmat p).det) ∧
         (∀ a : Fin (N + 1), ∀ b c : Fin (N + 1), b ≠ c →
           dist (p idxN1) (p (idxSimp a)) < dist (p (idxSimp b)) (p (idxSimp c)))}
  have hPcont : Continuous Pmat := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp
      ((continuous_apply (idxSucc j)).sub (continuous_apply idx0))
  have hvcont : Continuous vdiff := by
    refine continuous_pi fun i => ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp
      ((continuous_apply idxN1).sub (continuous_apply idx0))
  have hnumCont : ∀ j : Fin N, Continuous (fun p => numVec p j) := by
    intro j
    have h1 : (fun p => numVec p j) = fun p => ∑ k : Fin N, (Pmat p).adjugate j k * vdiff p k := by
      ext p; simp [numVec, mulVec, dotProduct]
    rw [h1]
    refine continuous_finset_sum _ fun k _ => ?_
    exact (hPcont.matrix_adjugate.matrix_elem j k).mul ((continuous_apply k).comp hvcont)
  have hUopen : IsOpen U := by
    have h1 : IsOpen {p : Fin K → Space N | ∀ i : Fin K, ‖p i‖ < R} := by
      rw [show {p : Fin K → Space N | ∀ i : Fin K, ‖p i‖ < R} =
          ⋂ i : Fin K, {p | ‖p i‖ < R} by ext; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const
    have h2 : IsOpen {p : Fin K → Space N | ∀ i j : Fin K, i ≠ j → p i ≠ p j} := by
      rw [show {p : Fin K → Space N | ∀ i j : Fin K, i ≠ j → p i ≠ p j} =
          ⋂ i : Fin K, ⋂ j : Fin K, ⋂ _ : i ≠ j, {p | p i ≠ p j} by ext; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    have h3 : IsOpen {p : Fin K → Space N | 0 < (Pmat p).det} :=
      isOpen_lt continuous_const hPcont.matrix_det
    have h4 : IsOpen {p : Fin K → Space N | ∀ j : Fin N, 0 < numVec p j} := by
      rw [show {p : Fin K → Space N | ∀ j : Fin N, 0 < numVec p j} =
          ⋂ j : Fin N, {p | 0 < numVec p j} by ext; simp]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hnumCont j)
    have h5 : IsOpen {p : Fin K → Space N | ∑ j : Fin N, numVec p j < (Pmat p).det} :=
      isOpen_lt (continuous_finset_sum _ fun j _ => hnumCont j) hPcont.matrix_det
    have h6 : IsOpen {p : Fin K → Space N | ∀ a : Fin (N + 1), ∀ b c : Fin (N + 1), b ≠ c →
        dist (p idxN1) (p (idxSimp a)) < dist (p (idxSimp b)) (p (idxSimp c))} := by
      rw [show {p : Fin K → Space N | ∀ a : Fin (N + 1), ∀ b c : Fin (N + 1), b ≠ c →
            dist (p idxN1) (p (idxSimp a)) < dist (p (idxSimp b)) (p (idxSimp c))} =
          ⋂ a : Fin (N + 1), ⋂ b : Fin (N + 1), ⋂ c : Fin (N + 1), ⋂ _ : b ≠ c,
            {p | dist (p idxN1) (p (idxSimp a)) < dist (p (idxSimp b)) (p (idxSimp c))} by
        ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
          isOpen_lt ((continuous_apply idxN1).dist (continuous_apply (idxSimp a)))
            ((continuous_apply (idxSimp b)).dist (continuous_apply (idxSimp c)))
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  let e0 : Fin N := ⟨0, hN⟩
  let p₀ : Fin K → Space N := fun i =>
    if h0 : i.val = 0 then 0
    else if h1 : i.val ≤ N then r • EuclideanSpace.single ⟨i.val - 1, by omega⟩ (1 : ℝ)
    else if h2 : i.val = N + 1 then
      WithLp.toLp 2 (fun _ : Fin N => r / ((N : ℝ) + 1))
    else
      (r * (1 + ((i.val - N : ℕ) : ℝ) / (K : ℝ))) • EuclideanSpace.single e0 (1 : ℝ)
  have hp₀_0 : p₀ idx0 = 0 := by simp [p₀, idx0]
  have hp₀_succ : ∀ j : Fin N, p₀ (idxSucc j) = r • EuclideanSpace.single j (1 : ℝ) := by
    intro j
    have hne0 : ¬ (idxSucc j).val = 0 := by simp [idxSucc]
    have hleN : (idxSucc j).val ≤ N := by simp [idxSucc]
    dsimp only [p₀]
    rw [dif_neg hne0, dif_pos hleN]
    exact congrArg (fun k => r • EuclideanSpace.single k (1 : ℝ)) (Fin.ext (Nat.add_sub_cancel j.val 1))
  have hsingle_apply : ∀ (c : ℝ) (k m : Fin N),
      (c • EuclideanSpace.single k (1 : ℝ)).ofLp m = if m = k then c else 0 := by
    intro c k m
    by_cases h : m = k <;> simp [h]
  have hp₀_N1 : p₀ idxN1 = WithLp.toLp 2 (fun _ : Fin N => r / ((N : ℝ) + 1)) := by
    have hne0 : ¬ (idxN1).val = 0 := by simp [idxN1]
    have hnotN : ¬ (idxN1).val ≤ N := by simp [idxN1]
    have heq : (idxN1).val = N + 1 := rfl
    simp only [p₀, dif_neg hne0, dif_neg hnotN, dif_pos heq]
  have hP0 : Pmat p₀ = r • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    simp [Pmat, hp₀_succ, hp₀_0, Matrix.one_apply, eq_comm]
  have hdet0 : (Pmat p₀).det = r ^ N := by
    rw [hP0, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hadj0 : (Pmat p₀).adjugate = (r ^ (N - 1)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have hmul : Pmat p₀ * (Pmat p₀).adjugate = (Pmat p₀).det • (1 : Matrix (Fin N) (Fin N) ℝ) :=
      Matrix.mul_adjugate _
    rw [hdet0] at hmul
    have hmul' : r • (Pmat p₀).adjugate = r • ((r ^ (N - 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      have h1 : Pmat p₀ * (Pmat p₀).adjugate = r • (Pmat p₀).adjugate := by
        rw [hP0, Matrix.smul_mul, one_mul]
      have hpow : r ^ N = r * r ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
      rw [← h1, hmul, hpow, mul_smul]
    exact smul_right_injective (Matrix (Fin N) (Fin N) ℝ) hr.ne' hmul'
  have hnum0 : ∀ j : Fin N, numVec p₀ j = r ^ N / ((N : ℝ) + 1) := fun j => by
    simp only [numVec, hadj0, vdiff, hp₀_N1, hp₀_0, sub_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hpow : r ^ N = r ^ (N - 1) * r := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    rw [hpow]
    ring
  have hp₀_in_U : p₀ ∈ U := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h0 : i.val = 0
      · simp only [p₀, dif_pos h0, norm_zero]; exact hR
      · by_cases h1 : i.val ≤ N
        · simp only [p₀, dif_neg h0, dif_pos h1, norm_smul, Real.norm_of_nonneg hr.le,
            EuclideanSpace.norm_single, norm_one, mul_one]
          exact hr_lt
        · by_cases h2 : i.val = N + 1
          · simp only [p₀, dif_neg h0, dif_neg h1, dif_pos h2]
            have hnorm_sq : ‖(WithLp.toLp 2 (fun _ : Fin N => r / ((N : ℝ) + 1)) : Space N)‖ ^ 2 < R ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              have hNlt : (N : ℝ) < ((N : ℝ) + 1) ^ 2 := by nlinarith
              have hle1 : (N : ℝ) * (r / ((N : ℝ) + 1)) ^ 2 < r ^ 2 := by
                rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
                nlinarith [sq_pos_of_pos hr]
              nlinarith [hr_lt, hr]
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin N => r / ((N : ℝ) + 1)) : Space N)]
          · simp only [p₀, dif_neg h0, dif_neg h1, dif_neg h2, norm_smul,
              EuclideanSpace.norm_single, norm_one, mul_one]
            have hc_pos : 0 ≤ r * (1 + ((i.val - N : ℕ) : ℝ) / (K : ℝ)) := by positivity
            rw [Real.norm_of_nonneg hc_pos]
            have hfrac : ((i.val - N : ℕ) : ℝ) / (K : ℝ) < 1 := by
              rw [div_lt_one (by exact_mod_cast (show 0 < K by omega))]
              exact_mod_cast (show i.val - N < K by omega)
            nlinarith [h2r_lt, hr]
    · intro i j hij
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hcoord0 : ∀ a : Fin K,
          (a.val = 0 → (p₀ a).ofLp e0 = 0) ∧
          (a.val = 1 → (p₀ a).ofLp e0 = r) ∧
          (2 ≤ a.val → a.val ≤ N → (p₀ a).ofLp e0 = 0) ∧
          (a.val = N + 1 → (p₀ a).ofLp e0 = r / ((N : ℝ) + 1)) ∧
          (N + 2 ≤ a.val → (p₀ a).ofLp e0 = r * (1 + ((a.val - N : ℕ) : ℝ) / (K : ℝ))) := by
        intro a
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro h; simp only [p₀, dif_pos h]; rfl
        · intro h
          have hne0 : ¬ a.val = 0 := by omega
          have hleN : a.val ≤ N := by omega
          simp only [p₀, dif_neg hne0, dif_pos hleN, PiLp.smul_apply, smul_eq_mul]
          have heq : (⟨a.val - 1, by omega⟩ : Fin N) = e0 := Fin.ext (by simp [e0]; omega)
          rw [heq, PiLp.single_apply, if_pos rfl, mul_one]
        · intro h2 hleN
          have hne0 : ¬ a.val = 0 := by omega
          simp only [p₀, dif_neg hne0, dif_pos hleN, PiLp.smul_apply, smul_eq_mul]
          have hne : e0 ≠ (⟨a.val - 1, by omega⟩ : Fin N) := by
            intro h; have := congr_arg Fin.val h; simp [e0] at this; omega
          rw [PiLp.single_apply, if_neg hne, mul_zero]
        · intro h
          have hne0 : ¬ a.val = 0 := by omega
          have hnotN : ¬ a.val ≤ N := by omega
          simp only [p₀, dif_neg hne0, dif_neg hnotN, dif_pos h]
        · intro h
          have hne0 : ¬ a.val = 0 := by omega
          have hnotN : ¬ a.val ≤ N := by omega
          have hneN1 : ¬ a.val = N + 1 := by omega
          dsimp only [p₀]
          rw [dif_neg hne0, dif_neg hnotN, dif_neg hneN1, hsingle_apply, if_pos rfl]
      intro heq
      have heq0 : (p₀ i).ofLp e0 = (p₀ j).ofLp e0 := congr_arg (fun z : Space N => z.ofLp e0) heq
      have hN1_lt : r / ((N : ℝ) + 1) < r := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have hN1_pos : 0 < r / ((N : ℝ) + 1) := by positivity
      by_cases hiN2 : N + 2 ≤ i.val
      · have hi0 := (hcoord0 i).2.2.2.2 hiN2
        have hgt : r < (p₀ i).ofLp e0 := by
          rw [hi0]
          have hpos : 0 < ((i.val - N : ℕ) : ℝ) / (K : ℝ) := by
            apply div_pos
            · exact_mod_cast (show 0 < i.val - N by omega)
            · exact_mod_cast (show 0 < K by omega)
          nlinarith
        by_cases hjN2 : N + 2 ≤ j.val
        · have hj0 := (hcoord0 j).2.2.2.2 hjN2
          rw [hi0, hj0] at heq0
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
          have hcast : ((i.val - N : ℕ) : ℝ) = ((j.val - N : ℕ) : ℝ) := by
            have h1 : 1 + ((i.val - N : ℕ) : ℝ) / (K : ℝ) = 1 + ((j.val - N : ℕ) : ℝ) / (K : ℝ) :=
              mul_left_cancel₀ hr.ne' heq0
            have h2 : ((i.val - N : ℕ) : ℝ) / (K : ℝ) = ((j.val - N : ℕ) : ℝ) / (K : ℝ) := by linarith
            exact (div_left_inj' hKpos.ne').mp h2
          have hnat : i.val - N = j.val - N := by exact_mod_cast hcast
          omega
        · have hjle : (p₀ j).ofLp e0 ≤ r := by
            by_cases hj0 : j.val = 0
            · rw [(hcoord0 j).1 hj0]; linarith
            · by_cases hj1 : j.val = 1
              · rw [(hcoord0 j).2.1 hj1]
              · by_cases hjN : j.val ≤ N
                · rw [(hcoord0 j).2.2.1 (by omega) hjN]; linarith
                · rw [(hcoord0 j).2.2.2.1 (by omega)]; linarith
          linarith
      · by_cases hjN2 : N + 2 ≤ j.val
        · have hj0 := (hcoord0 j).2.2.2.2 hjN2
          have hgt : r < (p₀ j).ofLp e0 := by
            rw [hj0]
            have hpos : 0 < ((j.val - N : ℕ) : ℝ) / (K : ℝ) := by
              apply div_pos
              · exact_mod_cast (show 0 < j.val - N by omega)
              · exact_mod_cast (show 0 < K by omega)
            nlinarith
          have hile : (p₀ i).ofLp e0 ≤ r := by
            by_cases hi0 : i.val = 0
            · rw [(hcoord0 i).1 hi0]; linarith
            · by_cases hi1 : i.val = 1
              · rw [(hcoord0 i).2.1 hi1]
              · by_cases hiN : i.val ≤ N
                · rw [(hcoord0 i).2.2.1 (by omega) hiN]; linarith
                · rw [(hcoord0 i).2.2.2.1 (by omega)]; linarith
          linarith
        · by_cases hiN1 : i.val = N + 1
          · rw [(hcoord0 i).2.2.2.1 hiN1] at heq0
            by_cases hj0 : j.val = 0
            · rw [(hcoord0 j).1 hj0] at heq0; linarith
            · by_cases hj1 : j.val = 1
              · rw [(hcoord0 j).2.1 hj1] at heq0; linarith
              · by_cases hjN : j.val ≤ N
                · rw [(hcoord0 j).2.2.1 (by omega) hjN] at heq0; linarith
                · omega
          · by_cases hjN1 : j.val = N + 1
            · rw [(hcoord0 j).2.2.2.1 hjN1] at heq0
              by_cases hi0 : i.val = 0
              · rw [(hcoord0 i).1 hi0] at heq0; linarith
              · by_cases hi1 : i.val = 1
                · rw [(hcoord0 i).2.1 hi1] at heq0; linarith
                · rw [(hcoord0 i).2.2.1 (by omega) (by omega)] at heq0; linarith
            · by_cases hi0 : i.val = 0
              · have hjpos : 1 ≤ j.val ∧ j.val ≤ N := ⟨by omega, by omega⟩
                have hje : (p₀ j).ofLp ⟨j.val - 1, by omega⟩ = r := by
                  dsimp only [p₀]
                  rw [dif_neg (show ¬ j.val = 0 by omega), dif_pos hjpos.2, hsingle_apply, if_pos rfl]
                have hie : (p₀ i).ofLp ⟨j.val - 1, by omega⟩ = 0 := by
                  simp only [p₀, dif_pos hi0]; rfl
                have hcj := congr_arg (fun z : Space N => z.ofLp ⟨j.val - 1, by omega⟩) heq
                linarith
              · by_cases hj0 : j.val = 0
                · have hipos : 1 ≤ i.val ∧ i.val ≤ N := ⟨by omega, by omega⟩
                  have hie : (p₀ i).ofLp ⟨i.val - 1, by omega⟩ = r := by
                    dsimp only [p₀]
                    rw [dif_neg hi0, dif_pos hipos.2, hsingle_apply, if_pos rfl]
                  have hje : (p₀ j).ofLp ⟨i.val - 1, by omega⟩ = 0 := by
                    simp only [p₀, dif_pos hj0]; rfl
                  have hci := congr_arg (fun z : Space N => z.ofLp ⟨i.val - 1, by omega⟩) heq
                  linarith
                · have hipos : 1 ≤ i.val ∧ i.val ≤ N := ⟨by omega, by omega⟩
                  have hjpos : 1 ≤ j.val ∧ j.val ≤ N := ⟨by omega, by omega⟩
                  have hie : (p₀ i).ofLp ⟨i.val - 1, by omega⟩ = r := by
                    dsimp only [p₀]
                    rw [dif_neg hi0, dif_pos hipos.2, hsingle_apply, if_pos rfl]
                  have hje : (p₀ j).ofLp ⟨i.val - 1, by omega⟩ = 0 := by
                    have hne_idx : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨j.val - 1, by omega⟩ := by
                      intro h
                      have hv : i.val - 1 = j.val - 1 := congr_arg Fin.val h
                      omega
                    dsimp only [p₀]
                    rw [dif_neg hj0, dif_pos hjpos.2, hsingle_apply, if_neg hne_idx]
                  have hci := congr_arg (fun z : Space N => z.ofLp ⟨i.val - 1, by omega⟩) heq
                  linarith
    · rw [hdet0]
      exact pow_pos hr N
    · intro j
      rw [hnum0 j]
      positivity
    · simp_rw [hnum0]
      rw [hdet0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_pos hr N]
    · intro a b c hbc
      have hbc_val : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have hdist_lt : dist (p₀ idxN1) (p₀ (idxSimp a)) < r := by
        have hsq : dist (p₀ idxN1) (p₀ (idxSimp a)) ^ 2 < r ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
          by_cases ha0 : a.val = 0
          · have hia : idxSimp a = idx0 := Fin.ext ha0
            rw [hia, hp₀_N1, hp₀_0, sub_zero]
            simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
            have hNlt : (N : ℝ) < ((N : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos hr]
          · let j₀ : Fin N := ⟨a.val - 1, by omega⟩
            have hia : idxSimp a = idxSucc j₀ := Fin.ext (by simp [idxSimp, idxSucc, j₀]; omega)
            rw [hia, hp₀_N1, hp₀_succ j₀]
            have hterm : ∀ k : Fin N,
                ‖(WithLp.toLp 2 (fun _ : Fin N => r / ((N : ℝ) + 1)) -
                    r • EuclideanSpace.single j₀ (1 : ℝ)).ofLp k‖ ^ 2 =
                  if k = j₀ then (r * (N : ℝ) / ((N : ℝ) + 1)) ^ 2
                  else (r / ((N : ℝ) + 1)) ^ 2 := by
              intro k
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                PiLp.single_apply, Real.norm_eq_abs, sq_abs]
              by_cases hkj : k = j₀
              · subst hkj
                simp only [↓reduceIte, mul_one]
                have hN1ne : ((N : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hN1ne]
                ring
              · simp [hkj]
            simp_rw [hterm]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            simp only [↓reduceIte]
            have hrest : ∀ k ∈ Finset.univ.erase j₀,
                (if k = j₀ then (r * (N : ℝ) / ((N : ℝ) + 1)) ^ 2
                  else (r / ((N : ℝ) + 1)) ^ 2) = (r / ((N : ℝ) + 1)) ^ 2 := fun k hk => by
              rw [if_neg (Finset.ne_of_mem_erase hk)]
            rw [Finset.sum_congr rfl hrest, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            rw [hNsub]
            have hN1ne : ((N : ℝ) + 1) ^ 2 > 0 := by positivity
            have hlhs : (r * (N : ℝ) / ((N : ℝ) + 1)) ^ 2 +
                ((N : ℝ) - 1) * (r / ((N : ℝ) + 1)) ^ 2 =
                r ^ 2 * ((N : ℝ) ^ 2 + (N : ℝ) - 1) / ((N : ℝ) + 1) ^ 2 := by
              field_simp [hN1ne.ne']
              ring
            rw [hlhs, div_lt_iff₀ hN1ne]
            have h1 : (N : ℝ) ^ 2 + (N : ℝ) - 1 < ((N : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos hr]
        nlinarith [dist_nonneg (x := p₀ idxN1) (y := p₀ (idxSimp a))]
      have hdist_ge : r ≤ dist (p₀ (idxSimp b)) (p₀ (idxSimp c)) := by
        have hsq : r ^ 2 ≤ dist (p₀ (idxSimp b)) (p₀ (idxSimp c)) ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
          by_cases hb0 : b.val = 0
          · have hc0 : c.val ≠ 0 := by omega
            let jc : Fin N := ⟨c.val - 1, by omega⟩
            have hib : idxSimp b = idx0 := Fin.ext hb0
            have hic : idxSimp c = idxSucc jc := Fin.ext (by simp [idxSimp, idxSucc, jc]; omega)
            rw [hib, hic, hp₀_0, hp₀_succ jc, zero_sub]
            have hle : ‖(-(r • EuclideanSpace.single jc (1 : ℝ))).ofLp jc‖ ^ 2 ≤
                ∑ k : Fin N, ‖(-(r • EuclideanSpace.single jc (1 : ℝ))).ofLp k‖ ^ 2 :=
              Finset.single_le_sum
                (f := fun k => ‖(-(r • EuclideanSpace.single jc (1 : ℝ))).ofLp k‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ jc)
            have hval : ‖(-(r • EuclideanSpace.single jc (1 : ℝ))).ofLp jc‖ ^ 2 = r ^ 2 := by
              simp [PiLp.single_apply, Real.norm_eq_abs]
            linarith
          · by_cases hc0 : c.val = 0
            · let jb : Fin N := ⟨b.val - 1, by omega⟩
              have hib : idxSimp b = idxSucc jb := Fin.ext (by simp [idxSimp, idxSucc, jb]; omega)
              have hic : idxSimp c = idx0 := Fin.ext hc0
              rw [hib, hic, hp₀_0, hp₀_succ jb, sub_zero]
              have hle : ‖(r • EuclideanSpace.single jb (1 : ℝ)).ofLp jb‖ ^ 2 ≤
                  ∑ k : Fin N, ‖(r • EuclideanSpace.single jb (1 : ℝ)).ofLp k‖ ^ 2 :=
                Finset.single_le_sum
                  (f := fun k => ‖(r • EuclideanSpace.single jb (1 : ℝ)).ofLp k‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ jb)
              have hval : ‖(r • EuclideanSpace.single jb (1 : ℝ)).ofLp jb‖ ^ 2 = r ^ 2 := by
                simp [PiLp.single_apply, Real.norm_eq_abs]
              linarith
            · let jb : Fin N := ⟨b.val - 1, by omega⟩
              let jc : Fin N := ⟨c.val - 1, by omega⟩
              have hib : idxSimp b = idxSucc jb := Fin.ext (by simp [idxSimp, idxSucc, jb]; omega)
              have hic : idxSimp c = idxSucc jc := Fin.ext (by simp [idxSimp, idxSucc, jc]; omega)
              have hjbjc : jb ≠ jc := by
                intro h
                have hv : b.val - 1 = c.val - 1 := congr_arg Fin.val h
                omega
              rw [hib, hic, hp₀_succ jb, hp₀_succ jc]
              have hle : ‖(r • EuclideanSpace.single jb (1 : ℝ) -
                    r • EuclideanSpace.single jc (1 : ℝ)).ofLp jb‖ ^ 2 ≤
                  ∑ k : Fin N, ‖(r • EuclideanSpace.single jb (1 : ℝ) -
                    r • EuclideanSpace.single jc (1 : ℝ)).ofLp k‖ ^ 2 :=
                Finset.single_le_sum
                  (f := fun k => ‖(r • EuclideanSpace.single jb (1 : ℝ) -
                    r • EuclideanSpace.single jc (1 : ℝ)).ofLp k‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ jb)
              have hval : ‖(r • EuclideanSpace.single jb (1 : ℝ) -
                    r • EuclideanSpace.single jc (1 : ℝ)).ofLp jb‖ ^ 2 = r ^ 2 := by
                simp [PiLp.single_apply, if_neg hjbjc, Real.norm_eq_abs]
              linarith
        nlinarith [dist_nonneg (x := p₀ (idxSimp b)) (y := p₀ (idxSimp c))]
      linarith
  refine ⟨U, hUopen, ⟨p₀, hp₀_in_U⟩, fun p hp => ?_⟩
  rcases hp with ⟨hnorm, hinj, hdet, hnum_pos, hnum_sum, hdist_sep⟩
  refine ⟨?_, hnorm, ?_⟩
  · intro i j hij
    by_contra hne
    exact hinj i j hne hij
  · intro f hf ⟨T, hT⟩
    let D : ℝ := (Pmat p).det
    let w : Fin (N + 1) → ℝ := fun a =>
      if h : a.val = 0 then 1 - (∑ j : Fin N, numVec p j) / D
      else numVec p ⟨a.val - 1, by omega⟩ / D
    have hw_nn : ∀ a : Fin (N + 1), 0 ≤ w a := by
      intro a
      by_cases ha0 : a.val = 0
      · simp only [w, dif_pos ha0]
        rw [sub_nonneg, div_le_one hdet]
        exact hnum_sum.le
      · simp only [w, dif_neg ha0]
        exact div_nonneg (hnum_pos _).le hdet.le
    have hw_sum : ∑ a : Fin (N + 1), w a = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      simp only [← Finset.sum_div]
      ring
    have hpN1_comb : p idxN1 = ∑ a : Fin (N + 1), w a • p (idxSimp a) := by
      have hmul : Pmat p *ᵥ (fun j : Fin N => numVec p j / D) = vdiff p := by
        have h1 : (fun j : Fin N => numVec p j / D) = D⁻¹ • numVec p := by
          ext j; simp [div_eq_inv_mul]
        rw [h1, Matrix.mulVec_smul]
        dsimp only [numVec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      have hidx0 : idxSimp 0 = idx0 := rfl
      have hidxsucc : ∀ j : Fin N, idxSimp j.succ = idxSucc j := fun j => rfl
      rw [hidx0]
      simp_rw [hidxsucc]
      ext i
      have hmi := congr_fun hmul i
      simp only [mulVec, dotProduct, Pmat, vdiff, PiLp.sub_apply] at hmi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsum_apply : (∑ j : Fin N, (numVec p j / D) • p (idxSucc j)).ofLp i =
          ∑ j : Fin N, (numVec p j / D) * (p (idxSucc j)).ofLp i := by
        let proj_i : Space N →ₗ[ℝ] ℝ := (EuclideanSpace.equiv (Fin N) ℝ).toLinearMap.comp LinearMap.id |>
          fun L => (LinearMap.proj i).comp L
        have h1 : proj_i (∑ j : Fin N, (numVec p j / D) • p (idxSucc j)) =
            ∑ j : Fin N, (numVec p j / D) * (p (idxSucc j)).ofLp i := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
        exact h1
      rw [hsum_apply]
      have hmi' : ∑ j : Fin N, ((p (idxSucc j)).ofLp i - (p idx0).ofLp i) * (numVec p j / D) =
          (p idxN1).ofLp i - (p idx0).ofLp i := hmi
      have hdist_expand :
          ∑ j : Fin N, ((p (idxSucc j)).ofLp i - (p idx0).ofLp i) * (numVec p j / D) =
            (∑ j : Fin N, (numVec p j / D) * (p (idxSucc j)).ofLp i) -
              ((∑ j : Fin N, numVec p j) / D) * (p idx0).ofLp i := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · ring
      rw [hdist_expand] at hmi'
      linarith
    have hTpN1 : T (p idxN1) = ∑ a : Fin (N + 1), w a • T (p (idxSimp a)) := by
      rw [hpN1_comb, map_sum]
      refine Finset.sum_congr rfl fun a _ => map_smul T (w a) (p (idxSimp a))
    obtain ⟨b₁, _, hb₁_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1)))
      (fun b => dist (T (p (idxSimp 0))) (T (p (idxSimp b)))) Finset.univ_nonempty
    let Mdist : ℝ := dist (T (p (idxSimp 0))) (T (p (idxSimp b₁)))
    have hball : T (p idxN1) ∈ Metric.closedBall (T (p (idxSimp 0))) Mdist := by
      rw [hTpN1]
      refine (convex_closedBall (T (p (idxSimp 0))) Mdist).sum_mem
        (fun a _ => hw_nn a) hw_sum (fun a _ => ?_)
      rw [Metric.mem_closedBall, dist_comm]
      exact hb₁_max a (Finset.mem_univ a)
    have hle_M : dist (T (p idxN1)) (T (p (idxSimp 0))) ≤ Mdist := by
      simpa [Metric.mem_closedBall] using hball
    by_cases hb1_0 : b₁ = 0
    · have hM0 : Mdist = 0 := by simp [Mdist, hb1_0]
      let b2 : Fin (N + 1) := ⟨1, by omega⟩
      have hb2_ne : (0 : Fin (N + 1)) ≠ b2 := by
        intro h; have := congr_arg Fin.val h; simp [b2] at this
      have hdist_b2_le : dist (T (p (idxSimp 0))) (T (p (idxSimp b2))) ≤ 0 := by
        rw [← hM0]; exact hb₁_max b2 (Finset.mem_univ b2)
      have hdist_b2 : dist (T (p (idxSimp 0))) (T (p (idxSimp b2))) = 0 :=
        le_antisymm hdist_b2_le dist_nonneg
      have hdist_N1 : dist (T (p idxN1)) (T (p (idxSimp 0))) = 0 :=
        le_antisymm (hM0 ▸ hle_M) dist_nonneg
      have hsep := hdist_sep 0 0 b2 hb2_ne
      have hne1 : idxN1 ≠ idxSimp 0 := by
        intro h; have := congr_arg Fin.val h; simp [idxN1, idxSimp] at this
      have hne2 : idxSimp 0 ≠ idxSimp b2 := by
        intro h; have := congr_arg Fin.val h; simp [idxSimp, b2] at this
      have hflt := hf dist_nonneg dist_nonneg hsep
      rw [← hT idxN1 (idxSimp 0) hne1, ← hT (idxSimp 0) (idxSimp b2) hne2,
        hdist_b2, hdist_N1] at hflt
      linarith
    · have hsep := hdist_sep 0 0 b₁ (Ne.symm hb1_0)
      have hne1 : idxN1 ≠ idxSimp 0 := by
        intro h; have := congr_arg Fin.val h; simp [idxN1, idxSimp] at this
      have hne2 : idxSimp 0 ≠ idxSimp b₁ := by
        intro h; apply hb1_0; apply Fin.ext
        have := congr_arg Fin.val h; simpa [idxSimp] using this.symm
      have hflt := hf dist_nonneg dist_nonneg hsep
      rw [← hT idxN1 (idxSimp 0) hne1, ← hT (idxSimp 0) (idxSimp b₁) hne2] at hflt
      linarith

lemma main_proof : type_of% @OMA.S_mo_279670.main := by
  intro N M K hN hNM
  refine ⟨?_, ?_, ?_⟩
  · intro hK1 p f
    refine ⟨0, fun i j hij => ?_⟩
    exfalso
    exact hij (Fin.ext (by omega))
  · intro hK2 hKN
    refine ⟨profile_strictAntiOn hK2, ?_, isOpen_affineIndependent hK2,
      dense_affineIndependent hN hKN, ?_⟩
    · intro p hp
      exact realizes_of_affineIndependent hK2 (by omega) p hp
    · filter_upwards [ae_affineIndependent hN K hKN] with p hp
      exact (affineIndependent_toLp_iff p).mpr hp
  · intro hNK R hR
    exact exists_obstruction hN hNK R hR

end MO279670Proof

theorem OMA.solution : type_of% @OMA.S_mo_279670.main :=
  MO279670Proof.main_proof
