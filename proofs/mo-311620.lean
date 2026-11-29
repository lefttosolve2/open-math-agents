import OMAStatements.S_mo_311620
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Determinant of a rank r perturbation

We prove the squared-minor expansion of the secular determinant
`det (1 - Uᵀ * diag((t - λ_i)⁻¹) * U)` in two steps:
1. Expand `det (1 - M)` over all subsets `T ⊆ Fin r` as `∑ T, (-1)^|T| * det (M_{T,T})`.
2. Apply the Cauchy-Binet formula to each principal submatrix `M_{T,T} = U_Tᵀ * (D * U_T)`,
   obtaining the sum over `J ⊆ Fin n` with `|J| = |T|` of `minorSq U J T / ∏ j ∈ J, (t - λ_j)`.
-/

namespace OMA.S_mo_311620_Proof

open scoped BigOperators
open Matrix Equiv Finset

/-- Principal minor expansion of `det (1 - M)`. -/
private lemma det_one_sub {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) :
    (1 - M).det = ∑ T : Finset α, (-1 : ℝ) ^ T.card *
      (M.submatrix (fun i : T => (i : α)) (fun j : T => (j : α))).det := by
  have h1 : (1 - M).det = ∑ σ : Perm α, (Perm.sign σ : ℝ) *
      ∑ T : Finset α, (∏ i ∈ T, (-M) (σ i) i) * (∏ i ∈ Tᶜ, (1 : Matrix α α ℝ) (σ i) i) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    have hsub : ∀ i : α, (1 - M) (σ i) i = (-M) (σ i) i + (1 : Matrix α α ℝ) (σ i) i := fun i => by
      simp [sub_eq_neg_add]
    simp_rw [hsub]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.compl_eq_univ_sdiff]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hterm : ∀ σ : Perm α,
      (∏ i ∈ Tᶜ, (1 : Matrix α α ℝ) (σ i) i) = if ∀ i ∉ T, σ i = i then 1 else 0 := by
    intro σ
    by_cases hfix : ∀ i ∉ T, σ i = i
    · rw [if_pos hfix]
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ∉ T := Finset.mem_compl.mp hi
      simp [Matrix.one_apply, hfix i hi']
    · rw [if_neg hfix]
      push Not at hfix
      obtain ⟨i, hi, hne⟩ := hfix
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr hi) ?_
      simp [hne]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [Matrix.det_apply, Finset.mul_sum]
  have hmem_iff : ∀ {σ : Perm α}, (∀ i ∉ T, σ i = i) → ∀ i, σ i ∈ T ↔ i ∈ T := by
    intro σ hfix i
    constructor
    · intro hσi
      by_contra hi
      exact hi (hfix i hi ▸ hσi)
    · intro hi
      by_contra hnot
      have hEq : σ i = i := σ.injective (hfix (σ i) hnot)
      exact hnot (hEq.symm ▸ hi)
  refine Finset.sum_bij (fun (σ : Perm α) (hσ : σ ∈ Finset.univ.filter (fun σ : Perm α => ∀ i ∉ T, σ i = i)) =>
      σ.subtypePerm (hmem_iff (Finset.mem_filter.mp hσ).2)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h1 := (Finset.mem_filter.mp hσ₁).2
    have h2 := (Finset.mem_filter.mp hσ₂).2
    ext x
    by_cases hx : x ∈ T
    · have := Equiv.congr_fun heq ⟨x, hx⟩
      exact congrArg Subtype.val this
    · rw [h1 x hx, h2 x hx]
  · intro τ _
    refine ⟨Perm.ofSubtype τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact Perm.ofSubtype_apply_of_not_mem τ hi
    · ext ⟨x, hx⟩
      simp
  · intro σ hσ
    have hfix := (Finset.mem_filter.mp hσ).2
    set τ : Perm T := σ.subtypePerm (hmem_iff hfix)
    have hσ_eq : σ = Perm.ofSubtype τ := by
      ext x
      by_cases hx : x ∈ T
      · simp [τ, Perm.ofSubtype_apply_of_mem τ hx]
      · rw [hfix x hx, Perm.ofSubtype_apply_of_not_mem τ hx]
    have hsign : Perm.sign σ = Perm.sign τ := by
      rw [hσ_eq, Perm.sign_ofSubtype]
    rw [hsign, Units.smul_def, zsmul_eq_mul]
    have hprod : (∏ i ∈ T, (-M) (σ i) i) =
        (-1 : ℝ) ^ T.card * ∏ i : T, M (τ i : α) (i : α) := by
      rw [← Finset.prod_coe_sort T (fun i => (-M) (σ i) i)]
      have hneg : ∀ i : T, (-M) (σ (i : α)) (i : α) = (-1 : ℝ) * M (τ i : α) (i : α) := fun i => by
        simp [τ]
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hprod]
    simp only [Matrix.submatrix_apply]
    ring

/-- Cauchy-Binet formula for `A : Matrix T (Fin n) ℝ` and `B : Matrix (Fin n) T ℝ`,
using any chosen equivalences `e J h : T ≃ J`. -/
private lemma det_mul_cauchy_binet {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ}
    (A : Matrix T (Fin n) ℝ) (B : Matrix (Fin n) T ℝ)
    (e : ∀ (J : Finset (Fin n)), Fintype.card T = J.card → T ≃ J) :
    (A * B).det = ∑ J : Finset (Fin n),
      if h : Fintype.card T = J.card then
        (B.submatrix (fun i : T => (e J h i : Fin n)) id).det *
        (A.submatrix id (fun j : T => (e J h j : Fin n))).det
      else 0 := by
  have h1 : (A * B).det = ∑ f : T → Fin n,
      (∏ i : T, B (f i) i) * (A.submatrix id f).det := by
    rw [Matrix.det_apply]
    have hexp : ∀ σ : Perm T,
        (∏ i : T, (A * B) (σ i) i) =
          ∑ f : T → Fin n, (∏ i : T, B (f i) i) * (∏ i : T, A (σ i) (f i)) := fun σ => by
      simp_rw [Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => mul_comm _ _
    simp_rw [hexp, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, id_eq]
    ring
  rw [h1]
  have hzero : ∀ f : T → Fin n, ¬ Function.Injective f →
      (∏ i : T, B (f i) i) * (A.submatrix id f).det = 0 := by
    intro f hni
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    have hdet : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
    rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : T → Fin n => Function.Injective f)
    (fun f _ hne => by_contra fun hni => hne (hzero f hni))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset (Fin n))))
    (g := fun f : T → Fin n => Finset.univ.image f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs with hcard
  · rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_bij (fun (f : T → Fin n) hf =>
        (Equiv.ofBijective (fun i : T => (⟨f i, by
            have hmem := (Finset.mem_filter.mp hf).2
            rw [← hmem]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : J))
            (by
              have hinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
              have hfinj : Function.Injective (fun i : T => (⟨f i, by
                have hmem := (Finset.mem_filter.mp hf).2
                rw [← hmem]
                exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : J)) := by
                intro a b hab
                exact hinj (congrArg Subtype.val hab)
              exact (Fintype.bijective_iff_injective_and_card _).mpr
                ⟨hfinj, by simp [hcard]⟩)).trans (e J hcard).symm) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      funext i
      have h := Equiv.congr_fun heq i
      have h' := congrArg (fun x : T => (e J hcard x : Fin n)) h
      simpa using h'
    · intro τ _
      refine ⟨fun i => (e J hcard (τ i) : Fin n), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro a b hab
          exact τ.injective ((e J hcard).injective (Subtype.ext hab))
        · ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (e J hcard (τ i)).2
          · intro hx
            refine ⟨τ.symm ((e J hcard).symm ⟨x, hx⟩), ?_⟩
            simp
      · ext i
        simp
    · intro f hf
      set g : T ≃ J := Equiv.ofBijective (fun i : T => (⟨f i, by
        have hmem := (Finset.mem_filter.mp hf).2
        rw [← hmem]
        exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : J))
        (by
          have hinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hfinj : Function.Injective (fun i : T => (⟨f i, by
            have hmem := (Finset.mem_filter.mp hf).2
            rw [← hmem]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : J)) := by
            intro a b hab
            exact hinj (congrArg Subtype.val hab)
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj, by simp [hcard]⟩)
      set τ : Perm T := g.trans (e J hcard).symm
      have hf_eq : f = fun i => (e J hcard (τ i) : Fin n) := by
        ext i
        simp [τ, g]
      have hA : (A.submatrix id f).det =
          (Perm.sign τ : ℝ) * (A.submatrix id (fun j : T => (e J hcard j : Fin n))).det := by
        have hsub : A.submatrix id f = (A.submatrix id (fun j : T => (e J hcard j : Fin n))).submatrix id τ := by
          ext i j
          simp [hf_eq]
        rw [hsub, Matrix.det_permute']
      rw [hA]
      have hB : (∏ i : T, B (f i) i) = ∏ i : T, (B.submatrix (fun k : T => (e J hcard k : Fin n)) id) (τ i) i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [hf_eq]
      rw [hB, Units.smul_def, zsmul_eq_mul]
      ring
  · refine Finset.sum_eq_zero fun f hf => ?_
    exfalso
    have hinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have hmem := (Finset.mem_filter.mp hf).2
    have hcard' : Fintype.card T = J.card := by
      rw [← hmem, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact hcard hcard'

end OMA.S_mo_311620_Proof

theorem OMA.solution : type_of% @OMA.S_mo_311620.main := by
  intro n r U eigenvalue t _
  open OMA.S_mo_311620 OMA.S_mo_311620_Proof in
  let c : Fin n → ℝ := fun i => (t - eigenvalue i)⁻¹
  let M : Matrix (Fin r) (Fin r) ℝ := U.transpose * Matrix.diagonal c * U
  change (1 - M).det = _
  rw [det_one_sub M]
  refine Finset.sum_congr rfl fun T _ => ?_
  let UT : Matrix (Fin n) T ℝ := U.submatrix id (fun j : T => (j : Fin r))
  have hMT : M.submatrix (fun i : T => (i : Fin r)) (fun j : T => (j : Fin r)) =
      UT.transpose * (Matrix.diagonal c * UT) := by
    ext i j
    simp [M, UT, Matrix.mul_assoc, Matrix.mul_apply]
  rw [hMT]
  rw [det_mul_cauchy_binet UT.transpose (Matrix.diagonal c * UT)
    (fun J h => rowEquiv T J (by simpa [Fintype.card_coe] using h))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hcard : T.card = J.card
  · have hcard' : Fintype.card T = J.card := by simpa [Fintype.card_coe] using hcard
    rw [dif_pos hcard']
    simp only [minorSq, dif_pos hcard]
    let e : T ≃ J := rowEquiv T J hcard
    let S : Matrix T T ℝ := U.submatrix (fun i : T => (e i : Fin n)) (fun j : T => (j : Fin r))
    have hA : (UT.transpose.submatrix id (fun j : T => (e j : Fin n))).det = S.det := by
      have htr : UT.transpose.submatrix id (fun j : T => (e j : Fin n)) = S.transpose := by
        ext i j
        simp [UT, S]
      rw [htr, Matrix.det_transpose]
    have hB : ((Matrix.diagonal c * UT).submatrix (fun i : T => (e i : Fin n)) id).det =
        (∏ j ∈ J, c j) * S.det := by
      have hmul : (Matrix.diagonal c * UT).submatrix (fun i : T => (e i : Fin n)) id =
          Matrix.diagonal (fun i : T => c (e i : Fin n)) * S := by
        ext i j
        simp [UT, S, Matrix.diagonal_mul]
      rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
      congr 1
      rw [← Finset.prod_coe_sort J c]
      exact Equiv.prod_comp e (fun j : J => c (j : Fin n))
    rw [hA, hB]
    have hprod : (∏ j ∈ J, c j) = (∏ j ∈ J, (t - eigenvalue j))⁻¹ := by
      simp [c, Finset.prod_inv_distrib]
    rw [hprod]
    ring
  · have hcard' : Fintype.card T ≠ J.card := by simpa [Fintype.card_coe] using hcard
    rw [dif_neg hcard', mul_zero]
    simp [minorSq, dif_neg hcard]
