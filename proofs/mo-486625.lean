import OMAStatements.S_mo_486625
import Mathlib

noncomputable section

namespace OMA.S_mo_486625_Proof

open OMA.S_mo_486625
open scoped Matrix

private abbrev SO (n : Type*) [DecidableEq n] [Fintype n] :=
  Matrix.specialOrthogonalGroup n ℝ

private lemma isTopologicalGroup_SO (n : Type*) [DecidableEq n] [Fintype n] :
    IsTopologicalGroup (SO n) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.matrix_transpose

private def kronMat {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  Matrix.of fun i j => ∏ k : Fin l, A k (i k) (j k)

private lemma kronMat_one {l : ℕ} :
    kronMat (fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ k : Fin l, i k ≠ j k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private lemma kronMat_mul {l : ℕ} (A B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    kronMat (fun k => A k * B k) = kronMat A * kronMat B := by
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun k r => A k (i k) r * B k r (j k))]
  congr 1
  ext m
  rw [Finset.prod_mul_distrib]

private lemma kronMat_transpose {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (kronMat A)ᵀ = kronMat (fun k => (A k)ᵀ) := by
  ext i j
  simp [kronMat]

private lemma so2_comm (A B : SO (Fin 2)) :
    A.1 * B.1 = B.1 * A.1 := by
  have hA := (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp A.2
  have hB := (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp B.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
  · rw [hA.2.1, hB.2.1]; ring
  · rw [← hA.1, ← hB.1]; ring
  · rw [← hA.1, ← hB.1]; ring
  · rw [hA.2.1, hB.2.1]; ring

private lemma tensorSO2_mul_comm {l : ℕ} {x y : SO (Fin l → Fin 2)}
    (hx : x ∈ tensorSO2Set l) (hy : y ∈ tensorSO2Set l) : x * y = y * x := by
  rcases hx with ⟨A, hA⟩
  rcases hy with ⟨B, hB⟩
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rw [hA, hB]
  change kronMat (fun k => (A k).1) * kronMat (fun k => (B k).1) =
    kronMat (fun k => (B k).1) * kronMat (fun k => (A k).1)
  rw [← kronMat_mul, ← kronMat_mul]
  congr 1
  funext k
  exact so2_comm (A k) (B k)

private lemma compact_so2 : CompactSpace (SO (Fin 2)) := by
  rw [← isCompact_univ_iff]
  have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    have heq : (Matrix.specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
        { M | M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 ∧ M 0 0 ^ 2 + M 0 1 ^ 2 = 1 } := by
      ext M
      exact Matrix.mem_specialOrthogonalGroup_fin_two_iff
    rw [heq]
    have c00 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0 :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
    have c01 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1 :=
      (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
    have c10 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0 :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2))
    have c11 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1 :=
      (continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))
    exact (isClosed_eq c00 c11).inter ((isClosed_eq c01 c10.neg).inter
      (isClosed_eq ((c00.pow 2).add (c01.pow 2)) continuous_const))
  have hsub : (Matrix.specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆
      Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1 := by
    intro M hM
    rcases (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp hM with ⟨h1, h2, h3⟩
    have h00 : M 0 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg (M 0 1)]
    have h01 : M 0 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg (M 0 0)]
    intro i _ j _
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · change M 1 0 ∈ Set.Icc (-1 : ℝ) 1
      constructor <;> linarith [h01.1, h01.2, h2]
    · change M 1 1 ∈ Set.Icc (-1 : ℝ) 1
      rw [← h1]; exact h00
  have hcomp_box : IsCompact (Set.univ.pi fun _ : Fin 2 =>
      Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcomp_set : IsCompact (Matrix.specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    hcomp_box.of_isClosed_subset hclosed hsub
  have : CompactSpace (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    isCompact_iff_compactSpace.mp hcomp_set
  exact isCompact_univ

private lemma tensorSO2Set_isClosed (l : ℕ) : IsClosed (tensorSO2Set l) := by
  have : CompactSpace (SO (Fin 2)) := compact_so2
  let f : (Fin l → SO (Fin 2)) → Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
    fun A => kronMat (fun k => (A k).1)
  have hf : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hfk : ∀ k : Fin l,
        Continuous fun A : Fin l → SO (Fin 2) => (A k).1 (i k) (j k) := by
      intro k
      have h1 : Continuous fun A : Fin l → SO (Fin 2) => A k := continuous_apply k
      have h2 : Continuous fun M : SO (Fin 2) => M.1 := continuous_subtype_val
      have h3 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M (i k) (j k) :=
        (continuous_apply (j k)).comp (continuous_apply (i k))
      exact h3.comp (h2.comp h1)
    change Continuous fun A : Fin l → SO (Fin 2) =>
      ∏ k ∈ (Finset.univ : Finset (Fin l)), (A k).1 (i k) (j k)
    refine Finset.induction_on (Finset.univ : Finset (Fin l)) (by simpa using continuous_const) ?_
    intro k s hks ih
    simp_rw [Finset.prod_insert hks]
    exact (hfk k).mul ih
  have hcomp : IsCompact (Set.range f) := isCompact_range hf
  have hclosed_range : IsClosed (Set.range f) := hcomp.isClosed
  have heq : tensorSO2Set l = Subtype.val ⁻¹' Set.range f := by
    ext M
    simp only [tensorSO2Set, Set.mem_preimage, Set.mem_range, f, kronMat]
    constructor
    · rintro ⟨A, hA⟩; exact ⟨A, hA.symm⟩
    · rintro ⟨A, hA⟩; exact ⟨A, hA.symm⟩
  rw [heq]
  exact hclosed_range.preimage continuous_subtype_val

private lemma setNormalizer_isClosed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Set G) (hS : IsClosed S) :
    IsClosed (Subgroup.normalizer S : Set G) := by
  have heq : (Subgroup.normalizer S : Set G) =
      (⋂ x ∈ S, (fun g : G => g * x * g⁻¹) ⁻¹' S) ∩
      (⋂ x ∈ S, (fun g : G => g⁻¹ * x * g) ⁻¹' S) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    change (∀ x, x ∈ S ↔ g * x * g⁻¹ ∈ S) ↔ _
    constructor
    · intro hg
      refine ⟨fun x hx => (hg x).mp hx, fun x hx => ?_⟩
      have := (hg (g⁻¹ * x * g)).mpr
      have hcalc : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
      rw [hcalc] at this
      exact this hx
    · rintro ⟨h1, h2⟩ x
      constructor
      · exact h1 x
      · intro hx
        have := h2 (g * x * g⁻¹) hx
        have hcalc : g⁻¹ * (g * x * g⁻¹) * g = x := by group
        rwa [hcalc] at this
  rw [heq]
  refine (isClosed_biInter fun x _ => hS.preimage ?_).inter
    (isClosed_biInter fun x _ => hS.preimage ?_)
  · fun_prop
  · fun_prop

private lemma connectedComponentIn_le_normalizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (S : Set G)
    (hconn : connectedComponentIn (H : Set G) 1 = S) :
    H ≤ Subgroup.normalizer S := by
  intro h hh
  change ∀ x, x ∈ S ↔ h * x * h⁻¹ ∈ S
  intro x
  have hconj : ∀ a ∈ H, ∀ y ∈ S, a * y * a⁻¹ ∈ S := by
    intro a ha y hy
    rw [← hconn] at hy ⊢
    let f : G → G := fun z => a * z * a⁻¹
    have hf_cont : Continuous f := by fun_prop
    have hf_sub : f '' connectedComponentIn (H : Set G) 1 ⊆ (H : Set G) := by
      rintro _ ⟨z, hz, rfl⟩
      exact H.mul_mem (H.mul_mem ha (connectedComponentIn_subset (H : Set G) 1 hz)) (H.inv_mem ha)
    have hf_pre : IsPreconnected (f '' connectedComponentIn (H : Set G) 1) :=
      isPreconnected_connectedComponentIn.image f hf_cont.continuousOn
    have h1_mem : (1 : G) ∈ f '' connectedComponentIn (H : Set G) 1 :=
      ⟨1, mem_connectedComponentIn H.one_mem, by simp [f]⟩
    have hsub := hf_pre.subset_connectedComponentIn h1_mem hf_sub
    exact hsub ⟨y, hy, rfl⟩
  constructor
  · intro hx; exact hconj h hh x hx
  · intro hx
    have := hconj h⁻¹ (H.inv_mem hh) (h * x * h⁻¹) hx
    have hcalc : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x := by group
    rwa [hcalc] at this

-- 2-plane rotation matrices in SO(n)
private lemma det_eq_one_of_path {n : Type*} [DecidableEq n] [Fintype n]
    (γ : ℝ → Matrix n n ℝ) (hcont : Continuous γ)
    (horth : ∀ t, (γ t)ᵀ * γ t = 1) (h0 : γ 0 = 1) (t : ℝ) :
    (γ t).det = 1 := by
  let f : ℝ → ℝ := fun s => (γ s).det
  have hf_cont : Continuous f := hcont.matrix_det
  have hf_sq : ∀ s, f s ^ 2 = 1 := by
    intro s
    have h := congrArg Matrix.det (horth s)
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [f, sq] using h
  have hf0 : f 0 = 1 := by simp [f, h0]
  have hpre : IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f hf_cont.continuousOn
  by_contra hne
  have hneg : f t = -1 := by
    rcases sq_eq_one_iff.mp (hf_sq t) with h | h
    · exact absurd h hne
    · exact h
  have hcov : Set.range f ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨s, rfl⟩
    rcases sq_eq_one_iff.mp (hf_sq s) with h | h
    · right; rw [h]; norm_num
    · left; rw [h]; norm_num
  have hne1 : (Set.range f ∩ Set.Iio (0 : ℝ)).Nonempty :=
    ⟨f t, ⟨t, rfl⟩, by rw [hneg]; norm_num⟩
  have hne2 : (Set.range f ∩ Set.Ioi (0 : ℝ)).Nonempty :=
    ⟨f 0, ⟨0, rfl⟩, by rw [hf0]; norm_num⟩
  rcases hpre (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hcov hne1 hne2 with ⟨x, _, hx1, hx2⟩
  exact not_lt_of_gt (Set.mem_Ioi.mp hx2) (Set.mem_Iio.mp hx1)

private def planeProj {n : Type*} (u₁ u₂ : n → ℝ) : Matrix n n ℝ :=
  Matrix.vecMulVec u₁ u₁ + Matrix.vecMulVec u₂ u₂

private def planeSkew {n : Type*} (u₁ u₂ : n → ℝ) : Matrix n n ℝ :=
  Matrix.vecMulVec u₂ u₁ - Matrix.vecMulVec u₁ u₂

private def planeRotMat {n : Type*} [DecidableEq n] (u₁ u₂ : n → ℝ) (t : ℝ) : Matrix n n ℝ :=
  1 + (Real.cos t - 1) • planeProj u₁ u₂ + Real.sin t • planeSkew u₁ u₂

private lemma vecMulVec_mul_vecMulVec {n : Type*} [Fintype n] (a b c d : n → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (dotProduct b c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  congr 1; ext k; ring

private lemma planeRotMat_orth {n : Type*} [DecidableEq n] [Fintype n]
    (u₁ u₂ : n → ℝ) (h11 : dotProduct u₁ u₁ = 1) (h22 : dotProduct u₂ u₂ = 1)
    (h12 : dotProduct u₁ u₂ = 0) (t : ℝ) :
    (planeRotMat u₁ u₂ t)ᵀ * planeRotMat u₁ u₂ t = 1 := by
  have h21 : dotProduct u₂ u₁ = 0 := by rw [dotProduct_comm, h12]
  have hPt : (planeProj u₁ u₂)ᵀ = planeProj u₁ u₂ := by
    ext i j; simp [planeProj, Matrix.vecMulVec_apply]; ring
  have hJt : (planeSkew u₁ u₂)ᵀ = -planeSkew u₁ u₂ := by
    ext i j; simp [planeSkew, Matrix.vecMulVec_apply]; ring
  have hPP : planeProj u₁ u₂ * planeProj u₁ u₂ = planeProj u₁ u₂ := by
    simp [planeProj, add_mul, mul_add, vecMulVec_mul_vecMulVec, h11, h22, h12, h21]
  have hPJ : planeProj u₁ u₂ * planeSkew u₁ u₂ = planeSkew u₁ u₂ := by
    simp only [planeProj, planeSkew, add_mul, mul_sub, vecMulVec_mul_vecMulVec, h11, h22, h12, h21,
      one_smul, zero_smul]
    abel
  have hJP : planeSkew u₁ u₂ * planeProj u₁ u₂ = planeSkew u₁ u₂ := by
    simp only [planeProj, planeSkew, sub_mul, mul_add, vecMulVec_mul_vecMulVec, h11, h22, h12, h21,
      one_smul, zero_smul]
    abel
  have hJJ : planeSkew u₁ u₂ * planeSkew u₁ u₂ = -planeProj u₁ u₂ := by
    simp [planeProj, planeSkew, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, h11, h22, h12, h21]
    abel
  have htr : (planeRotMat u₁ u₂ t)ᵀ =
      1 + (Real.cos t - 1) • planeProj u₁ u₂ - Real.sin t • planeSkew u₁ u₂ := by
    simp only [planeRotMat, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      hPt, hJt, smul_neg, sub_eq_add_neg]
  rw [htr]
  simp only [planeRotMat, sub_eq_add_neg, add_mul, mul_add, neg_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, hPP, hPJ, hJP, hJJ, smul_neg, neg_neg]
  have htrig : (Real.cos t - 1) + (Real.cos t - 1) + (Real.cos t - 1) * (Real.cos t - 1) +
      Real.sin t * Real.sin t = 0 := by
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (planeProj u₁ u₂ i j) * htrig

private lemma planeRotMat_mem_SO {n : Type*} [DecidableEq n] [Fintype n]
    (u₁ u₂ : n → ℝ) (h11 : dotProduct u₁ u₁ = 1) (h22 : dotProduct u₂ u₂ = 1)
    (h12 : dotProduct u₁ u₂ = 0) (t : ℝ) :
    planeRotMat u₁ u₂ t ∈ Matrix.specialOrthogonalGroup n ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    exact planeRotMat_orth u₁ u₂ h11 h22 h12 t
  · refine det_eq_one_of_path (planeRotMat u₁ u₂) ?_ (planeRotMat_orth u₁ u₂ h11 h22 h12) ?_ t
    · exact ((continuous_const.add ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
        (Real.continuous_sin.smul continuous_const))
    · simp [planeRotMat]

private def planeRot {n : Type*} [DecidableEq n] [Fintype n]
    (u₁ u₂ : n → ℝ) (h11 : dotProduct u₁ u₁ = 1) (h22 : dotProduct u₂ u₂ = 1)
    (h12 : dotProduct u₁ u₂ = 0) (t : ℝ) : SO n :=
  ⟨planeRotMat u₁ u₂ t, planeRotMat_mem_SO u₁ u₂ h11 h22 h12 t⟩

private lemma continuous_planeRot {n : Type*} [DecidableEq n] [Fintype n]
    (u₁ u₂ : n → ℝ) (h11 : dotProduct u₁ u₁ = 1) (h22 : dotProduct u₂ u₂ = 1)
    (h12 : dotProduct u₁ u₂ = 0) :
    Continuous (planeRot u₁ u₂ h11 h22 h12) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.add ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const))

-- Showing normalizer (tensorSO2Set l) ≠ ⊤ for l ≥ 2
private def rot2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private lemma rot2_mem_SO2 (t : ℝ) : rot2 t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simp only [rot2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    true_and]
  have := Real.cos_sq_add_sin_sq t
  nlinarith

private lemma kron_single_mem_SO {l : ℕ} (hl : 1 ≤ l) (t : ℝ) :
    kronMat (fun k : Fin l => if k = ⟨0, hl⟩ then rot2 t else 1) ∈
      Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ := by
  let γ : ℝ → Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
    fun s => kronMat (fun k : Fin l => if k = ⟨0, hl⟩ then rot2 s else 1)
  have horth : ∀ s, (γ s)ᵀ * γ s = 1 := by
    intro s
    dsimp only [γ]
    rw [kronMat_transpose, ← kronMat_mul]
    rw [show (fun k : Fin l => (if k = ⟨0, hl⟩ then rot2 s else 1)ᵀ *
        (if k = ⟨0, hl⟩ then rot2 s else 1)) = fun _ => 1 by
      funext k
      by_cases hk : k = ⟨0, hl⟩
      · simp only [hk, ↓reduceIte]
        have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp (rot2_mem_SO2 s)).1
        exact (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hmem
      · simp [hk]]
    exact kronMat_one
  have hcont : Continuous γ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun s : ℝ =>
      ∏ k ∈ (Finset.univ : Finset (Fin l)), (if k = ⟨0, hl⟩ then rot2 s else 1) (i k) (j k)
    refine Finset.induction_on (Finset.univ : Finset (Fin l)) (by simpa using continuous_const) ?_
    intro k s hks ih
    simp_rw [Finset.prod_insert hks]
    refine Continuous.mul ?_ ih
    by_cases hk : k = ⟨0, hl⟩
    · simp only [hk, ↓reduceIte, rot2]
      generalize i ⟨0, hl⟩ = a
      generalize j ⟨0, hl⟩ = b
      fin_cases a <;> fin_cases b <;> simp <;> fun_prop
    · simp only [hk, ↓reduceIte]; exact continuous_const
  have h0 : γ 0 = 1 := by
    dsimp only [γ]
    rw [show (fun k : Fin l => if k = ⟨0, hl⟩ then rot2 0 else 1) = fun _ => 1 by
      funext k
      by_cases hk : k = ⟨0, hl⟩
      · simp only [hk, ↓reduceIte, rot2, Real.cos_zero, Real.sin_zero, neg_zero]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      · simp [hk]]
    exact kronMat_one
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin l → Fin 2) ℝ).mpr (horth t),
    det_eq_one_of_path γ hcont horth h0 t⟩

private lemma normalizer_ne_top {l : ℕ} (hl : 2 ≤ l) :
    Subgroup.normalizer (tensorSO2Set l) ≠ ⊤ := by
  have hl0 : 0 < l := by omega
  have hl1 : 1 < l := by omega
  let A₀_mat : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
    kronMat (fun k : Fin l => if k = ⟨0, hl0⟩ then rot2 (Real.pi / 2) else 1)
  let A₀ : SO (Fin l → Fin 2) := ⟨A₀_mat, kron_single_mem_SO hl0 (Real.pi / 2)⟩
  have hA₀_mem : A₀ ∈ tensorSO2Set l := by
    refine ⟨fun k => if k = ⟨0, hl0⟩ then ⟨rot2 (Real.pi / 2), rot2_mem_SO2 _⟩ else 1, ?_⟩
    ext i j
    simp only [A₀, A₀_mat, kronMat, Matrix.of_apply]
    congr 1; ext k
    split_ifs <;> rfl
  let s₁ : Fin l → Fin 2 := fun _ => 0
  let s₂ : Fin l → Fin 2 := Function.update s₁ ⟨1, hl1⟩ 1
  have hs12 : s₁ ≠ s₂ := by
    intro h
    have := congrFun h ⟨1, hl1⟩
    simp [s₁, s₂] at this
  let e₁ : (Fin l → Fin 2) → ℝ := Pi.single s₁ 1
  let e₂ : (Fin l → Fin 2) → ℝ := Pi.single s₂ 1
  have he11 : dotProduct e₁ e₁ = 1 := by simp [e₁, dotProduct, Pi.single_apply]
  have he22 : dotProduct e₂ e₂ = 1 := by simp [e₂, dotProduct, Pi.single_apply]
  have he12 : dotProduct e₁ e₂ = 0 := by
    simp only [e₁, e₂, dotProduct, Pi.single_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : x = s₁
    · subst h1; simp [hs12]
    · simp [h1]
  let S : SO (Fin l → Fin 2) := planeRot e₁ e₂ he11 he22 he12 (Real.pi / 2)
  intro htop
  have hS_norm : S ∈ Subgroup.normalizer (tensorSO2Set l) := by rw [htop]; trivial
  have hconj_mem : S * A₀ * S⁻¹ ∈ tensorSO2Set l := (hS_norm A₀).mp hA₀_mem
  have hcomm := tensorSO2_mul_comm hconj_mem hA₀_mem
  have hmat : ((S * A₀ * S⁻¹ * A₀ : SO (Fin l → Fin 2)).1) s₂ s₁ =
      ((A₀ * (S * A₀ * S⁻¹) : SO (Fin l → Fin 2)).1) s₂ s₁ := by
    rw [hcomm]
  let s₃ : Fin l → Fin 2 := Function.update s₁ ⟨0, hl0⟩ 1
  let s₄ : Fin l → Fin 2 := Function.update s₂ ⟨0, hl0⟩ 1
  have hA₀_mulVec : ∀ s : Fin l → Fin 2,
      A₀_mat.mulVec (Pi.single s 1) =
        (if s ⟨0, hl0⟩ = 0 then (1 : ℝ) else -1) • Pi.single (Function.update s ⟨0, hl0⟩ (1 - s ⟨0, hl0⟩)) 1 := by
    intro s
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      A₀_mat, kronMat, Matrix.of_apply]
    by_cases hi : i = Function.update s ⟨0, hl0⟩ (1 - s ⟨0, hl0⟩)
    · subst hi
      simp only [↓reduceIte]
      have hprod : ∀ k : Fin l, k ≠ ⟨0, hl0⟩ →
          (if k = ⟨0, hl0⟩ then rot2 (Real.pi / 2) else 1)
            (Function.update s ⟨0, hl0⟩ (1 - s ⟨0, hl0⟩) k) (s k) = 1 := by
        intro k hk
        simp [hk, Matrix.one_apply]
      rw [Finset.prod_eq_single ⟨0, hl0⟩ (fun k _ hk => hprod k hk) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, Function.update_self, rot2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      generalize s ⟨0, hl0⟩ = a
      fin_cases a <;> simp
    · simp only [hi, ↓reduceIte]
      have hex : ∃ k : Fin l, i k ≠ Function.update s ⟨0, hl0⟩ (1 - s ⟨0, hl0⟩) k := by
        by_contra hall; push Not at hall; exact hi (funext hall)
      rcases hex with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      by_cases hk0 : k = ⟨0, hl0⟩
      · subst hk0
        simp only [↓reduceIte, Function.update_self] at hk ⊢
        simp only [rot2, Real.cos_pi_div_two, Real.sin_pi_div_two]
        generalize hia : i ⟨0, hl0⟩ = a at hk ⊢
        generalize hsb : s ⟨0, hl0⟩ = b at hk ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      · simp only [hk0, ↓reduceIte, Function.update_of_ne hk0] at hk ⊢
        simp [hk]
  have hvv_mv : ∀ (a b : (Fin l → Fin 2) → ℝ) (x : Fin l → Fin 2),
      (Matrix.vecMulVec a b).mulVec (Pi.single x 1) = (b x) • a := by
    intro a b x
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]
  have hS_mulVec : ∀ x : Fin l → Fin 2,
      S.1.mulVec (Pi.single x 1) =
        if x = s₁ then e₂ else if x = s₂ then -e₁ else Pi.single x 1 := by
    intro x
    have hmatS : S.1 = 1 - (Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂) +
        (Matrix.vecMulVec e₂ e₁ - Matrix.vecMulVec e₁ e₂) := by
      ext i j
      simp [S, planeRot, planeRotMat, planeProj, planeSkew, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    rw [hmatS]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hvv_mv]
    by_cases h1 : x = s₁
    · subst h1
      have he1 : e₁ s₁ = 1 := by simp [e₁]
      have he2 : e₂ s₁ = 0 := by simp [e₂, hs12.symm]
      rw [if_pos rfl, he1, he2]; simp [e₁]
    · by_cases h2 : x = s₂
      · subst h2
        have he1 : e₁ s₂ = 0 := by simp [e₁, hs12]
        have he2 : e₂ s₂ = 1 := by simp [e₂]
        rw [if_neg h1, if_pos rfl, he1, he2]; simp [e₂]
      · have he1 : e₁ x = 0 := by simp [e₁, h1]
        have he2 : e₂ x = 0 := by simp [e₂, h2]
        rw [if_neg h1, if_neg h2, he1, he2]; simp
  have hSinv_mulVec : ∀ x : Fin l → Fin 2,
      (S⁻¹ : SO (Fin l → Fin 2)).1.mulVec (Pi.single x 1) =
        if x = s₁ then -e₂ else if x = s₂ then e₁ else Pi.single x 1 := by
    intro x
    have hmatSinv : (S⁻¹ : SO (Fin l → Fin 2)).1 =
        1 - (Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂) -
        (Matrix.vecMulVec e₂ e₁ - Matrix.vecMulVec e₁ e₂) := by
      have hinv : (S⁻¹ : SO (Fin l → Fin 2)).1 = S.1ᵀ := rfl
      rw [hinv]
      ext i j
      simp [S, planeRot, planeRotMat, planeProj, planeSkew, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Matrix.vecMulVec_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
    rw [hmatSinv]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hvv_mv]
    by_cases h1 : x = s₁
    · subst h1
      have he1 : e₁ s₁ = 1 := by simp [e₁]
      have he2 : e₂ s₁ = 0 := by simp [e₂, hs12.symm]
      rw [if_pos rfl, he1, he2]; simp [e₁]
    · by_cases h2 : x = s₂
      · subst h2
        have he1 : e₁ s₂ = 0 := by simp [e₁, hs12]
        have he2 : e₂ s₂ = 1 := by simp [e₂]
        rw [if_neg h1, if_pos rfl, he1, he2]; simp [e₂]
      · have he1 : e₁ x = 0 := by simp [e₁, h1]
        have he2 : e₂ x = 0 := by simp [e₂, h2]
        rw [if_neg h1, if_neg h2, he1, he2]; simp
  have hs3_ne1 : s₃ ≠ s₁ := by
    intro h; have := congrFun h ⟨0, hl0⟩; simp [s₃, s₁] at this
  have hs3_ne2 : s₃ ≠ s₂ := by
    intro h; have := congrFun h ⟨0, hl0⟩
    simp [s₃, s₂, s₁] at this
  have hs4_ne1 : s₄ ≠ s₁ := by
    intro h; have := congrFun h ⟨0, hl0⟩; simp [s₄, s₁] at this
  have hs4_ne2 : s₄ ≠ s₂ := by
    intro h; have := congrFun h ⟨0, hl0⟩
    simp [s₄, s₂, s₁] at this
  have hs1_0 : s₁ ⟨0, hl0⟩ = 0 := rfl
  have hs2_0 : s₂ ⟨0, hl0⟩ = 0 := by
    simp [s₂, s₁]
  have hs3_0 : s₃ ⟨0, hl0⟩ = 1 := by simp [s₃]
  have hs4_0 : s₄ ⟨0, hl0⟩ = 1 := by simp [s₄]
  have hupd3 : Function.update s₃ ⟨0, hl0⟩ (1 - s₃ ⟨0, hl0⟩) = s₁ := by
    ext k; by_cases hk : k = ⟨0, hl0⟩
    · subst hk; simp [s₃, s₁]
    · simp [s₃, Function.update_of_ne hk]
  have hupd4 : Function.update s₄ ⟨0, hl0⟩ (1 - s₄ ⟨0, hl0⟩) = s₂ := by
    ext k; by_cases hk : k = ⟨0, hl0⟩
    · subst hk; rw [hs4_0, hs2_0]; simp
    · simp [s₄, Function.update_of_ne hk]
  have hmulVec_eq : ((S * A₀ * S⁻¹ * A₀ : SO (Fin l → Fin 2)).1.mulVec e₁) s₂ =
      ((A₀ * (S * A₀ * S⁻¹) : SO (Fin l → Fin 2)).1.mulVec e₁) s₂ := by
    simp only [Matrix.mulVec, dotProduct, e₁, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hmat
  have hlhs : ((S * A₀ * S⁻¹ * A₀ : SO (Fin l → Fin 2)).1.mulVec e₁) s₂ = -1 := by
    change (S.1 * A₀_mat * (S⁻¹ : SO _).1 * A₀_mat).mulVec (Pi.single s₁ 1) s₂ = -1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hA₀_mulVec s₁, hs1_0, if_pos rfl, one_smul]
    change (S.1.mulVec (A₀_mat.mulVec ((S⁻¹ : SO _).1.mulVec (Pi.single s₃ 1)))) s₂ = -1
    rw [hSinv_mulVec s₃, if_neg hs3_ne1, if_neg hs3_ne2]
    rw [hA₀_mulVec s₃, hupd3, hs3_0, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
    rw [Matrix.mulVec_smul, hS_mulVec s₁, if_pos rfl]
    simp [e₂]
  have hrhs : ((A₀ * (S * A₀ * S⁻¹) : SO (Fin l → Fin 2)).1.mulVec e₁) s₂ = 1 := by
    change (A₀_mat * (S.1 * A₀_mat * (S⁻¹ : SO _).1)).mulVec (Pi.single s₁ 1) s₂ = 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hSinv_mulVec s₁, if_pos rfl]
    change (A₀_mat.mulVec (S.1.mulVec (A₀_mat.mulVec (-Pi.single s₂ 1)))) s₂ = 1
    rw [Matrix.mulVec_neg, hA₀_mulVec s₂, hs2_0, if_pos rfl, one_smul]
    change (A₀_mat.mulVec (S.1.mulVec (-Pi.single s₄ 1))) s₂ = 1
    rw [Matrix.mulVec_neg, hS_mulVec s₄, if_neg hs4_ne1, if_neg hs4_ne2]
    rw [Matrix.mulVec_neg, hA₀_mulVec s₄, hupd4, hs4_0, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
    simp
  linarith

-- Complex eigenbasis for tensorSO2
private def wVec {l : ℕ} (β : Fin l → ℝ) (s : Fin l → Fin 2) : ℂ :=
  ∏ k : Fin l, if s k = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I

private def wOne {l : ℕ} : (Fin l → Fin 2) → ℂ := wVec (fun _ => 1)

private def cVec (l : ℕ) (s : Fin l → Fin 2) : ℝ := (wOne s).re
private def dVec (l : ℕ) (s : Fin l → Fin 2) : ℝ := (wOne s).im

private lemma normSq_wOne {l : ℕ} (s : Fin l → Fin 2) :
    (cVec l s) ^ 2 + (dVec l s) ^ 2 = 1 := by
  have h : Complex.normSq (wOne s) = 1 := by
    simp only [wOne, wVec, map_prod]
    refine Finset.prod_eq_one fun k _ => ?_
    split_ifs <;> simp
  simpa [cVec, dVec, Complex.normSq_apply, sq] using h

private lemma sum_wOne_sq {l : ℕ} (hl : 1 ≤ l) :
    ∑ s : Fin l → Fin 2, (wOne s) ^ 2 = 0 := by
  have h : ∑ s : Fin l → Fin 2, (wOne s) ^ 2 =
      ∏ k : Fin l, ∑ r : Fin 2, (if r = 0 then (1 : ℂ) else -Complex.I) ^ 2 := by
    rw [Fintype.prod_sum]
    congr 1; ext s
    simp only [wOne, wVec, Complex.ofReal_one, neg_one_mul, Finset.prod_pow]
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hl⟩ : Fin l)) ?_
  simp [Fin.sum_univ_two]

private lemma cd_dots {l : ℕ} (hl : 1 ≤ l) :
    dotProduct (cVec l) (cVec l) = (2 : ℝ) ^ (l - 1) ∧
    dotProduct (dVec l) (dVec l) = (2 : ℝ) ^ (l - 1) ∧
    dotProduct (cVec l) (dVec l) = 0 := by
  have hsum : dotProduct (cVec l) (cVec l) + dotProduct (dVec l) (dVec l) = (2 : ℝ) ^ l := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    have h1 : ∀ s : Fin l → Fin 2, cVec l s * cVec l s + dVec l s * dVec l s = 1 := by
      intro s; simpa [sq] using normSq_wOne s
    simp [h1]
  have hsq : ∑ s : Fin l → Fin 2, (wOne s) ^ 2 = 0 := sum_wOne_sq hl
  have hre : dotProduct (cVec l) (cVec l) - dotProduct (dVec l) (dVec l) = 0 := by
    have h0 : (∑ s : Fin l → Fin 2, (wOne s) ^ 2).re = 0 := by rw [hsq]; rfl
    rw [Complex.re_sum] at h0
    rw [← h0]
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [cVec, dVec, sq, Complex.mul_re]
  have him : 2 * dotProduct (cVec l) (dVec l) = 0 := by
    have h0 : (∑ s : Fin l → Fin 2, (wOne s) ^ 2).im = 0 := by rw [hsq]; rfl
    rw [Complex.im_sum] at h0
    rw [← h0]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [cVec, dVec, sq, Complex.mul_im]; ring
  have h2pow : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
    cases l with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma kronMat_mulVec_wVec {l : ℕ} (A : Fin l → SO (Fin 2)) (β : Fin l → ℝ)
    (hβ : ∀ k, β k ^ 2 = 1) :
    ((kronMat (fun k => (A k).1)).map Complex.ofReal).mulVec (wVec β) =
      (∏ k : Fin l, (((A k).1 0 0 : ℂ) +
        (β k : ℂ) * ((A k).1 1 0 : ℂ) * Complex.I)) • wVec β := by
  ext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kronMat, Matrix.of_apply, wVec,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod]
  trans ∑ t : Fin l → Fin 2, ∏ k : Fin l,
      (((A k).1 (s k) (t k) : ℂ) *
        if t k = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I)
  · congr 1; ext t; rw [Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k r => ((A k).1 (s k) r : ℂ) *
      if r = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I), ← Finset.prod_mul_distrib]
  congr 1; ext k
  have hA := (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp (A k).2
  have hβc : (β k : ℂ) ^ 2 = 1 := by exact_mod_cast hβ k
  rw [Fin.sum_univ_two]
  generalize s k = a
  fin_cases a
  · simp only [Fin.zero_eta, ↓reduceIte, Fin.one_eq_zero_iff, mul_one]
    rw [hA.2.1]
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.one_eq_zero_iff, ↓reduceIte, mul_one]
    rw [← hA.1]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      ((A k).1 1 0 : ℂ) + ((A k).1 0 0 : ℂ) * (-(β k : ℂ) * Complex.I)
          = ((A k).1 1 0 : ℂ) * 1 - ((A k).1 0 0 : ℂ) * (β k : ℂ) * Complex.I := by ring
      _ = ((A k).1 1 0 : ℂ) * (β k : ℂ) ^ 2 - ((A k).1 0 0 : ℂ) * (β k : ℂ) * Complex.I := by rw [hβc]
      _ = (((A k).1 0 0 : ℂ) + (β k : ℂ) * ((A k).1 1 0 : ℂ) * Complex.I) *
          (-(β k : ℂ) * Complex.I) := by
          linear_combination ((A k).1 1 0 : ℂ) * (β k : ℂ) ^ 2 * hI

private lemma tensorSO2_comm_planeRot {l : ℕ} (_hl : 1 ≤ l) (t : ℝ) :
    let sc : ℝ := (Real.sqrt ((2 : ℝ) ^ (l - 1)))⁻¹
    let u₁ : (Fin l → Fin 2) → ℝ := sc • cVec l
    let u₂ : (Fin l → Fin 2) → ℝ := sc • dVec l
    ∀ A : Fin l → SO (Fin 2),
      let M := kronMat (fun k => (A k).1)
      M * planeRotMat u₁ u₂ t = planeRotMat u₁ u₂ t * M := by
  intro sc u₁ u₂ A M
  have hM_orth : M * Mᵀ = 1 := by
    dsimp only [M]
    rw [kronMat_transpose, ← kronMat_mul]
    rw [show (fun k : Fin l => (A k).1 * (A k).1ᵀ) = fun _ => 1 by
      funext k
      exact (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp (A k).2).1]
    exact kronMat_one
  let z : ℂ := ∏ k : Fin l, (((A k).1 0 0 : ℂ) + ((A k).1 1 0 : ℂ) * Complex.I)
  have hz_norm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by
      dsimp only [z]
      rw [map_prod]
      refine Finset.prod_eq_one fun k _ => ?_
      have hA := (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp (A k).2
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hsq : ((A k).1 0 1) ^ 2 = ((A k).1 1 0) ^ 2 := by rw [hA.2.1]; ring
      nlinarith [hA.2.2, hsq]
    simpa [Complex.normSq_apply, sq] using hns
  have hw := kronMat_mulVec_wVec A (fun _ => 1) (fun _ => by norm_num)
  have hMc : M.mulVec (cVec l) = z.re • cVec l - z.im • dVec l := by
    ext s
    have hs := congrArg Complex.re (congrFun hw s)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_one, one_mul] at hs
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cVec, dVec]
    simpa [z, wOne] using hs
  have hMd : M.mulVec (dVec l) = z.im • cVec l + z.re • dVec l := by
    ext s
    have hs := congrArg Complex.im (congrFun hw s)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.ofReal_one, one_mul] at hs
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cVec, dVec]
    simpa [z, wOne, add_comm] using hs
  have hMu1 : M.mulVec u₁ = z.re • u₁ - z.im • u₂ := by
    ext s
    have h1 := congrFun (Matrix.mulVec_smul M sc (cVec l)) s
    have h2 := congrFun hMc s
    simp only [u₁, u₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hMu2 : M.mulVec u₂ = z.im • u₁ + z.re • u₂ := by
    ext s
    have h1 := congrFun (Matrix.mulVec_smul M sc (dVec l)) s
    have h2 := congrFun hMd s
    simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hvecMulVec : ∀ v w : (Fin l → Fin 2) → ℝ,
      M * Matrix.vecMulVec v w * Mᵀ = Matrix.vecMulVec (M.mulVec v) (M.mulVec w) := by
    intro v w
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hMP : M * planeProj u₁ u₂ * Mᵀ = planeProj u₁ u₂ := by
    simp only [planeProj, mul_add, add_mul, hvecMulVec, hMu1, hMu2]
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (u₁ i * u₁ j + u₂ i * u₂ j) * hz_norm
  have hMJ : M * planeSkew u₁ u₂ * Mᵀ = planeSkew u₁ u₂ := by
    simp only [planeSkew, mul_sub, sub_mul, hvecMulVec, hMu1, hMu2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (u₂ i * u₁ j - u₁ i * u₂ j) * hz_norm
  have hconj : M * planeRotMat u₁ u₂ t * Mᵀ = planeRotMat u₁ u₂ t := by
    simp only [planeRotMat, mul_add, add_mul, mul_one, hM_orth, mul_smul_comm, smul_mul_assoc,
      hMP, hMJ]
  calc
    M * planeRotMat u₁ u₂ t = M * planeRotMat u₁ u₂ t * 1 := (Matrix.mul_one _).symm
    _ = M * planeRotMat u₁ u₂ t * (Mᵀ * M) := by
      have hMtM : Mᵀ * M = 1 := by
        dsimp only [M]
        rw [kronMat_transpose, ← kronMat_mul]
        rw [show (fun k : Fin l => (A k).1ᵀ * (A k).1) = fun _ => 1 by
          funext k
          exact (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp (A k).2).1]
        exact kronMat_one
      rw [hMtM]
    _ = (M * planeRotMat u₁ u₂ t * Mᵀ) * M := by simp only [Matrix.mul_assoc]
    _ = planeRotMat u₁ u₂ t * M := by rw [hconj]

private lemma planeRot_pi_not_mem_tensorSO2 {l : ℕ} (hl : 3 ≤ l) :
    let sc : ℝ := (Real.sqrt ((2 : ℝ) ^ (l - 1)))⁻¹
    let u₁ : (Fin l → Fin 2) → ℝ := sc • cVec l
    let u₂ : (Fin l → Fin 2) → ℝ := sc • dVec l
    ¬ ∃ A : Fin l → SO (Fin 2),
      planeRotMat u₁ u₂ Real.pi = kronMat (fun k => (A k).1) := by
  intro sc u₁ u₂
  rintro ⟨A, hA⟩
  have hsc_sq : sc ^ 2 = ((2 : ℝ) ^ (l - 1))⁻¹ := by
    dsimp only [sc]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h2pow : (2 : ℂ) * ((2 : ℂ) ^ (l - 1)) = (2 : ℂ) ^ l := by
    cases l with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have heig_rot : ∀ β : Fin l → ℝ,
      (((planeRotMat u₁ u₂ Real.pi).map Complex.ofReal).mulVec (wVec β)) (fun _ => 0) =
        1 - ((2 : ℂ) ^ (l - 1))⁻¹ * ((∏ k : Fin l, (1 + (β k : ℂ))) + (∏ k : Fin l, (1 - (β k : ℂ)))) := by
    intro β
    have hP_entry : ∀ i j : Fin l → Fin 2,
        ((planeProj u₁ u₂ i j : ℝ) : ℂ) =
          (2 : ℂ)⁻¹ * ((2 : ℂ) ^ (l - 1))⁻¹ * (wOne i * star (wOne j) + star (wOne i) * wOne j) := by
      intro i j
      simp only [planeProj, Matrix.add_apply, Matrix.vecMulVec_apply, u₁, u₂, Pi.smul_apply,
        smul_eq_mul]
      have hsc_eq : sc * cVec l i * (sc * cVec l j) + sc * dVec l i * (sc * dVec l j) =
          sc ^ 2 * (cVec l i * cVec l j + dVec l i * dVec l j) := by ring
      rw [hsc_eq, hsc_sq]
      push_cast
      have hcd : ((cVec l i : ℂ) * (cVec l j : ℂ) + (dVec l i : ℂ) * (dVec l j : ℂ)) =
          (2 : ℂ)⁻¹ * (wOne i * star (wOne j) + star (wOne i) * wOne j) := by
        have h1 : wOne i = (cVec l i : ℂ) + (dVec l i : ℂ) * Complex.I := (Complex.re_add_im _).symm
        have h2 : wOne j = (cVec l j : ℂ) + (dVec l j : ℂ) * Complex.I := (Complex.re_add_im _).symm
        have h1s : star (wOne i) = (cVec l i : ℂ) - (dVec l i : ℂ) * Complex.I := by
          rw [h1]; simp [sub_eq_add_neg]
        have h2s : star (wOne j) = (cVec l j : ℂ) - (dVec l j : ℂ) * Complex.I := by
          rw [h2]; simp [sub_eq_add_neg]
        rw [h1s, h2s, h1, h2]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (dVec l i : ℂ) * (dVec l j : ℂ) * hI
      rw [hcd]; ring
    have hw0 : wOne (fun _ : Fin l => (0 : Fin 2)) = 1 := by simp [wOne, wVec]
    have hwb0 : wVec β (fun _ : Fin l => (0 : Fin 2)) = 1 := by simp [wVec]
    have hdot1 : ∑ j : Fin l → Fin 2, star (wOne j) * wVec β j = ∏ k : Fin l, (1 + (β k : ℂ)) := by
      trans ∑ j : Fin l → Fin 2, ∏ k : Fin l,
          ((if j k = 0 then (1 : ℂ) else Complex.I) * (if j k = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I))
      · congr 1; ext j
        simp only [wOne, wVec, star_prod]
        rw [← Finset.prod_mul_distrib]
        congr 1; ext k; split_ifs <;> simp
      rw [← Fintype.prod_sum (fun k r =>
          (if r = 0 then (1 : ℂ) else Complex.I) * (if r = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I))]
      congr 1; ext k
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide]
      linear_combination -(β k : ℂ) * Complex.I_sq
    have hdot2 : ∑ j : Fin l → Fin 2, wOne j * wVec β j = ∏ k : Fin l, (1 - (β k : ℂ)) := by
      trans ∑ j : Fin l → Fin 2, ∏ k : Fin l,
          ((if j k = 0 then (1 : ℂ) else -Complex.I) * (if j k = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I))
      · congr 1; ext j
        simp only [wOne, wVec]
        rw [← Finset.prod_mul_distrib]
        congr 1; ext k; split_ifs <;> simp
      rw [← Fintype.prod_sum (fun k r =>
          (if r = 0 then (1 : ℂ) else -Complex.I) * (if r = 0 then (1 : ℂ) else -(β k : ℂ) * Complex.I))]
      congr 1; ext k
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide]
      linear_combination (β k : ℂ) * Complex.I_sq
    have hrotpi : (planeRotMat u₁ u₂ Real.pi).map Complex.ofReal =
        1 - (2 : ℂ) • (planeProj u₁ u₂).map Complex.ofReal := by
      ext i j
      simp only [planeRotMat, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, Matrix.map_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul]
      have hneg2 : ((-1 - 1 : ℝ) : ℂ) = -2 := by norm_num
      rw [hneg2]
      split_ifs <;> simp [sub_eq_add_neg]
    rw [hrotpi, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwb0, Matrix.mulVec, dotProduct,
      Matrix.map_apply]
    have hsumP : 2 * ∑ j : Fin l → Fin 2, ((planeProj u₁ u₂ (fun _ => 0) j : ℝ) : ℂ) * wVec β j =
        ((2 : ℂ) ^ (l - 1))⁻¹ * ((∏ k : Fin l, (1 + (β k : ℂ))) + (∏ k : Fin l, (1 - (β k : ℂ)))) := by
      simp only [hP_entry, hw0, star_one, one_mul, mul_assoc, ← Finset.mul_sum, add_mul,
        Finset.sum_add_distrib, hdot1, hdot2]
      ring
    rw [hsumP]
  have heig_kron : ∀ β : Fin l → ℝ, (∀ k, β k ^ 2 = 1) →
      (((planeRotMat u₁ u₂ Real.pi).map Complex.ofReal).mulVec (wVec β)) (fun _ => 0) =
        ∏ k : Fin l, (((A k).1 0 0 : ℂ) + (β k : ℂ) * ((A k).1 1 0 : ℂ) * Complex.I) := by
    intro β hβ
    rw [hA, kronMat_mulVec_wVec A β hβ]
    simp [wVec]
  let k0 : Fin l := ⟨0, by omega⟩
  let k1 : Fin l := ⟨1, by omega⟩
  let k2 : Fin l := ⟨2, by omega⟩
  let β₁ : Fin l → ℝ := fun _ => 1
  let β₂ : Fin l → ℝ := fun k => if k = k1 then -1 else 1
  let β₃ : Fin l → ℝ := fun k => if k = k0 then -1 else 1
  let β₄ : Fin l → ℝ := fun k => if k = k0 ∨ k = k1 then -1 else 1
  have hβ1 : ∀ k, β₁ k ^ 2 = 1 := fun _ => by norm_num [β₁]
  have hβ2 : ∀ k, β₂ k ^ 2 = 1 := fun k => by dsimp only [β₂]; split_ifs <;> norm_num
  have hβ3 : ∀ k, β₃ k ^ 2 = 1 := fun k => by dsimp only [β₃]; split_ifs <;> norm_num
  have hβ4 : ∀ k, β₄ k ^ 2 = 1 := fun k => by dsimp only [β₄]; split_ifs <;> norm_num
  let lam : (Fin l → ℝ) → ℂ := fun β =>
    ∏ k : Fin l, (((A k).1 0 0 : ℂ) + (β k : ℂ) * ((A k).1 1 0 : ℂ) * Complex.I)
  have hlam1 : lam β₁ = -1 := by
    dsimp only [lam]
    rw [← heig_kron β₁ hβ1, heig_rot β₁]
    have hp1 : ∏ _k : Fin l, (1 + (1 : ℂ)) = (2 : ℂ) ^ l := by
      simp [show (1 : ℂ) + 1 = 2 by norm_num]
    have hp2 : ∏ _k : Fin l, (1 - (1 : ℂ)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (by norm_num)
    simp only [β₁, Complex.ofReal_one, hp1, hp2, add_zero]
    rw [← h2pow]
    have hne : (2 : ℂ) ^ (l - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
    norm_num
  have hlam_one : ∀ β : Fin l → ℝ, (∀ k, β k ^ 2 = 1) →
      (∃ i, β i = -1) → (∃ j, β j = 1) → lam β = 1 := by
    intro β hβ ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only [lam]
    rw [← heig_kron β hβ, heig_rot β]
    have hp1 : ∏ k : Fin l, (1 + (β k : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hp2 : ∏ k : Fin l, (1 - (β k : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [hp1, hp2]
  have hlam2 : lam β₂ = 1 :=
    hlam_one β₂ hβ2 ⟨k1, by simp [β₂]⟩ ⟨k0, by simp [β₂, k0, k1, Fin.ext_iff]⟩
  have hlam3 : lam β₃ = 1 :=
    hlam_one β₃ hβ3 ⟨k0, by simp [β₃]⟩ ⟨k1, by simp [β₃, k0, k1, Fin.ext_iff]⟩
  have hlam4 : lam β₄ = 1 :=
    hlam_one β₄ hβ4 ⟨k0, by simp [β₄]⟩ ⟨k2, by simp [β₄, k0, k1, k2, Fin.ext_iff]⟩
  have hprod_eq : lam β₁ * lam β₄ = lam β₂ * lam β₃ := by
    dsimp only [lam]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1; ext k
    by_cases hk0 : k = k0
    · subst hk0
      have h01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      simp [β₁, β₂, β₃, β₄, h01]
    · by_cases hk1 : k = k1
      · subst hk1
        simp only [β₁, β₂, β₃, β₄, hk0, ↓reduceIte, or_true]
        push_cast; ring
      · simp [β₁, β₂, β₃, β₄, hk0, hk1]
  rw [hlam1, hlam2, hlam3, hlam4] at hprod_eq
  norm_num at hprod_eq

end OMA.S_mo_486625_Proof

theorem OMA.solution : type_of% @OMA.S_mo_486625.main := by
  intro l hl
  rintro ⟨H, hH_closed, hH_ne_top, hH_max, hH_conn⟩
  open OMA.S_mo_486625 OMA.S_mo_486625_Proof in
  let _ : IsTopologicalGroup (SO (Fin l → Fin 2)) := isTopologicalGroup_SO (Fin l → Fin 2)
  have hl1 : 1 ≤ l := by omega
  have hl2 : 2 ≤ l := by omega
  have hH_le_norm : H ≤ Subgroup.normalizer (tensorSO2Set l) :=
    connectedComponentIn_le_normalizer H (tensorSO2Set l) hH_conn
  have hnorm_closed : IsClosed (Subgroup.normalizer (tensorSO2Set l) : Set (SO (Fin l → Fin 2))) :=
    setNormalizer_isClosed (tensorSO2Set l) (tensorSO2Set_isClosed l)
  have hnorm_ne_top : Subgroup.normalizer (tensorSO2Set l) ≠ ⊤ :=
    normalizer_ne_top hl2
  have hH_eq_norm : H = Subgroup.normalizer (tensorSO2Set l) := by
    rcases hH_max (Subgroup.normalizer (tensorSO2Set l)) hnorm_closed hH_le_norm with h | h
    · exact h.symm
    · exact absurd h hnorm_ne_top
  let sc : ℝ := (Real.sqrt ((2 : ℝ) ^ (l - 1)))⁻¹
  let u₁ : (Fin l → Fin 2) → ℝ := sc • cVec l
  let u₂ : (Fin l → Fin 2) → ℝ := sc • dVec l
  have hdots := cd_dots hl1
  have hsc_sq : sc ^ 2 = ((2 : ℝ) ^ (l - 1))⁻¹ := by
    dsimp only [sc]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hu11 : dotProduct u₁ u₁ = 1 := by
    simp only [u₁, dotProduct_smul, smul_dotProduct, smul_eq_mul, hdots.1]
    have hpos : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
    calc sc * (sc * (2 : ℝ) ^ (l - 1)) = sc ^ 2 * (2 : ℝ) ^ (l - 1) := by ring
      _ = ((2 : ℝ) ^ (l - 1))⁻¹ * (2 : ℝ) ^ (l - 1) := by rw [hsc_sq]
      _ = 1 := inv_mul_cancel₀ hpos
  have hu22 : dotProduct u₂ u₂ = 1 := by
    simp only [u₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, hdots.2.1]
    have hpos : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
    calc sc * (sc * (2 : ℝ) ^ (l - 1)) = sc ^ 2 * (2 : ℝ) ^ (l - 1) := by ring
      _ = ((2 : ℝ) ^ (l - 1))⁻¹ * (2 : ℝ) ^ (l - 1) := by rw [hsc_sq]
      _ = 1 := inv_mul_cancel₀ hpos
  have hu12 : dotProduct u₁ u₂ = 0 := by
    simp only [u₁, u₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, hdots.2.2, mul_zero]
  let γ : ℝ → SO (Fin l → Fin 2) := planeRot u₁ u₂ hu11 hu22 hu12
  have hγ_cont : Continuous γ := continuous_planeRot u₁ u₂ hu11 hu22 hu12
  have hγ_mem_H : ∀ t : ℝ, γ t ∈ H := by
    intro t
    rw [hH_eq_norm]
    change ∀ x, x ∈ tensorSO2Set l ↔ γ t * x * (γ t)⁻¹ ∈ tensorSO2Set l
    intro x
    have hcomm_with : ∀ y : SO (Fin l → Fin 2), y ∈ tensorSO2Set l → γ t * y = y * γ t := by
      rintro y ⟨A, hA⟩
      apply Subtype.ext
      change planeRotMat u₁ u₂ t * y.1 = y.1 * planeRotMat u₁ u₂ t
      rw [hA]
      exact (tensorSO2_comm_planeRot hl1 t A).symm
    constructor
    · intro hx
      have hc := hcomm_with x hx
      have heq : γ t * x * (γ t)⁻¹ = x := by rw [hc, mul_inv_cancel_right]
      rwa [heq]
    · intro hx
      have hcomm_inv : ∀ y : SO (Fin l → Fin 2), y ∈ tensorSO2Set l → (γ t)⁻¹ * y * γ t = y := by
        intro y hy
        have := hcomm_with y hy
        calc (γ t)⁻¹ * y * γ t = (γ t)⁻¹ * (γ t * y) := by rw [mul_assoc, ← this]
          _ = y := by group
      have := hcomm_inv (γ t * x * (γ t)⁻¹) hx
      have hcalc : (γ t)⁻¹ * (γ t * x * (γ t)⁻¹) * γ t = x := by group
      rw [hcalc] at this
      rwa [this]
  have hγ_sub : Set.range γ ⊆ (H : Set (SO (Fin l → Fin 2))) := by
    rintro _ ⟨t, rfl⟩; exact hγ_mem_H t
  have hγ_pre : IsPreconnected (Set.range γ) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image γ hγ_cont.continuousOn
  have h1_mem : (1 : SO (Fin l → Fin 2)) ∈ Set.range γ :=
    ⟨0, by apply Subtype.ext; simp [γ, planeRot, planeRotMat]⟩
  have hpi_conn : γ Real.pi ∈ connectedComponentIn (H : Set (SO (Fin l → Fin 2))) 1 :=
    (hγ_pre.subset_connectedComponentIn h1_mem hγ_sub) ⟨Real.pi, rfl⟩
  rw [hH_conn] at hpi_conn
  rcases hpi_conn with ⟨A, hA⟩
  exact planeRot_pi_not_mem_tensorSO2 hl ⟨A, hA⟩

end
