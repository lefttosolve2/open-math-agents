import OMAStatements.S_mo_27652
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace Mo27652Proof

open OMA.S_mo_27652
open Matrix

abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

/-! ### Section 1: Plucker Zariski topology and closedness criteria -/

private lemma pluckerMinor_change {n d : ℕ}
    (v v' : Fin d → Mat n) (P : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i, v' i = ∑ k, P i k • v k) (I : PluckerIndex n d) :
    pluckerMinor v' I = P.det * pluckerMinor v I := by
  unfold pluckerMinor
  have hmat : Matrix.of (fun i j : Fin d => v' i (I j).1 (I j).2) =
      P * Matrix.of (fun i j : Fin d => v i (I j).1 (I j).2) := by
    ext i j
    simp [h i, Matrix.mul_apply, Matrix.sum_apply]
  change (Matrix.of fun i j : Fin d => v' i (I j).1 (I j).2).det = _
  rw [hmat, Matrix.det_mul]; rfl

private lemma eval_homog_scale {σ : Type*} (F : MvPolynomial σ ℂ) {m : ℕ}
    (hF : F.IsHomogeneous m) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (fun i => c * x i) F = c ^ m * MvPolynomial.eval x F := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hdeg : ∑ i ∈ s.support, s i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF (MvPolynomial.mem_support_iff.mp hs)
  have hprod : (∏ i ∈ s.support, (c * x i) ^ s i) =
      c ^ m * ∏ i ∈ s.support, x i ^ s i := by
    rw [← hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [mul_pow]
  rw [hprod]
  ring

private lemma exists_frame {n d : ℕ} (W : Grassmannian n d) :
    ∃ v : Fin d → Mat n, LinearIndependent ℂ v ∧
      Submodule.span ℂ (Set.range v) = W.1 := by
  let b : Module.Basis (Fin d) ℂ W.1 := Module.finBasisOfFinrankEq ℂ W.1 W.2
  refine ⟨fun i => (b i).1, ?_, ?_⟩
  · exact b.linearIndependent.map' W.1.subtype W.1.ker_subtype
  · have h1 : Submodule.map W.1.subtype (Submodule.span ℂ (Set.range b)) =
        Submodule.map W.1.subtype ⊤ := by
      rw [b.span_eq]
    rw [Submodule.map_span, ← Set.range_comp] at h1
    simpa [Function.comp_def, Submodule.map_subtype_top] using h1

private lemma isHomog_sum {α σ : Type*} {S : Finset α} {f : α → MvPolynomial σ ℂ} {m : ℕ}
    (h : ∀ a ∈ S, (f a).IsHomogeneous m) : (∑ a ∈ S, f a).IsHomogeneous m :=
  MvPolynomial.IsHomogeneous.sum S f m h

private lemma eval_eval₂_C {σ τ : Type*} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ)
    (G : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.eval₂ MvPolynomial.C f G) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) G := by
  rw [MvPolynomial.eval₂_eq, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [map_prod]

private lemma conj_inv_cancel {n : ℕ} (g A : Mat n) (hu : IsUnit g.det) :
    g * (g⁻¹ * A * g) * g⁻¹ = A := by
  calc
    g * (g⁻¹ * A * g) * g⁻¹ = (g * g⁻¹) * A * (g * g⁻¹) := by simp only [mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv g hu, one_mul, mul_one]

private lemma inv_conj_cancel {n : ℕ} (g A : Mat n) (hu : IsUnit g.det) :
    g⁻¹ * (g * A * g⁻¹) * g = A := by
  calc
    g⁻¹ * (g * A * g⁻¹) * g = (g⁻¹ * g) * A * (g⁻¹ * g) := by simp only [mul_assoc]
    _ = A := by rw [Matrix.nonsing_inv_mul g hu, one_mul, mul_one]

private lemma mat_eq_zero_of_rank_zero {n : ℕ} {A : Mat n} (h : A.rank = 0) : A = 0 := by
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  apply Matrix.ext_of_mulVec_single; intro j
  have hm : A.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hbot ▸ ⟨_, rfl⟩
  rw [Submodule.mem_bot] at hm
  simpa only [Matrix.mulVecLin_apply, Matrix.zero_mulVec] using hm

private lemma mem_span_of_smul_mem {n : ℕ} {S : Set (Mat n)} {t : ℂ} (ht : t ≠ 0) {A : Mat n}
    (h : t • A ∈ Submodule.span ℂ S) : A ∈ Submodule.span ℂ S := by
  have hm := Submodule.smul_mem (Submodule.span ℂ S) t⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at hm

private lemma linIndep_of_span_eq {n d : ℕ} (W : Grassmannian n d)
    (v : Fin d → Mat n) (hv : Submodule.span ℂ (Set.range v) = W.1) :
    LinearIndependent ℂ v := by
  let vW : Fin d → W.1 := fun i => ⟨v i, hv ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hliW : LinearIndependent ℂ vW := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · intro x _
      have hx : x.1 ∈ Submodule.span ℂ (Set.range v) := hv.symm ▸ x.2
      rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx with ⟨c, hc⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, Subtype.ext (by simpa [vW] using hc)⟩
    · rw [Fintype.card_fin, W.2]
  exact hliW.map' W.1.subtype W.1.ker_subtype

private lemma exists_change_matrix {n d : ℕ} (W : Grassmannian n d)
    (v v' : Fin d → Mat n)
    (hv : Submodule.span ℂ (Set.range v) = W.1)
    (hv' : Submodule.span ℂ (Set.range v') = W.1) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, P.det ≠ 0 ∧ ∀ i, v' i = ∑ k, P i k • v k := by
  have hmem : ∀ i, v' i ∈ Submodule.span ℂ (Set.range v) := fun i => by
    rw [hv, ← hv']
    exact Submodule.subset_span ⟨i, rfl⟩
  have hmem' : ∀ i, v i ∈ Submodule.span ℂ (Set.range v') := fun i => by
    rw [hv', ← hv]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose P0 hP using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem i)
  choose Q0 hQ using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem' i)
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of P0
  let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of Q0
  have hli : LinearIndependent ℂ v := linIndep_of_span_eq W v hv
  have hQP : Q * P = 1 := by
    ext i k
    have heq : ∑ m, ((Q * P) i m - (1 : Matrix (Fin d) (Fin d) ℂ) i m) • v m = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      calc
        ∑ m, (Q * P) i m • v m
            = ∑ j, Q0 i j • ∑ m, P0 j m • v m := by
              simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul, P, Q,
                Matrix.of_apply]
              exact Finset.sum_comm
        _ = ∑ j, Q0 i j • v' j := by simp_rw [hP]
        _ = v i := hQ i
        _ = ∑ m, (1 : Matrix (Fin d) (Fin d) ℂ) i m • v m := by
          simp [Matrix.one_apply, ite_smul]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ heq k)
  have hdet : P.det ≠ 0 := by
    intro h0
    have h1 : (Q * P).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hQP, Matrix.det_one] at h1
    exact one_ne_zero h1
  exact ⟨P, hdet, fun i => (hP i).symm⟩

private lemma pluckerZeroLocus_empty (n d : ℕ) :
    pluckerZeroLocus n d ∅ = Set.univ := by
  ext W
  simp [pluckerZeroLocus]

private lemma pluckerZeroLocus_one (n d : ℕ) :
    pluckerZeroLocus n d {(1 : MvPolynomial (PluckerIndex n d) ℂ)} = ∅ := by
  ext W
  simp only [pluckerZeroLocus, Set.mem_ofPred, Set.mem_singleton_iff, forall_eq,
    Set.mem_empty_iff_false, iff_false, not_forall]
  rcases exists_frame W with ⟨v, _, hv⟩
  exact ⟨v, hv, by simp⟩

private lemma pluckerZeroLocus_union (n d : ℕ)
    {S₁ S₂ : Set (MvPolynomial (PluckerIndex n d) ℂ)}
    (h₂ : IsHomogeneousSet S₂) :
    pluckerZeroLocus n d S₁ ∪ pluckerZeroLocus n d S₂ =
      pluckerZeroLocus n d {H | ∃ F ∈ S₁, ∃ G ∈ S₂, H = F * G} := by
  ext W
  constructor
  · rintro (hW | hW) _ ⟨F, hF, G, hG, rfl⟩ v hv
    · simp [hW F hF v hv]
    · simp [hW G hG v hv]
  · intro hW
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩
    simp only [pluckerZeroLocus, Set.mem_ofPred, not_forall] at h1 h2
    rcases h1 with ⟨F, hF, v₁, hv₁, hFv₁⟩
    rcases h2 with ⟨G, hG, v₂, hv₂, hGv₂⟩
    rcases h₂ G hG with ⟨m, hGm⟩
    rcases exists_change_matrix W v₁ v₂ hv₁ hv₂ with ⟨P, hPdet, hP⟩
    have hGv₁ : MvPolynomial.eval (pluckerMinor v₁) G ≠ 0 := by
      intro h0
      have heq : MvPolynomial.eval (pluckerMinor v₂) G =
          P.det ^ m * MvPolynomial.eval (pluckerMinor v₁) G := by
        have hpm : pluckerMinor v₂ = fun I => P.det * pluckerMinor v₁ I :=
          funext (pluckerMinor_change v₁ v₂ P hP)
        rw [hpm, eval_homog_scale G hGm]
      exact hGv₂ (by rw [heq, h0, mul_zero])
    have hFG : MvPolynomial.eval (pluckerMinor v₁) (F * G) = 0 :=
      hW (F * G) ⟨F, hF, G, hG, rfl⟩ v₁ hv₁
    rw [map_mul] at hFG
    exact mul_ne_zero hFv₁ hGv₁ hFG

private lemma pluckerZeroLocus_sUnion (n d : ℕ)
    (𝒜 : Set (Set (MvPolynomial (PluckerIndex n d) ℂ))) :
    pluckerZeroLocus n d (⋃₀ 𝒜) = ⋂ S ∈ 𝒜, pluckerZeroLocus n d S := by
  ext W
  simp only [pluckerZeroLocus, Set.mem_sUnion, Set.mem_ofPred, Set.mem_iInter]
  exact ⟨fun h S hS F hF v hv => h F ⟨S, hS, hF⟩ v hv,
    fun h F ⟨S, hS, hF⟩ v hv => h S hS F hF v hv⟩

private lemma isOpen_iff_plucker {n d : ℕ} (U : Set (Grassmannian n d)) :
    IsOpen U ↔ ∃ S : Set (MvPolynomial (PluckerIndex n d) ℂ),
      IsHomogeneousSet S ∧ U = (pluckerZeroLocus n d S)ᶜ := by
  let gen : Set (Set (Grassmannian n d)) :=
    {U | ∃ S, IsHomogeneousSet S ∧ U = (pluckerZeroLocus n d S)ᶜ}
  change TopologicalSpace.GenerateOpen gen U ↔ U ∈ gen
  constructor
  · intro hU
    induction hU with
    | basic V hV => exact hV
    | univ =>
      refine ⟨{1}, ?_, by rw [pluckerZeroLocus_one, Set.compl_empty]⟩
      rintro F rfl
      exact ⟨0, MvPolynomial.isHomogeneous_one (PluckerIndex n d) ℂ⟩
    | inter V₁ V₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, hS₁, rfl⟩
      rcases ih₂ with ⟨S₂, hS₂, rfl⟩
      refine ⟨{H | ∃ F ∈ S₁, ∃ G ∈ S₂, H = F * G}, ?_, ?_⟩
      · rintro _ ⟨F, hF, G, hG, rfl⟩
        rcases hS₁ F hF with ⟨m₁, hm₁⟩
        rcases hS₂ G hG with ⟨m₂, hm₂⟩
        exact ⟨m₁ + m₂, hm₁.mul hm₂⟩
      · rw [← Set.compl_union, pluckerZeroLocus_union n d hS₂]
    | sUnion 𝒰 _ ih =>
      choose S hShom hSeq using fun V (hV : V ∈ 𝒰) => ih V hV
      refine ⟨⋃₀ Set.range (fun p : 𝒰 => S p.1 p.2), ?_, ?_⟩
      · rintro F ⟨_, ⟨⟨V, hV⟩, rfl⟩, hF⟩
        exact hShom V hV F hF
      · rw [pluckerZeroLocus_sUnion]
        ext W
        simp only [Set.mem_sUnion, Set.mem_compl_iff, Set.mem_iInter, Set.mem_range,
          forall_exists_index, Subtype.exists]
        constructor
        · rintro ⟨V, hV, hWV⟩ hAll
          rw [hSeq V hV, Set.mem_compl_iff] at hWV
          exact hWV (hAll _ V hV rfl)
        · intro h
          rw [not_forall] at h
          rcases h with ⟨_, h⟩
          rw [not_forall] at h
          rcases h with ⟨V, h⟩
          rw [not_forall] at h
          rcases h with ⟨hV, h⟩
          rw [not_forall] at h
          rcases h with ⟨rfl, hWV⟩
          refine ⟨V, hV, ?_⟩
          rw [hSeq V hV]
          exact hWV
  · exact TopologicalSpace.GenerateOpen.basic U

private lemma isClosed_iff_plucker {n d : ℕ} (Z : Set (Grassmannian n d)) :
    IsClosed Z ↔ ∃ S : Set (MvPolynomial (PluckerIndex n d) ℂ),
      IsHomogeneousSet S ∧ Z = pluckerZeroLocus n d S := by
  rw [← isOpen_compl_iff, isOpen_iff_plucker]
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, compl_injective h⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS, rfl⟩

private lemma pluckerMinor2_eq {n : ℕ} (v : Fin 2 → Mat n) (p q : Fin n × Fin n) :
    pluckerMinor v ![p, q] = v 0 p.1 p.2 * v 1 q.1 q.2 - v 0 q.1 q.2 * v 1 p.1 p.2 := by
  change (Matrix.of fun i j : Fin 2 => v i (![p, q] j).1 (![p, q] j).2).det = _
  rw [Matrix.det_fin_two]; simp

private noncomputable def chartMat0 {n : ℕ} (I₀ : PluckerIndex n 2) (v : Fin 2 → Mat n) :
    Mat n :=
  Matrix.of fun a b => pluckerMinor v ![(a, b), I₀ 1]

private noncomputable def chartMat1 {n : ℕ} (I₀ : PluckerIndex n 2) (v : Fin 2 → Mat n) :
    Mat n :=
  Matrix.of fun a b => pluckerMinor v ![I₀ 0, (a, b)]

private lemma chartMat0_eq {n : ℕ} (I₀ : PluckerIndex n 2) (v : Fin 2 → Mat n) :
    chartMat0 I₀ v = v 1 (I₀ 1).1 (I₀ 1).2 • v 0 - v 0 (I₀ 1).1 (I₀ 1).2 • v 1 := by
  ext a b
  simp [chartMat0, pluckerMinor2_eq]
  ring

private lemma chartMat1_eq {n : ℕ} (I₀ : PluckerIndex n 2) (v : Fin 2 → Mat n) :
    chartMat1 I₀ v = v 0 (I₀ 0).1 (I₀ 0).2 • v 1 - v 1 (I₀ 0).1 (I₀ 0).2 • v 0 := by
  ext a b
  simp [chartMat1, pluckerMinor2_eq]
  ring

private lemma chartMat_mem {n : ℕ} {W : Submodule ℂ (Mat n)} (I₀ : PluckerIndex n 2)
    (v : Fin 2 → Mat n) (hv : Submodule.span ℂ (Set.range v) = W) :
    chartMat0 I₀ v ∈ W ∧ chartMat1 I₀ v ∈ W := by
  have h0 : v 0 ∈ W := hv ▸ Submodule.subset_span ⟨0, rfl⟩
  have h1 : v 1 ∈ W := hv ▸ Submodule.subset_span ⟨1, rfl⟩
  exact ⟨by rw [chartMat0_eq]; exact W.sub_mem (W.smul_mem _ h0) (W.smul_mem _ h1),
    by rw [chartMat1_eq]; exact W.sub_mem (W.smul_mem _ h1) (W.smul_mem _ h0)⟩

private lemma chartMat_span {n : ℕ} {W : Submodule ℂ (Mat n)} (I₀ : PluckerIndex n 2)
    (v : Fin 2 → Mat n) (hv : Submodule.span ℂ (Set.range v) = W)
    (hΔ : pluckerMinor v I₀ ≠ 0) :
    Submodule.span ℂ {chartMat0 I₀ v, chartMat1 I₀ v} = W := by
  have hΔeq : pluckerMinor v I₀ =
      v 0 (I₀ 0).1 (I₀ 0).2 * v 1 (I₀ 1).1 (I₀ 1).2 -
        v 0 (I₀ 1).1 (I₀ 1).2 * v 1 (I₀ 0).1 (I₀ 0).2 := by
    have hI : I₀ = ![I₀ 0, I₀ 1] := funext fun i => by fin_cases i <;> rfl
    conv_lhs => rw [hI]
    exact pluckerMinor2_eq v (I₀ 0) (I₀ 1)
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact (chartMat_mem I₀ v hv).1
    · exact (chartMat_mem I₀ v hv).2
  · rw [← hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let S := Submodule.span ℂ {chartMat0 I₀ v, chartMat1 I₀ v}
    have hc0 : chartMat0 I₀ v ∈ S := Submodule.subset_span (by simp)
    have hc1 : chartMat1 I₀ v ∈ S := Submodule.subset_span (by simp)
    have hid : ∀ k : Fin 2, pluckerMinor v I₀ • v k =
        v k (I₀ 0).1 (I₀ 0).2 • chartMat0 I₀ v +
          v k (I₀ 1).1 (I₀ 1).2 • chartMat1 I₀ v := by
      intro k
      ext a b
      fin_cases k <;> simp [hΔeq, chartMat0_eq, chartMat1_eq] <;> ring
    have hmem : pluckerMinor v I₀ • v i ∈ S := by
      rw [hid i]
      exact S.add_mem (S.smul_mem _ hc0) (S.smul_mem _ hc1)
    simpa [smul_smul, inv_mul_cancel₀ hΔ] using S.smul_mem (pluckerMinor v I₀)⁻¹ hmem

private lemma exists_nonzero_minor2 {n : ℕ} (v : Fin 2 → Mat n)
    (hli : LinearIndependent ℂ v) :
    ∃ I₀ : PluckerIndex n 2, pluckerMinor v I₀ ≠ 0 := by
  have hv0 : v 0 ≠ 0 := hli.ne_zero 0
  have hex0 : ∃ p : Fin n × Fin n, v 0 p.1 p.2 ≠ 0 := by
    by_contra hall
    exact hv0 (Matrix.ext fun a b => Classical.not_not.mp fun h => hall ⟨(a, b), h⟩)
  rcases hex0 with ⟨p, hp⟩
  have hne : v 0 p.1 p.2 • v 1 - v 1 p.1 p.2 • v 0 ≠ 0 := by
    intro h0
    have hrel : (-v 1 p.1 p.2) • v 0 + v 0 p.1 p.2 • v 1 = 0 := by
      rw [← h0]
      ext a b
      simp
      ring
    have hlin := Fintype.linearIndependent_iff.mp hli ![-v 1 p.1 p.2, v 0 p.1 p.2]
      (by simpa [Fin.sum_univ_two] using hrel) 1
    exact hp (by simpa using hlin)
  have hex1 : ∃ q : Fin n × Fin n,
      (v 0 p.1 p.2 • v 1 - v 1 p.1 p.2 • v 0) q.1 q.2 ≠ 0 := by
    by_contra hall
    have : v 0 p.1 p.2 • v 1 - v 1 p.1 p.2 • v 0 = 0 :=
      Matrix.ext fun a b => Classical.not_not.mp fun h => hall ⟨(a, b), h⟩
    exact hne this
  rcases hex1 with ⟨q, hq⟩
  refine ⟨![p, q], ?_⟩
  rw [pluckerMinor2_eq]
  intro h0
  apply hq
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination h0

private def det3 {R : Type*} [CommRing R] (r₀ r₁ r₂ : Fin 3 → R) : R :=
  r₀ 0 * (r₁ 1 * r₂ 2 - r₁ 2 * r₂ 1) -
  r₀ 1 * (r₁ 0 * r₂ 2 - r₁ 2 * r₂ 0) +
  r₀ 2 * (r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0)

private lemma mem_span_pair_iff_det3 {n : ℕ} (A B M : Mat n)
    (hΔ : ∃ I₀ : PluckerIndex n 2, pluckerMinor ![A, B] I₀ ≠ 0) :
    M ∈ Submodule.span ℂ ({A, B} : Set (Mat n)) ↔
      ∀ J : Fin 3 → Fin n × Fin n,
        det3 (fun j => A (J j).1 (J j).2) (fun j => B (J j).1 (J j).2)
          (fun j => M (J j).1 (J j).2) = 0 := by
  constructor
  · intro hM J
    rcases Submodule.mem_span_pair.mp hM with ⟨c, d, rfl⟩
    simp only [det3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    rcases hΔ with ⟨I₀, hI₀⟩
    let p := I₀ 0
    let q := I₀ 1
    let Δ := A p.1 p.2 * B q.1 q.2 - A q.1 q.2 * B p.1 p.2
    have hΔne : Δ ≠ 0 := by
      have hI : I₀ = ![p, q] := funext fun i => by fin_cases i <;> rfl
      have hΔeq : pluckerMinor ![A, B] I₀ = Δ := by
        conv_lhs => rw [hI]
        simp [pluckerMinor2_eq, Δ]
      exact hΔeq ▸ hI₀
    let c := Δ⁻¹ * (M p.1 p.2 * B q.1 q.2 - M q.1 q.2 * B p.1 p.2)
    let d := Δ⁻¹ * (A p.1 p.2 * M q.1 q.2 - A q.1 q.2 * M p.1 p.2)
    rw [Submodule.mem_span_pair]
    refine ⟨c, d, ?_⟩
    ext a b
    have h3 : det3 (fun j => A (![p, q, (a, b)] j).1 (![p, q, (a, b)] j).2)
        (fun j => B (![p, q, (a, b)] j).1 (![p, q, (a, b)] j).2)
        (fun j => M (![p, q, (a, b)] j).1 (![p, q, (a, b)] j).2) = 0 := hdet ![p, q, (a, b)]
    have hJ0 : (![p, q, (a, b)] : Fin 3 → Fin n × Fin n) 0 = p := rfl
    have hJ1 : (![p, q, (a, b)] : Fin 3 → Fin n × Fin n) 1 = q := rfl
    have hJ2 : (![p, q, (a, b)] : Fin 3 → Fin n × Fin n) 2 = (a, b) := rfl
    dsimp only [det3] at h3
    rw [hJ0, hJ1, hJ2] at h3
    have hmul : Δ * M a b =
        (M p.1 p.2 * B q.1 q.2 - M q.1 q.2 * B p.1 p.2) * A a b +
          (A p.1 p.2 * M q.1 q.2 - A q.1 q.2 * M p.1 p.2) * B a b := by
      dsimp only [Δ]; linear_combination h3
    change c * A a b + d * B a b = M a b
    apply mul_left_cancel₀ hΔne
    calc
      Δ * (c * A a b + d * B a b)
          = (Δ * Δ⁻¹) * ((M p.1 p.2 * B q.1 q.2 - M q.1 q.2 * B p.1 p.2) * A a b +
              (A p.1 p.2 * M q.1 q.2 - A q.1 q.2 * M p.1 p.2) * B a b) := by
            dsimp only [c, d]; ring
      _ = Δ * M a b := by rw [mul_inv_cancel₀ hΔne, one_mul, hmul]

private lemma det3_isHomog {σ : Type*} {d₀ d₁ d₂ : ℕ}
    (r₀ r₁ r₂ : Fin 3 → MvPolynomial σ ℂ)
    (h₀ : ∀ j, (r₀ j).IsHomogeneous d₀)
    (h₁ : ∀ j, (r₁ j).IsHomogeneous d₁)
    (h₂ : ∀ j, (r₂ j).IsHomogeneous d₂) :
    (det3 r₀ r₁ r₂).IsHomogeneous (d₀ + d₁ + d₂) := by
  have sub2 : ∀ i j : Fin 3, (r₁ i * r₂ j - r₁ j * r₂ i).IsHomogeneous (d₁ + d₂) :=
    fun i j => ((h₁ i).mul (h₂ j)).sub ((h₁ j).mul (h₂ i))
  have t : ∀ k i j : Fin 3, (r₀ k * (r₁ i * r₂ j - r₁ j * r₂ i)).IsHomogeneous (d₀ + d₁ + d₂) :=
    fun k i j => by simpa [add_assoc] using (h₀ k).mul (sub2 i j)
  exact ((t 0 1 2).sub (t 1 0 2)).add (t 2 0 1)

private lemma det3_zero_of_dep {n : ℕ} (A B M : Mat n) (c d : ℂ) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hrel : c • A + d • B = 0) (J : Fin 3 → Fin n × Fin n) :
    det3 (fun j => A (J j).1 (J j).2) (fun j => B (J j).1 (J j).2)
      (fun j => M (J j).1 (J j).2) = 0 := by
  dsimp only [det3]
  have hr : ∀ j : Fin 3, c * A (J j).1 (J j).2 + d * B (J j).1 (J j).2 = 0 := fun j => by
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      congr_fun (congr_fun hrel (J j).1) (J j).2
  rcases hcd with hc | hd
  · apply mul_left_cancel₀ hc; rw [mul_zero]
    linear_combination
      (B (J 1).1 (J 1).2 * M (J 2).1 (J 2).2 - B (J 2).1 (J 2).2 * M (J 1).1 (J 1).2) * hr 0 -
      (B (J 0).1 (J 0).2 * M (J 2).1 (J 2).2 - B (J 2).1 (J 2).2 * M (J 0).1 (J 0).2) * hr 1 +
      (B (J 0).1 (J 0).2 * M (J 1).1 (J 1).2 - B (J 1).1 (J 1).2 * M (J 0).1 (J 0).2) * hr 2
  · apply mul_left_cancel₀ hd; rw [mul_zero]
    linear_combination
      -(A (J 1).1 (J 1).2 * M (J 2).1 (J 2).2 - A (J 2).1 (J 2).2 * M (J 1).1 (J 1).2) * hr 0 +
      (A (J 0).1 (J 0).2 * M (J 2).1 (J 2).2 - A (J 2).1 (J 2).2 * M (J 0).1 (J 0).2) * hr 1 -
      (A (J 0).1 (J 0).2 * M (J 1).1 (J 1).2 - A (J 1).1 (J 1).2 * M (J 0).1 (J 0).2) * hr 2

private noncomputable def chartPoly0 {n : ℕ} (I₀ : PluckerIndex n 2) :
    Matrix (Fin n) (Fin n) (MvPolynomial (PluckerIndex n 2) ℂ) :=
  Matrix.of fun a b => MvPolynomial.X ![(a, b), I₀ 1]

private noncomputable def chartPoly1 {n : ℕ} (I₀ : PluckerIndex n 2) :
    Matrix (Fin n) (Fin n) (MvPolynomial (PluckerIndex n 2) ℂ) :=
  Matrix.of fun a b => MvPolynomial.X ![I₀ 0, (a, b)]

private lemma matMul_isHomog {n : ℕ} {σ : Type*} {d₁ d₂ : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ a b, (A a b).IsHomogeneous d₁)
    (hB : ∀ a b, (B a b).IsHomogeneous d₂) (a b : Fin n) :
    ((A * B) a b).IsHomogeneous (d₁ + d₂) := by
  rw [Matrix.mul_apply]
  exact isHomog_sum fun k _ => (hA a k).mul (hB k b)

private lemma eval_det3 {n : ℕ} (φ : PluckerIndex n 2 → ℂ)
    (A B M : Matrix (Fin n) (Fin n) (MvPolynomial (PluckerIndex n 2) ℂ))
    (J : Fin 3 → Fin n × Fin n) :
    MvPolynomial.eval φ (det3 (fun j => A (J j).1 (J j).2)
      (fun j => B (J j).1 (J j).2) (fun j => M (J j).1 (J j).2)) =
      det3 (fun j => MvPolynomial.eval φ (A (J j).1 (J j).2))
        (fun j => MvPolynomial.eval φ (B (J j).1 (J j).2))
        (fun j => MvPolynomial.eval φ (M (J j).1 (J j).2)) := by
  simp [det3]

private lemma chartMat_dep_or_minor {n : ℕ} (I₀ : PluckerIndex n 2) (v : Fin 2 → Mat n) :
    (pluckerMinor v I₀ = 0 → ∃ c d : ℂ, (c ≠ 0 ∨ d ≠ 0) ∧
      c • chartMat0 I₀ v + d • chartMat1 I₀ v = 0) ∧
    (pluckerMinor v I₀ ≠ 0 → ∃ I₁ : PluckerIndex n 2,
      pluckerMinor ![chartMat0 I₀ v, chartMat1 I₀ v] I₁ ≠ 0) := by
  have hI : I₀ = ![I₀ 0, I₀ 1] := funext fun i => by fin_cases i <;> rfl
  refine ⟨fun hΔ => ?_, fun hΔ => ⟨I₀, ?_⟩⟩
  · by_cases h0 : chartMat0 I₀ v = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    · have hex : ∃ r : Fin n × Fin n, chartMat0 I₀ v r.1 r.2 ≠ 0 := by
        by_contra hall
        exact h0 (Matrix.ext fun a b => Classical.not_not.mp fun h => hall ⟨(a, b), h⟩)
      rcases hex with ⟨r, hr⟩
      refine ⟨chartMat1 I₀ v r.1 r.2, -chartMat0 I₀ v r.1 r.2,
        Or.inr (neg_ne_zero.mpr hr), ?_⟩
      ext a b
      have hΔ' : v 0 (I₀ 0).1 (I₀ 0).2 * v 1 (I₀ 1).1 (I₀ 1).2 -
          v 0 (I₀ 1).1 (I₀ 1).2 * v 1 (I₀ 0).1 (I₀ 0).2 = 0 := by
        rw [← pluckerMinor2_eq, ← hI, hΔ]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        chartMat0, chartMat1, Matrix.of_apply, pluckerMinor2_eq]
      linear_combination (v 1 r.1 r.2 * v 0 a b - v 0 r.1 r.2 * v 1 a b) * hΔ'
  · conv_lhs => rw [hI]
    rw [pluckerMinor2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, chartMat0, chartMat1, Matrix.of_apply]
    have h00 : pluckerMinor v ![I₀ 0, I₀ 1] = pluckerMinor v I₀ := by conv_rhs => rw [hI]
    have h01 : pluckerMinor v ![I₀ 1, I₀ 1] = 0 := by simp [pluckerMinor2_eq]
    rw [h00, h01, zero_mul, sub_zero]
    exact mul_ne_zero hΔ hΔ

private lemma isClosed_subalgebraVariety (n : ℕ) : IsClosed (subalgebraVariety n 2) := by
  let prodChoice : PluckerIndex n 2 → Fin 4 →
      Matrix (Fin n) (Fin n) (MvPolynomial (PluckerIndex n 2) ℂ)
    | I₀, 0 => chartPoly0 I₀ * chartPoly0 I₀
    | I₀, 1 => chartPoly0 I₀ * chartPoly1 I₀
    | I₀, 2 => chartPoly1 I₀ * chartPoly0 I₀
    | I₀, 3 => chartPoly1 I₀ * chartPoly1 I₀
  let eqPoly (I₀ : PluckerIndex n 2) (k : Fin 4) (J : Fin 3 → Fin n × Fin n) :
      MvPolynomial (PluckerIndex n 2) ℂ :=
    det3 (fun j => chartPoly0 I₀ (J j).1 (J j).2)
      (fun j => chartPoly1 I₀ (J j).1 (J j).2)
      (fun j => prodChoice I₀ k (J j).1 (J j).2)
  rw [isClosed_iff_plucker]
  refine ⟨{F | ∃ I₀ k J, F = eqPoly I₀ k J}, ?_, ?_⟩
  · rintro _ ⟨I₀, k, J, rfl⟩
    refine ⟨1 + 1 + 2, det3_isHomog _ _ _
      (fun _ => MvPolynomial.isHomogeneous_X _ _)
      (fun _ => MvPolynomial.isHomogeneous_X _ _) (fun _ => ?_)⟩
    fin_cases k <;> exact matMul_isHomog _ _
      (fun _ _ => MvPolynomial.isHomogeneous_X _ _)
      (fun _ _ => MvPolynomial.isHomogeneous_X _ _) _ _
  · ext W
    constructor
    · rintro hW _ ⟨I₀, k, J, rfl⟩ v hv
      have hAB := chartMat_mem I₀ v hv
      dsimp only [eqPoly]; rw [eval_det3]
      by_cases hΔ : pluckerMinor v I₀ = 0
      · rcases (chartMat_dep_or_minor I₀ v).1 hΔ with ⟨c, d, hcd, hrel⟩
        have h0 := det3_zero_of_dep (chartMat0 I₀ v) (chartMat1 I₀ v)
          (Matrix.of fun a b => MvPolynomial.eval (pluckerMinor v) (prodChoice I₀ k a b))
          c d hcd hrel J
        simpa only [chartPoly0, chartPoly1, chartMat0, chartMat1, Matrix.of_apply,
          MvPolynomial.eval_X] using h0
      · have hsp := chartMat_span I₀ v hv hΔ
        have hΔAB := (chartMat_dep_or_minor I₀ v).2 hΔ
        have closeProd : ∀ (M : Mat n), M ∈ W.1 →
            (∀ a b, MvPolynomial.eval (pluckerMinor v) (prodChoice I₀ k a b) = M a b) →
            det3 (fun j => MvPolynomial.eval (pluckerMinor v) (chartPoly0 I₀ (J j).1 (J j).2))
              (fun j => MvPolynomial.eval (pluckerMinor v) (chartPoly1 I₀ (J j).1 (J j).2))
              (fun j => MvPolynomial.eval (pluckerMinor v) (prodChoice I₀ k (J j).1 (J j).2)) =
                0 := by
          intro M hM hev
          have hm : M ∈ Submodule.span ℂ ({chartMat0 I₀ v, chartMat1 I₀ v} : Set (Mat n)) := by
            rwa [hsp]
          have h0 := (mem_span_pair_iff_det3 _ _ _ hΔAB).mp hm J
          simpa only [hev, chartPoly0, chartPoly1, chartMat0, chartMat1, Matrix.of_apply,
            MvPolynomial.eval_X] using h0
        have evMul : ∀ (X Y : Matrix (Fin n) (Fin n) (MvPolynomial (PluckerIndex n 2) ℂ))
            (X' Y' : Mat n),
            (∀ a b, MvPolynomial.eval (pluckerMinor v) (X a b) = X' a b) →
            (∀ a b, MvPolynomial.eval (pluckerMinor v) (Y a b) = Y' a b) →
            ∀ a b, MvPolynomial.eval (pluckerMinor v) ((X * Y) a b) = (X' * Y') a b := by
          intro X Y X' Y' hX hY a b
          simp only [Matrix.mul_apply, map_sum, map_mul, hX, hY]
        have hev0 : ∀ a b, MvPolynomial.eval (pluckerMinor v) (chartPoly0 I₀ a b) =
            chartMat0 I₀ v a b := fun _ _ => MvPolynomial.eval_X _
        have hev1 : ∀ a b, MvPolynomial.eval (pluckerMinor v) (chartPoly1 I₀ a b) =
            chartMat1 I₀ v a b := fun _ _ => MvPolynomial.eval_X _
        fin_cases k
        · exact closeProd _ (hW _ hAB.1 _ hAB.1) (evMul _ _ _ _ hev0 hev0)
        · exact closeProd _ (hW _ hAB.1 _ hAB.2) (evMul _ _ _ _ hev0 hev1)
        · exact closeProd _ (hW _ hAB.2 _ hAB.1) (evMul _ _ _ _ hev1 hev0)
        · exact closeProd _ (hW _ hAB.2 _ hAB.2) (evMul _ _ _ _ hev1 hev1)
    · intro hW
      rcases exists_frame W with ⟨v, hli, hv⟩
      rcases exists_nonzero_minor2 v hli with ⟨I₀, hΔ⟩
      have hsp := chartMat_span I₀ v hv hΔ
      have hΔAB := (chartMat_dep_or_minor I₀ v).2 hΔ
      have hmemP : ∀ (k : Fin 4) (M : Mat n),
          (∀ a b, MvPolynomial.eval (pluckerMinor v) (prodChoice I₀ k a b) = M a b) → M ∈ W.1 := by
        intro k M hM
        rw [← hsp, mem_span_pair_iff_det3 _ _ _ hΔAB]
        intro J
        have h0 := hW (eqPoly I₀ k J) ⟨I₀, k, J, rfl⟩ v hv
        dsimp only [eqPoly] at h0; rw [eval_det3] at h0
        simpa [chartPoly0, chartPoly1, chartMat0, chartMat1, hM] using h0
      have h00 := hmemP 0 (chartMat0 I₀ v * chartMat0 I₀ v) fun a b => by
        simp [prodChoice, Matrix.mul_apply, chartPoly0, chartMat0]
      have h01 := hmemP 1 (chartMat0 I₀ v * chartMat1 I₀ v) fun a b => by
        simp [prodChoice, Matrix.mul_apply, chartPoly0, chartPoly1, chartMat0, chartMat1]
      have h10 := hmemP 2 (chartMat1 I₀ v * chartMat0 I₀ v) fun a b => by
        simp [prodChoice, Matrix.mul_apply, chartPoly0, chartPoly1, chartMat0, chartMat1]
      have h11 := hmemP 3 (chartMat1 I₀ v * chartMat1 I₀ v) fun a b => by
        simp [prodChoice, Matrix.mul_apply, chartPoly1, chartMat1]
      intro X hX Y hY
      rw [← hsp, Submodule.mem_span_pair] at hX hY
      rcases hX with ⟨a₁, b₁, rfl⟩; rcases hY with ⟨a₂, b₂, rfl⟩
      have hexp : (a₁ • chartMat0 I₀ v + b₁ • chartMat1 I₀ v) *
          (a₂ • chartMat0 I₀ v + b₂ • chartMat1 I₀ v) =
          (a₁ * a₂) • (chartMat0 I₀ v * chartMat0 I₀ v) +
          (a₁ * b₂) • (chartMat0 I₀ v * chartMat1 I₀ v) +
          (b₁ * a₂) • (chartMat1 I₀ v * chartMat0 I₀ v) +
          (b₁ * b₂) • (chartMat1 I₀ v * chartMat1 I₀ v) := by
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
          smul_smul, mul_comm a₂ b₁, mul_comm a₂ a₁, mul_comm b₂ a₁, mul_comm b₂ b₁]; abel
      rw [hexp]
      exact W.1.add_mem (W.1.add_mem (W.1.add_mem (W.1.smul_mem _ h00) (W.1.smul_mem _ h01))
        (W.1.smul_mem _ h10)) (W.1.smul_mem _ h11)

private lemma isClosed_mem_fixed {n : ℕ} (M : Mat n) :
    IsClosed {W : Grassmannian n 2 | M ∈ W.1} := by
  let eqPoly (I₀ : PluckerIndex n 2) (J : Fin 3 → Fin n × Fin n) :
      MvPolynomial (PluckerIndex n 2) ℂ :=
    det3 (fun j => chartPoly0 I₀ (J j).1 (J j).2)
      (fun j => chartPoly1 I₀ (J j).1 (J j).2)
      (fun j => MvPolynomial.C (M (J j).1 (J j).2))
  rw [isClosed_iff_plucker]
  refine ⟨{F | ∃ I₀ J, F = eqPoly I₀ J}, ?_, ?_⟩
  · rintro _ ⟨I₀, J, rfl⟩
    exact ⟨1 + 1 + 0, det3_isHomog _ _ _
      (fun _ => MvPolynomial.isHomogeneous_X _ _)
      (fun _ => MvPolynomial.isHomogeneous_X _ _)
      (fun _ => MvPolynomial.isHomogeneous_C _ _)⟩
  · ext W
    constructor
    · rintro hM _ ⟨I₀, J, rfl⟩ v hv
      have heq0 : MvPolynomial.eval (pluckerMinor v) (eqPoly I₀ J) =
          det3 (fun j => chartMat0 I₀ v (J j).1 (J j).2)
            (fun j => chartMat1 I₀ v (J j).1 (J j).2)
            (fun j => M (J j).1 (J j).2) := by
        simp only [eqPoly, det3, map_add, map_sub, map_mul, chartPoly0, chartPoly1,
          chartMat0, chartMat1, Matrix.of_apply, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rw [heq0]
      by_cases hΔ : pluckerMinor v I₀ = 0
      · rcases (chartMat_dep_or_minor I₀ v).1 hΔ with ⟨c, d, hcd, hrel⟩
        exact det3_zero_of_dep (chartMat0 I₀ v) (chartMat1 I₀ v) M c d hcd hrel J
      · have hsp := chartMat_span I₀ v hv hΔ
        have hΔAB := (chartMat_dep_or_minor I₀ v).2 hΔ
        have hm : M ∈ Submodule.span ℂ ({chartMat0 I₀ v, chartMat1 I₀ v} : Set (Mat n)) := by
          change M ∈ W.1 at hM; rwa [hsp]
        exact (mem_span_pair_iff_det3 _ _ _ hΔAB).mp hm J
    · intro hW
      rcases exists_frame W with ⟨v, hli, hv⟩
      rcases exists_nonzero_minor2 v hli with ⟨I₀, hΔ⟩
      have hsp := chartMat_span I₀ v hv hΔ
      have hΔAB := (chartMat_dep_or_minor I₀ v).2 hΔ
      change M ∈ W.1
      rw [← hsp, mem_span_pair_iff_det3 _ _ _ hΔAB]
      intro J
      have h0 := hW (eqPoly I₀ J) ⟨I₀, J, rfl⟩ v hv
      simpa only [eqPoly, det3, map_add, map_sub, map_mul, chartPoly0, chartPoly1,
        chartMat0, chartMat1, Matrix.of_apply, MvPolynomial.eval_X, MvPolynomial.eval_C] using h0

private lemma isClosed_unitalSubalgebraVariety (n : ℕ) :
    IsClosed (unitalSubalgebraVariety n 2) :=
  (isClosed_subalgebraVariety n).inter (isClosed_mem_fixed 1)

private lemma isHomogeneous_eval₂_linear {σ τ : Type*}
    (G : MvPolynomial σ ℂ) {m : ℕ} (hG : G.IsHomogeneous m)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, (f i).IsHomogeneous 1) :
    (MvPolynomial.eval₂ MvPolynomial.C f G).IsHomogeneous m := by
  rw [MvPolynomial.eval₂_eq]
  refine isHomog_sum fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hG (MvPolynomial.mem_support_iff.mp hs)
  have hprod : (∏ i ∈ s.support, f i ^ s i).IsHomogeneous (∑ i ∈ s.support, s i) := by
    have := MvPolynomial.IsHomogeneous.prod s.support (fun i => f i ^ s i) (fun i => s i)
      (fun i _ => by simpa using (hf i).pow (s i))
    exact this
  rw [hdeg] at hprod
  simpa using (MvPolynomial.isHomogeneous_C τ (G.coeff s)).mul hprod

private lemma isClosed_forall_homog {n k : ℕ}
    (𝒮 : Set (MvPolynomial (Fin k × Fin n × Fin n) ℂ))
    (h𝒮 : ∀ G ∈ 𝒮, ∃ m : ℕ, G.IsHomogeneous m) :
    IsClosed {W : Grassmannian n 2 | ∀ G ∈ 𝒮, ∀ u : Fin k → Mat n,
      (∀ i, u i ∈ W.1) →
      MvPolynomial.eval (fun t : Fin k × Fin n × Fin n => u t.1 t.2.1 t.2.2) G = 0} := by
  let sub (I₀ : PluckerIndex n 2) (c : Fin k → Fin 2 → ℂ)
      (t : Fin k × Fin n × Fin n) : MvPolynomial (PluckerIndex n 2) ℂ :=
    MvPolynomial.C (c t.1 0) * chartPoly0 I₀ t.2.1 t.2.2 +
      MvPolynomial.C (c t.1 1) * chartPoly1 I₀ t.2.1 t.2.2
  rw [isClosed_iff_plucker]
  refine ⟨{F | ∃ G ∈ 𝒮, ∃ I₀ c, F = MvPolynomial.eval₂ MvPolynomial.C (sub I₀ c) G}, ?_, ?_⟩
  · rintro _ ⟨G, hG, I₀, c, rfl⟩
    rcases h𝒮 G hG with ⟨m, hm⟩
    refine ⟨m, isHomogeneous_eval₂_linear G hm (sub I₀ c) fun t => ?_⟩
    have h0 : (MvPolynomial.C (c t.1 0) * chartPoly0 I₀ t.2.1 t.2.2).IsHomogeneous 1 := by
      simpa [chartPoly0] using (MvPolynomial.isHomogeneous_C _ (c t.1 0)).mul
        (MvPolynomial.isHomogeneous_X ℂ ![(t.2.1, t.2.2), I₀ 1])
    have h1 : (MvPolynomial.C (c t.1 1) * chartPoly1 I₀ t.2.1 t.2.2).IsHomogeneous 1 := by
      simpa [chartPoly1] using (MvPolynomial.isHomogeneous_C _ (c t.1 1)).mul
        (MvPolynomial.isHomogeneous_X ℂ ![I₀ 0, (t.2.1, t.2.2)])
    exact h0.add h1
  · ext W
    constructor
    · rintro hW _ ⟨G, hG, I₀, c, rfl⟩ v hv
      have hAB := chartMat_mem I₀ v hv
      let u : Fin k → Mat n := fun i => c i 0 • chartMat0 I₀ v + c i 1 • chartMat1 I₀ v
      have hu : ∀ i, u i ∈ W.1 := fun i =>
        W.1.add_mem (W.1.smul_mem _ hAB.1) (W.1.smul_mem _ hAB.2)
      rw [eval_eval₂_C]
      simpa [sub, u, chartPoly0, chartPoly1, chartMat0, chartMat1] using hW G hG u hu
    · intro hW G hG u hu
      rcases exists_frame W with ⟨v, hli, hv⟩
      rcases exists_nonzero_minor2 v hli with ⟨I₀, hΔ⟩
      have hsp : Submodule.span ℂ {chartMat0 I₀ v, chartMat1 I₀ v} = W.1 :=
        chartMat_span I₀ v hv hΔ
      have hex : ∀ i, ∃ p : Fin 2 → ℂ,
          p 0 • chartMat0 I₀ v + p 1 • chartMat1 I₀ v = u i := by
        intro i
        have hi : u i ∈ Submodule.span ℂ {chartMat0 I₀ v, chartMat1 I₀ v} := hsp.symm ▸ hu i
        rcases Submodule.mem_span_pair.mp hi with ⟨a, b, hab⟩
        exact ⟨![a, b], hab⟩
      choose c hc using hex
      have hev := hW (MvPolynomial.eval₂ MvPolynomial.C (sub I₀ c) G) ⟨G, hG, I₀, c, rfl⟩ v hv
      rw [eval_eval₂_C] at hev
      have hfun : (fun i => MvPolynomial.eval (pluckerMinor v) (sub I₀ c i)) =
          (fun t : Fin k × Fin n × Fin n => u t.1 t.2.1 t.2.2) := by
        ext t
        rw [← hc t.1]
        simp [sub, chartPoly0, chartPoly1, chartMat0, chartMat1]
      rwa [hfun] at hev

/-! ### Section 2: Polynomial irreducibility and 1-parameter deformation lemmas -/

private lemma mvPoly_exists_nonzero {ι : Type*} {P : MvPolynomial ι ℂ} (hP : P ≠ 0) :
    ∃ x : ι → ℂ, MvPolynomial.eval x P ≠ 0 := by
  by_contra hall
  apply hP
  apply MvPolynomial.funext
  intro x
  simpa using Classical.not_not.mp fun h => hall ⟨x, h⟩

private lemma isIrreducible_of_polyParam {n : ℕ} {ι : Type*}
    (P : Fin 2 → Fin n → Fin n → MvPolynomial ι ℂ)
    (Ω : Set (ι → ℂ))
    (hΩ : ∀ R : MvPolynomial ι ℂ, R ≠ 0 → ∃ x ∈ Ω, MvPolynomial.eval x R ≠ 0)
    (X : Set (Grassmannian n 2)) (Y : Set X)
    (hsurj : ∀ y ∈ Y, ∃ x ∈ Ω,
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b))) =
        y.1.1)
    (himg : ∀ x ∈ Ω, ∃ y ∈ Y,
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b))) =
        y.1.1) :
    IsIrreducible Y := by
  let minorPoly (I : PluckerIndex n 2) : MvPolynomial ι ℂ :=
    P 0 (I 0).1 (I 0).2 * P 1 (I 1).1 (I 1).2 -
      P 0 (I 1).1 (I 1).2 * P 1 (I 0).1 (I 0).2
  let pull (F : MvPolynomial (PluckerIndex n 2) ℂ) : MvPolynomial ι ℂ :=
    MvPolynomial.eval₂ MvPolynomial.C minorPoly F
  have hpull : ∀ (F : MvPolynomial (PluckerIndex n 2) ℂ) (x : ι → ℂ),
      MvPolynomial.eval x (pull F) =
        MvPolynomial.eval (pluckerMinor (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a
          b))) F := by
    intro F x
    dsimp only [pull]
    rw [eval_eval₂_C]
    have hfn : (fun I : PluckerIndex n 2 => MvPolynomial.eval x (minorPoly I)) =
        pluckerMinor (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b)) := by
      funext I
      have hI : I = ![I 0, I 1] := funext fun i => by fin_cases i <;> rfl
      conv_rhs => rw [hI]
      rw [pluckerMinor2_eq]; simp [minorPoly]
    rw [hfn]
  refine ⟨?_, ?_⟩
  · rcases hΩ 1 one_ne_zero with ⟨x, hx, _⟩
    rcases himg x hx with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  · intro U₁ U₂ hU₁ hU₂ hY₁ hY₂
    rw [isOpen_induced_iff] at hU₁ hU₂
    rcases hU₁ with ⟨V₁, hV₁, rfl⟩
    rcases hU₂ with ⟨V₂, hV₂, rfl⟩
    rw [isOpen_iff_plucker] at hV₁ hV₂
    rcases hV₁ with ⟨S₁, hS₁, rfl⟩
    rcases hV₂ with ⟨S₂, hS₂, rfl⟩
    rcases hY₁ with ⟨y₁, hy₁, hy₁V⟩
    rcases hY₂ with ⟨y₂, hy₂, hy₂V⟩
    rcases hsurj y₁ hy₁ with ⟨x₁, _, hx₁⟩
    rcases hsurj y₂ hy₂ with ⟨x₂, _, hx₂⟩
    have hexF : ∀ (y : X) (S : Set (MvPolynomial (PluckerIndex n 2) ℂ))
        (hS : IsHomogeneousSet S) (hy : y.1 ∈ (pluckerZeroLocus n 2 S)ᶜ)
        (v : Fin 2 → Mat n) (hv : Submodule.span ℂ (Set.range v) = y.1.1),
        ∃ F ∈ S, MvPolynomial.eval (pluckerMinor v) F ≠ 0 := by
      intro y S hS hy v hv
      simp only [Set.mem_compl_iff, pluckerZeroLocus, Set.mem_ofPred, not_forall] at hy
      rcases hy with ⟨F, hF, v', hv', hne⟩
      rcases hS F hF with ⟨m, hm⟩
      rcases exists_change_matrix y.1 v v' hv hv' with ⟨M, _, hM⟩
      refine ⟨F, hF, fun h0 => hne ?_⟩
      have hpm : pluckerMinor v' = fun I => M.det * pluckerMinor v I :=
        funext (pluckerMinor_change v v' M hM)
      rw [hpm, eval_homog_scale F hm, h0, mul_zero]
    rcases hexF y₁ S₁ hS₁ hy₁V _ hx₁ with ⟨F₁, hF₁, hF₁ne⟩
    rcases hexF y₂ S₂ hS₂ hy₂V _ hx₂ with ⟨F₂, hF₂, hF₂ne⟩
    have hP₁ : pull F₁ ≠ 0 := fun h0 => hF₁ne (by rw [← hpull, h0, map_zero])
    have hP₂ : pull F₂ ≠ 0 := fun h0 => hF₂ne (by rw [← hpull, h0, map_zero])
    rcases hΩ (pull F₁ * pull F₂) (mul_ne_zero hP₁ hP₂) with ⟨x, hx, hxne⟩
    rw [map_mul] at hxne
    rcases himg x hx with ⟨y, hy, hxy⟩
    refine ⟨y, hy, ?_, ?_⟩
    · intro h0
      exact (left_ne_zero_of_mul hxne) (by rw [hpull]; exact h0 F₁ hF₁ _ hxy)
    · intro h0
      exact (right_ne_zero_of_mul hxne) (by rw [hpull]; exact h0 F₂ hF₂ _ hxy)

private lemma mem_closure_of_polyCurve {n : ℕ}
    (P : Fin 2 → Fin n → Fin n → Polynomial ℂ)
    {X : Set (Grassmannian n 2)} {Y : Set X} {w : X}
    (h0 : Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => (P i a b).eval 0)) = w.1.1)
    (ht : ∀ t : ℂ, t ≠ 0 → ∃ y ∈ Y,
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => (P i a b).eval t)) = y.1.1) :
    w ∈ closure Y := by
  rw [mem_closure_iff]
  intro U hU hwU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [isOpen_iff_plucker] at hV
  rcases hV with ⟨S, hS, rfl⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, pluckerZeroLocus, Set.mem_ofPred,
    not_forall] at hwU
  rcases hwU with ⟨F, hF, v', hv', hne⟩
  rcases hS F hF with ⟨m, hm⟩
  let v : ℂ → Fin 2 → Mat n := fun t i => Matrix.of fun a b => (P i a b).eval t
  have hv0ne : MvPolynomial.eval (pluckerMinor (v 0)) F ≠ 0 := by
    rcases exists_change_matrix w.1 (v 0) v' h0 hv' with ⟨M, _, hM⟩
    intro hz
    apply hne
    have hpm : pluckerMinor v' = fun I => M.det * pluckerMinor (v 0) I :=
      funext (pluckerMinor_change (v 0) v' M hM)
    rw [hpm, eval_homog_scale F hm, hz, mul_zero]
  let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun I : PluckerIndex n 2 => P 0 (I 0).1 (I 0).2 * P 1 (I 1).1 (I 1).2 -
      P 0 (I 1).1 (I 1).2 * P 1 (I 0).1 (I 0).2) F
  have hq : ∀ t : ℂ, q.eval t = MvPolynomial.eval (pluckerMinor (v t)) F := by
    intro t
    dsimp only [q]
    rw [MvPolynomial.eval₂_eq, Polynomial.eval_finsetSum, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [Polynomial.eval_prod (s := s.support)]
    refine Finset.prod_congr rfl fun I _ => ?_
    rw [Polynomial.eval_pow]
    congr 1
    have hI : I = ![I 0, I 1] := funext fun i => by fin_cases i <;> rfl
    conv_rhs => rw [hI]
    rw [pluckerMinor2_eq]; simp [v]
  have hqne : q ≠ 0 := fun hz => hv0ne (by rw [← hq 0, hz, Polynomial.eval_zero])
  have hex : ∃ t : ℂ, t ≠ 0 ∧ q.eval t ≠ 0 := by
    by_contra hall
    have hinf : ((Set.univ : Set ℂ) \ {0}).Infinite :=
      Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton 0)
    have hsub : ((Set.univ : Set ℂ) \ {0}) ⊆ (q.roots.toFinset : Set ℂ) := by
      intro t ht0
      have htne : t ≠ 0 := ht0.2
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqne]
      exact Classical.not_not.mp fun h => hall ⟨t, htne, h⟩
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  rcases hex with ⟨t, ht0, hqt⟩
  rcases ht t ht0 with ⟨y, hy, hyt⟩
  refine ⟨y, ?_, hy⟩
  change y.1 ∈ (pluckerZeroLocus n 2 S)ᶜ
  intro hy0
  exact hqt (by rw [hq t]; exact hy0 F hF (v t) hyt)

/-! ### Section 3: Standard models, GL_n conjugation, and irreducibility of all loci -/

private def diagBlock (n a b : ℕ) : Mat n :=
  Matrix.diagonal fun i : Fin n => if a ≤ i.1 ∧ i.1 < b then 1 else 0

private lemma diagBlock_mul (n a b c d : ℕ) :
    diagBlock n a b * diagBlock n c d = diagBlock n (max a c) (min b d) := by
  unfold diagBlock
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  by_cases h1 : a ≤ i.1 ∧ i.1 < b <;> by_cases h2 : c ≤ i.1 ∧ i.1 < d
  · rw [if_pos h1, if_pos h2, mul_one, if_pos (by omega)]
  · rw [if_pos h1, if_neg h2, mul_zero, if_neg (by omega)]
  · rw [if_neg h1, zero_mul, if_neg (by omega)]
  · rw [if_neg h1, zero_mul, if_neg (by omega)]

private lemma diagBlock_idemp (n a b : ℕ) :
    diagBlock n a b * diagBlock n a b = diagBlock n a b := by
  rw [diagBlock_mul, max_self, min_self]

private lemma diagBlock_orth {n a b c d : ℕ} (h : b ≤ c) :
    diagBlock n a b * diagBlock n c d = 0 := by
  rw [diagBlock_mul]
  unfold diagBlock
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]; rw [if_neg]; omega
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma diagBlock_add_compl {n r : ℕ} (hr : r ≤ n) :
    diagBlock n 0 r + diagBlock n r n = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagBlock, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      Nat.zero_le, true_and, i.2, and_true]
    by_cases h : i.1 < r
    · have h' : ¬ r ≤ i.1 := by omega
      simp [h, h']
    · have h' : r ≤ i.1 := by omega
      simp [h, h']
  · have _ := hr
    simp [diagBlock, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma diagBlock_rank {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (diagBlock n a b).rank = b - a := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < b
  have hrange : LinearMap.range (diagBlock n a b).mulVecLin =
      Submodule.span ℂ (Set.range fun s : S => (Pi.single s.1 1 : Fin n → ℂ)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : (diagBlock n a b).mulVecLin x =
          ∑ s : S, x s.1 • Pi.single s.1 (1 : ℂ) := by
        ext i
        simp only [Matrix.mulVecLin_apply, diagBlock, Matrix.mulVec_diagonal,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsing : ∀ t : S, (Pi.single t.1 (1 : ℂ) : Fin n → ℂ) i = if i = t.1 then 1 else 0 :=
          fun t => Pi.single_apply t.1 (1 : ℂ) i
        simp_rw [hsing, mul_ite, mul_one, mul_zero]
        by_cases hi : a ≤ i.1 ∧ i.1 < b
        · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [if_pos hi, one_mul, Finset.sum_eq_single ⟨i, hmem⟩]
          · simp
          · intro t _ hne
            exact if_neg fun heq => hne (Subtype.ext heq.symm)
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        · rw [if_neg hi, zero_mul, Finset.sum_eq_zero]
          intro t _
          refine if_neg ?_
          rintro rfl
          exact hi (Finset.mem_filter.mp t.2).2
      rw [hx]
      exact Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      let e_s : Fin n → ℂ := fun i => if i = s.1 then 1 else 0
      refine ⟨e_s, ?_⟩
      ext i
      have hs := (Finset.mem_filter.mp s.2).2
      by_cases hi : i = s.1
      · subst hi
        simp [e_s, diagBlock, Matrix.mulVec_diagonal, hs]
      · simp [e_s, diagBlock, Matrix.mulVec_diagonal, hi]
  have hli : LinearIndependent ℂ (fun s : S => (Pi.single s.1 1 : Fin n → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h1 := congr_fun hc s.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single s] at h1
    · simpa using h1
    · intro t _ hne
      exact if_neg fun heq => hne (Subtype.ext heq.symm)
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_coe]
  let f : Fin (b - a) → S := fun k =>
    ⟨⟨a + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun k₁ k₂ h => Fin.ext (by
      have := congr_arg (fun s : S => s.1.1) h
      dsimp [f] at this
      omega), fun s => ?_⟩
    have hs := (Finset.mem_filter.mp s.2).2
    refine ⟨⟨s.1.1 - a, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
    dsimp [f]
    omega
  rw [← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Fintype.card_fin]

private lemma basis_to_inv_matrix {n : ℕ} (b : Fin n → (Fin n → ℂ))
    (hli : LinearIndependent ℂ b) :
    ∃ g : Mat n, g.det ≠ 0 ∧ ∀ j : Fin n, g.mulVecLin (Pi.single j 1) = b j := by
  let g : Mat n := Matrix.of fun i j => b j i
  have hcol : ∀ j : Fin n, g.mulVecLin (Pi.single j 1) = b j := by
    intro j
    ext i
    simp [g, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdet : g.det ≠ 0 := by
    intro h0
    have hnu : ¬ IsUnit g.det := fun hu => hu.ne_zero h0
    have hker : LinearMap.ker g.mulVecLin ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective g.mulVecLin := LinearMap.ker_eq_bot.mp hbot
      have hbij : Function.Bijective g.mulVecLin :=
        (LinearMap.injective_iff_surjective.mp hinj |> fun hs => ⟨hinj, hs⟩)
      let e := LinearEquiv.ofBijective g.mulVecLin hbij
      let g' := LinearMap.toMatrix' e.symm.toLinearMap
      have hmul : g * g' = 1 := by
        apply Matrix.ext_of_mulVec_single
        intro j
        have hg' : g'.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) := by
          change Matrix.toLin' g' (Pi.single j 1) = e.symm.toLinearMap (Pi.single j 1)
          rw [Matrix.toLin'_toMatrix']
        change (g * g').mulVec (Pi.single j 1) = (1 : Mat n).mulVec (Pi.single j 1)
        rw [← Matrix.mulVec_mulVec, hg', Matrix.one_mulVec]
        exact e.apply_symm_apply (Pi.single j 1)
      have h1 : (g * g').det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
      rw [hmul, Matrix.det_one] at h1
      exact one_ne_zero h1
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨c, hc, hcne⟩
    have hsum : ∑ j, c j • b j = 0 := by
      have : g.mulVecLin (∑ j, c j • Pi.single j 1) = 0 := by
        have hceq : (∑ j, c j • Pi.single j (1 : ℂ)) = c := by
          ext i; simp [Pi.single_apply]
        rwa [hceq]
      simpa [map_sum, map_smul, hcol] using this
    have hall := Fintype.linearIndependent_iff.mp hli c hsum
    exact hcne (funext hall)
  exact ⟨g, hdet, hcol⟩

private lemma conj_eq_of_action {n : ℕ} (g A D : Mat n) (hg : g.det ≠ 0)
    (h : ∀ j : Fin n, A.mulVecLin (g.mulVecLin (Pi.single j 1)) =
      g.mulVecLin (D.mulVecLin (Pi.single j 1))) :
    A = g * D * g⁻¹ := by
  have hu : IsUnit g.det := Ne.isUnit hg
  have hmul : A * g = g * D := by
    ext i j
    have hj := congr_fun (h j) i
    have hL : (A.mulVecLin (g.mulVecLin (Pi.single j 1))) i = (A * g) i j := by
      change (A.mulVec (g.mulVec (Pi.single j 1))) i = (A * g) i j
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    have hR : (g.mulVecLin (D.mulVecLin (Pi.single j 1))) i = (g * D) i j := by
      change (g.mulVec (D.mulVec (Pi.single j 1))) i = (g * D) i j
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    rwa [hL, hR] at hj
  rw [← hmul, mul_assoc, Matrix.mul_nonsing_inv g hu, mul_one]

private lemma rank_conj {n : ℕ} (g A : Mat n) (hg : g.det ≠ 0) :
    (g * A * g⁻¹).rank = A.rank := by
  have hu : IsUnit g.det := Ne.isUnit hg
  have h1 : (g * A * g⁻¹).rank = (g * A).rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det g⁻¹ (g * A) (by
      rw [Matrix.isUnit_nonsing_inv_det_iff]; exact hu)
  have h2 : (g * A).rank = A.rank := Matrix.rank_mul_eq_right_of_isUnit_det g A hu
  exact h1.trans h2

private lemma orth_idemp_conj {n r₁ r₂ : ℕ} (e₁ e₂ : Mat n)
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (hr₁ : e₁.rank = r₁) (hr₂ : e₂.rank = r₂) :
    r₁ + r₂ ≤ n ∧ ∃ g : Mat n, g.det ≠ 0 ∧
      e₁ = g * diagBlock n 0 r₁ * g⁻¹ ∧
      e₂ = g * diagBlock n r₁ (r₁ + r₂) * g⁻¹ := by
  let U₁ := LinearMap.range e₁.mulVecLin
  let U₂ := LinearMap.range e₂.mulVecLin
  let U₃ := LinearMap.ker e₁.mulVecLin ⊓ LinearMap.ker e₂.mulVecLin
  have hd₁ : Module.finrank ℂ U₁ = r₁ := hr₁
  have hd₂ : Module.finrank ℂ U₂ = r₂ := hr₂
  have he₁v : ∀ u ∈ U₁, e₁.mulVecLin u = u := by
    rintro _ ⟨x, rfl⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec x) he₁
  have he₂v : ∀ u ∈ U₂, e₂.mulVecLin u = u := by
    rintro _ ⟨x, rfl⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec x) he₂
  have h12v : ∀ u ∈ U₂, e₁.mulVecLin u = 0 := by
    rintro _ ⟨x, rfl⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec x) h12
  have h21v : ∀ u ∈ U₁, e₂.mulVecLin u = 0 := by
    rintro _ ⟨x, rfl⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec x) h21
  let b₁ := Module.finBasisOfFinrankEq ℂ U₁ hd₁
  let b₂ := Module.finBasisOfFinrankEq ℂ U₂ hd₂
  let r₃ := Module.finrank ℂ U₃
  let b₃ := Module.finBasis ℂ U₃
  let bSum : Fin r₁ ⊕ Fin r₂ ⊕ Fin r₃ → (Fin n → ℂ)
    | .inl i => (b₁ i).1
    | .inr (.inl j) => (b₂ j).1
    | .inr (.inr k) => (b₃ k).1
  have hliSum : LinearIndependent ℂ bSum := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ i : Fin r₁, c (.inl i) • (b₁ i).1) +
        (∑ j : Fin r₂, c (.inr (.inl j)) • (b₂ j).1) +
        (∑ k : Fin r₃, c (.inr (.inr k)) • (b₃ k).1) = 0 := by
      simpa [bSum, Fintype.sum_sum_type, add_assoc] using hc
    let s₁ := ∑ i : Fin r₁, c (.inl i) • (b₁ i).1
    let s₂ := ∑ j : Fin r₂, c (.inr (.inl j)) • (b₂ j).1
    let s₃ := ∑ k : Fin r₃, c (.inr (.inr k)) • (b₃ k).1
    have hs₁U : s₁ ∈ U₁ := Submodule.sum_mem U₁ fun i _ => U₁.smul_mem _ (b₁ i).2
    have hs₂U : s₂ ∈ U₂ := Submodule.sum_mem U₂ fun j _ => U₂.smul_mem _ (b₂ j).2
    have hs₃U : s₃ ∈ U₃ := Submodule.sum_mem U₃ fun k _ => U₃.smul_mem _ (b₃ k).2
    have hs₁0 : s₁ = 0 := by
      have := congr_arg e₁.mulVecLin hsplit
      simpa [s₁, s₂, s₃, map_add, he₁v s₁ hs₁U, h12v s₂ hs₂U,
        (show e₁.mulVecLin s₃ = 0 from hs₃U.1)]
        using this
    have hs₂0 : s₂ = 0 := by
      have := congr_arg e₂.mulVecLin hsplit
      simpa [s₁, s₂, s₃, map_add, h21v s₁ hs₁U, he₂v s₂ hs₂U,
        (show e₂.mulVecLin s₃ = 0 from hs₃U.2)]
        using this
    have hs₃0 : s₃ = 0 := by
      change s₁ + s₂ + s₃ = 0 at hsplit
      simpa [hs₁0, hs₂0] using hsplit
    intro idx
    rcases idx with i | (j | k)
    · exact Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun i => c (.inl i))
        (Subtype.ext (by simpa [s₁] using hs₁0)) i
    · exact Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j => c (.inr (.inl j)))
        (Subtype.ext (by simpa [s₂] using hs₂0)) j
    · exact Fintype.linearIndependent_iff.mp b₃.linearIndependent (fun k => c (.inr (.inr k)))
        (Subtype.ext (by simpa [s₃] using hs₃0)) k
  have hspSum : Submodule.span ℂ (Set.range bSum) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let x₁ := e₁.mulVecLin x
    let x₂ := e₂.mulVecLin x
    let x₃ := x - x₁ - x₂
    have hx₁ : x₁ ∈ U₁ := ⟨x, rfl⟩
    have hx₂ : x₂ ∈ U₂ := ⟨x, rfl⟩
    have hx₃ : x₃ ∈ U₃ := by
      refine ⟨?_, ?_⟩
      · change e₁.mulVecLin (x - x₁ - x₂) = 0
        rw [map_sub, map_sub, he₁v x₁ hx₁, h12v x₂ hx₂, sub_zero]; exact sub_self x₁
      · change e₂.mulVecLin (x - x₁ - x₂) = 0
        rw [map_sub, map_sub, h21v x₁ hx₁, he₂v x₂ hx₂, sub_zero, sub_self]
    have hxeq : x = x₁ + x₂ + x₃ := by simp [x₃]
    have hmem₁ : x₁ ∈ Submodule.span ℂ (Set.range bSum) := by
      have hv : x₁ = ∑ i, b₁.repr ⟨x₁, hx₁⟩ i • bSum (.inl i) := by
        have h0 := congr_arg Subtype.val (b₁.sum_repr ⟨x₁, hx₁⟩).symm
        exact h0.trans (AddSubmonoidClass.coe_finsetSum _ _)
      rw [hv]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩)
    have hmem₂ : x₂ ∈ Submodule.span ℂ (Set.range bSum) := by
      have hv : x₂ = ∑ j, b₂.repr ⟨x₂, hx₂⟩ j • bSum (.inr (.inl j)) := by
        have h0 := congr_arg Subtype.val (b₂.sum_repr ⟨x₂, hx₂⟩).symm
        exact h0.trans (AddSubmonoidClass.coe_finsetSum _ _)
      rw [hv]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (.inl j), rfl⟩)
    have hmem₃ : x₃ ∈ Submodule.span ℂ (Set.range bSum) := by
      have hv : x₃ = ∑ k, b₃.repr ⟨x₃, hx₃⟩ k • bSum (.inr (.inr k)) := by
        have h0 := congr_arg Subtype.val (b₃.sum_repr ⟨x₃, hx₃⟩).symm
        exact h0.trans (AddSubmonoidClass.coe_finsetSum _ _)
      rw [hv]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (.inr k), rfl⟩)
    rw [hxeq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hmem₁ hmem₂) hmem₃
  have hcard : r₁ + r₂ + r₃ = n := by
    have h := finrank_span_eq_card hliSum
    rw [hspSum, finrank_top, Module.finrank_fin_fun] at h
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  refine ⟨by omega, ?_⟩
  let eqv : Fin n → Fin r₁ ⊕ Fin r₂ ⊕ Fin r₃ := fun i =>
    if h1 : i.1 < r₁ then .inl ⟨i.1, h1⟩
    else if h2 : i.1 < r₁ + r₂ then .inr (.inl ⟨i.1 - r₁, by omega⟩)
    else .inr (.inr ⟨i.1 - (r₁ + r₂), by omega⟩)
  have heqvInj : Function.Injective eqv := by
    intro i j hij
    dsimp only [eqv] at hij
    by_cases hi1 : i.1 < r₁ <;> by_cases hj1 : j.1 < r₁
    · simp only [dif_pos hi1, dif_pos hj1, Sum.inl.injEq, Fin.mk.injEq] at hij
      exact Fin.ext hij
    · simp only [dif_pos hi1, dif_neg hj1] at hij
      split_ifs at hij
    · simp only [dif_neg hi1, dif_pos hj1] at hij
      split_ifs at hij
    · by_cases hi2 : i.1 < r₁ + r₂ <;> by_cases hj2 : j.1 < r₁ + r₂
      · simp only [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_pos hj2,
          Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at hij
        exact Fin.ext (by omega)
      · simp only [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2, Sum.inr.injEq] at hij
        exact nomatch hij
      · simp only [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_pos hj2, Sum.inr.injEq] at hij
        exact nomatch hij
      · simp only [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2,
          Sum.inr.injEq, Fin.mk.injEq] at hij
        exact Fin.ext (by omega)
  have hli : LinearIndependent ℂ (bSum ∘ eqv) := hliSum.comp eqv heqvInj
  rcases basis_to_inv_matrix (bSum ∘ eqv) hli with ⟨g, hgdet, hgcol⟩
  refine ⟨g, hgdet, ?_, ?_⟩
  · apply conj_eq_of_action g e₁ (diagBlock n 0 r₁) hgdet
    intro j
    rw [hgcol j]
    have hd : (diagBlock n 0 r₁).mulVecLin (Pi.single j 1) =
        if j.1 < r₁ then Pi.single j 1 else 0 := by
      ext i
      by_cases hi : i = j
      · subst hi
        by_cases hj : i.1 < r₁ <;> simp [diagBlock, Matrix.mulVec_diagonal, hj]
      · by_cases hj : j.1 < r₁ <;>
          simp [diagBlock, Matrix.mulVec_diagonal, hj, Pi.single_eq_of_ne hi]
    rw [hd]
    by_cases hj1 : j.1 < r₁
    · rw [if_pos hj1, hgcol j]
      simp only [Function.comp_apply, eqv, dif_pos hj1, bSum]
      exact he₁v _ (b₁ _).2
    · rw [if_neg hj1, map_zero]
      by_cases hj2 : j.1 < r₁ + r₂
      · simp only [Function.comp_apply, eqv, dif_neg hj1, dif_pos hj2, bSum]
        exact h12v _ (b₂ _).2
      · simp only [Function.comp_apply, eqv, dif_neg hj1, dif_neg hj2, bSum]
        exact (b₃ _).2.1
  · apply conj_eq_of_action g e₂ (diagBlock n r₁ (r₁ + r₂)) hgdet
    intro j
    rw [hgcol j]
    have hd : (diagBlock n r₁ (r₁ + r₂)).mulVecLin (Pi.single j 1) =
        if r₁ ≤ j.1 ∧ j.1 < r₁ + r₂ then Pi.single j 1 else 0 := by
      ext i
      by_cases hi : i = j
      · subst hi
        by_cases hj : r₁ ≤ i.1 ∧ i.1 < r₁ + r₂ <;>
          simp [diagBlock, Matrix.mulVec_diagonal, hj]
      · by_cases hj : r₁ ≤ j.1 ∧ j.1 < r₁ + r₂ <;>
          simp [diagBlock, Matrix.mulVec_diagonal, hj, Pi.single_eq_of_ne hi]
    rw [hd]
    by_cases hj1 : j.1 < r₁
    · have hnot : ¬ (r₁ ≤ j.1 ∧ j.1 < r₁ + r₂) := by omega
      rw [if_neg hnot, map_zero]
      simp only [Function.comp_apply, eqv, dif_pos hj1, bSum]
      exact h21v _ (b₁ _).2
    · by_cases hj2 : j.1 < r₁ + r₂
      · have hok : r₁ ≤ j.1 ∧ j.1 < r₁ + r₂ := ⟨by omega, hj2⟩
        rw [if_pos hok, hgcol j]
        simp only [Function.comp_apply, eqv, dif_neg hj1, dif_pos hj2, bSum]
        exact he₂v _ (b₂ _).2
      · have hnot : ¬ (r₁ ≤ j.1 ∧ j.1 < r₁ + r₂) := by omega
        rw [if_neg hnot, map_zero]
        simp only [Function.comp_apply, eqv, dif_neg hj1, dif_neg hj2, bSum]
        exact (b₃ _).2.2

private lemma idemp_conj {n r : ℕ} (e : Mat n) (he : e * e = e) (hr : e.rank = r) :
    r ≤ n ∧ ∃ g : Mat n, g.det ≠ 0 ∧ e = g * diagBlock n 0 r * g⁻¹ := by
  rcases orth_idemp_conj e 0 he (by simp) (by simp) (by simp) hr Matrix.rank_zero with
    ⟨hle, g, hg, he', _⟩
  exact ⟨by omega, g, hg, he'⟩

private lemma span_pair_eq_range {n : ℕ} (A B : Mat n) :
    Submodule.span ℂ (Set.range ![A, B]) = Submodule.span ℂ ({A, B} : Set (Mat n)) := by
  congr 1
  ext x
  simp [or_comm]

private lemma adjugate_conj_span {n : ℕ} (g A B : Mat n) (hg : g.det ≠ 0) :
    Submodule.span ℂ ({g * A * g.adjugate, g * B * g.adjugate} : Set (Mat n)) =
      Submodule.span ℂ ({g * A * g⁻¹, g * B * g⁻¹} : Set (Mat n)) := by
  have hadj : g.adjugate = g.det • g⁻¹ := by
    have hu : IsUnit g.det := Ne.isUnit hg
    calc
      g.adjugate = g⁻¹ * (g * g.adjugate) := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul g hu, one_mul]
      _ = g⁻¹ * (g.det • 1) := by rw [Matrix.mul_adjugate]
      _ = g.det • g⁻¹ := by rw [Matrix.mul_smul, mul_one]
  have hA : g * A * g.adjugate = g.det • (g * A * g⁻¹) := by
    rw [hadj, Matrix.mul_smul]
  have hB : g * B * g.adjugate = g.det • (g * B * g⁻¹) := by
    rw [hadj, Matrix.mul_smul]
  rw [hA, hB]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro w hw; rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact mem_span_of_smul_mem (A := g * A * g⁻¹) hg (Submodule.subset_span (Set.mem_insert _ _))
    · rw [Set.mem_singleton_iff.mp hw]
      exact mem_span_of_smul_mem (A := g * B * g⁻¹) hg
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma mk_orthIdemp_mem {n r₁ r₂ : ℕ} (e₁ e₂ : Mat n)
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (hr₁ : e₁.rank = r₁) (hr₂ : e₂.rank = r₂)
    (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂) :
    ∃ y ∈ orthIdempLocus n r₁ r₂, y.1.1 = Submodule.span ℂ ({e₁, e₂} : Set (Mat n)) := by
  have he₁ne : e₁ ≠ 0 := by rintro rfl; simp at hr₁; omega
  have he₂ne : e₂ ≠ 0 := by rintro rfl; simp at hr₂; omega
  have hli : LinearIndependent ℂ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    fin_cases i
    · have := congr_arg (· * e₁) hc
      simp only [add_mul, Algebra.smul_mul_assoc, he₁, h21, smul_zero, add_zero, zero_mul] at this
      exact (smul_eq_zero.mp this).resolve_right he₁ne
    · have := congr_arg (· * e₂) hc
      simp only [add_mul, Algebra.smul_mul_assoc, he₂, h12, smul_zero, zero_add, zero_mul] at this
      exact (smul_eq_zero.mp this).resolve_right he₂ne
  let W : Submodule ℂ (Mat n) := Submodule.span ℂ {e₁, e₂}
  have hdim : Module.finrank ℂ W = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ {e₁, e₂}) = 2
    rw [← span_pair_eq_range, finrank_span_eq_card hli, Fintype.card_fin]
  have hsub : ∀ A ∈ W, ∀ B ∈ W, A * B ∈ W := by
    intro A hA B hB
    rcases Submodule.mem_span_pair.mp hA with ⟨a₁, a₂, rfl⟩
    rcases Submodule.mem_span_pair.mp hB with ⟨b₁, b₂, rfl⟩
    have : (a₁ • e₁ + a₂ • e₂) * (b₁ • e₁ + b₂ • e₂) =
        (a₁ * b₁) • e₁ + (a₂ * b₂) • e₂ := by
      simp [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, he₁, he₂,
        h12, h21, mul_comm]
    rw [this]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  refine ⟨⟨⟨W, hdim⟩, hsub⟩, ⟨e₁, e₂, he₁, he₂, h12, h21, hr₁, hr₂, rfl⟩, rfl⟩

private lemma mk_unitalIdemp_mem {n r : ℕ} (e₁ e₂ : Mat n)
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) (hsum : e₁ + e₂ = 1)
    (hr₁ : e₁.rank = r) (hr₂ : e₂.rank = n - r)
    (h1 : 1 ≤ r) (h2 : 2 * r ≤ n) :
    ∃ y ∈ unitalIdempLocus n r, y.1.1 = Submodule.span ℂ ({e₁, e₂} : Set (Mat n)) := by
  rcases mk_orthIdemp_mem e₁ e₂ he₁ he₂ h12 h21 hr₁ hr₂ h1 (by omega) with ⟨y, _, hyW⟩
  have h1mem : (1 : Mat n) ∈ y.1.1 := by
    rw [hyW, ← hsum]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))
  exact ⟨⟨y.1, y.2, h1mem⟩, ⟨e₁, e₂, he₁, he₂, h12, h21, hsum, hr₁, hr₂, hyW⟩, hyW⟩

private lemma mk_leftUnit_mem {n r : ℕ} (e z : Mat n)
    (he : e * e = e) (hez : e * z = z) (hze : z * e = 0) (hz : z ≠ 0)
    (hr : e.rank = r) (h1 : 1 ≤ r) :
    ∃ y ∈ leftUnitLocus n r, y.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := by
  have hene : e ≠ 0 := by rintro rfl; simp at hr; omega
  have hzz : z * z = 0 := by
    calc
      z * z = z * (e * z) := by rw [hez]
      _ = (z * e) * z := by rw [mul_assoc]
      _ = 0 := by rw [hze, zero_mul]
  have hli : LinearIndependent ℂ ![e, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc0 : c 0 = 0 := by
      have := congr_arg (· * e) hc
      simp only [add_mul, Algebra.smul_mul_assoc, he, hze, smul_zero, add_zero, zero_mul] at this
      exact (smul_eq_zero.mp this).resolve_right hene
    fin_cases i
    · exact hc0
    · simp only [hc0, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hz
  let W : Submodule ℂ (Mat n) := Submodule.span ℂ {e, z}
  have hdim : Module.finrank ℂ W = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ {e, z}) = 2
    rw [← span_pair_eq_range, finrank_span_eq_card hli, Fintype.card_fin]
  have hsub : ∀ A ∈ W, ∀ B ∈ W, A * B ∈ W := by
    intro A hA B hB
    rcases Submodule.mem_span_pair.mp hA with ⟨a₁, a₂, rfl⟩
    rcases Submodule.mem_span_pair.mp hB with ⟨b₁, b₂, rfl⟩
    have : (a₁ • e + a₂ • z) * (b₁ • e + b₂ • z) =
        (a₁ * b₁) • e + (a₁ * b₂) • z := by
      simp [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, he, hez,
        hze, hzz, mul_comm]
    rw [this]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  exact ⟨⟨⟨W, hdim⟩, hsub⟩, ⟨e, z, he, hez, hze, hz, hr, rfl⟩, rfl⟩

private lemma mk_rightUnit_mem {n r : ℕ} (e z : Mat n)
    (he : e * e = e) (hze : z * e = z) (hez : e * z = 0) (hz : z ≠ 0)
    (hr : e.rank = r) (h1 : 1 ≤ r) :
    ∃ y ∈ rightUnitLocus n r, y.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := by
  have hene : e ≠ 0 := by rintro rfl; simp at hr; omega
  have hzz : z * z = 0 := by
    calc
      z * z = (z * e) * z := by rw [hze]
      _ = z * (e * z) := by rw [mul_assoc]
      _ = 0 := by rw [hez, mul_zero]
  have hli : LinearIndependent ℂ ![e, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc0 : c 0 = 0 := by
      have := congr_arg (e * ·) hc
      simp only [mul_add, Algebra.mul_smul_comm, he, hez, smul_zero, add_zero, mul_zero] at this
      exact (smul_eq_zero.mp this).resolve_right hene
    fin_cases i
    · exact hc0
    · simp only [hc0, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hz
  let W : Submodule ℂ (Mat n) := Submodule.span ℂ {e, z}
  have hdim : Module.finrank ℂ W = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ {e, z}) = 2
    rw [← span_pair_eq_range, finrank_span_eq_card hli, Fintype.card_fin]
  have hsub : ∀ A ∈ W, ∀ B ∈ W, A * B ∈ W := by
    intro A hA B hB
    rcases Submodule.mem_span_pair.mp hA with ⟨a₁, a₂, rfl⟩
    rcases Submodule.mem_span_pair.mp hB with ⟨b₁, b₂, rfl⟩
    have : (a₁ • e + a₂ • z) * (b₁ • e + b₂ • z) =
        (a₁ * b₁) • e + (a₂ * b₁) • z := by
      simp [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, he, hze,
        hez, hzz, mul_comm]
    rw [this]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  exact ⟨⟨⟨W, hdim⟩, hsub⟩, ⟨e, z, he, hze, hez, hz, hr, rfl⟩, rfl⟩

private lemma detPoly_ne_zero {n : ℕ} {ι : Type*} (f : Fin n × Fin n → ι)
    (hf : Function.Injective f) :
    (Matrix.of fun i j : Fin n => (MvPolynomial.X (f (i, j)) : MvPolynomial ι ℂ)).det ≠ 0 := by
  intro h0
  classical
  have h1 : MvPolynomial.eval
      (fun k => if ∃ i : Fin n, k = f (i, i) then (1 : ℂ) else 0)
      (Matrix.of fun i j : Fin n => (MvPolynomial.X (f (i, j)) : MvPolynomial ι ℂ)).det =
      (1 : Mat n).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      MvPolynomial.eval_X, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; rw [if_pos ⟨i, rfl⟩, if_pos rfl]
    · rw [if_neg, if_neg hij]
      rintro ⟨k, hk⟩
      have := hf hk
      exact hij ((Prod.mk.inj this).1.trans (Prod.mk.inj this).2.symm)
  rw [h0, map_zero, Matrix.det_one] at h1
  exact one_ne_zero h1.symm

private lemma map_adjugate_eval {n : ℕ} {ι : Type*} (x : ι → ℂ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) :
    (Matrix.of fun i j => MvPolynomial.eval x (M.adjugate i j)) =
      (Matrix.of fun i j => MvPolynomial.eval x (M i j)).adjugate := by
  let ψ : MvPolynomial ι ℂ →+* ℂ := MvPolynomial.eval x
  ext i j
  have h : (ψ.mapMatrix M.adjugate) i j = (ψ.mapMatrix M).adjugate i j := by
    rw [ψ.map_adjugate]
  have hm : ψ.mapMatrix M = Matrix.of fun a b => MvPolynomial.eval x (M a b) := by
    ext a b; rfl
  rw [← hm]; exact h

private lemma isIrreducible_orthIdemp {n r₁ r₂ : ℕ}
    (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂) (hsum : r₁ + r₂ ≤ n) :
    IsIrreducible (orthIdempLocus n r₁ r₂) := by
  let gP : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  let cMat (M : Mat n) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
    Matrix.of fun i j => MvPolynomial.C (M i j)
  let E₁ := diagBlock n 0 r₁
  let E₂ := diagBlock n r₁ (r₁ + r₂)
  let P : Fin 2 → Fin n → Fin n → MvPolynomial (Fin n × Fin n) ℂ :=
    ![fun a b => (gP * cMat E₁ * gP.adjugate) a b,
      fun a b => (gP * cMat E₂ * gP.adjugate) a b]
  let Ω : Set (Fin n × Fin n → ℂ) := {x | (Matrix.of fun i j => x (i, j)).det ≠ 0}
  have hevConj : ∀ (x : Fin n × Fin n → ℂ) (M : Mat n),
      Matrix.of (fun a b => MvPolynomial.eval x ((gP * cMat M * gP.adjugate) a b)) =
        (Matrix.of fun i j => x (i, j)) * M * (Matrix.of fun i j => x (i, j)).adjugate := by
    intro x M
    have hadj : ∀ u v, MvPolynomial.eval x (gP.adjugate u v) =
        (Matrix.of fun i j : Fin n => x (i, j)).adjugate u v := fun u v => by
      have := congr_arg (fun A : Mat n => A u v) (map_adjugate_eval x gP)
      simpa [gP] using this
    ext a b
    simp [Matrix.mul_apply, gP, cMat, hadj]
  have hspanP : ∀ (x : Fin n × Fin n → ℂ), x ∈ Ω →
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b))) =
        Submodule.span ℂ ({(Matrix.of fun i j => x (i, j)) * E₁ *
            (Matrix.of fun i j => x (i, j))⁻¹,
          (Matrix.of fun i j => x (i, j)) * E₂ *
            (Matrix.of fun i j => x (i, j))⁻¹} : Set (Mat n)) := by
    intro x hx
    have hpair : (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b)) =
        ![(Matrix.of fun i j => x (i, j)) * E₁ * (Matrix.of fun i j => x (i, j)).adjugate,
          (Matrix.of fun i j => x (i, j)) * E₂ * (Matrix.of fun i j => x (i, j)).adjugate] := by
      ext i a b
      fin_cases i
      · simpa [P] using congr_fun (congr_fun (hevConj x E₁) a) b
      · simpa [P] using congr_fun (congr_fun (hevConj x E₂) a) b
    rw [hpair, span_pair_eq_range, adjugate_conj_span _ E₁ E₂ hx]
  apply isIrreducible_of_polyParam P Ω
  · intro R hR
    have hdet : gP.det ≠ 0 := by
      simpa [gP] using detPoly_ne_zero (n := n) id Function.injective_id
    rcases mvPoly_exists_nonzero (mul_ne_zero hdet hR) with ⟨x, hx⟩
    rw [map_mul] at hx
    refine ⟨x, ?_, right_ne_zero_of_mul hx⟩
    have hdx : (MvPolynomial.eval x : MvPolynomial (Fin n × Fin n) ℂ →+* ℂ) gP.det =
        (Matrix.of fun i j => x (i, j)).det := by
      rw [RingHom.map_det]; congr 1; ext i j; simp [gP]
    change (Matrix.of fun i j => x (i, j)).det ≠ 0
    rw [← hdx]; exact left_ne_zero_of_mul hx
  · rintro y ⟨e₁, e₂, he₁, he₂, h12, h21, hr₁, hr₂, hyW⟩
    rcases orth_idemp_conj e₁ e₂ he₁ he₂ h12 h21 hr₁ hr₂ with ⟨_, g, hg, rfl, rfl⟩
    refine ⟨fun p => g p.1 p.2, hg, ?_⟩
    have hge : (Matrix.of fun i j => g i j) = g := by ext i j; rfl
    rw [hspanP _ hg, hge, hyW]
  · intro x hx
    let g : Mat n := Matrix.of fun i j => x (i, j)
    have hu : IsUnit g.det := Ne.isUnit hx
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    have hE₁ : (g * E₁ * g⁻¹) * (g * E₁ * g⁻¹) = g * E₁ * g⁻¹ := by
      rw [conjMul, diagBlock_idemp]
    have hE₂ : (g * E₂ * g⁻¹) * (g * E₂ * g⁻¹) = g * E₂ * g⁻¹ := by
      rw [conjMul, diagBlock_idemp]
    have hE12 : (g * E₁ * g⁻¹) * (g * E₂ * g⁻¹) = 0 := by
      rw [conjMul, diagBlock_orth le_rfl, mul_zero, zero_mul]
    have hE21 : (g * E₂ * g⁻¹) * (g * E₁ * g⁻¹) = 0 := by
      ext a b
      have : E₂ * E₁ = 0 := by
        rw [diagBlock_mul]
        ext u v
        by_cases huv : u = v
        · subst huv
          simp only [diagBlock, Matrix.diagonal_apply_eq, Matrix.zero_apply]
          rw [if_neg (by omega)]
        · exact Matrix.diagonal_apply_ne _ huv
      rw [conjMul, this, mul_zero, zero_mul]
    have hr₁ : (g * E₁ * g⁻¹).rank = r₁ := by
      rw [rank_conj g E₁ hx, diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero]
    have hr₂ : (g * E₂ * g⁻¹).rank = r₂ := by
      rw [rank_conj g E₂ hx, diagBlock_rank (by omega) hsum, Nat.add_sub_cancel_left]
    rcases mk_orthIdemp_mem _ _ hE₁ hE₂ hE12 hE21 hr₁ hr₂ h1 h2 with ⟨y, hy, hyW⟩
    exact ⟨y, hy, (hspanP x hx).trans hyW.symm⟩

private lemma isIrreducible_unitalIdemp {n r : ℕ} (h1 : 1 ≤ r) (h2 : 2 * r ≤ n) :
    IsIrreducible (unitalIdempLocus n r) := by
  let gP : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  let cMat (M : Mat n) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
    Matrix.of fun i j => MvPolynomial.C (M i j)
  let E₁ := diagBlock n 0 r
  let E₂ := diagBlock n r n
  let P : Fin 2 → Fin n → Fin n → MvPolynomial (Fin n × Fin n) ℂ :=
    ![fun a b => (gP * cMat E₁ * gP.adjugate) a b,
      fun a b => (gP * cMat E₂ * gP.adjugate) a b]
  let Ω : Set (Fin n × Fin n → ℂ) := {x | (Matrix.of fun i j => x (i, j)).det ≠ 0}
  have hevConj : ∀ (x : Fin n × Fin n → ℂ) (M : Mat n),
      Matrix.of (fun a b => MvPolynomial.eval x ((gP * cMat M * gP.adjugate) a b)) =
        (Matrix.of fun i j => x (i, j)) * M * (Matrix.of fun i j => x (i, j)).adjugate := by
    intro x M
    have hadj : ∀ u v, MvPolynomial.eval x (gP.adjugate u v) =
        (Matrix.of fun i j : Fin n => x (i, j)).adjugate u v := fun u v => by
      have := congr_arg (fun A : Mat n => A u v) (map_adjugate_eval x gP)
      simpa [gP] using this
    ext a b
    simp [Matrix.mul_apply, gP, cMat, hadj]
  have hspanP : ∀ (x : Fin n × Fin n → ℂ), x ∈ Ω →
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b))) =
        Submodule.span ℂ ({(Matrix.of fun i j => x (i, j)) * E₁ *
            (Matrix.of fun i j => x (i, j))⁻¹,
          (Matrix.of fun i j => x (i, j)) * E₂ *
            (Matrix.of fun i j => x (i, j))⁻¹} : Set (Mat n)) := by
    intro x hx
    have hpair : (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b)) =
        ![(Matrix.of fun i j => x (i, j)) * E₁ * (Matrix.of fun i j => x (i, j)).adjugate,
          (Matrix.of fun i j => x (i, j)) * E₂ * (Matrix.of fun i j => x (i, j)).adjugate] := by
      ext i a b
      fin_cases i
      · simpa [P] using congr_fun (congr_fun (hevConj x E₁) a) b
      · simpa [P] using congr_fun (congr_fun (hevConj x E₂) a) b
    rw [hpair, span_pair_eq_range, adjugate_conj_span _ E₁ E₂ hx]
  apply isIrreducible_of_polyParam P Ω
  · intro R hR
    have hdet : gP.det ≠ 0 := by
      simpa [gP] using detPoly_ne_zero (n := n) id Function.injective_id
    rcases mvPoly_exists_nonzero (mul_ne_zero hdet hR) with ⟨x, hx⟩
    rw [map_mul] at hx
    refine ⟨x, ?_, right_ne_zero_of_mul hx⟩
    have hdx : (MvPolynomial.eval x : MvPolynomial (Fin n × Fin n) ℂ →+* ℂ) gP.det =
        (Matrix.of fun i j => x (i, j)).det := by
      rw [RingHom.map_det]; congr 1; ext i j; simp [gP]
    change (Matrix.of fun i j => x (i, j)).det ≠ 0
    rw [← hdx]; exact left_ne_zero_of_mul hx
  · rintro y ⟨e₁, e₂, he₁, he₂, h12, h21, _, hr₁, hr₂, hyW⟩
    rcases orth_idemp_conj e₁ e₂ he₁ he₂ h12 h21 hr₁ hr₂ with ⟨_, g, hg, rfl, rfl⟩
    have hrn : r + (n - r) = n := by omega
    refine ⟨fun p => g p.1 p.2, hg, ?_⟩
    have hge : (Matrix.of fun i j => g i j) = g := by ext i j; rfl
    rw [hspanP _ hg, hge, hyW, hrn]
  · intro x hx
    let g : Mat n := Matrix.of fun i j => x (i, j)
    have hu : IsUnit g.det := Ne.isUnit hx
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    have hE21 : E₂ * E₁ = 0 := by
      rw [diagBlock_mul]
      ext u v
      by_cases huv : u = v
      · subst huv
        simp only [diagBlock, Matrix.diagonal_apply_eq, Matrix.zero_apply]
        rw [if_neg (by omega)]
      · exact Matrix.diagonal_apply_ne _ huv
    have hsum : g * E₁ * g⁻¹ + g * E₂ * g⁻¹ = 1 := by
      rw [← add_mul, ← mul_add, diagBlock_add_compl (by omega), mul_one,
        Matrix.mul_nonsing_inv g hu]
    rcases mk_unitalIdemp_mem (g * E₁ * g⁻¹) (g * E₂ * g⁻¹)
      (by rw [conjMul, diagBlock_idemp])
      (by rw [conjMul, diagBlock_idemp])
      (by rw [conjMul, diagBlock_orth le_rfl, mul_zero, zero_mul])
      (by rw [conjMul, hE21, mul_zero, zero_mul])
      hsum
      (by rw [rank_conj g E₁ hx, diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero])
      (by rw [rank_conj g E₂ hx, diagBlock_rank (by omega) le_rfl])
      h1 h2 with ⟨y, hy, hyW⟩
    exact ⟨y, hy, (hspanP x hx).trans hyW.symm⟩

private lemma isIrreducible_leftUnit {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    IsIrreducible (leftUnitLocus n r) := by
  let ι := (Fin n × Fin n) ⊕ (Fin r × Fin (n - r))
  let gP : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (.inl (i, j))
  let E : Mat n := diagBlock n 0 r
  let cE : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) := Matrix.of fun i j => MvPolynomial.C (E i j)
  let zP : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) := Matrix.of fun i j =>
    if hi : i.1 < r then
      if hj : r ≤ j.1 then MvPolynomial.X (.inr (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩))
      else 0
    else 0
  let P : Fin 2 → Fin n → Fin n → MvPolynomial ι ℂ :=
    ![fun a b => (gP * cE * gP.adjugate) a b,
      fun a b => (gP * zP * gP.adjugate) a b]
  let zMat (x : ι → ℂ) : Mat n := Matrix.of fun i j =>
    if hi : i.1 < r then
      if hj : r ≤ j.1 then x (.inr (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩)) else 0
    else 0
  let gMat (x : ι → ℂ) : Mat n := Matrix.of fun i j => x (.inl (i, j))
  let Ω : Set (ι → ℂ) := {x | (gMat x).det ≠ 0 ∧ zMat x ≠ 0}
  have hspanP : ∀ x ∈ Ω,
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b))) =
        Submodule.span ℂ ({gMat x * E * (gMat x)⁻¹,
          gMat x * zMat x * (gMat x)⁻¹} : Set (Mat n)) := by
    intro x hx
    have hadj : ∀ u v, MvPolynomial.eval x (gP.adjugate u v) = (gMat x).adjugate u v :=
      fun u v => by
        have := congr_arg (fun A : Mat n => A u v) (map_adjugate_eval x gP)
        simpa [gP, gMat] using this
    have hevz : ∀ u v, MvPolynomial.eval x (zP u v) = zMat x u v := fun u v => by
      by_cases hu' : u.1 < r <;> by_cases hv' : r ≤ v.1 <;> simp [zP, zMat, hu', hv']
    have hpair : (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b)) =
        ![gMat x * E * (gMat x).adjugate, gMat x * zMat x * (gMat x).adjugate] := by
      ext i a b
      fin_cases i <;> simp [P, Matrix.mul_apply, gP, gMat, cE, hevz, hadj]
    rw [hpair, span_pair_eq_range, adjugate_conj_span _ E (zMat x) hx.1]
  apply isIrreducible_of_polyParam P Ω
  · intro R hR
    have hdet : gP.det ≠ 0 :=
      detPoly_ne_zero Sum.inl Sum.inl_injective
    let b0 : MvPolynomial ι ℂ := MvPolynomial.X (.inr (⟨0, by omega⟩, ⟨0, by omega⟩))
    have hb0 : b0 ≠ 0 := MvPolynomial.X_ne_zero _
    rcases mvPoly_exists_nonzero (mul_ne_zero (mul_ne_zero hdet hb0) hR) with ⟨x, hx⟩
    rw [map_mul, map_mul] at hx
    have h1x := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have h2x := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have h3x := right_ne_zero_of_mul hx
    refine ⟨x, ⟨?_, ?_⟩, h3x⟩
    · have hdx : MvPolynomial.eval x gP.det = (gMat x).det := by
        rw [RingHom.map_det]; congr 1; ext i j; simp [gP, gMat]
      rw [← hdx]; exact h1x
    · intro hz0
      have := congr_fun (congr_fun hz0 ⟨0, by omega⟩) ⟨r, hr⟩
      have hlt0 : (0 : ℕ) < r := h1
      simp only [zMat, Matrix.of_apply, Matrix.zero_apply, dif_pos hlt0,
        dif_pos (le_refl r)] at this
      have hsub0 : (⟨r - r, by omega⟩ : Fin (n - r)) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self r)
      rw [hsub0] at this
      exact h2x (by simpa [b0] using this)
  · rintro y ⟨e, z, he, hez, hze, hz, her, hyW⟩
    rcases idemp_conj e he her with ⟨_, g, hg, heeq⟩
    have hu : IsUnit g.det := Ne.isUnit hg
    let z' : Mat n := g⁻¹ * z * g
    have hEz' : E * z' = z' := by
      calc
        E * (g⁻¹ * z * g) = g⁻¹ * (g * E * g⁻¹) * z * g := by
          simp only [← mul_assoc, Matrix.nonsing_inv_mul g hu, one_mul]
        _ = g⁻¹ * (e * z) * g := by rw [← heeq, mul_assoc g⁻¹ e z]
        _ = z' := by rw [hez]
    have hz'E : z' * E = 0 := by
      calc
        (g⁻¹ * z * g) * E = g⁻¹ * (z * (g * E * g⁻¹)) * g := by
          simp only [mul_assoc, Matrix.nonsing_inv_mul g hu, mul_one]
        _ = g⁻¹ * (z * e) * g := by rw [← heeq]
        _ = 0 := by rw [hze, mul_zero, zero_mul]
    have hz'ne : z' ≠ 0 := by
      intro h0
      apply hz
      calc
        z = g * z' * g⁻¹ := (conj_inv_cancel g z hu).symm
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    let x : ι → ℂ
      | .inl p => g p.1 p.2
      | .inr q => z' ⟨q.1.1, lt_trans q.1.2 hr⟩ ⟨r + q.2.1, by have := q.2.2; omega⟩
    have hzx : zMat x = z' := by
      ext i j
      by_cases hi : i.1 < r
      · by_cases hj : r ≤ j.1
        · simp only [zMat, Matrix.of_apply, dif_pos hi, dif_pos hj, x]
          have h2e : (⟨r + (j.1 - r), by have := j.2; omega⟩ : Fin n) = j :=
            Fin.ext (by dsimp; omega)
          rw [h2e]
        · simp only [zMat, Matrix.of_apply, dif_pos hi, dif_neg hj]
          have h0 : (z' * E) i j = 0 := by rw [hz'E]; rfl
          have hj' : j.1 < r := by omega
          rw [← h0]; simp [E, diagBlock, Matrix.mul_diagonal, hj']
      · simp only [zMat, Matrix.of_apply, dif_neg hi]
        have h0 : (E * z') i j = z' i j := by rw [hEz']
        simpa [E, diagBlock, Matrix.diagonal_mul, hi] using h0
    have hgx : gMat x = g := by ext i j; rfl
    have hxΩ : x ∈ Ω := ⟨by rwa [hgx], by rwa [hzx]⟩
    have hzz : g * z' * g⁻¹ = z := conj_inv_cancel g z hu
    refine ⟨x, hxΩ, ?_⟩
    rw [hspanP x hxΩ, hgx, hzx, hzz, ← heeq, hyW]
  · intro x hx
    let g := gMat x
    have hu : IsUnit g.det := Ne.isUnit hx.1
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    have hEz : E * zMat x = zMat x := by
      ext i j
      by_cases hi : i.1 < r <;> simp [E, diagBlock, Matrix.diagonal_mul, zMat, hi]
    have hzE : zMat x * E = 0 := by
      ext i j
      by_cases hi : i.1 < r
      · by_cases hj : j.1 < r
        · have hj' : ¬ r ≤ j.1 := by omega
          simp [E, diagBlock, Matrix.mul_diagonal, zMat, hi, hj, hj']
        · simp [E, diagBlock, Matrix.mul_diagonal, hj]
      · simp [E, diagBlock, Matrix.mul_diagonal, zMat, hi]
    have hzne : g * zMat x * g⁻¹ ≠ 0 := by
      intro h0
      apply hx.2
      calc
        zMat x = g⁻¹ * (g * zMat x * g⁻¹) * g := (inv_conj_cancel g (zMat x) hu).symm
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    rcases mk_leftUnit_mem (g * E * g⁻¹) (g * zMat x * g⁻¹)
      (by rw [conjMul, diagBlock_idemp])
      (by rw [conjMul, hEz])
      (by rw [conjMul, hzE, mul_zero, zero_mul])
      hzne
      (by rw [rank_conj g E hx.1, diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero])
      h1 with ⟨y, hy, hyW⟩
    exact ⟨y, hy, (hspanP x hx).trans hyW.symm⟩

private lemma isIrreducible_rightUnit {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    IsIrreducible (rightUnitLocus n r) := by
  let ι := (Fin n × Fin n) ⊕ (Fin (n - r) × Fin r)
  let gP : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (.inl (i, j))
  let E : Mat n := diagBlock n 0 r
  let cE : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) := Matrix.of fun i j => MvPolynomial.C (E i j)
  let zP : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) := Matrix.of fun i j =>
    if hi : r ≤ i.1 then
      if hj : j.1 < r then MvPolynomial.X (.inr (⟨i.1 - r, by omega⟩, ⟨j.1, hj⟩))
      else 0
    else 0
  let P : Fin 2 → Fin n → Fin n → MvPolynomial ι ℂ :=
    ![fun a b => (gP * cE * gP.adjugate) a b,
      fun a b => (gP * zP * gP.adjugate) a b]
  let zMat (x : ι → ℂ) : Mat n := Matrix.of fun i j =>
    if hi : r ≤ i.1 then
      if hj : j.1 < r then x (.inr (⟨i.1 - r, by omega⟩, ⟨j.1, hj⟩)) else 0
    else 0
  let gMat (x : ι → ℂ) : Mat n := Matrix.of fun i j => x (.inl (i, j))
  let Ω : Set (ι → ℂ) := {x | (gMat x).det ≠ 0 ∧ zMat x ≠ 0}
  have hspanP : ∀ x ∈ Ω,
      Submodule.span ℂ (Set.range (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b))) =
        Submodule.span ℂ ({gMat x * E * (gMat x)⁻¹,
          gMat x * zMat x * (gMat x)⁻¹} : Set (Mat n)) := by
    intro x hx
    have hadj : ∀ u v, MvPolynomial.eval x (gP.adjugate u v) = (gMat x).adjugate u v :=
      fun u v => by
        have := congr_arg (fun A : Mat n => A u v) (map_adjugate_eval x gP)
        simpa [gP, gMat] using this
    have hevz : ∀ u v, MvPolynomial.eval x (zP u v) = zMat x u v := fun u v => by
      by_cases hu' : r ≤ u.1 <;> by_cases hv' : v.1 < r <;> simp [zP, zMat, hu', hv']
    have hpair : (fun i => Matrix.of fun a b => MvPolynomial.eval x (P i a b)) =
        ![gMat x * E * (gMat x).adjugate, gMat x * zMat x * (gMat x).adjugate] := by
      ext i a b
      fin_cases i <;> simp [P, Matrix.mul_apply, gP, gMat, cE, hevz, hadj]
    rw [hpair, span_pair_eq_range, adjugate_conj_span _ E (zMat x) hx.1]
  apply isIrreducible_of_polyParam P Ω
  · intro R hR
    have hdet : gP.det ≠ 0 := detPoly_ne_zero Sum.inl Sum.inl_injective
    let b0 : MvPolynomial ι ℂ := MvPolynomial.X (.inr (⟨0, by omega⟩, ⟨0, by omega⟩))
    have hb0 : b0 ≠ 0 := MvPolynomial.X_ne_zero _
    rcases mvPoly_exists_nonzero (mul_ne_zero (mul_ne_zero hdet hb0) hR) with ⟨x, hx⟩
    rw [map_mul, map_mul] at hx
    have h1x := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have h2x := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have h3x := right_ne_zero_of_mul hx
    refine ⟨x, ⟨?_, ?_⟩, h3x⟩
    · have hdx : MvPolynomial.eval x gP.det = (gMat x).det := by
        rw [RingHom.map_det]; congr 1; ext i j; simp [gP, gMat]
      rw [← hdx]; exact h1x
    · intro hz0
      have := congr_fun (congr_fun hz0 ⟨r, hr⟩) ⟨0, by omega⟩
      have hlt0 : (0 : ℕ) < r := h1
      simp only [zMat, Matrix.of_apply, Matrix.zero_apply, dif_pos (le_refl r),
        dif_pos hlt0] at this
      have hsub0 : (⟨r - r, by omega⟩ : Fin (n - r)) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self r)
      rw [hsub0] at this
      exact h2x (by simpa [b0] using this)
  · rintro y ⟨e, z, he, hze, hez, hz, her, hyW⟩
    rcases idemp_conj e he her with ⟨_, g, hg, heeq⟩
    have hu : IsUnit g.det := Ne.isUnit hg
    let z' : Mat n := g⁻¹ * z * g
    have hz'E : z' * E = z' := by
      calc
        (g⁻¹ * z * g) * E = g⁻¹ * (z * (g * E * g⁻¹)) * g := by
          simp only [mul_assoc, Matrix.nonsing_inv_mul g hu, mul_one]
        _ = g⁻¹ * (z * e) * g := by rw [← heeq]
        _ = z' := by rw [hze]
    have hEz' : E * z' = 0 := by
      calc
        E * (g⁻¹ * z * g) = g⁻¹ * (g * E * g⁻¹) * z * g := by
          simp only [← mul_assoc, Matrix.nonsing_inv_mul g hu, one_mul]
        _ = g⁻¹ * (e * z) * g := by rw [← heeq, mul_assoc g⁻¹ e z]
        _ = 0 := by rw [hez, mul_zero, zero_mul]
    have hz'ne : z' ≠ 0 := by
      intro h0
      apply hz
      calc
        z = g * z' * g⁻¹ := (conj_inv_cancel g z hu).symm
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    let x : ι → ℂ
      | .inl p => g p.1 p.2
      | .inr q => z' ⟨r + q.1.1, by have := q.1.2; omega⟩ ⟨q.2.1, lt_trans q.2.2 hr⟩
    have hzx : zMat x = z' := by
      ext i j
      by_cases hi : r ≤ i.1
      · by_cases hj : j.1 < r
        · simp only [zMat, Matrix.of_apply, dif_pos hi, dif_pos hj, x]
          have h1e : (⟨r + (i.1 - r), by have := i.2; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rw [h1e]
        · simp only [zMat, Matrix.of_apply, dif_pos hi, dif_neg hj]
          have h0 : (z' * E) i j = z' i j := by rw [hz'E]
          simpa [E, diagBlock, Matrix.mul_diagonal, hj] using h0
      · simp only [zMat, Matrix.of_apply, dif_neg hi]
        have h0 : (E * z') i j = 0 := by rw [hEz']; rfl
        have hi' : i.1 < r := by omega
        simpa [E, diagBlock, Matrix.diagonal_mul, hi'] using h0.symm
    have hgx : gMat x = g := by ext i j; rfl
    have hxΩ : x ∈ Ω := ⟨by rwa [hgx], by rwa [hzx]⟩
    have hzz : g * z' * g⁻¹ = z := conj_inv_cancel g z hu
    refine ⟨x, hxΩ, ?_⟩
    rw [hspanP x hxΩ, hgx, hzx, hzz, ← heeq, hyW]
  · intro x hx
    let g := gMat x
    have hu : IsUnit g.det := Ne.isUnit hx.1
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    have hzE : zMat x * E = zMat x := by
      ext i j
      by_cases hj : j.1 < r <;> simp [E, diagBlock, Matrix.mul_diagonal, zMat, hj]
    have hEz : E * zMat x = 0 := by
      ext i j
      by_cases hi : i.1 < r
      · have hi' : ¬ r ≤ i.1 := by omega
        simp [E, diagBlock, Matrix.diagonal_mul, zMat, hi, hi']
      · simp [E, diagBlock, Matrix.diagonal_mul, hi]
    have hzne : g * zMat x * g⁻¹ ≠ 0 := by
      intro h0
      apply hx.2
      calc
        zMat x = g⁻¹ * (g * zMat x * g⁻¹) * g := (inv_conj_cancel g (zMat x) hu).symm
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    rcases mk_rightUnit_mem (g * E * g⁻¹) (g * zMat x * g⁻¹)
      (by rw [conjMul, diagBlock_idemp])
      (by rw [conjMul, hzE])
      (by rw [conjMul, hEz, mul_zero, zero_mul])
      hzne
      (by rw [rank_conj g E hx.1, diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero])
      h1 with ⟨y, hy, hyW⟩
    exact ⟨y, hy, (hspanP x hx).trans hyW.symm⟩

private lemma isIrreducible_componentClosure (n : ℕ) (idx : ComponentIndex n) :
    IsIrreducible (componentClosure n idx) := by
  cases idx with
  | orthIdemp r₁ r₂ h₁ h₁₂ hsum =>
    exact (isIrreducible_orthIdemp h₁ (le_trans h₁ h₁₂) hsum).closure
  | leftUnit r h₁ hr =>
    exact (isIrreducible_leftUnit h₁ hr).closure
  | rightUnit r h₁ hr =>
    exact (isIrreducible_rightUnit h₁ hr).closure

private lemma isIrreducible_unitalComponentClosure (n : ℕ) (idx : UnitalComponentIndex n) :
    IsIrreducible (unitalComponentClosure n idx) :=
  (isIrreducible_unitalIdemp idx.2.1 idx.2.2).closure

/-! ### Section 4: Elementary nilpotent canonical forms and 1-parameter deformations -/

private lemma trace_conj {n : ℕ} (g A : Mat n) (hu : IsUnit g.det) :
    (g * A * g⁻¹).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul g hu, one_mul]

private lemma trace_diagBlock0 {n r : ℕ} (hr : r ≤ n) :
    (diagBlock n 0 r).trace = (r : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, diagBlock, Matrix.diagonal_apply_eq, Nat.zero_le, true_and]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r
  rw [← Finset.sum_filter]
  have hc : S.card = r := by
    let fn : Fin r → S := fun k =>
      ⟨⟨k.1, lt_of_lt_of_le k.2 hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
    have hb : Function.Bijective fn :=
      ⟨fun a b h => Fin.ext (congr_arg (fun s : S => s.1.1) h),
        fun s => ⟨⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
    rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
  simpa [S] using congr_arg (Nat.cast (R := ℂ)) hc

private lemma idemp_rank_of_trace {n r : ℕ} (e : Mat n) (he : e * e = e)
    (htr : e.trace = (r : ℂ)) : e.rank = r := by
  rcases idemp_conj e he rfl with ⟨hle, g, hg, heq⟩
  have hu : IsUnit g.det := Ne.isUnit hg
  have htr1 : e.trace = (diagBlock n 0 e.rank).trace := by
    calc
      e.trace = (g * diagBlock n 0 e.rank * g⁻¹).trace := congr_arg Matrix.trace heq
      _ = (g⁻¹ * (g * diagBlock n 0 e.rank)).trace := Matrix.trace_mul_comm _ _
      _ = (diagBlock n 0 e.rank).trace := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul g hu, one_mul]
  have htr2 : (diagBlock n 0 e.rank).trace = (e.rank : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, diagBlock, Matrix.diagonal_apply_eq, Nat.zero_le,
      true_and]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < e.rank
    have hsum : (∑ i : Fin n, if i.1 < e.rank then (1 : ℂ) else 0) = (S.card : ℂ) := by
      rw [← Finset.sum_filter]
      simp [S]
    rw [hsum]
    congr 1
    let f : Fin e.rank → S := fun k =>
      ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
    have hbij : Function.Bijective f :=
      ⟨fun a b h => Fin.ext (congr_arg (fun s : S => s.1.1) h),
        fun s => ⟨⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
    rw [← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
  exact Nat.cast_injective (htr2.symm.trans (htr1.symm.trans htr))

private lemma extend_linIndep_in_subspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {a m : ℕ} (hV : Module.finrank ℂ V = m)
    (u : Fin a → V) (hu : LinearIndependent ℂ u) :
    a ≤ m ∧ ∃ w : Fin (m - a) → V,
      LinearIndependent ℂ (Sum.elim u w) ∧
      Submodule.span ℂ (Set.range (Sum.elim u w)) = ⊤ := by
  have hle : a ≤ m := by
    have := hu.fintype_card_le_finrank
    rwa [Fintype.card_fin, hV] at this
  let S := Submodule.span ℂ (Set.range u)
  rcases Submodule.exists_isCompl S with ⟨C, hC⟩
  have hdimS : Module.finrank ℂ S = a := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hdimC : Module.finrank ℂ C = m - a := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let bC := Module.finBasisOfFinrankEq ℂ C hdimC
  let w : Fin (m - a) → V := fun j => (bC j).1
  have hli : LinearIndependent ℂ (Sum.elim u w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsp : (∑ i, c (.inl i) • u i) + (∑ j, c (.inr j) • w j) = 0 := by
      simpa [Fintype.sum_sum_type] using hc
    have h1 : ∑ i, c (.inl i) • u i ∈ S :=
      Submodule.sum_mem S fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : ∑ j, c (.inr j) • w j ∈ C :=
      Submodule.sum_mem C fun j _ => C.smul_mem _ (bC j).2
    have h1eq : ∑ i, c (.inl i) • u i = -(∑ j, c (.inr j) • w j) :=
      eq_neg_of_add_eq_zero_left hsp
    have hmem : ∑ i, c (.inl i) • u i ∈ S ⊓ C := ⟨h1, h1eq ▸ C.neg_mem h2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have hmem2 : ∑ j, c (.inr j) • w j = 0 := by simpa [hmem] using hsp
    rintro (i | j)
    · exact Fintype.linearIndependent_iff.mp hu _ hmem i
    · exact Fintype.linearIndependent_iff.mp bC.linearIndependent _
        (Subtype.ext (by simpa [w] using hmem2)) j
  have htop : Submodule.span ℂ (Set.range (Sum.elim u w)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hV]
    omega
  exact ⟨hle, w, hli, htop⟩

private lemma sq_zero_end_basis {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] {m : ℕ} (hm : Module.finrank ℂ U = m)
    (T : Module.End ℂ U) (hT : T ∘ₗ T = 0) :
    ∀ k : ℕ, Module.finrank ℂ (LinearMap.range T) = k →
    ∃ h2k : 2 * k ≤ m, ∃ b : Fin m → U, LinearIndependent ℂ b ∧
      (∀ s : Fin k, T (b ⟨2 * s.1, by omega⟩) = 0 ∧
        T (b ⟨2 * s.1 + 1, by omega⟩) = b ⟨2 * s.1, by omega⟩) ∧
      (∀ j : Fin m, 2 * k ≤ j.1 → T (b j) = 0) := by
  intro k hk_def
  let R := LinearMap.range T
  let K := LinearMap.ker T
  have hRK : R ≤ K := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun hT x
  have hrn : k + Module.finrank ℂ K = m := by
    simpa [R, K, hk_def, hm] using LinearMap.finrank_range_add_finrank_ker T
  let bR := Module.finBasisOfFinrankEq ℂ R hk_def
  let bR' : Fin k → R := bR
  choose v hv using fun s : Fin k => (bR' s).2
  let uK : Fin k → K := fun s => ⟨(bR' s).1, hRK (bR' s).2⟩
  have huK : LinearIndependent ℂ uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hval : ∑ i, c i • (bR' i).1 = 0 := by simpa [uK] using congr_arg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp bR.linearIndependent c (Subtype.ext (by simpa [bR']
      using hval)) s
  rcases extend_linIndep_in_subspace (m := m - k) (by omega) uK huK with
    ⟨hkle, wK, hliK, _⟩
  have h2k : 2 * k ≤ m := by omega
  let b : Fin m → U := fun j =>
    if hj : j.1 < 2 * k then
      if j.1 % 2 = 0 then (bR' ⟨j.1 / 2, by omega⟩).1
      else v ⟨j.1 / 2, by omega⟩
    else (wK ⟨j.1 - 2 * k, by omega⟩).1
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hTsum : T (∑ j : Fin m, c j • b j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hTsum
    have hTb : ∀ j : Fin m, T (c j • b j) =
        if hj : j.1 < 2 * k then
          if j.1 % 2 = 0 then 0 else c j • (bR' ⟨j.1 / 2, by omega⟩).1
        else 0 := by
      intro j
      rw [map_smul]
      by_cases hj : j.1 < 2 * k
      · by_cases hp : j.1 % 2 = 0
        · simp only [b, dif_pos hj, if_pos hp]
          have : T (bR' ⟨j.1 / 2, by omega⟩).1 = 0 := hRK (bR' _).2
          rw [this, smul_zero]
        · simp only [b, dif_pos hj, if_neg hp, hv]
      · simp only [b, dif_neg hj]
        have : T (wK ⟨j.1 - 2 * k, by omega⟩).1 = 0 := (wK _).2
        rw [this, smul_zero]
    simp_rw [hTb] at hTsum
    have hodd : ∀ s : Fin k, c ⟨2 * s.1 + 1, by omega⟩ = 0 := by
      have hrew : (∑ s : Fin k, c ⟨2 * s.1 + 1, by omega⟩ • (bR' s).1) = 0 := by
        rw [← hTsum]
        symm
        let f : Fin k → Fin m := fun s => ⟨2 * s.1 + 1, by omega⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image (fun s₁ _ s₂ _ h => Fin.ext (by
            have := congr_arg Fin.val h; dsimp [f] at this; omega))]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hlt : 2 * s.1 + 1 < 2 * k := by omega
          have hmod : (2 * s.1 + 1) % 2 ≠ 0 := by omega
          have hdiv : (⟨(2 * s.1 + 1) / 2, by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
          simp [f, dif_pos hlt, hdiv]
        · intro j _ hjnot
          by_cases hj : j.1 < 2 * k
          · by_cases hp : j.1 % 2 = 0
            · simp [dif_pos hj, if_pos hp]
            · exfalso
              apply hjnot
              rw [Finset.mem_image]
              exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
          · simp [dif_neg hj]
      exact Fintype.linearIndependent_iff.mp bR.linearIndependent _ (Subtype.ext (by simpa [bR']
        using hrew))
    let cK : Fin k ⊕ Fin (m - k - k) → ℂ
      | .inl s => c ⟨2 * s.1, by omega⟩
      | .inr t => c ⟨2 * k + t.1, by omega⟩
    have hcK : ∑ x, cK x • Sum.elim uK wK x = 0 := by
      apply Subtype.ext
      have hval : (∑ s : Fin k, c ⟨2 * s.1, by omega⟩ • (bR' s).1) +
          (∑ t : Fin (m - k - k), c ⟨2 * k + t.1, by omega⟩ • (wK t).1) =
          ∑ j : Fin m, c j • b j := by
        symm
        let S₁ : Finset (Fin m) := Finset.univ.image fun s : Fin k => ⟨2 * s.1, by omega⟩
        let S₂ : Finset (Fin m) :=
          Finset.univ.image fun t : Fin (m - k - k) => ⟨2 * k + t.1, by omega⟩
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          rcases Finset.mem_image.mp h1 with ⟨s, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨t, _, heq⟩
          have := congr_arg Fin.val heq; dsimp at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)), Finset.sum_union hdisj]
        · congr 1
          · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
              have := congr_arg Fin.val h; dsimp at this; omega))]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hlt : 2 * s.1 < 2 * k := by omega
            have hmod : (2 * s.1) % 2 = 0 := by omega
            have hdiv : (⟨2 * s.1 / 2, by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
            simp only [b, dif_pos hlt, if_pos hmod, hdiv]
          · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
              have := congr_arg Fin.val h; dsimp at this; omega))]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hlt : ¬ 2 * k + t.1 < 2 * k := by omega
            have hsub : (⟨2 * k + t.1 - 2 * k, by omega⟩ : Fin (m - k - k)) = t :=
              Fin.ext (by dsimp; omega)
            simp only [b, dif_neg hlt, hsub]
        · intro j _ hjnot
          rw [Finset.mem_union, not_or] at hjnot
          by_cases hj : j.1 < 2 * k
          · by_cases hp : j.1 % 2 = 0
            · exfalso; apply hjnot.1; rw [Finset.mem_image]
              exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            · have hjeq : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hjeq, hodd ⟨j.1 / 2, by omega⟩, zero_smul]
          · exfalso; apply hjnot.2; rw [Finset.mem_image]
            exact ⟨⟨j.1 - 2 * k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      simpa [cK, uK, Fintype.sum_sum_type, hc] using hval
    have hallK := Fintype.linearIndependent_iff.mp hliK cK hcK
    intro j
    by_cases hj : j.1 < 2 * k
    · by_cases hp : j.1 % 2 = 0
      · have hjeq : j = ⟨2 * (j.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        exact hallK (.inl ⟨j.1 / 2, by omega⟩)
      · have hjeq : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        exact hodd ⟨j.1 / 2, by omega⟩
    · have hjeq : j = ⟨2 * k + (j.1 - 2 * k), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]
      exact hallK (.inr ⟨j.1 - 2 * k, by omega⟩)
  refine ⟨h2k, b, hli, ?_, ?_⟩
  · intro s
    have hlt0 : 2 * s.1 < 2 * k := by omega
    have hlt1 : 2 * s.1 + 1 < 2 * k := by omega
    have hm0 : (2 * s.1) % 2 = 0 := by omega
    have hm1 : (2 * s.1 + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨2 * s.1 / 2, by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * s.1 + 1) / 2, by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
    refine ⟨?_, ?_⟩
    · simp only [b, dif_pos hlt0, if_pos hm0, hd0]
      exact hRK (bR' s).2
    · simp only [b, dif_pos hlt1, if_neg hm1, hd1, dif_pos hlt0, if_pos hm0, hd0, hv]
  · intro j hj
    have hnot : ¬ j.1 < 2 * k := by omega
    simp only [b, dif_neg hnot]
    exact (wK _).2

private def defBlock2 (n start k : ℕ) (t : ℂ) : Mat n := Matrix.of fun i j =>
  if start ≤ i.1 ∧ i.1 < start + 2 * k ∧ (i.1 - start) % 2 = 0 then
    if j.1 = i.1 then t else if j.1 = i.1 + 1 then 1 else 0
  else 0

private lemma defBlock2_sq {n start k : ℕ} (h : start + 2 * k ≤ n) (t : ℂ) :
    defBlock2 n start k t * defBlock2 n start k t = t • defBlock2 n start k t := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : start ≤ i.1 ∧ i.1 < start + 2 * k ∧ (i.1 - start) % 2 = 0
  · rw [Finset.sum_eq_single i]
    · simp [defBlock2, hi]
    · intro l _ hli
      have hne : l.1 ≠ i.1 := fun he => hli (Fin.ext he)
      by_cases hl1 : l.1 = i.1 + 1
      · have hnotl : ¬ (l.1 - start) % 2 = 0 := by omega
        simp only [defBlock2, Matrix.of_apply, if_pos hi, if_neg hne, if_pos hl1, one_mul]
        rw [if_neg (fun h' => hnotl h'.2.2)]
      · simp [defBlock2, hi, hne, hl1]
    · intro hn; exact (hn (Finset.mem_univ i)).elim
  · have _ := h
    simp [defBlock2, hi]

private lemma defBlock2_trace {n start k : ℕ} (h : start + 2 * k ≤ n) (t : ℂ) :
    (defBlock2 n start k t).trace = (k : ℂ) * t := by
  simp only [Matrix.trace, Matrix.diag, defBlock2, Matrix.of_apply]
  let f : Fin k → Fin n := fun s => ⟨start + 2 * s.1, by omega⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ he => Fin.ext (by
      have := congr_arg Fin.val he; dsimp [f] at this; omega))]
    have hterm : ∀ s : Fin k,
        (if start ≤ (f s).1 ∧ (f s).1 < start + 2 * k ∧ ((f s).1 - start) % 2 = 0
          then t else 0) = t := fun s => if_pos ⟨by dsimp [f]; omega, by dsimp [f]; omega,
            by dsimp [f]; omega⟩
    simp [hterm]
  · intro i _ hinot
    refine if_neg fun hi => hinot ?_
    rw [Finset.mem_image]
    exact ⟨⟨(i.1 - start) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩

private lemma diagBlock_mul_defBlock2_in {n r k : ℕ} (h : 2 * k ≤ r) (t : ℂ) :
    diagBlock n 0 r * defBlock2 n 0 k t = defBlock2 n 0 k t ∧
      defBlock2 n 0 k t * diagBlock n 0 r = defBlock2 n 0 k t := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hi : i.1 < r
    · simp [diagBlock, Matrix.diagonal_mul, hi]
    · simp [diagBlock, Matrix.diagonal_mul, hi, defBlock2]; omega
  · ext i j
    by_cases hj : j.1 < r
    · simp [diagBlock, Matrix.mul_diagonal, hj]
    · simp only [diagBlock, Matrix.mul_diagonal, Nat.zero_le, true_and, if_neg hj, mul_zero]
      symm
      simp only [defBlock2, Matrix.of_apply, Nat.zero_le, true_and, zero_add, Nat.sub_zero]
      by_cases hi : i.1 < 2 * k ∧ i.1 % 2 = 0
      · have h1 : j.1 ≠ i.1 := by omega
        have h2 : j.1 ≠ i.1 + 1 := by omega
        simp [hi, h1, h2]
      · simp [hi]

private lemma diagBlock_mul_defBlock2_out {n r k : ℕ} (t : ℂ) :
    diagBlock n 0 r * defBlock2 n r k t = 0 ∧
      defBlock2 n r k t * diagBlock n 0 r = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hi : i.1 < r
    · have hnot : ¬ (r ≤ i.1 ∧ i.1 < r + 2 * k ∧ (i.1 - r) % 2 = 0) := by omega
      simp [diagBlock, Matrix.diagonal_mul, hi, defBlock2, hnot]
    · simp [diagBlock, Matrix.diagonal_mul, hi]
  · ext i j
    by_cases hj : j.1 < r
    · simp only [diagBlock, Matrix.mul_diagonal, Nat.zero_le, true_and, if_pos hj, mul_one,
        Matrix.zero_apply]
      by_cases hi : r ≤ i.1 ∧ i.1 < r + 2 * k ∧ (i.1 - r) % 2 = 0
      · have h1 : j.1 ≠ i.1 := by omega
        have h2 : j.1 ≠ i.1 + 1 := by omega
        simp [defBlock2, hi, h1, h2]
      · simp [defBlock2, hi]
    · simp [diagBlock, Matrix.mul_diagonal, hj]

private noncomputable def defBlock2Poly (n start k : ℕ) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
  if start ≤ i.1 ∧ i.1 < start + 2 * k ∧ (i.1 - start) % 2 = 0 then
    if j.1 = i.1 then Polynomial.X else if j.1 = i.1 + 1 then 1 else 0
  else 0

private lemma eval_defBlock2Poly (n start k : ℕ) (t : ℂ) :
    Matrix.of (fun i j => (defBlock2Poly n start k i j).eval t) = defBlock2 n start k t := by
  ext i j
  by_cases hi : start ≤ i.1 ∧ i.1 < start + 2 * k ∧ (i.1 - start) % 2 = 0
  · by_cases h1 : j.1 = i.1
    · simp [defBlock2Poly, defBlock2, hi, h1]
    · by_cases h2 : j.1 = i.1 + 1 <;> simp [defBlock2Poly, defBlock2, hi, h1, h2]
  · simp [defBlock2Poly, defBlock2, hi]

private noncomputable def conjPoly {n : ℕ} (g : Mat n)
    (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  (g.map Polynomial.C) * M * (g⁻¹.map Polynomial.C)

private lemma eval_conjPoly {n : ℕ} (g : Mat n)
    (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : ℂ) :
    Matrix.of (fun a b => (conjPoly g M a b).eval t) =
      g * Matrix.of (fun a b => (M a b).eval t) * g⁻¹ := by
  ext a b
  simp [conjPoly, Matrix.mul_apply, Polynomial.eval_finsetSum, Finset.sum_mul]

private lemma typeA2_conj {n : ℕ} (e η : Mat n)
    (he : e * e = e) (heη : e * η = η) (hηe : η * e = η)
    (hη2 : η * η = 0) (hηne : η ≠ 0) :
    ∃ r k : ℕ, 1 ≤ k ∧ 2 * k ≤ r ∧ r ≤ n ∧
      ∃ g : Mat n, g.det ≠ 0 ∧
        e = g * diagBlock n 0 r * g⁻¹ ∧
        η = g * defBlock2 n 0 k 0 * g⁻¹ := by
  let U := LinearMap.range e.mulVecLin
  let K := LinearMap.ker e.mulVecLin
  let r := Module.finrank ℂ U
  have heU : ∀ u ∈ U, e.mulVecLin u = u := by
    rintro _ ⟨x, rfl⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec x) he
  have hηU : ∀ u ∈ U, η.mulVecLin u ∈ U := by
    intro u _
    refine ⟨η.mulVecLin u, ?_⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec u) heη
  have hηK : ∀ u ∈ K, η.mulVecLin u = 0 := by
    intro u hu
    have h1 : η.mulVecLin (e.mulVecLin u) = η.mulVecLin u := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congr_arg (·.mulVec u) hηe
    rw [hu, map_zero] at h1
    exact h1.symm
  let T : Module.End ℂ U :=
    { toFun := fun u => ⟨η.mulVecLin u.1, hηU u.1 u.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul _ c a.1) }
  have hT2 : T ∘ₗ T = 0 := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    change η.mulVec (η.mulVec u.1) = 0
    rw [Matrix.mulVec_mulVec, hη2, Matrix.zero_mulVec]
  let k := Module.finrank ℂ (LinearMap.range T)
  have hkpos : 1 ≤ k := by
    have hTne : T ≠ 0 := by
      intro h0
      apply hηne
      apply Matrix.ext_of_mulVec_single
      intro j
      let x : Fin n → ℂ := Pi.single j 1
      have hx : x = e.mulVecLin x + (x - e.mulVecLin x) := by simp
      have hxK : x - e.mulVecLin x ∈ K := by
        change e.mulVecLin (x - e.mulVecLin x) = 0
        rw [map_sub, heU _ ⟨x, rfl⟩, sub_self]
      have hTu : η.mulVecLin (e.mulVecLin x) = 0 :=
        congr_arg Subtype.val (LinearMap.congr_fun h0 ⟨e.mulVecLin x, ⟨x, rfl⟩⟩)
      calc
        η.mulVec x = η.mulVecLin (e.mulVecLin x) + η.mulVecLin (x - e.mulVecLin x) := by
          conv_lhs => rw [hx]
          exact map_add η.mulVecLin _ _
        _ = (0 : Mat n).mulVec x := by rw [hTu, hηK _ hxK, add_zero, Matrix.zero_mulVec]
    have hne : LinearMap.range T ≠ ⊥ := by
      intro hb
      apply hTne
      apply LinearMap.ext; intro u
      have : T u ∈ (⊥ : Submodule ℂ U) := hb ▸ ⟨u, rfl⟩
      rwa [Submodule.mem_bot] at this
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨y, hy, hy0⟩
    have : Nontrivial (LinearMap.range T) := ⟨⟨y, hy⟩, 0, fun h => hy0 (congr_arg Subtype.val h)⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := LinearMap.range T))
  rcases sq_zero_end_basis (m := r) rfl T hT2 k rfl with ⟨h2k, bU, hlibU, hpair, htail⟩
  have hrn : r + Module.finrank ℂ K = n := by
    simpa [U, K, r] using LinearMap.finrank_range_add_finrank_ker e.mulVecLin
  have hrle : r ≤ n := by omega
  let bK : Fin (n - r) → K := Module.finBasisOfFinrankEq ℂ K (by omega)
  have hlibK : LinearIndependent ℂ bK :=
    (Module.finBasisOfFinrankEq ℂ K (by omega)).linearIndependent
  let b : Fin n → (Fin n → ℂ) := fun j =>
    if hj : j.1 < r then (bU ⟨j.1, hj⟩).1 else (bK ⟨j.1 - r, by omega⟩).1
  have hlib : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ i : Fin r, c ⟨i.1, by omega⟩ • (bU i).1) +
        (∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bK l).1) = 0 := by
      rw [← hc]
      let S₁ : Finset (Fin n) := Finset.univ.image fun i : Fin r => ⟨i.1, by omega⟩
      let S₂ : Finset (Fin n) := Finset.univ.image fun l : Fin (n - r) => ⟨r + l.1, by omega⟩
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l, _, he⟩
        have := congr_arg Fin.val he; dsimp at this; omega
      have huniv : S₁ ∪ S₂ = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, S₁, S₂, Finset.mem_image,
          true_and]
        by_cases hj : j.1 < r
        · exact Or.inl ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨j.1 - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [← huniv, Finset.sum_union hdisj]
      congr 1
      · dsimp only [S₁]
        rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
          have := congr_arg Fin.val h; dsimp at this; exact this))]
        exact Finset.sum_congr rfl fun i _ => by simp [b, i.2]
      · dsimp only [S₂]
        rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
          have := congr_arg Fin.val h; dsimp at this; omega))]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hnot : ¬ r + l.1 < r := by omega
        have hsub : (⟨r + l.1 - r, by omega⟩ : Fin (n - r)) = l := Fin.ext (by dsimp; omega)
        simp only [b, dif_neg hnot, hsub]
    have hsU : ∑ i : Fin r, c ⟨i.1, by omega⟩ • (bU i).1 ∈ U :=
      Submodule.sum_mem U fun i _ => U.smul_mem _ (bU i).2
    have hsK : ∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bK l).1 ∈ K :=
      Submodule.sum_mem K fun l _ => K.smul_mem _ (bK l).2
    have hsU0 : ∑ i : Fin r, c ⟨i.1, by omega⟩ • (bU i).1 = 0 := by
      have := congr_arg e.mulVecLin hsplit
      rw [map_add, heU _ hsU, hsK, add_zero, map_zero] at this
      exact this
    have hsK0 : ∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bK l).1 = 0 := by
      simpa [hsU0] using hsplit
    intro j
    by_cases hj : j.1 < r
    · exact Fintype.linearIndependent_iff.mp hlibU _ (Subtype.ext (by simpa using hsU0)) ⟨j.1, hj⟩
    · have hjeq : j = ⟨r + (j.1 - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]
      exact Fintype.linearIndependent_iff.mp hlibK _
        (Subtype.ext (by simpa using hsK0)) ⟨j.1 - r, by omega⟩
  rcases basis_to_inv_matrix b hlib with ⟨g, hgdet, hgcol⟩
  refine ⟨r, k, hkpos, h2k, hrle, g, hgdet, ?_, ?_⟩
  · apply conj_eq_of_action g e (diagBlock n 0 r) hgdet
    intro j
    rw [hgcol j]
    have hd : (diagBlock n 0 r).mulVecLin (Pi.single j 1) =
        if j.1 < r then Pi.single j 1 else 0 := by
      ext i
      by_cases hi : i = j
      · subst hi; by_cases hj : i.1 < r <;> simp [diagBlock, Matrix.mulVec_diagonal, hj]
      · by_cases hj : j.1 < r <;>
          simp [diagBlock, Matrix.mulVec_diagonal, hj, Pi.single_eq_of_ne hi]
    rw [hd]
    by_cases hj : j.1 < r
    · rw [if_pos hj, hgcol j]; simp only [b, dif_pos hj]; exact heU _ (bU _).2
    · rw [if_neg hj, map_zero]; simp only [b, dif_neg hj]; exact (bK _).2
  · apply conj_eq_of_action g η (defBlock2 n 0 k 0) hgdet
    intro j
    rw [hgcol j]
    by_cases hj2 : j.1 < 2 * k
    · by_cases hp : j.1 % 2 = 0
      · have hd0 : (defBlock2 n 0 k 0).mulVecLin (Pi.single j 1) = 0 := by
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
            Pi.zero_apply,
            defBlock2, Nat.zero_le, true_and, zero_add, Nat.sub_zero]
          by_cases hi : i.1 < 2 * k ∧ i.1 % 2 = 0
          · have h2 : j.1 ≠ i.1 + 1 := by omega
            by_cases h1 : j.1 = i.1 <;> simp [hi, h1, h2]
          · simp [hi]
        rw [hd0, map_zero]
        have hjr : j.1 < r := by omega
        simp only [b, dif_pos hjr]
        have hjeq : (⟨j.1, hjr⟩ : Fin r) = ⟨2 * (j.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        exact congr_arg Subtype.val (hpair ⟨j.1 / 2, by omega⟩).1
      · let j' : Fin n := ⟨j.1 - 1, by omega⟩
        have hd1 : (defBlock2 n 0 k 0).mulVecLin (Pi.single j 1) = Pi.single j' 1 := by
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, defBlock2,
            Nat.zero_le, true_and, zero_add, Nat.sub_zero]
          by_cases hi : i = j'
          · subst hi
            have hok : j'.1 < 2 * k ∧ j'.1 % 2 = 0 := ⟨by dsimp [j']; omega, by dsimp [j']; omega⟩
            have h1 : j.1 ≠ j'.1 := by dsimp [j']; omega
            have h2 : j.1 = j'.1 + 1 := by dsimp [j']; omega
            simp [hok, h2]
          · rw [Pi.single_eq_of_ne hi]
            by_cases hok : i.1 < 2 * k ∧ i.1 % 2 = 0
            · have h2 : j.1 ≠ i.1 + 1 := fun he => hi (Fin.ext (by dsimp [j']; omega))
              by_cases h1 : j.1 = i.1 <;> simp [hok, h2]
            · simp [hok]
        rw [hd1, hgcol j']
        have hjr : j.1 < r := by omega
        have hj'r : j'.1 < r := by dsimp [j']; omega
        simp only [b, dif_pos hjr, dif_pos hj'r]
        let s : Fin k := ⟨j.1 / 2, by omega⟩
        have h1 : (⟨j.1, hjr⟩ : Fin r) = ⟨2 * s.1 + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
        have h0 : (⟨j'.1, hj'r⟩ : Fin r) = ⟨2 * s.1, by omega⟩ :=
          Fin.ext (by dsimp [s, j']; omega)
        rw [h1, h0]
        exact congr_arg Subtype.val (hpair s).2
    · have hd0 : (defBlock2 n 0 k 0).mulVecLin (Pi.single j 1) = 0 := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
          Pi.zero_apply,
          defBlock2, Nat.zero_le, true_and, zero_add, Nat.sub_zero]
        by_cases hi : i.1 < 2 * k ∧ i.1 % 2 = 0
        · have h1 : j.1 ≠ i.1 := by omega
          have h2 : j.1 ≠ i.1 + 1 := by omega
          simp [hi, h1, h2]
        · simp [hi]
      rw [hd0, map_zero]
      by_cases hjr : j.1 < r
      · simp only [b, dif_pos hjr]
        exact congr_arg Subtype.val (htail ⟨j.1, hjr⟩ (by dsimp; omega))
      · simp only [b, dif_neg hjr]
        exact hηK _ (bK _).2

private lemma mem_closure_typeA2 {n : ℕ} (W : subalgebraVariety n 2) (e η : Mat n)
    (he : e * e = e) (heη : e * η = η) (hηe : η * e = η)
    (hη2 : η * η = 0) (hηne : η ≠ 0)
    (hW : W.1.1 = Submodule.span ℂ ({e, η} : Set (Mat n))) :
    ∃ idx : ComponentIndex n, W ∈ componentClosure n idx := by
  rcases typeA2_conj e η he heη hηe hη2 hηne with ⟨r, k, hk1, h2k, hrn, g, hg, heeq, hηeq⟩
  have hu : IsUnit g.det := Ne.isUnit hg
  let idx : ComponentIndex n := .orthIdemp k (r - k) hk1 (by omega) (by omega)
  refine ⟨idx, ?_⟩
  let P : Fin 2 → Fin n → Fin n → Polynomial ℂ :=
    ![fun a b => Polynomial.C (e a b),
      fun a b => conjPoly g (defBlock2Poly n 0 k) a b]
  apply mem_closure_of_polyCurve P
  · have h0 : (fun i => Matrix.of fun a b => (P i a b).eval 0) = ![e, η] := by
      ext i a b
      fin_cases i
      · simp [P]
      · change (conjPoly g (defBlock2Poly n 0 k) a b).eval 0 = _
        have h1 := congr_arg (fun A : Mat n => A a b) (eval_conjPoly g (defBlock2Poly n 0 k) 0)
        simp only [Matrix.of_apply] at h1
        rw [h1, eval_defBlock2Poly, hηeq]; rfl
    rw [h0, span_pair_eq_range, hW]
  · intro t ht
    let D := defBlock2 n 0 k t
    let E := diagBlock n 0 r
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    let f₁ : Mat n := g * (t⁻¹ • D) * g⁻¹
    let f₂ : Mat n := e - f₁
    have hD1 : (t⁻¹ • D) * (t⁻¹ • D) = t⁻¹ • D := by
      rw [Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm]; dsimp only [D]; rw [defBlock2_sq (by omega),
        smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hED := diagBlock_mul_defBlock2_in (n := n) h2k t
    have hf₁ : f₁ * f₁ = f₁ := by rw [conjMul, hD1]
    have hef₁ : e * f₁ = f₁ := by rw [heeq, conjMul, Algebra.mul_smul_comm, hED.1]
    have hf₁e : f₁ * e = f₁ := by rw [heeq, conjMul, Algebra.smul_mul_assoc, hED.2]
    have hf₂ : f₂ * f₂ = f₂ := by
      dsimp [f₂]; rw [sub_mul, mul_sub, mul_sub, he, hef₁, hf₁e, hf₁]; abel
    have h12 : f₁ * f₂ = 0 := by dsimp [f₂]; rw [mul_sub, hf₁e, hf₁, sub_self]
    have h21 : f₂ * f₁ = 0 := by dsimp [f₂]; rw [sub_mul, hef₁, hf₁, sub_self]
    have hrk₁ : f₁.rank = k := by
      apply idemp_rank_of_trace f₁ hf₁
      have htr : f₁.trace = (t⁻¹ • D).trace := by
        dsimp [f₁]; rw [trace_conj g _ hu]
      rw [htr, Matrix.trace_smul, defBlock2_trace (by omega), smul_eq_mul, ← mul_assoc,
        mul_comm t⁻¹ (k : ℂ), mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hrk₂ : f₂.rank = r - k := by
      apply idemp_rank_of_trace f₂ hf₂
      have htre : e.trace = (r : ℂ) := by
        rw [heeq, trace_conj g _ hu]
        have hdb : (diagBlock n 0 r).rank = r := by
          rw [diagBlock_rank (Nat.zero_le _) hrn, Nat.sub_zero]
        have htr' : (diagBlock n 0 r).trace = (r : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, diagBlock, Matrix.diagonal_apply_eq,
            Nat.zero_le, true_and]
          let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r
          rw [← Finset.sum_filter]
          have hcard : S.card = r := by
            let fn : Fin r → S := fun s =>
              ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
            have hb : Function.Bijective fn :=
              ⟨fun a b h => Fin.ext (congr_arg (fun s : S => s.1.1) h),
                fun s => ⟨⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
            rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
          simpa [S] using congr_arg (Nat.cast (R := ℂ)) hcard
        exact htr'
      have htrf₁ : f₁.trace = (k : ℂ) := by
        dsimp [f₁]; rw [trace_conj g _ hu,
          Matrix.trace_smul, defBlock2_trace (by omega), smul_eq_mul, ← mul_assoc,
          mul_comm t⁻¹ (k : ℂ), mul_assoc, inv_mul_cancel₀ ht, mul_one]
      have hkle : k ≤ r := by omega
      dsimp [f₂]; rw [Matrix.trace_sub, htre, htrf₁, Nat.cast_sub hkle]
    rcases mk_orthIdemp_mem f₁ f₂ hf₁ hf₂ h12 h21 hrk₁ hrk₂ hk1 (by omega) with ⟨y, hy, hyW⟩
    refine ⟨y, hy, ?_⟩
    have hpt : (fun i => Matrix.of fun a b => (P i a b).eval t) = ![e, t • f₁] := by
      ext i a b
      fin_cases i
      · simp [P]
      · change (conjPoly g (defBlock2Poly n 0 k) a b).eval t = _
        have h1 := congr_arg (fun A : Mat n => A a b) (eval_conjPoly g (defBlock2Poly n 0 k) t)
        simp only [Matrix.of_apply] at h1
        rw [h1, eval_defBlock2Poly]
        have htf : t • f₁ = g * D * g⁻¹ := by
          dsimp [f₁]
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
        rw [htf]; rfl
    rw [hpt, span_pair_eq_range, hyW]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro w hw; rcases Set.mem_insert_iff.mp hw with hw | hw
      · rw [hw, show e = f₁ + f₂ by dsimp [f₂]; abel]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [Set.mem_singleton_iff.mp hw]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      intro w hw; rcases Set.mem_insert_iff.mp hw with hw | hw
      · rw [hw]; exact mem_span_of_smul_mem (A := f₁) ht
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [Set.mem_singleton_iff.mp hw]
        have hf1m : f₁ ∈ Submodule.span ℂ ({e, t • f₁} : Set (Mat n)) :=
          mem_span_of_smul_mem (A := f₁) ht
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) hf1m

private lemma mem_closure_unitalA2 {n : ℕ} (W : unitalSubalgebraVariety n 2) (η : Mat n)
    (hη2 : η * η = 0) (hηne : η ≠ 0)
    (hW : W.1.1 = Submodule.span ℂ ({(1 : Mat n), η} : Set (Mat n))) :
    ∃ idx : UnitalComponentIndex n, W ∈ unitalComponentClosure n idx := by
  rcases typeA2_conj (1 : Mat n) η (mul_one 1) (one_mul η) (mul_one η) hη2 hηne with
    ⟨r, k, hk1, h2k, hrn, g, hg, h1eq, hηeq⟩
  have hu : IsUnit g.det := Ne.isUnit hg
  have hr_eq : r = n := by
    have h1r : (1 : Mat n).rank = n := by simp
    rw [h1eq, rank_conj g _ hg, diagBlock_rank (Nat.zero_le _) hrn, Nat.sub_zero] at h1r
    exact h1r
  rw [hr_eq] at h2k
  refine ⟨⟨k, hk1, h2k⟩, ?_⟩
  let P : Fin 2 → Fin n → Fin n → Polynomial ℂ :=
    ![fun a b => Polynomial.C ((1 : Mat n) a b),
      fun a b => conjPoly g (defBlock2Poly n 0 k) a b]
  apply mem_closure_of_polyCurve P
  · have h0 : (fun i => Matrix.of fun a b => (P i a b).eval 0) = ![(1 : Mat n), η] := by
      ext i a b
      fin_cases i
      · simp [P]
      · change (conjPoly g (defBlock2Poly n 0 k) a b).eval 0 = _
        have h1 := congr_arg (fun A : Mat n => A a b) (eval_conjPoly g (defBlock2Poly n 0 k) 0)
        simp only [Matrix.of_apply] at h1
        rw [h1, eval_defBlock2Poly, hηeq]; rfl
    rw [h0, span_pair_eq_range, hW]
  · intro t ht
    let D := defBlock2 n 0 k t
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    let f₁ : Mat n := g * (t⁻¹ • D) * g⁻¹
    let f₂ : Mat n := 1 - f₁
    have hf₁ : f₁ * f₁ = f₁ := by
      dsimp only [f₁, D]; rw [conjMul]; congr 2
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, defBlock2_sq (by omega),
        smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hf₂ : f₂ * f₂ = f₂ := by
      dsimp [f₂]; simp only [sub_mul, mul_sub, mul_one, one_mul, hf₁]; abel
    have h12 : f₁ * f₂ = 0 := by dsimp [f₂]; rw [mul_sub, mul_one, hf₁, sub_self]
    have h21 : f₂ * f₁ = 0 := by dsimp [f₂]; rw [sub_mul, one_mul, hf₁, sub_self]
    have htrf₁ : f₁.trace = (k : ℂ) := by
      dsimp [f₁]; rw [trace_conj g _ hu,
        Matrix.trace_smul, defBlock2_trace (by omega), smul_eq_mul, ← mul_assoc,
        mul_comm t⁻¹ (k : ℂ), mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hrk₁ : f₁.rank = k := idemp_rank_of_trace f₁ hf₁ htrf₁
    have hrk₂ : f₂.rank = n - k := by
      apply idemp_rank_of_trace f₂ hf₂
      have hkle : k ≤ n := by omega
      dsimp [f₂]
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htrf₁, Nat.cast_sub hkle]
    rcases mk_unitalIdemp_mem f₁ f₂ hf₁ hf₂ h12 h21 (by simp [f₂]) hrk₁ hrk₂ hk1 h2k with
      ⟨y, hy, hyW⟩
    refine ⟨y, hy, ?_⟩
    have hpt : (fun i => Matrix.of fun a b => (P i a b).eval t) = ![(1 : Mat n), t • f₁] := by
      ext i a b
      fin_cases i
      · simp [P]
      · change (conjPoly g (defBlock2Poly n 0 k) a b).eval t = _
        have h1 := congr_arg (fun A : Mat n => A a b) (eval_conjPoly g (defBlock2Poly n 0 k) t)
        simp only [Matrix.of_apply] at h1
        rw [h1, eval_defBlock2Poly]
        have htf : t • f₁ = g * D * g⁻¹ := by
          dsimp [f₁]
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
        rw [htf]; rfl
    rw [hpt, span_pair_eq_range, hyW]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro w hw; rcases Set.mem_insert_iff.mp hw with hw | hw
      · rw [hw, show (1 : Mat n) = f₁ + f₂ by dsimp [f₂]; abel]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [Set.mem_singleton_iff.mp hw]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      intro w hw; rcases Set.mem_insert_iff.mp hw with hw | hw
      · rw [hw]; exact mem_span_of_smul_mem (A := f₁) ht
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [Set.mem_singleton_iff.mp hw]
        have hf1m : f₁ ∈ Submodule.span ℂ ({(1 : Mat n), t • f₁} : Set (Mat n)) :=
          mem_span_of_smul_mem (A := f₁) ht
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) hf1m

private lemma mem_closure_typeA5 {n : ℕ} (W : subalgebraVariety n 2) (e z : Mat n)
    (he : e * e = e) (hene : e ≠ 0) (hez : e * z = 0) (hze : z * e = 0)
    (hz2 : z * z = 0) (hzne : z ≠ 0)
    (hW : W.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n))) :
    ∃ idx : ComponentIndex n, W ∈ componentClosure n idx := by
  let f : Mat n := 1 - e
  have hf : f * f = f := by
    dsimp [f]; simp only [sub_mul, mul_sub, mul_one, one_mul, he]; abel
  have hfz : f * z = z := by dsimp [f]; rw [sub_mul, one_mul, hez, sub_zero]
  have hzf : z * f = z := by dsimp [f]; rw [mul_sub, mul_one, hze, sub_zero]
  rcases typeA2_conj f z hf hfz hzf hz2 hzne with ⟨m, k, hk1, h2k, hmn, g, hg, hfeq, hzeq⟩
  have hu : IsUnit g.det := Ne.isUnit hg
  let r := n - m
  have heeq : e = g * diagBlock n m n * g⁻¹ := by
    have hef : e = 1 - f := by dsimp [f]; abel
    rw [hef, hfeq]
    have h1 : (1 : Mat n) = g * (diagBlock n 0 m + diagBlock n m n) * g⁻¹ := by
      rw [diagBlock_add_compl hmn, mul_one, Matrix.mul_nonsing_inv g hu]
    rw [h1, mul_add, add_mul, add_sub_cancel_left]
  have hrk_e : e.rank = r := by
    rw [heeq, rank_conj g _ hg, diagBlock_rank hmn le_rfl]
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : e.rank = 0 := by omega
    exact hene (mat_eq_zero_of_rank_zero hr0)
  let r₁ := min r k
  let r₂ := max r k
  refine ⟨.orthIdemp r₁ r₂ (by omega) (min_le_max) (by omega), ?_⟩
  let P : Fin 2 → Fin n → Fin n → Polynomial ℂ :=
    ![fun a b => Polynomial.C (e a b),
      fun a b => conjPoly g (defBlock2Poly n 0 k) a b]
  apply mem_closure_of_polyCurve P
  · have h0 : (fun i => Matrix.of fun a b => (P i a b).eval 0) = ![e, z] := by
      ext i a b
      fin_cases i
      · simp [P]
      · change (conjPoly g (defBlock2Poly n 0 k) a b).eval 0 = _
        have h1 := congr_arg (fun A : Mat n => A a b) (eval_conjPoly g (defBlock2Poly n 0 k) 0)
        simp only [Matrix.of_apply] at h1
        rw [h1, eval_defBlock2Poly, hzeq]; rfl
    rw [h0, span_pair_eq_range, hW]
  · intro t ht
    let D := defBlock2 n 0 k t
    have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
      intro A B
      calc
        (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (A * B) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    let e' : Mat n := g * (t⁻¹ • D) * g⁻¹
    have he' : e' * e' = e' := by
      dsimp only [e', D]; rw [conjMul]; congr 2
      have h2kn : 0 + 2 * k ≤ n := by omega
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, defBlock2_sq h2kn,
        smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hMD := diagBlock_mul_defBlock2_in (n := n) h2k t
    have hfe' : f * e' = e' := by rw [hfeq, conjMul, Algebra.mul_smul_comm, hMD.1]
    have he'f : e' * f = e' := by rw [hfeq, conjMul, Algebra.smul_mul_assoc, hMD.2]
    have hee' : e * e' = 0 := by
      have hef : e = 1 - f := by dsimp [f]; abel
      rw [hef, sub_mul, one_mul, hfe', sub_self]
    have he'e : e' * e = 0 := by
      have hef : e = 1 - f := by dsimp [f]; abel
      rw [hef, mul_sub, mul_one, he'f, sub_self]
    have hrk_e' : e'.rank = k := by
      apply idemp_rank_of_trace e' he'
      dsimp [e']; rw [trace_conj g _ hu,
        Matrix.trace_smul, defBlock2_trace (by omega), smul_eq_mul, ← mul_assoc,
        mul_comm t⁻¹ (k : ℂ), mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hpt : (fun i => Matrix.of fun a b => (P i a b).eval t) = ![e, t • e'] := by
      ext i a b
      fin_cases i
      · simp [P]
      · change (conjPoly g (defBlock2Poly n 0 k) a b).eval t = _
        have h1 := congr_arg (fun A : Mat n => A a b) (eval_conjPoly g (defBlock2Poly n 0 k) t)
        simp only [Matrix.of_apply] at h1
        rw [h1, eval_defBlock2Poly]
        have htf : t • e' = g * D * g⁻¹ := by
          dsimp [e']
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
        rw [htf]; rfl
    have hspEq : Submodule.span ℂ ({e, t • e'} : Set (Mat n)) =
        Submodule.span ℂ ({e, e'} : Set (Mat n)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact mem_span_of_smul_mem (A := e') ht
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    by_cases hrk : r ≤ k
    · have hm1 : r₁ = r := min_eq_left hrk
      have hm2 : r₂ = k := max_eq_right hrk
      rcases mk_orthIdemp_mem e e' he he' hee' he'e (hm1 ▸ hrk_e) (hm2 ▸ hrk_e')
        (by omega) (by omega) with ⟨y, hy, hyW⟩
      exact ⟨y, hy, by rw [hpt, span_pair_eq_range, hspEq, hyW]⟩
    · have hkr : k ≤ r := by omega
      have hm1 : r₁ = k := min_eq_right hkr
      have hm2 : r₂ = r := max_eq_left hkr
      rcases mk_orthIdemp_mem e' e he' he he'e hee' (hm1 ▸ hrk_e') (hm2 ▸ hrk_e)
        (by omega) (by omega) with ⟨y, hy, hyW⟩
      exact ⟨y, hy, by rw [hpt, span_pair_eq_range, hspEq, Set.pair_comm, hyW]⟩

private def defBlock32 (n a b : ℕ) (t : ℂ) : Mat n := Matrix.of fun i j =>
  if i.1 < 3 * a then
    if i.1 % 3 = 0 then
      if j.1 = i.1 then 2 * t else if j.1 = i.1 + 1 then 1 else 0
    else if i.1 % 3 = 1 then
      if j.1 = i.1 then t else if j.1 = i.1 + 1 then 1 else 0
    else 0
  else if i.1 < 3 * a + 2 * b then
    if (i.1 - 3 * a) % 2 = 0 then
      if j.1 = i.1 then t else if j.1 = i.1 + 1 then 1 else 0
    else 0
  else 0

private noncomputable def defBlock32Poly (n a b : ℕ) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
  if i.1 < 3 * a then
    if i.1 % 3 = 0 then
      if j.1 = i.1 then Polynomial.C 2 * Polynomial.X else if j.1 = i.1 + 1 then 1 else 0
    else if i.1 % 3 = 1 then
      if j.1 = i.1 then Polynomial.X else if j.1 = i.1 + 1 then 1 else 0
    else 0
  else if i.1 < 3 * a + 2 * b then
    if (i.1 - 3 * a) % 2 = 0 then
      if j.1 = i.1 then Polynomial.X else if j.1 = i.1 + 1 then 1 else 0
    else 0
  else 0

private lemma eval_defBlock32Poly (n a b : ℕ) (t : ℂ) :
    Matrix.of (fun i j => (defBlock32Poly n a b i j).eval t) = defBlock32 n a b t := by
  ext i j
  simp only [defBlock32Poly, defBlock32, Matrix.of_apply]
  split_ifs <;> simp

private lemma defBlock32_sq_apply {n a b : ℕ} (h : 3 * a + 2 * b ≤ n) (t : ℂ) (i j : Fin n) :
    (defBlock32 n a b t * defBlock32 n a b t) i j =
      if i.1 < 3 * a then
        if i.1 % 3 = 0 then
          if j.1 = i.1 then 4 * t ^ 2
          else if j.1 = i.1 + 1 then 3 * t
          else if j.1 = i.1 + 2 then 1 else 0
        else if i.1 % 3 = 1 then
          if j.1 = i.1 then t ^ 2 else if j.1 = i.1 + 1 then t else 0
        else 0
      else if i.1 < 3 * a + 2 * b then
        if (i.1 - 3 * a) % 2 = 0 then
          if j.1 = i.1 then t ^ 2 else if j.1 = i.1 + 1 then t else 0
        else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi3 : i.1 < 3 * a
  · by_cases hm0 : i.1 % 3 = 0
    · let i1 : Fin n := ⟨i.1 + 1, by omega⟩
      have hne01 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
      rw [← Finset.sum_subset (Finset.subset_univ ({i, i1} : Finset (Fin n))),
        Finset.sum_pair hne01]
      · have hi1_3 : i1.1 < 3 * a := by dsimp [i1]; omega
        have hi1_m0 : i1.1 % 3 ≠ 0 := by dsimp [i1]; omega
        have hi1_m1 : i1.1 % 3 = 1 := by dsimp [i1]; omega
        simp only [defBlock32, Matrix.of_apply, if_pos hi3, if_pos hm0, if_pos hi1_3,
          if_neg hi1_m0, if_pos hi1_m1,
          if_true]
        have h10 : i1.1 ≠ i.1 := by dsimp [i1]; omega
        have h11 : i1.1 = i.1 + 1 := rfl
        have h12 : i1.1 + 1 = i.1 + 2 := rfl
        simp only [if_neg h10, if_pos h11, h12, one_mul]
        by_cases hj0 : j.1 = i.1
        · have : j.1 ≠ i.1 + 1 := by omega
          have : j.1 ≠ i.1 + 2 := by omega
          simp_all; ring
        · by_cases hj1 : j.1 = i.1 + 1
          · have : j.1 ≠ i.1 + 2 := by omega
            simp_all; ring
          · by_cases hj2 : j.1 = i.1 + 2 <;> simp_all
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have h1 : l.1 ≠ i.1 := fun he => hl.1 (Fin.ext he)
        have h2 : l.1 ≠ i.1 + 1 := fun he => hl.2 (Fin.ext he)
        simp [defBlock32, hi3, hm0, h1, h2]
    · by_cases hm1 : i.1 % 3 = 1
      · let i1 : Fin n := ⟨i.1 + 1, by omega⟩
        have hne01 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
        rw [← Finset.sum_subset (Finset.subset_univ ({i, i1} : Finset (Fin n))),
          Finset.sum_pair hne01]
        · have hi1_3 : i1.1 < 3 * a := by dsimp [i1]; omega
          have hi1_m0 : i1.1 % 3 ≠ 0 := by dsimp [i1]; omega
          have hi1_m1 : i1.1 % 3 ≠ 1 := by dsimp [i1]; omega
          simp only [defBlock32, Matrix.of_apply, if_pos hi3, if_neg hm0, if_pos hm1, if_pos hi1_3,
            if_neg hi1_m0, if_neg hi1_m1, mul_zero, add_zero]
          by_cases hj0 : j.1 = i.1
          · simp [hj0]; ring
          · by_cases hj1 : j.1 = i.1 + 1 <;> simp [hj0, hj1]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have h1 : l.1 ≠ i.1 := fun he => hl.1 (Fin.ext he)
          have h2 : l.1 ≠ i.1 + 1 := fun he => hl.2 (Fin.ext he)
          simp [defBlock32, hi3, hm1, h1, h2]
      · simp only [defBlock32, Matrix.of_apply, if_pos hi3, if_neg hm0, if_neg hm1, zero_mul,
        Finset.sum_const_zero]
  · by_cases hi2 : i.1 < 3 * a + 2 * b
    · by_cases hm0 : (i.1 - 3 * a) % 2 = 0
      · rw [Finset.sum_eq_single i]
        · simp only [defBlock32, Matrix.of_apply, if_neg hi3, if_pos hi2, if_pos hm0, if_true]
          by_cases hj0 : j.1 = i.1
          · simp [hj0]; ring
          · by_cases hj1 : j.1 = i.1 + 1 <;> simp [hj0, hj1]
        · intro l _ hli
          have h1 : l.1 ≠ i.1 := fun he => hli (Fin.ext he)
          by_cases h2 : l.1 = i.1 + 1
          · have hl3 : ¬ l.1 < 3 * a := by omega
            have hl2 : l.1 < 3 * a + 2 * b := by omega
            have hlm : (l.1 - 3 * a) % 2 ≠ 0 := by omega
            simp only [defBlock32, Matrix.of_apply, if_neg hi3, if_pos hi2, if_pos hm0,
              if_neg h1, if_pos h2, if_neg hl3, if_pos hl2, if_neg hlm, mul_zero]
          · simp [defBlock32, hi3, hi2, hm0, h1, h2]
        · intro hn; exact (hn (Finset.mem_univ i)).elim
      · simp [defBlock32, hi3, hi2, hm0]
    · simp [defBlock32, hi3, hi2]

private lemma defBlock32_cubic {n a b : ℕ} (h : 3 * a + 2 * b ≤ n) (t : ℂ) :
    let D := defBlock32 n a b t
    D * (D * D) = (3 * t) • (D * D) - (2 * t ^ 2) • D := by
  intro D
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, defBlock32_sq_apply h t i j]
  by_cases hi3 : i.1 < 3 * a
  · by_cases hm0 : i.1 % 3 = 0
    · let i1 : Fin n := ⟨i.1 + 1, by omega⟩
      have hne01 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
      rw [← Finset.sum_subset (Finset.subset_univ ({i, i1} : Finset (Fin n))),
        Finset.sum_pair hne01, defBlock32_sq_apply h t i j, defBlock32_sq_apply h t i1 j]
      · have hi1_3 : i1.1 < 3 * a := by dsimp [i1]; omega
        have hi1_m0 : i1.1 % 3 ≠ 0 := by dsimp [i1]; omega
        have hi1_m1 : i1.1 % 3 = 1 := by dsimp [i1]; omega
        have h10 : i1.1 ≠ i.1 := by dsimp [i1]; omega
        have h11 : i1.1 = i.1 + 1 := rfl
        have h12 : i1.1 + 1 = i.1 + 2 := rfl
        simp only [D, defBlock32, Matrix.of_apply, if_pos hi3, if_pos hm0, if_pos hi1_3,
          if_neg hi1_m0,
          if_pos hi1_m1, if_true, if_neg h10, if_pos h11, h12, one_mul]
        have hi1_val : i1.1 = i.1 + 1 := rfl
        simp only [hi1_val]
        by_cases hj0 : j.1 = i.1
        · simp [hj0]; ring
        · by_cases hj1 : j.1 = i.1 + 1
          · simp [hj1]; ring
          · by_cases hj2 : j.1 = i.1 + 2
            · simp [hj2]; ring
            · simp [hj0, hj1, hj2]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have h1 : l.1 ≠ i.1 := fun he => hl.1 (Fin.ext he)
        have h2 : l.1 ≠ i.1 + 1 := fun he => hl.2 (Fin.ext he)
        simp [D, defBlock32, hi3, hm0, h1, h2]
    · by_cases hm1 : i.1 % 3 = 1
      · let i1 : Fin n := ⟨i.1 + 1, by omega⟩
        have hne01 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
        rw [← Finset.sum_subset (Finset.subset_univ ({i, i1} : Finset (Fin n))),
          Finset.sum_pair hne01, defBlock32_sq_apply h t i j, defBlock32_sq_apply h t i1 j]
        · have hi1_3 : i1.1 < 3 * a := by dsimp [i1]; omega
          have hi1_m0 : i1.1 % 3 ≠ 0 := by dsimp [i1]; omega
          have hi1_m1 : i1.1 % 3 ≠ 1 := by dsimp [i1]; omega
          simp only [D, defBlock32, Matrix.of_apply, if_pos hi3, if_neg hm0, if_pos hm1,
            if_pos hi1_3,
            if_neg hi1_m0, if_neg hi1_m1, mul_zero, add_zero]
          by_cases hj0 : j.1 = i.1
          · simp_all; ring
          · by_cases hj1 : j.1 = i.1 + 1
            · simp [hj1]; ring
            · simp [hj0, hj1]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have h1 : l.1 ≠ i.1 := fun he => hl.1 (Fin.ext he)
          have h2 : l.1 ≠ i.1 + 1 := fun he => hl.2 (Fin.ext he)
          simp [D, defBlock32, hi3, hm1, h1, h2]
      · simp only [D, defBlock32, Matrix.of_apply, if_pos hi3, if_neg hm0, if_neg hm1, zero_mul,
        Finset.sum_const_zero, mul_zero, sub_zero]
  · by_cases hi2 : i.1 < 3 * a + 2 * b
    · by_cases hm0 : (i.1 - 3 * a) % 2 = 0
      · rw [Finset.sum_eq_single i, defBlock32_sq_apply h t i j]
        · simp only [D, defBlock32, Matrix.of_apply, if_neg hi3, if_pos hi2, if_pos hm0, if_true]
          by_cases hj0 : j.1 = i.1
          · simp [hj0]; ring
          · by_cases hj1 : j.1 = i.1 + 1
            · simp [hj1]; ring
            · simp [hj0, hj1]
        · intro l _ hli
          have h1 : l.1 ≠ i.1 := fun he => hli (Fin.ext he)
          by_cases h2 : l.1 = i.1 + 1
          · have hl3 : ¬ l.1 < 3 * a := by omega
            have hl2 : l.1 < 3 * a + 2 * b := by omega
            have hlm : (l.1 - 3 * a) % 2 ≠ 0 := by omega
            rw [defBlock32_sq_apply h t l j]
            simp only [D, defBlock32, Matrix.of_apply, if_neg hi3, if_pos hi2, if_pos hm0,
              if_neg h1, if_pos h2, if_neg hl3, if_pos hl2, if_neg hlm, mul_zero]
          · simp [D, defBlock32, hi3, hi2, hm0, h1, h2]
        · intro hn; exact (hn (Finset.mem_univ i)).elim
      · simp [D, defBlock32, hi3, hi2, hm0]
    · simp [D, defBlock32, hi3, hi2]

private lemma defBlock32_traces {n a b : ℕ} (h : 3 * a + 2 * b ≤ n) (t : ℂ) :
    (defBlock32 n a b t).trace = (3 * (a : ℂ) + (b : ℂ)) * t ∧
      (defBlock32 n a b t * defBlock32 n a b t).trace = (5 * (a : ℂ) + (b : ℂ)) * t ^ 2 := by
  let S₀ : Finset (Fin n) := Finset.univ.image fun s : Fin a => ⟨3 * s.1, by omega⟩
  let S₁ : Finset (Fin n) := Finset.univ.image fun s : Fin a => ⟨3 * s.1 + 1, by omega⟩
  let S₂ : Finset (Fin n) := Finset.univ.image fun s : Fin b => ⟨3 * a + 2 * s.1, by omega⟩
  have hd01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i h0 h1 => by
    rcases Finset.mem_image.mp h0 with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨r, _, he⟩
    have := congr_arg Fin.val he; dsimp at this; omega
  have hd012 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun i h01 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨s, _, rfl⟩
      have := congr_arg Fin.val hr; dsimp at this; omega
    · rcases Finset.mem_image.mp h1 with ⟨s, _, rfl⟩
      have := congr_arg Fin.val hr; dsimp at this; omega
  have hc0 : S₀.card = a := by
    rw [Finset.card_image_of_injective _ (fun x y he => Fin.ext (by
      have := congr_arg Fin.val he; dsimp at this; omega)), Finset.card_fin]
  have hc1 : S₁.card = a := by
    rw [Finset.card_image_of_injective _ (fun x y he => Fin.ext (by
      have := congr_arg Fin.val he; dsimp at this; omega)), Finset.card_fin]
  have hc2 : S₂.card = b := by
    rw [Finset.card_image_of_injective _ (fun x y he => Fin.ext (by
      have := congr_arg Fin.val he; dsimp at this; omega)), Finset.card_fin]
  have hsum_gen : ∀ (c₀ c₁ c₂ : ℂ) (fn : Fin n → ℂ),
      (∀ i ∈ S₀, fn i = c₀) → (∀ i ∈ S₁, fn i = c₁) → (∀ i ∈ S₂, fn i = c₂) →
      (∀ i : Fin n, i ∉ (S₀ ∪ S₁) ∪ S₂ → fn i = 0) →
      ∑ i : Fin n, fn i = (a : ℂ) * c₀ + (a : ℂ) * c₁ + (b : ℂ) * c₂ := by
    intro c₀ c₁ c₂ fn h0 h1 h2 hout
    rw [← Finset.sum_subset (Finset.subset_univ ((S₀ ∪ S₁) ∪ S₂)) (fun i _ hi => hout i hi),
      Finset.sum_union hd012, Finset.sum_union hd01,
      Finset.sum_congr rfl (fun i hi => h0 i hi),
      Finset.sum_congr rfl (fun i hi => h1 i hi),
      Finset.sum_congr rfl (fun i hi => h2 i hi)]
    simp [hc0, hc1, hc2]
  have hout_idx : ∀ i : Fin n, i ∉ (S₀ ∪ S₁) ∪ S₂ →
      ¬ (i.1 < 3 * a ∧ (i.1 % 3 = 0 ∨ i.1 % 3 = 1)) ∧
      ¬ (¬ i.1 < 3 * a ∧ i.1 < 3 * a + 2 * b ∧ (i.1 - 3 * a) % 2 = 0) := by
    intro i hi
    simp only [Finset.mem_union, not_or] at hi
    refine ⟨?_, ?_⟩
    · rintro ⟨h3, hm0 | hm1⟩
      · exact hi.1.1 (Finset.mem_image.mpr ⟨⟨i.1 / 3, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
      · exact hi.1.2 (Finset.mem_image.mpr ⟨⟨i.1 / 3, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
    · rintro ⟨hn3, h2, hm⟩
      exact hi.2 (Finset.mem_image.mpr ⟨⟨(i.1 - 3 * a) / 2, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)
  refine ⟨?_, ?_⟩
  · change ∑ i : Fin n, defBlock32 n a b t i i = _
    rw [hsum_gen (2 * t) t t (fun i => defBlock32 n a b t i i)]
    · ring
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      have h3 : 3 * s.1 < 3 * a := by omega
      have hm : 3 * s.1 % 3 = 0 := by omega
      simp [defBlock32, h3, hm]
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      have h3 : 3 * s.1 + 1 < 3 * a := by omega
      have hm0 : (3 * s.1 + 1) % 3 ≠ 0 := by omega
      have hm1 : (3 * s.1 + 1) % 3 = 1 := by omega
      simp [defBlock32, h3, hm1]
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      have hn3 : ¬ 3 * a + 2 * s.1 < 3 * a := by omega
      have h2 : 3 * a + 2 * s.1 < 3 * a + 2 * b := by omega
      have hm : (3 * a + 2 * s.1 - 3 * a) % 2 = 0 := by omega
      simp [defBlock32, hn3, h2]
    · intro i hi
      rcases hout_idx i hi with ⟨h1, h2⟩
      by_cases h3 : i.1 < 3 * a
      · have hm0 : i.1 % 3 ≠ 0 := fun hm => h1 ⟨h3, Or.inl hm⟩
        have hm1 : i.1 % 3 ≠ 1 := fun hm => h1 ⟨h3, Or.inr hm⟩
        simp only [defBlock32, Matrix.of_apply, if_pos h3, if_neg hm0, if_neg hm1]
      · by_cases h2' : i.1 < 3 * a + 2 * b
        · have hm : (i.1 - 3 * a) % 2 ≠ 0 := fun hm => h2 ⟨h3, h2', hm⟩
          simp only [defBlock32, Matrix.of_apply, if_neg h3, if_pos h2', if_neg hm]
        · simp [defBlock32, h3, h2']
  · change ∑ i : Fin n, (defBlock32 n a b t * defBlock32 n a b t) i i = _
    rw [hsum_gen (4 * t ^ 2) (t ^ 2) (t ^ 2)
      (fun i => (defBlock32 n a b t * defBlock32 n a b t) i i)]
    · ring
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      rw [defBlock32_sq_apply h]
      have h3 : 3 * s.1 < 3 * a := by omega
      have hm : 3 * s.1 % 3 = 0 := by omega
      simp [h3, hm]
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      rw [defBlock32_sq_apply h]
      have h3 : 3 * s.1 + 1 < 3 * a := by omega
      have hm0 : (3 * s.1 + 1) % 3 ≠ 0 := by omega
      have hm1 : (3 * s.1 + 1) % 3 = 1 := by omega
      simp [h3, hm1]
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      rw [defBlock32_sq_apply h]
      have hn3 : ¬ 3 * a + 2 * s.1 < 3 * a := by omega
      have h2 : 3 * a + 2 * s.1 < 3 * a + 2 * b := by omega
      have hm : (3 * a + 2 * s.1 - 3 * a) % 2 = 0 := by omega
      simp [hn3, h2]
    · intro i hi
      rw [defBlock32_sq_apply h]
      rcases hout_idx i hi with ⟨h1, h2⟩
      by_cases h3 : i.1 < 3 * a
      · have hm0 : i.1 % 3 ≠ 0 := fun hm => h1 ⟨h3, Or.inl hm⟩
        have hm1 : i.1 % 3 ≠ 1 := fun hm => h1 ⟨h3, Or.inr hm⟩
        simp only [if_pos h3, if_neg hm0, if_neg hm1]
      · by_cases h2' : i.1 < 3 * a + 2 * b
        · have hm : (i.1 - 3 * a) % 2 ≠ 0 := fun hm => h2 ⟨h3, h2', hm⟩
          simp only [if_neg h3, if_pos h2', if_neg hm]
        · simp [h3, h2']

private lemma cube_zero_conj {n : ℕ} (u : Mat n) (hu3 : u * u * u = 0) (hu2 : u * u ≠ 0) :
    ∃ a b : ℕ, 1 ≤ a ∧ 3 * a + 2 * b ≤ n ∧
      ∃ g : Mat n, g.det ≠ 0 ∧ u = g * defBlock32 n a b 0 * g⁻¹ := by
  let T := u.mulVecLin
  let T2 := (u * u).mulVecLin
  have hT2_eq : ∀ x, T2 x = T (T x) := fun x => by
    simp [T, T2, Matrix.mulVec_mulVec]
  have hT3 : ∀ x, T (T2 x) = 0 := fun x => by
    have : (u * (u * u)).mulVec x = 0 := by rw [← mul_assoc, hu3, Matrix.zero_mulVec]
    simpa [T, T2, Matrix.mulVec_mulVec] using this
  have hT2T : ∀ x, T2 (T x) = 0 := fun x => by
    change (u * u).mulVec (u.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, mul_assoc, ← mul_assoc u u u, hu3, Matrix.zero_mulVec]
  let R2 := LinearMap.range T2
  let R1 := LinearMap.range T
  let K1 := LinearMap.ker T
  let M := R1 ⊓ K1
  have hR2M : R2 ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨T x, (hT2_eq x).symm⟩, hT3 x⟩
  have hMK : M ≤ K1 := inf_le_right
  let a := Module.finrank ℂ R2
  have ha1 : 1 ≤ a := by
    have hne : R2 ≠ ⊥ := by
      intro hb
      apply hu2
      apply Matrix.ext_of_mulVec_single
      intro j
      have hm : T2 (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hb ▸ ⟨_, rfl⟩
      rw [Submodule.mem_bot] at hm
      simpa only [T2, Matrix.mulVecLin_apply, Matrix.zero_mulVec] using hm
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨y, hy, hy0⟩
    have : Nontrivial R2 := ⟨⟨y, hy⟩, 0, fun h => hy0 (congr_arg Subtype.val h)⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := R2))
  let bR2 := Module.finBasis ℂ R2
  let bR2' : Fin a → R2 := bR2
  choose v hv using fun s : Fin a => (bR2' s).2
  let uM : Fin a → M := fun s => ⟨(bR2' s).1, hR2M (bR2' s).2⟩
  have huM : LinearIndependent ℂ uM := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    exact Fintype.linearIndependent_iff.mp bR2.linearIndependent c
      (Subtype.ext (by simpa [uM] using congr_arg Subtype.val hc)) s
  let mDim := Module.finrank ℂ M
  rcases extend_linIndep_in_subspace (m := mDim) rfl uM huM with ⟨ham, wM, hliM, _⟩
  let b := mDim - a
  choose w hw using fun t : Fin b => (wM t).2.1
  have hTwK : ∀ t : Fin b, T (w t) = (wM t).1 ∧ T (T (w t)) = 0 :=
    fun t => ⟨hw t, (hw t).symm ▸ (wM t).2.2⟩
  let uK : Fin (a + b) → K1 := fun idx =>
    if h : idx.1 < a then ⟨(uM ⟨idx.1, h⟩).1, hMK (uM ⟨idx.1, h⟩).2⟩
    else ⟨(wM ⟨idx.1 - a, by omega⟩).1, hMK (wM ⟨idx.1 - a, by omega⟩).2⟩
  have huK : LinearIndependent ℂ uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c' : Fin a ⊕ Fin b → ℂ
      | .inl s => c ⟨s.1, by omega⟩
      | .inr t => c ⟨a + t.1, by omega⟩
    have hc' : ∑ x, c' x • Sum.elim uM wM x = 0 := by
      apply Subtype.ext
      have hval : (∑ s : Fin a, c ⟨s.1, by omega⟩ • (uM s).1) +
          (∑ t : Fin b, c ⟨a + t.1, by omega⟩ • (wM t).1) =
          ∑ idx : Fin (a + b), c idx • (uK idx).1 := by
        let eqv : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
        rw [← eqv.sum_comp]
        simp only [Fintype.sum_sum_type, eqv, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hca : Fin.castAdd b s = ⟨s.1, by omega⟩ := Fin.ext (Fin.val_castAdd b s)
          rw [hca]; simp only [uK, dif_pos s.2]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hna : Fin.natAdd a t = ⟨a + t.1, by omega⟩ := Fin.ext (Fin.val_natAdd a t)
          have hnot : ¬ a + t.1 < a := by omega
          have hsub : (⟨a + t.1 - a, by omega⟩ : Fin b) = t := Fin.ext (by dsimp; omega)
          rw [hna]; simp only [uK, dif_neg hnot, hsub]
      have h0 : ∑ idx : Fin (a + b), c idx • (uK idx).1 = 0 := by
        simpa using congr_arg Subtype.val hc
      simpa [c', Fintype.sum_sum_type, h0] using hval
    have hall := Fintype.linearIndependent_iff.mp hliM c' hc'
    intro idx
    by_cases h : idx.1 < a
    · exact hall (.inl ⟨idx.1, h⟩)
    · have heq : idx = ⟨a + (idx.1 - a), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hall (.inr ⟨idx.1 - a, by omega⟩)
  let kDim := Module.finrank ℂ K1
  rcases extend_linIndep_in_subspace (m := kDim) rfl uK huK with ⟨habk, zK, hliK, _⟩
  let c := kDim - (a + b)
  let TR1 : R1 →ₗ[ℂ] R2 :=
    { toFun := fun x => ⟨T x.1, by rcases x.2 with ⟨y, hy⟩; exact ⟨y, hy ▸ hT2_eq y⟩⟩
      map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul T r x.1) }
  have hTR1_surj : Function.Surjective TR1 := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    exact ⟨⟨T y, ⟨y, rfl⟩⟩, Subtype.ext (hT2_eq y).symm⟩
  have hkerTR1 : Module.finrank ℂ (LinearMap.ker TR1) = mDim := by
    let eqM : LinearMap.ker TR1 ≃ₗ[ℂ] M :=
      { toFun := fun x => ⟨x.1.1, x.1.2, congr_arg Subtype.val x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eqM.finrank_eq
  have hr1Dim : Module.finrank ℂ R1 = a + mDim := by
    have h1 := LinearMap.finrank_range_add_finrank_ker TR1
    have hrng : LinearMap.range TR1 = ⊤ := LinearMap.range_eq_top.mpr hTR1_surj
    rw [hrng, finrank_top, hkerTR1] at h1
    exact h1.symm
  have hn_eq : 3 * a + 2 * b + c = n := by
    have h1 : Module.finrank ℂ R1 + kDim = n := by
      simpa [R1, K1, kDim] using LinearMap.finrank_range_add_finrank_ker T
    omega
  let basis : Fin n → (Fin n → ℂ) := fun j =>
    if hj3 : j.1 < 3 * a then
      if j.1 % 3 = 0 then T2 (v ⟨j.1 / 3, by omega⟩)
      else if j.1 % 3 = 1 then T (v ⟨j.1 / 3, by omega⟩)
      else v ⟨j.1 / 3, by omega⟩
    else if hj2 : j.1 < 3 * a + 2 * b then
      if (j.1 - 3 * a) % 2 = 0 then T (w ⟨(j.1 - 3 * a) / 2, by omega⟩)
      else w ⟨(j.1 - 3 * a) / 2, by omega⟩
    else (zK ⟨j.1 - (3 * a + 2 * b), by omega⟩).1
  have hli : LinearIndependent ℂ basis := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hγ : ∀ s : Fin a, coeff ⟨3 * s.1 + 2, by omega⟩ = 0 := by
      have h0 : T2 (∑ j, coeff j • basis j) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ j : Fin n, T2 (coeff j • basis j) =
          if hj : j.1 < 3 * a ∧ j.1 % 3 = 2 then
            coeff j • (bR2' ⟨j.1 / 3, by omega⟩).1 else 0 := by
        intro j; rw [map_smul]
        by_cases hj3 : j.1 < 3 * a
        · by_cases hm0 : j.1 % 3 = 0
          · have hnot : j.1 % 3 ≠ 2 := by omega
            have hz : T2 (T2 (v ⟨j.1 / 3, by omega⟩)) = 0 := by rw [hT2_eq, hT3, map_zero]
            simp [basis, dif_pos hj3, if_pos hm0, hnot, hz]
          · by_cases hm1 : j.1 % 3 = 1
            · have hnot : j.1 % 3 ≠ 2 := by omega
              simp [basis, dif_pos hj3, if_neg hm0, if_pos hm1, hnot, hT2T]
            · have hm2 : j.1 % 3 = 2 := by omega
              have hok : j.1 < 3 * a ∧ j.1 % 3 = 2 := ⟨hj3, hm2⟩
              simp only [basis, dif_pos hj3, if_neg hm0, if_neg hm1, dif_pos hok, hv]
        · have hnok : ¬ (j.1 < 3 * a ∧ j.1 % 3 = 2) := fun h => hj3 h.1
          rw [dif_neg hnok]
          by_cases hj2 : j.1 < 3 * a + 2 * b
          · by_cases hm0 : (j.1 - 3 * a) % 2 = 0
            · simp only [basis, dif_neg hj3, dif_pos hj2, if_pos hm0, hT2T, smul_zero]
            · have hz : T2 (w ⟨(j.1 - 3 * a) / 2, by omega⟩) = 0 := by
                rw [hT2_eq, (hTwK _).2]
              simp only [basis, dif_neg hj3, dif_pos hj2, if_neg hm0, hz, smul_zero]
          · have hz : T2 (zK ⟨j.1 - (3 * a + 2 * b), by omega⟩).1 = 0 := by
              rw [hT2_eq, (zK _).2, map_zero]
            simp only [basis, dif_neg hj3, dif_neg hj2, hz, smul_zero]
      simp_rw [hterm] at h0
      have hrew : ∑ s : Fin a, coeff ⟨3 * s.1 + 2, by omega⟩ • (bR2' s).1 = 0 := by
        rw [← h0]; symm
        let f : Fin a → Fin n := fun s => ⟨3 * s.1 + 2, by omega⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
          Finset.sum_image (fun x _ y _ he => Fin.ext (by
            have := congr_arg Fin.val he; dsimp [f] at this; omega))]
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hok : 3 * s.1 + 2 < 3 * a ∧ (3 * s.1 + 2) % 3 = 2 := ⟨by omega, by omega⟩
          have hd : (⟨(3 * s.1 + 2) / 3, by omega⟩ : Fin a) = s := Fin.ext (by dsimp; omega)
          simp only [f, dif_pos hok, hd]
        · intro j _ hjn
          refine dif_neg fun hj => hjn (Finset.mem_image.mpr
            ⟨⟨j.1 / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩)
      exact Fintype.linearIndependent_iff.mp bR2.linearIndependent _ (Subtype.ext (by simpa [bR2']
        using hrew))
    have hβε : (∀ s : Fin a, coeff ⟨3 * s.1 + 1, by omega⟩ = 0) ∧
        (∀ t : Fin b, coeff ⟨3 * a + 2 * t.1 + 1, by omega⟩ = 0) := by
      have h0 : T (∑ j, coeff j • basis j) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0
      let cM : Fin a ⊕ Fin b → ℂ
        | .inl s => coeff ⟨3 * s.1 + 1, by omega⟩
        | .inr t => coeff ⟨3 * a + 2 * t.1 + 1, by omega⟩
      have hcM : ∑ x, cM x • Sum.elim uM wM x = 0 := by
        apply Subtype.ext
        have hval : (∑ s : Fin a, coeff ⟨3 * s.1 + 1, by omega⟩ • (uM s).1) +
            (∑ t : Fin b, coeff ⟨3 * a + 2 * t.1 + 1, by omega⟩ • (wM t).1) =
            ∑ j, T (coeff j • basis j) := by
          symm
          let S₁ : Finset (Fin n) := Finset.univ.image fun s : Fin a => ⟨3 * s.1 + 1, by omega⟩
          let S₂ : Finset (Fin n) :=
            Finset.univ.image fun t : Fin b => ⟨3 * a + 2 * t.1 + 1, by omega⟩
          have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨s, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨t, _, he⟩
            have := congr_arg Fin.val he; dsimp at this; omega
          rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)), Finset.sum_union hdisj]
          · congr 1
            · rw [Finset.sum_image (fun x _ y _ he => Fin.ext (by
                have := congr_arg Fin.val he; dsimp at this; omega))]
              refine Finset.sum_congr rfl fun s _ => ?_
              have h3 : 3 * s.1 + 1 < 3 * a := by omega
              have hm0 : (3 * s.1 + 1) % 3 ≠ 0 := by omega
              have hm1 : (3 * s.1 + 1) % 3 = 1 := by omega
              have hd : (⟨(3 * s.1 + 1) / 3, by omega⟩ : Fin a) = s := Fin.ext (by dsimp; omega)
              simp only [basis, dif_pos h3, if_neg hm0, if_pos hm1, hd, map_smul, ← hT2_eq, hv, uM]
            · rw [Finset.sum_image (fun x _ y _ he => Fin.ext (by
                have := congr_arg Fin.val he; dsimp at this; omega))]
              refine Finset.sum_congr rfl fun t _ => ?_
              have hn3 : ¬ 3 * a + 2 * t.1 + 1 < 3 * a := by omega
              have h2 : 3 * a + 2 * t.1 + 1 < 3 * a + 2 * b := by omega
              have hm : (3 * a + 2 * t.1 + 1 - 3 * a) % 2 ≠ 0 := by omega
              have hd : (⟨(3 * a + 2 * t.1 + 1 - 3 * a) / 2, by omega⟩ : Fin b) = t :=
                Fin.ext (by dsimp; omega)
              simp [basis, dif_neg hn3, dif_pos h2, if_neg hm, hd, map_smul, hw]
          · intro j _ hjn
            rw [Finset.mem_union, not_or] at hjn
            rw [map_smul]
            by_cases hj3 : j.1 < 3 * a
            · by_cases hm0 : j.1 % 3 = 0
              · simp [basis, dif_pos hj3, if_pos hm0, hT3]
              · by_cases hm1 : j.1 % 3 = 1
                · exfalso; exact hjn.1 (Finset.mem_image.mpr
                    ⟨⟨j.1 / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
                · have hjeq : j = ⟨3 * (j.1 / 3) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hjeq, hγ ⟨j.1 / 3, by omega⟩, zero_smul]
            · by_cases hj2 : j.1 < 3 * a + 2 * b
              · by_cases hm0 : (j.1 - 3 * a) % 2 = 0
                · simp [basis, dif_neg hj3, dif_pos hj2, if_pos hm0, (hTwK _).2]
                · exfalso; exact hjn.2 (Finset.mem_image.mpr
                    ⟨⟨(j.1 - 3 * a) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              · have hzk : T (zK ⟨j.1 - (3 * a + 2 * b), by omega⟩).1 = 0 := (zK _).2
                simp only [basis, dif_neg hj3, dif_neg hj2, hzk, smul_zero]
        rw [h0] at hval
        simpa [cM, Fintype.sum_sum_type] using hval
      have hall := Fintype.linearIndependent_iff.mp hliM cM hcM
      exact ⟨fun s => hall (.inl s), fun t => hall (.inr t)⟩
    let cK : Fin (a + b) ⊕ Fin c → ℂ
      | .inl idx =>
        if hx : idx.1 < a then coeff ⟨3 * idx.1, by omega⟩
        else coeff ⟨3 * a + 2 * (idx.1 - a), by have := idx.2; omega⟩
      | .inr l => coeff ⟨3 * a + 2 * b + l.1, by have := l.2; omega⟩
    have hcK : ∑ x, cK x • Sum.elim uK zK x = 0 := by
      apply Subtype.ext
      have hval : (∑ idx : Fin (a + b), cK (.inl idx) • (uK idx).1) +
          (∑ l : Fin c, cK (.inr l) • (zK l).1) = ∑ j, coeff j • basis j := by
        symm
        let f₁ : Fin (a + b) → Fin n := fun idx =>
          if hx : idx.1 < a then ⟨3 * idx.1, by omega⟩
          else ⟨3 * a + 2 * (idx.1 - a), by have := idx.2; omega⟩
        let f₂ : Fin c → Fin n := fun l => ⟨3 * a + 2 * b + l.1, by omega⟩
        have hf₁ : Function.Injective f₁ := by
          intro x y he
          have hv' := congr_arg Fin.val he
          dsimp only [f₁] at hv'
          by_cases hx : x.1 < a <;> by_cases hy : y.1 < a
          · simp only [dif_pos hx, dif_pos hy] at hv'; exact Fin.ext (by omega)
          · simp only [dif_pos hx, dif_neg hy] at hv'; omega
          · simp only [dif_neg hx, dif_pos hy] at hv'; omega
          · simp only [dif_neg hx, dif_neg hy] at hv'; exact Fin.ext (by omega)
        have hf₂ : Function.Injective f₂ := fun x y he => Fin.ext (by
          have := congr_arg Fin.val he; dsimp [f₂] at this; omega)
        let S₁ := Finset.univ.image f₁
        let S₂ := Finset.univ.image f₂
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨l, _, he⟩
          have hv' := congr_arg Fin.val he; dsimp [f₁, f₂] at hv'
          by_cases hx : x.1 < a
          · simp only [dif_pos hx] at hv'; omega
          · simp only [dif_neg hx] at hv'; omega
        rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)), Finset.sum_union hdisj,
          Finset.sum_image (fun x _ y _ he => hf₁ he),
          Finset.sum_image (fun x _ y _ he => hf₂ he)]
        · congr 1
          · refine Finset.sum_congr rfl fun idx _ => ?_
            by_cases hx : idx.1 < a
            · have h3 : 3 * idx.1 < 3 * a := by omega
              have hm : 3 * idx.1 % 3 = 0 := by omega
              have hd : (⟨3 * idx.1 / 3, by omega⟩ : Fin a) = ⟨idx.1,
                hx⟩ := Fin.ext (by dsimp; omega)
              simp only [f₁, cK, uK, dif_pos hx, basis, dif_pos h3, if_pos hm, hd, hv, uM]
            · have hn3 : ¬ 3 * a + 2 * (idx.1 - a) < 3 * a := by omega
              have h2 : 3 * a + 2 * (idx.1 - a) < 3 * a + 2 * b := by omega
              have hm : (3 * a + 2 * (idx.1 - a) - 3 * a) % 2 = 0 := by omega
              have hd : (⟨(3 * a + 2 * (idx.1 - a) - 3 * a) / 2, by omega⟩ : Fin b) =
                  ⟨idx.1 - a, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [f₁, cK, uK, dif_neg hx, basis, dif_neg hn3, dif_pos h2, if_pos hm, hd, hw]
          · refine Finset.sum_congr rfl fun l _ => ?_
            have hn3 : ¬ 3 * a + 2 * b + l.1 < 3 * a := by omega
            have hn2 : ¬ 3 * a + 2 * b + l.1 < 3 * a + 2 * b := by omega
            have hd : (⟨3 * a + 2 * b + l.1 - (3 * a + 2 * b), by omega⟩ : Fin c) = l :=
              Fin.ext (by dsimp; omega)
            simp only [f₂, cK, basis, dif_neg hn3, dif_neg hn2, hd]
        · intro j _ hjn
          rw [Finset.mem_union, not_or] at hjn
          by_cases hj3 : j.1 < 3 * a
          · by_cases hm0 : j.1 % 3 = 0
            · exfalso; apply hjn.1; rw [Finset.mem_image]
              refine ⟨⟨j.1 / 3, by omega⟩, Finset.mem_univ _, ?_⟩
              have hlt : j.1 / 3 < a := by omega
              simp only [f₁, dif_pos hlt]; exact Fin.ext (by dsimp; omega)
            · by_cases hm1 : j.1 % 3 = 1
              · have hjeq : j = ⟨3 * (j.1 / 3) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hjeq, hβε.1 ⟨j.1 / 3, by omega⟩, zero_smul]
              · have hjeq : j = ⟨3 * (j.1 / 3) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hjeq, hγ ⟨j.1 / 3, by omega⟩, zero_smul]
          · by_cases hj2 : j.1 < 3 * a + 2 * b
            · by_cases hm0 : (j.1 - 3 * a) % 2 = 0
              · exfalso; apply hjn.1; rw [Finset.mem_image]
                refine ⟨⟨a + (j.1 - 3 * a) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
                have hlt : ¬ a + (j.1 - 3 * a) / 2 < a := by omega
                simp only [f₁, dif_neg hlt]; exact Fin.ext (by dsimp; omega)
              · have hjeq : j = ⟨3 * a + 2 * ((j.1 - 3 * a) / 2) + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hjeq, hβε.2 ⟨(j.1 - 3 * a) / 2, by omega⟩, zero_smul]
            · exfalso; exact hjn.2 (Finset.mem_image.mpr
                ⟨⟨j.1 - (3 * a + 2 * b), by omega⟩, Finset.mem_univ _,
                  Fin.ext (by dsimp [f₂]; omega)⟩)
      simpa [Fintype.sum_sum_type, hsum] using hval
    have hallK := Fintype.linearIndependent_iff.mp hliK cK hcK
    intro j
    by_cases hj3 : j.1 < 3 * a
    · by_cases hm0 : j.1 % 3 = 0
      · have h1 := hallK (.inl ⟨j.1 / 3, by omega⟩)
        have hlt : j.1 / 3 < a := by omega
        have hjeq : (⟨3 * (j.1 / 3), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa [cK, hlt, hjeq] using h1
      · by_cases hm1 : j.1 % 3 = 1
        · have hjeq : j = ⟨3 * (j.1 / 3) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]; exact hβε.1 ⟨j.1 / 3, by omega⟩
        · have hjeq : j = ⟨3 * (j.1 / 3) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]; exact hγ ⟨j.1 / 3, by omega⟩
    · by_cases hj2 : j.1 < 3 * a + 2 * b
      · by_cases hm0 : (j.1 - 3 * a) % 2 = 0
        · have h1 := hallK (.inl ⟨a + (j.1 - 3 * a) / 2, by omega⟩)
          have hlt : ¬ a + (j.1 - 3 * a) / 2 < a := by omega
          simp only [cK, dif_neg hlt] at h1
          have hjeq : j = ⟨3 * a + 2 * (a + (j.1 - 3 * a) / 2 - a), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hjeq]; exact h1
        · have hjeq : j = ⟨3 * a + 2 * ((j.1 - 3 * a) / 2) + 1,
          by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]; exact hβε.2 ⟨(j.1 - 3 * a) / 2, by omega⟩
      · have h1 := hallK (.inr ⟨j.1 - (3 * a + 2 * b), by omega⟩)
        have hjeq : (⟨3 * a + 2 * b + (j.1 - (3 * a + 2 * b)), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        simpa [cK, hjeq] using h1
  rcases basis_to_inv_matrix basis hli with ⟨g, hgdet, hgcol⟩
  refine ⟨a, b, ha1, by omega, g, hgdet, ?_⟩
  apply conj_eq_of_action g u (defBlock32 n a b 0) hgdet
  intro j
  rw [hgcol j]
  have hshift : ∀ (hprev : 1 ≤ j.1),
      ((j.1 < 3 * a ∧ (j.1 % 3 = 1 ∨ j.1 % 3 = 2)) ∨
        (¬ j.1 < 3 * a ∧ j.1 < 3 * a + 2 * b ∧ (j.1 - 3 * a) % 2 = 1)) →
      (defBlock32 n a b 0).mulVecLin (Pi.single j 1) = Pi.single ⟨j.1 - 1, by omega⟩ 1 := by
    intro hprev hcond
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hi : i = j'
    · subst hi
      rw [Pi.single_eq_same]
      have h1 : j.1 ≠ j'.1 := by dsimp [j']; omega
      have h2 : j.1 = j'.1 + 1 := by dsimp [j']; omega
      rcases hcond with ⟨h3, hm1 | hm2⟩ | ⟨hn3, h2b, hm⟩
      · have hj'3 : j'.1 < 3 * a := by dsimp [j']; omega
        have hj'm : j'.1 % 3 = 0 := by dsimp [j']; omega
        simp [defBlock32, hj'3, hj'm, h2]
      · have hj'3 : j'.1 < 3 * a := by dsimp [j']; omega
        have hj'm0 : j'.1 % 3 ≠ 0 := by dsimp [j']; omega
        have hj'm1 : j'.1 % 3 = 1 := by dsimp [j']; omega
        simp [defBlock32, hj'3, hj'm1, h2]
      · have hj'n3 : ¬ j'.1 < 3 * a := by dsimp [j']; omega
        have hj'2 : j'.1 < 3 * a + 2 * b := by dsimp [j']; omega
        have hj'm : (j'.1 - 3 * a) % 2 = 0 := by dsimp [j']; omega
        simp [defBlock32, hj'n3, hj'2, hj'm, h2]
    · rw [Pi.single_eq_of_ne hi]
      have h2 : j.1 ≠ i.1 + 1 := fun he => hi (Fin.ext (by dsimp [j']; omega))
      change defBlock32 n a b 0 i j = 0
      simp only [defBlock32, Matrix.of_apply]
      split_ifs <;> simp_all
  have hzero : ((j.1 < 3 * a ∧ j.1 % 3 = 0) ∨
      (¬ j.1 < 3 * a ∧ j.1 < 3 * a + 2 * b ∧ (j.1 - 3 * a) % 2 = 0) ∨
      ¬ j.1 < 3 * a + 2 * b) →
      (defBlock32 n a b 0).mulVecLin (Pi.single j 1) = 0 := by
    intro hcond
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
      defBlock32, Matrix.of_apply]
    by_cases hi3 : i.1 < 3 * a
    · by_cases hm0 : i.1 % 3 = 0
      · have h2 : j.1 ≠ i.1 + 1 := by omega
        by_cases h1 : j.1 = i.1 <;> simp [hi3, hm0, h1, h2]
      · by_cases hm1 : i.1 % 3 = 1
        · have h2 : j.1 ≠ i.1 + 1 := by omega
          by_cases h1 : j.1 = i.1 <;> simp [hi3, hm1, h1, h2]
        · simp [hi3, hm0, hm1]
    · by_cases hi2 : i.1 < 3 * a + 2 * b
      · by_cases hm0 : (i.1 - 3 * a) % 2 = 0
        · have h2 : j.1 ≠ i.1 + 1 := by omega
          by_cases h1 : j.1 = i.1 <;> simp [hi3, hi2, hm0, h1, h2]
        · simp [hi3, hi2, hm0]
      · simp [hi3, hi2]
  by_cases hj3 : j.1 < 3 * a
  · by_cases hm0 : j.1 % 3 = 0
    · rw [hzero (Or.inl ⟨hj3, hm0⟩), map_zero]
      simp only [basis, dif_pos hj3, if_pos hm0]; exact hT3 (v ⟨j.1 / 3, by omega⟩)
    · by_cases hm1 : j.1 % 3 = 1
      · rw [hshift (by omega) (Or.inl ⟨hj3, Or.inl hm1⟩), hgcol]
        have hj'3 : j.1 - 1 < 3 * a := by omega
        have hj'm : (j.1 - 1) % 3 = 0 := by omega
        have hdv : (j.1 - 1) / 3 = j.1 / 3 := by omega
        have hd : (⟨(j.1 - 1) / 3, by omega⟩ : Fin a) = ⟨j.1 / 3, by omega⟩ := Fin.ext hdv
        simp only [basis, dif_pos hj3, if_neg hm0, if_pos hm1, dif_pos hj'3, if_pos hj'm, hd]
        exact (hT2_eq _).symm
      · have hm2 : j.1 % 3 = 2 := by omega
        rw [hshift (by omega) (Or.inl ⟨hj3, Or.inr hm2⟩), hgcol]
        have hj'3 : j.1 - 1 < 3 * a := by omega
        have hj'm0 : (j.1 - 1) % 3 ≠ 0 := by omega
        have hj'm1 : (j.1 - 1) % 3 = 1 := by omega
        have hdv : (j.1 - 1) / 3 = j.1 / 3 := by omega
        have hd : (⟨(j.1 - 1) / 3, by omega⟩ : Fin a) = ⟨j.1 / 3, by omega⟩ := Fin.ext hdv
        simp only [basis, dif_pos hj3, if_neg hm0, if_neg hm1, dif_pos hj'3, if_neg hj'm0,
          if_pos hj'm1, hd]; rfl
  · by_cases hj2 : j.1 < 3 * a + 2 * b
    · by_cases hm0 : (j.1 - 3 * a) % 2 = 0
      · rw [hzero (Or.inr (Or.inl ⟨hj3, hj2, hm0⟩)), map_zero]
        simp only [basis, dif_neg hj3, dif_pos hj2, if_pos hm0]
        exact (hTwK ⟨(j.1 - 3 * a) / 2, by omega⟩).2
      · have hm1 : (j.1 - 3 * a) % 2 = 1 := by omega
        rw [hshift (by omega) (Or.inr ⟨hj3, hj2, hm1⟩), hgcol]
        have hj'n3 : ¬ j.1 - 1 < 3 * a := by omega
        have hj'2 : j.1 - 1 < 3 * a + 2 * b := by omega
        have hj'm : (j.1 - 1 - 3 * a) % 2 = 0 := by omega
        have hdv : (j.1 - 1 - 3 * a) / 2 = (j.1 - 3 * a) / 2 := by omega
        have hd : (⟨(j.1 - 1 - 3 * a) / 2, by omega⟩ : Fin b) =
            ⟨(j.1 - 3 * a) / 2, by omega⟩ := Fin.ext hdv
        simp only [basis, dif_neg hj3, dif_pos hj2, if_neg hm0, dif_neg hj'n3, dif_pos hj'2,
          if_pos hj'm, hd]; rfl
    · rw [hzero (Or.inr (Or.inr hj2)), map_zero]
      have hn3 : ¬ j.1 < 3 * a := by omega
      simp only [basis, dif_neg hn3, dif_neg hj2]
      exact (zK ⟨j.1 - (3 * a + 2 * b), by omega⟩).2

private lemma mem_closure_cube_zero {n : ℕ} (W : subalgebraVariety n 2) (u : Mat n)
    (hu3 : u * u * u = 0) (hu2 : u * u ≠ 0)
    (hW : W.1.1 = Submodule.span ℂ ({u, u * u} : Set (Mat n))) :
    ∃ idx : ComponentIndex n, W ∈ componentClosure n idx := by
  rcases cube_zero_conj u hu3 hu2 with ⟨a, b, ha1, habn, g, hg, hueq⟩
  have hu : IsUnit g.det := Ne.isUnit hg
  refine ⟨.orthIdemp a (a + b) ha1 (by omega) (by omega), ?_⟩
  let DP := defBlock32Poly n a b
  let P : Fin 2 → Fin n → Fin n → Polynomial ℂ :=
    ![fun i j => conjPoly g DP i j,
      fun i j => conjPoly g (DP * DP) i j]
  have conjMul : ∀ A B : Mat n, (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by
    intro A B
    calc
      (g * A * g⁻¹) * (g * B * g⁻¹) = g * A * (g⁻¹ * g) * B * g⁻¹ := by
        simp only [mul_assoc]
      _ = g * (A * B) * g⁻¹ := by rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
  have hevSq : ∀ t : ℂ, Matrix.of (fun i j => ((DP * DP) i j).eval t) =
      defBlock32 n a b t * defBlock32 n a b t := by
    intro t; ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (DP i l).eval t = defBlock32 n a b t i l :=
      congr_arg (fun A : Mat n => A i l) (eval_defBlock32Poly n a b t)
    have h2 : (DP l j).eval t = defBlock32 n a b t l j :=
      congr_arg (fun A : Mat n => A l j) (eval_defBlock32Poly n a b t)
    exact congr_arg₂ (· * ·) h1 h2
  apply mem_closure_of_polyCurve P
  · have h0 : (fun k => Matrix.of fun i j => (P k i j).eval 0) = ![u, u * u] := by
      funext k; fin_cases k
      · change Matrix.of (fun i j => (conjPoly g DP i j).eval 0) = u
        rw [eval_conjPoly, eval_defBlock32Poly, hueq]
      · change Matrix.of (fun i j => (conjPoly g (DP * DP) i j).eval 0) = u * u
        rw [eval_conjPoly, hevSq 0, hueq, conjMul]
    rw [h0, span_pair_eq_range, hW]
  · intro t ht
    let D := defBlock32 n a b t
    have h3 : D * (D * D) = (3 * t) • (D * D) - (2 * t ^ 2) • D := defBlock32_cubic habn t
    have h4 : (D * D) * (D * D) = (7 * t ^ 2) • (D * D) - (6 * t ^ 3) • D := by
      calc
        (D * D) * (D * D) = D * (D * (D * D)) := by simp only [mul_assoc]
        _ = D * ((3 * t) • (D * D) - (2 * t ^ 2) • D) := by rw [h3]
        _ = (3 * t) • (D * (D * D)) - (2 * t ^ 2) • (D * D) := by
          rw [mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
        _ = (3 * t) • ((3 * t) • (D * D) - (2 * t ^ 2) • D) - (2 * t ^ 2) • (D * D) := by
          rw [h3]
        _ = (7 * t ^ 2) • (D * D) - (6 * t ^ 3) • D := by
          ext i j; simp; ring
    have h3' : (D * D) * D = (3 * t) • (D * D) - (2 * t ^ 2) • D := by
      rw [mul_assoc, h3]
    let E₁ : Mat n := (2⁻¹ * (t ^ 2)⁻¹) • (D * D) - (2⁻¹ * t⁻¹) • D
    let E₂ : Mat n := (2 * t⁻¹) • D - (t ^ 2)⁻¹ • (D * D)
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    have linProd : ∀ (p₁ q₁ p₂ q₂ : ℂ),
        (p₁ • (D * D) + q₁ • D) * (p₂ • (D * D) + q₂ • D) =
          (p₁ * p₂ * (7 * t ^ 2) + (p₁ * q₂ + q₁ * p₂) * (3 * t) + q₁ * q₂) • (D * D) +
          (-(p₁ * p₂ * (6 * t ^ 3)) - (p₁ * q₂ + q₁ * p₂) * (2 * t ^ 2)) • D := by
      intro p₁ q₁ p₂ q₂
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h4, h3, h3']
      ext i j; simp; ring
    have hrE₁ : E₁ = (2⁻¹ * (t ^ 2)⁻¹) • (D * D) + (-(2⁻¹ * t⁻¹)) • D := by
      dsimp [E₁]; ext i j; simp; ring
    have hrE₂ : E₂ = (-(t ^ 2)⁻¹) • (D * D) + (2 * t⁻¹) • D := by
      dsimp [E₂]; ext i j; simp; ring
    have hE₁ : E₁ * E₁ = E₁ := by
      rw [hrE₁, linProd]
      exact congr_arg₂ (· + ·) (congr_arg (· • (D * D)) (by field_simp [ht, h2ne]; ring))
        (congr_arg (· • D) (by field_simp [ht, h2ne]; ring))
    have hE₂ : E₂ * E₂ = E₂ := by
      rw [hrE₂, linProd]
      exact congr_arg₂ (· + ·) (congr_arg (· • (D * D)) (by field_simp [ht, h2ne]; ring))
        (congr_arg (· • D) (by field_simp [ht, h2ne]; ring))
    have hE12 : E₁ * E₂ = 0 := by
      rw [hrE₁, hrE₂, linProd]
      have hc1 : (2⁻¹ * (t ^ 2)⁻¹) * -(t ^ 2)⁻¹ * (7 * t ^ 2) +
          ((2⁻¹ * (t ^ 2)⁻¹) * (2 * t⁻¹) + -(2⁻¹ * t⁻¹) * -(t ^ 2)⁻¹) * (3 * t) +
          -(2⁻¹ * t⁻¹) * (2 * t⁻¹) = 0 := by field_simp [ht, h2ne]; ring
      have hc2 : -((2⁻¹ * (t ^ 2)⁻¹) * -(t ^ 2)⁻¹ * (6 * t ^ 3)) -
          ((2⁻¹ * (t ^ 2)⁻¹) * (2 * t⁻¹) + -(2⁻¹ * t⁻¹) * -(t ^ 2)⁻¹) * (2 * t ^ 2) = 0 := by
        field_simp [ht, h2ne]; ring
      rw [hc1, hc2, zero_smul, zero_smul, add_zero]
    have hE21 : E₂ * E₁ = 0 := by
      rw [hrE₂, hrE₁, linProd]
      have hc1 : -(t ^ 2)⁻¹ * (2⁻¹ * (t ^ 2)⁻¹) * (7 * t ^ 2) +
          (-(t ^ 2)⁻¹ * -(2⁻¹ * t⁻¹) + (2 * t⁻¹) * (2⁻¹ * (t ^ 2)⁻¹)) * (3 * t) +
          (2 * t⁻¹) * -(2⁻¹ * t⁻¹) = 0 := by field_simp [ht, h2ne]; ring
      have hc2 : -(-(t ^ 2)⁻¹ * (2⁻¹ * (t ^ 2)⁻¹) * (6 * t ^ 3)) -
          (-(t ^ 2)⁻¹ * -(2⁻¹ * t⁻¹) + (2 * t⁻¹) * (2⁻¹ * (t ^ 2)⁻¹)) * (2 * t ^ 2) = 0 := by
        field_simp [ht, h2ne]; ring
      rw [hc1, hc2, zero_smul, zero_smul, add_zero]
    rcases defBlock32_traces habn t with ⟨htrD, htrD2⟩
    have hrk₁ : (g * E₁ * g⁻¹).rank = a := by
      rw [rank_conj g E₁ hg]
      apply idemp_rank_of_trace E₁ hE₁
      dsimp [E₁]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htrD2, htrD,
        smul_eq_mul, smul_eq_mul]
      field_simp [ht, h2ne]; ring
    have hrk₂ : (g * E₂ * g⁻¹).rank = a + b := by
      rw [rank_conj g E₂ hg]
      apply idemp_rank_of_trace E₂ hE₂
      dsimp [E₂]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htrD, htrD2,
        smul_eq_mul, smul_eq_mul, Nat.cast_add]
      field_simp [ht, h2ne]; ring
    rcases mk_orthIdemp_mem (g * E₁ * g⁻¹) (g * E₂ * g⁻¹)
      (by rw [conjMul, hE₁]) (by rw [conjMul, hE₂])
      (by rw [conjMul, hE12, mul_zero, zero_mul])
      (by rw [conjMul, hE21, mul_zero, zero_mul])
      hrk₁ hrk₂ ha1 (by omega) with ⟨y, hy, hyW⟩
    refine ⟨y, hy, ?_⟩
    have hpt : (fun k => Matrix.of fun i j => (P k i j).eval t) = ![g * D * g⁻¹,
      g * (D * D) * g⁻¹] := by
      have ht0 : Matrix.of (fun i j => (conjPoly g DP i j).eval t) = g * D * g⁻¹ := by
        rw [eval_conjPoly, eval_defBlock32Poly]
      have ht1 : Matrix.of (fun i j => (conjPoly g (DP * DP) i j).eval t) = g * (D * D) * g⁻¹ := by
        rw [eval_conjPoly, hevSq t]
      funext k; fin_cases k
      · exact ht0
      · exact ht1
    rw [hpt, span_pair_eq_range, hyW]
    have hD_lin : D = (2 * t) • E₁ + t • E₂ := by
      dsimp [E₁, E₂]; ext i j; simp; field_simp [ht, h2ne]; ring
    have hD2_lin : D * D = (4 * t ^ 2) • E₁ + (t ^ 2) • E₂ := by
      dsimp [E₁, E₂]; ext i j; simp; field_simp [ht, h2ne]; ring
    have cLin : ∀ (M : Mat n) (p q : ℂ) (A B : Mat n),
        M = p • A + q • B → g * M * g⁻¹ = p • (g * A * g⁻¹) + q • (g * B * g⁻¹) := by
      intro M p q A B hM
      rw [hM, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · rw [cLin D _ _ E₁ E₂ hD_lin]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [cLin (D * D) _ _ E₁ E₂ hD2_lin]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · rw [cLin E₁ (2⁻¹ * (t ^ 2)⁻¹) (-(2⁻¹ * t⁻¹)) (D * D) D hrE₁]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [cLin E₂ (-(t ^ 2)⁻¹) (2 * t⁻¹) (D * D) D hrE₂]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_closure_sq_zero {n : ℕ} (W : subalgebraVariety n 2)
    (hsq : ∀ x ∈ W.1.1, x * x = 0) :
    ∃ idx : ComponentIndex n, W ∈ componentClosure n idx := by
  have hmul : ∀ x ∈ W.1.1, ∀ y ∈ W.1.1, x * y = 0 := by
    rcases exists_frame W.1 with ⟨v, hli, hv⟩
    have hv0 : v 0 ∈ W.1.1 := hv ▸ Submodule.subset_span ⟨0, rfl⟩
    have hv1 : v 1 ∈ W.1.1 := hv ▸ Submodule.subset_span ⟨1, rfl⟩
    have h00 : v 0 * v 0 = 0 := hsq _ hv0
    have h11 : v 1 * v 1 = 0 := hsq _ hv1
    have h01 : v 0 * v 1 = 0 := by
      have hmem : v 0 * v 1 ∈ Submodule.span ℂ ({v 0, v 1} : Set (Mat n)) := by
        rw [← span_pair_eq_range]
        have hveq : ![v 0, v 1] = v := funext fun i => by fin_cases i <;> rfl
        rw [hveq, hv]
        exact W.2 _ hv0 _ hv1
      rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
      by_contra hne
      have hb0 : b = 0 := by
        have := congr_arg (v 0 * ·) hab
        rw [← mul_assoc, h00, zero_mul, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, h00,
          smul_zero, zero_add] at this
        exact (smul_eq_zero.mp this).resolve_right hne
      have ha0 : a = 0 := by
        have := congr_arg (· * v 1) hab
        rw [mul_assoc, h11, mul_zero, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, h11,
          smul_zero, add_zero] at this
        exact (smul_eq_zero.mp this).resolve_right hne
      rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hab
      exact hne hab.symm
    have h10 : v 1 * v 0 = 0 := by
      have h := hsq _ (W.1.1.add_mem hv0 hv1)
      rw [add_mul, mul_add, mul_add, h00, h11, h01, zero_add, add_zero, zero_add] at h
      exact h
    intro x hx y hy
    have hsp : Submodule.span ℂ ({v 0, v 1} : Set (Mat n)) = W.1.1 := by
      rw [← span_pair_eq_range]
      have hveq : ![v 0, v 1] = v := funext fun i => by fin_cases i <;> rfl
      rw [hveq, hv]
    rw [← hsp, Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, b₁, rfl⟩
    rcases hy with ⟨a₂, b₂, rfl⟩
    simp [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h00, h01, h10, h11]
  rcases exists_frame W.1 with ⟨v, hli, hv⟩
  let A := v 0
  let B := v 1
  have hA : A ∈ W.1.1 := hv ▸ Submodule.subset_span ⟨0, rfl⟩
  have hB : B ∈ W.1.1 := hv ▸ Submodule.subset_span ⟨1, rfl⟩
  have hAne : A ≠ 0 := hli.ne_zero 0
  have hBne : B ≠ 0 := hli.ne_zero 1
  let U : Submodule ℂ (Fin n → ℂ) := LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin
  have hUK : U ≤ LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
    rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
          congr_arg (·.mulVec x) (hmul A hA A hA),
        by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
          congr_arg (·.mulVec x) (hmul B hB A hA)⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
          congr_arg (·.mulVec x) (hmul A hA B hB),
        by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
          congr_arg (·.mulVec x) (hmul B hB B hB)⟩
  let k := Module.finrank ℂ U
  have hk1 : 1 ≤ k := by
    have hne : U ≠ ⊥ := by
      intro hb
      apply hAne
      apply Matrix.ext_of_mulVec_single
      intro j
      have hm : A.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) :=
        hb ▸ Submodule.mem_sup_left ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hm
      simpa only [Matrix.mulVecLin_apply, Matrix.zero_mulVec] using hm
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨y, hy, hy0⟩
    have : Nontrivial U := ⟨⟨y, hy⟩, 0, fun h => hy0 (congr_arg Subtype.val h)⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := U))
  have hkn : k < n := by
    have hle : k ≤ n := by simpa using U.finrank_le
    refine lt_of_le_of_ne hle fun heq => hAne ?_
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using heq)
    apply Matrix.ext_of_mulVec_single
    intro j
    have htopm : (Pi.single j 1 : Fin n → ℂ) ∈ U := htop.symm ▸ Submodule.mem_top
    have hk0 : A.mulVec (Pi.single j 1) = 0 := (hUK htopm).1
    rw [hk0, Matrix.zero_mulVec]
  let bU := Module.finBasis ℂ U
  rcases Submodule.exists_isCompl U with ⟨CU, hCU⟩
  have hdimCU : Module.finrank ℂ CU = n - k := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hCU
    rw [Module.finrank_fin_fun] at h1; change k + Module.finrank ℂ CU = n at h1; omega
  let bCU := Module.finBasisOfFinrankEq ℂ CU hdimCU
  let uV : Fin k → (Fin n → ℂ) := fun s => (bU s).1
  let wV : Fin (n - k) → (Fin n → ℂ) := fun t => (bCU t).1
  have hliAll : LinearIndependent ℂ (Sum.elim uV wV) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsp : (∑ s, c (.inl s) • uV s) + (∑ t, c (.inr t) • wV t) = 0 := by
      simpa [Fintype.sum_sum_type] using hc
    have h1 : ∑ s, c (.inl s) • uV s ∈ U :=
      Submodule.sum_mem U fun s _ => U.smul_mem _ (bU s).2
    have h2 : ∑ t, c (.inr t) • wV t ∈ CU :=
      Submodule.sum_mem CU fun t _ => CU.smul_mem _ (bCU t).2
    have hm : ∑ s, c (.inl s) • uV s ∈ U ⊓ CU :=
      ⟨h1, (eq_neg_of_add_eq_zero_left hsp) ▸ CU.neg_mem h2⟩
    rw [hCU.inf_eq_bot, Submodule.mem_bot] at hm
    have hm2 : ∑ t, c (.inr t) • wV t = 0 := by simpa [hm] using hsp
    rintro (s | t)
    · exact Fintype.linearIndependent_iff.mp bU.linearIndependent _
        (Subtype.ext (by simpa [uV] using hm)) s
    · exact Fintype.linearIndependent_iff.mp bCU.linearIndependent _
        (Subtype.ext (by simpa [wV] using hm2)) t
  let bAll : Fin n → (Fin n → ℂ) := fun j =>
    if hj : j.1 < k then uV ⟨j.1, hj⟩ else wV ⟨j.1 - k, by omega⟩
  let idxAll (j : Fin n) : Fin k ⊕ Fin (n - k) :=
    if hj : j.1 < k then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j.1 - k, by omega⟩
  have hidxInj : Function.Injective idxAll := by
    intro x y he; dsimp only [idxAll] at he
    by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
    · simp only [dif_pos hx, dif_pos hy, Sum.inl.injEq, Fin.mk.injEq] at he; exact Fin.ext he
    · simp only [dif_pos hx, dif_neg hy] at he; exact nomatch he
    · simp only [dif_neg hx, dif_pos hy] at he; exact nomatch he
    · simp only [dif_neg hx, dif_neg hy, Sum.inr.injEq, Fin.mk.injEq] at he
      exact Fin.ext (by omega)
  have hbAll_eq : bAll = Sum.elim uV wV ∘ idxAll := by
    funext j; dsimp only [bAll, idxAll, Function.comp_apply]
    by_cases hj : j.1 < k <;> simp [hj]
  have hlibAll : LinearIndependent ℂ bAll := hbAll_eq ▸ hliAll.comp idxAll hidxInj
  rcases basis_to_inv_matrix bAll hlibAll with ⟨g, hgdet, hgcol⟩
  have hu : IsUnit g.det := Ne.isUnit hgdet
  let A' := g⁻¹ * A * g
  let B' := g⁻¹ * B * g
  let E := diagBlock n 0 k
  have hblock : ∀ M : Mat n, (∀ u ∈ U, M.mulVecLin u = 0) →
      (∀ x, M.mulVecLin x ∈ U) →
      E * (g⁻¹ * M * g) = g⁻¹ * M * g ∧ (g⁻¹ * M * g) * E = 0 := by
    intro M hker hrng
    have hEcol : ∀ u ∈ U, (g * E * g⁻¹).mulVecLin u = u := by
      intro u huU
      have hrep := (bU.sum_repr ⟨u, huU⟩).symm
      have huval : u = ∑ s : Fin k, bU.repr ⟨u, huU⟩ s • g.mulVecLin (Pi.single ⟨s.1,
        by omega⟩ 1) := by
        have h1 : ∀ s : Fin k, g.mulVecLin (Pi.single ⟨s.1, by omega⟩ 1) = (bU s).1 := fun s => by
          rw [hgcol]; simp [bAll, s.2, uV]
        have hrv := congr_arg Subtype.val hrep
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrv
        simp_rw [h1]; exact hrv
      conv_lhs => rw [huval]
      conv_rhs => rw [huval]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
      congr 1
      have h1 : (g * E * g⁻¹) * g = g * E := by
        rw [mul_assoc, Matrix.nonsing_inv_mul g hu, mul_one]
      have h2 : (g * E * g⁻¹).mulVecLin (g.mulVecLin (Pi.single ⟨s.1, by omega⟩ 1)) =
          g.mulVecLin (E.mulVecLin (Pi.single ⟨s.1, by omega⟩ 1)) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; rw [h1]
      rw [h2]
      congr 1
      ext i
      by_cases hi : i = ⟨s.1, by omega⟩
      · subst hi; simp [E, diagBlock, Matrix.mulVec_diagonal, s.2]
      · simp [E, diagBlock, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    have hEM : (g * E * g⁻¹) * M = M := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have hcol := hEcol (M.mulVec (Pi.single j 1)) (hrng (Pi.single j 1))
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hcol
    have hME : M * (g * E * g⁻¹) = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have : M.mulVecLin (g.mulVecLin (E.mulVecLin ((g⁻¹).mulVecLin (Pi.single j 1)))) = 0 := by
        let y := (g⁻¹).mulVecLin (Pi.single j 1)
        have hEy : g.mulVecLin (E.mulVecLin y) ∈ U := by
          have hy : E.mulVecLin y = ∑ s : Fin k, y ⟨s.1, by omega⟩ • Pi.single ⟨s.1,
            by omega⟩ 1 := by
            ext i
            simp only [Matrix.mulVecLin_apply, E, diagBlock, Matrix.mulVec_diagonal,
              Nat.zero_le, true_and, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply, mul_ite, mul_one, mul_zero]
            by_cases hi : i.1 < k
            · rw [if_pos hi, one_mul, Finset.sum_eq_single ⟨i.1, hi⟩]
              · simp
              · intro r _ hr
                refine if_neg fun he => hr (Fin.ext ?_)
                have hv : i.1 = r.1 := congr_arg Fin.val he
                exact hv.symm
              · intro hn; exact (hn (Finset.mem_univ _)).elim
            · rw [if_neg hi, zero_mul, Finset.sum_eq_zero]
              intro r _; exact if_neg fun he => hi ((congr_arg Fin.val he).symm ▸ r.2)
          rw [hy, map_sum]
          refine Submodule.sum_mem U fun s _ => ?_
          rw [map_smul, hgcol]
          simp only [bAll, dif_pos s.2, uV]
          exact U.smul_mem _ (bU s).2
        exact hker _ hEy
      have hmv : M * (g * E * g⁻¹) = M * (g * (E * g⁻¹)) := by simp only [mul_assoc]
      rw [hmv]
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.zero_mulVec] using this
    refine ⟨?_, ?_⟩
    · calc
        E * (g⁻¹ * M * g) = (g⁻¹ * g) * E * (g⁻¹ * M * g) := by
          rw [Matrix.nonsing_inv_mul g hu, one_mul]
        _ = g⁻¹ * ((g * E * g⁻¹) * M) * g := by simp only [mul_assoc]
        _ = g⁻¹ * M * g := by rw [hEM]
    · calc
        (g⁻¹ * M * g) * E = g⁻¹ * (M * (g * E * g⁻¹)) * g := by
          simp only [mul_assoc, Matrix.nonsing_inv_mul g hu, mul_one]
        _ = 0 := by rw [hME, mul_zero, zero_mul]
  have hA' : E * A' = A' ∧ A' * E = 0 :=
    hblock A (fun u hu' => (hUK hu').1) (fun x => Submodule.mem_sup_left ⟨x, rfl⟩)
  have hB' : E * B' = B' ∧ B' * E = 0 :=
    hblock B (fun u hu' => (hUK hu').2) (fun x => Submodule.mem_sup_right ⟨x, rfl⟩)
  have hA'2 : A' * A' = 0 := by
    have : A' * (E * A') = 0 := by rw [← mul_assoc, hA'.2, zero_mul]
    rwa [hA'.1] at this
  have hA'B' : A' * B' = 0 := by
    have : A' * (E * B') = 0 := by rw [← mul_assoc, hA'.2, zero_mul]
    rwa [hB'.1] at this
  have hB'A' : B' * A' = 0 := by
    have : B' * (E * A') = 0 := by rw [← mul_assoc, hB'.2, zero_mul]
    rwa [hA'.1] at this
  refine ⟨.leftUnit k hk1 hkn, ?_⟩
  let e0 : Mat n := g * E * g⁻¹
  let P : Fin 2 → Fin n → Fin n → Polynomial ℂ :=
    ![fun a b => Polynomial.C (e0 a b) * Polynomial.X + Polynomial.C (A a b),
      fun a b => Polynomial.C (B a b)]
  apply mem_closure_of_polyCurve P
  · have h0 : (fun i => Matrix.of fun a b => (P i a b).eval 0) = v := by
      ext i a b; fin_cases i <;> simp [P, A, B]
    rw [h0, hv]
  · intro t ht
    let et : Mat n := e0 + t⁻¹ • A
    have hAg : A = g * A' * g⁻¹ := (conj_inv_cancel g A hu).symm
    have hBg : B = g * B' * g⁻¹ := (conj_inv_cancel g B hu).symm
    have conjMul : ∀ X Y : Mat n, (g * X * g⁻¹) * (g * Y * g⁻¹) = g * (X * Y) * g⁻¹ := by
      intro X Y
      calc
        (g * X * g⁻¹) * (g * Y * g⁻¹) = g * X * (g⁻¹ * g) * Y * g⁻¹ := by
          simp only [mul_assoc]
        _ = g * (X * Y) * g⁻¹ := by
          rw [Matrix.nonsing_inv_mul g hu, mul_one]; simp only [mul_assoc]
    have het_eq : et = g * (E + t⁻¹ • A') * g⁻¹ := by
      dsimp [et, e0]
      rw [hAg, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have het2 : et * et = et := by
      rw [het_eq, conjMul]
      congr 2
      simp [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, E, diagBlock_idemp,
        hA'.1, hA'.2, hA'2]
    have hetB : et * B = B := by
      rw [het_eq, hBg, conjMul]
      congr 2
      simp [add_mul, Algebra.smul_mul_assoc, hB'.1, hA'B']
    have hBet : B * et = 0 := by
      rw [het_eq, hBg, conjMul]
      have : B' * (E + t⁻¹ • A') = 0 := by simp [mul_add, Algebra.mul_smul_comm, hB'.2, hB'A']
      rw [this, mul_zero, zero_mul]
    have hrket : et.rank = k := by
      have htrA' : A'.trace = 0 := by
        simp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.1 < k
        · have := congr_fun (congr_fun hA'.2 i) i
          simpa [E, diagBlock, Matrix.mul_diagonal, hi] using this
        · have := congr_fun (congr_fun hA'.1 i) i
          simpa [E, diagBlock, Matrix.diagonal_mul, hi] using this.symm
      apply idemp_rank_of_trace et het2
      rw [het_eq, trace_conj g _ hu,
        Matrix.trace_add, Matrix.trace_smul, htrA', smul_zero, add_zero]
      simp only [Matrix.trace, Matrix.diag, E, diagBlock, Matrix.diagonal_apply_eq,
        Nat.zero_le, true_and]
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < k
      rw [← Finset.sum_filter]
      have hcard : S.card = k := by
        let fn : Fin k → S := fun s =>
          ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
        have hb : Function.Bijective fn :=
          ⟨fun x y he => Fin.ext (congr_arg (fun s : S => s.1.1) he),
            fun s => ⟨⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
        rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
      simpa [S] using congr_arg (Nat.cast (R := ℂ)) hcard
    rcases mk_leftUnit_mem et B het2 hetB hBet hBne hrket hk1 with ⟨y, hy, hyW⟩
    refine ⟨y, hy, ?_⟩
    have hpt : (fun i => Matrix.of fun a b => (P i a b).eval t) = ![t • et, B] := by
      ext i a b
      fin_cases i
      · change (P 0 a b).eval t = (t • et) a b
        dsimp only [P, et]
        simp only [Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
        ring
      · simp [P]
    rw [hpt, span_pair_eq_range, hyW]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact mem_span_of_smul_mem (A := et) ht
          (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.subset_span (by simp)

/-! ### Section 5: Exhaustion of X_{n, 2} and unital X_{n, 2}^1 -/

private lemma exists_quad_roots (α β : ℂ) :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = β ∧ r₁ * r₂ = -α := by
  let p : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X + Polynomial.C (-α)
  have hdeg : p.degree = 2 := by
    have hp : p = Polynomial.X ^ 2 + (-(Polynomial.C β * Polynomial.X) + Polynomial.C (-α)) := by
      dsimp [p]; ring
    have hX2 : (Polynomial.X ^ 2 : Polynomial ℂ).degree = 2 := by simp
    rw [hp, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hX2
    · rw [hX2]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [max_lt_iff, Polynomial.degree_neg]
      exact ⟨lt_of_le_of_lt (Polynomial.degree_C_mul_X_le β) (by norm_num),
        lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)⟩
  rcases Complex.exists_root (by rw [hdeg]; norm_num : 0 < p.degree) with ⟨r₁, hr₁⟩
  have hroot : r₁ ^ 2 - β * r₁ - α = 0 := by
    simpa [p, Polynomial.IsRoot, sub_eq_add_neg, add_assoc] using hr₁
  refine ⟨r₁, β - r₁, by ring, ?_⟩
  linear_combination -hroot

private lemma mem_orthIdemp_symm {n : ℕ} (W : subalgebraVariety n 2) (e₁ e₂ : Mat n)
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (hne₁ : e₁ ≠ 0) (hne₂ : e₂ ≠ 0)
    (hW : W.1.1 = Submodule.span ℂ ({e₁, e₂} : Set (Mat n))) :
    ∃ idx : ComponentIndex n, W ∈ componentClosure n idx := by
  have hr₁ : 1 ≤ e₁.rank := by
    by_contra h0
    exact hne₁ (mat_eq_zero_of_rank_zero (by omega))
  have hr₂ : 1 ≤ e₂.rank := by
    by_contra h0
    exact hne₂ (mat_eq_zero_of_rank_zero (by omega))
  have hsum : e₁.rank + e₂.rank ≤ n :=
    (orth_idemp_conj e₁ e₂ he₁ he₂ h12 h21 rfl rfl).1
  by_cases hle : e₁.rank ≤ e₂.rank
  · refine ⟨.orthIdemp e₁.rank e₂.rank hr₁ hle hsum, subset_closure ?_⟩
    exact ⟨e₁, e₂, he₁, he₂, h12, h21, rfl, rfl, hW⟩
  · refine ⟨.orthIdemp e₂.rank e₁.rank hr₂ (by omega) (by omega), subset_closure ?_⟩
    exact ⟨e₂, e₁, he₂, he₁, h21, h12, rfl, rfl, by rw [Set.pair_comm, hW]⟩

private lemma subalgebra2_exhaustion (n : ℕ) (W : subalgebraVariety n 2) :
    ∃ idx : ComponentIndex n, W ∈ componentClosure n idx := by
  by_cases hA : ∃ u ∈ W.1.1, LinearIndependent ℂ ![u, u * u]
  · rcases hA with ⟨u, hu, hli⟩
    have hu2m : u * u ∈ W.1.1 := W.2 u hu u hu
    have hsp : W.1.1 = Submodule.span ℂ ({u, u * u} : Set (Mat n)) := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact hu
        · exact hu2m
      · rw [← span_pair_eq_range, finrank_span_eq_card hli, Fintype.card_fin, W.1.2]
    have hu3m : u * u * u ∈ Submodule.span ℂ ({u, u * u} : Set (Mat n)) :=
      hsp ▸ W.2 (u * u) hu2m u hu
    rcases Submodule.mem_span_pair.mp hu3m with ⟨α, β, hcubic⟩
    rcases exists_quad_roots α β with ⟨l₁, l₂, hsum, hprod⟩
    have hα : α = -(l₁ * l₂) := by linear_combination hprod
    have hβ : β = l₁ + l₂ := hsum.symm
    have hcub : u * u * u = (l₁ + l₂) • (u * u) - (l₁ * l₂) • u := by
      rw [← hcubic, hα, hβ, neg_smul]; abel
    have hune : u ≠ 0 := hli.ne_zero 0
    have hu2ne : u * u ≠ 0 := hli.ne_zero 1
    by_cases hl1 : l₁ = 0
    · subst hl1
      by_cases hl2 : l₂ = 0
      · subst hl2
        have hu3 : u * u * u = 0 := by simpa using hcub
        exact mem_closure_cube_zero W u hu3 hu2ne hsp
      · have hu3 : u * u * u = l₂ • (u * u) := by simpa using hcub
        have hu4 : (u * u) * (u * u) = (l₂ ^ 2) • (u * u) := by
          calc
            (u * u) * (u * u) = (u * u * u) * u := by simp only [mul_assoc]
            _ = l₂ • (u * u * u) := by conv_lhs => rw [hu3, Algebra.smul_mul_assoc]
            _ = (l₂ ^ 2) • (u * u) := by rw [hu3, smul_smul, ← sq]
        let e : Mat n := (l₂ ^ 2)⁻¹ • (u * u)
        let z : Mat n := u - l₂⁻¹ • (u * u)
        have hl22 : l₂ ^ 2 ≠ 0 := pow_ne_zero 2 hl2
        have he : e * e = e := by
          dsimp [e]
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu4, smul_smul, smul_smul, mul_assoc,
            inv_mul_cancel₀ hl22,
            mul_one]
        have hene : e ≠ 0 := smul_ne_zero (inv_ne_zero hl22) hu2ne
        have hez : e * z = 0 := by
          dsimp [e, z]
          rw [mul_sub, Algebra.smul_mul_assoc, hu3, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hu4,
            smul_smul, smul_smul, smul_smul]
          have : (l₂ ^ 2)⁻¹ * l₂ = (l₂ ^ 2)⁻¹ * l₂⁻¹ * l₂ ^ 2 := by field_simp [hl2]
          rw [this, sub_self]
        have hze : z * e = 0 := by
          dsimp [e, z]
          have hu3' : u * (u * u) = l₂ • (u * u) := by rw [← mul_assoc, hu3]
          rw [sub_mul, Algebra.mul_smul_comm, hu3', Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hu4,
            smul_smul, smul_smul, smul_smul]
          have : (l₂ ^ 2)⁻¹ * l₂ = l₂⁻¹ * (l₂ ^ 2)⁻¹ * l₂ ^ 2 := by field_simp [hl2]
          rw [this, sub_self]
        have hz2 : z * z = 0 := by
          dsimp [z]
          have hu3' : u * (u * u) = l₂ • (u * u) := by rw [← mul_assoc, hu3]
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu3, hu3',
            hu4, smul_smul]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
          field_simp [hl2]; ring
        have hzne : z ≠ 0 := by
          intro h0
          have hrel : (1 : ℂ) • u + (-l₂⁻¹) • (u * u) = 0 := by
            simpa [z, sub_eq_add_neg, neg_smul] using h0
          have := Fintype.linearIndependent_iff.mp hli ![1, -l₂⁻¹]
            (by simpa [Fin.sum_univ_two] using hrel) 0
          simp at this
        have hsp' : W.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := by
          rw [hsp]
          apply le_antisymm
          · rw [Submodule.span_le]
            intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hw | hw
            · rw [hw]; have : u = z + l₂ • e := by
                dsimp [e, z]; rw [smul_smul]
                have : l₂ * (l₂ ^ 2)⁻¹ = l₂⁻¹ := by field_simp [hl2]
                rw [this]; abel
              rw [this]
              exact Submodule.add_mem _ (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            · rw [hw]; have : u * u = (l₂ ^ 2) • e := by
                dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hl22, one_smul]
              rw [this]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · rw [Submodule.span_le]
            rintro _ (rfl | rfl)
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        exact mem_closure_typeA5 W e z he hene hez hze hz2 hzne hsp'
    · by_cases hl2 : l₂ = 0
      · subst hl2
        have hu3 : u * u * u = l₁ • (u * u) := by simpa using hcub
        have hu4 : (u * u) * (u * u) = (l₁ ^ 2) • (u * u) := by
          calc
            (u * u) * (u * u) = (u * u * u) * u := by simp only [mul_assoc]
            _ = l₁ • (u * u * u) := by conv_lhs => rw [hu3, Algebra.smul_mul_assoc]
            _ = (l₁ ^ 2) • (u * u) := by rw [hu3, smul_smul, ← sq]
        let e : Mat n := (l₁ ^ 2)⁻¹ • (u * u)
        let z : Mat n := u - l₁⁻¹ • (u * u)
        have hl12 : l₁ ^ 2 ≠ 0 := pow_ne_zero 2 hl1
        have hu3' : u * (u * u) = l₁ • (u * u) := by rw [← mul_assoc, hu3]
        have he : e * e = e := by
          dsimp [e]
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu4, smul_smul, smul_smul, mul_assoc,
            inv_mul_cancel₀ hl12,
            mul_one]
        have hene : e ≠ 0 := smul_ne_zero (inv_ne_zero hl12) hu2ne
        have hez : e * z = 0 := by
          dsimp [e, z]
          rw [mul_sub, Algebra.smul_mul_assoc, hu3, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hu4,
            smul_smul, smul_smul, smul_smul]
          have : (l₁ ^ 2)⁻¹ * l₁ = (l₁ ^ 2)⁻¹ * l₁⁻¹ * l₁ ^ 2 := by field_simp [hl1]
          rw [this, sub_self]
        have hze : z * e = 0 := by
          dsimp [e, z]
          rw [sub_mul, Algebra.mul_smul_comm, hu3', Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hu4,
            smul_smul, smul_smul, smul_smul]
          have : (l₁ ^ 2)⁻¹ * l₁ = l₁⁻¹ * (l₁ ^ 2)⁻¹ * l₁ ^ 2 := by field_simp [hl1]
          rw [this, sub_self]
        have hz2 : z * z = 0 := by
          dsimp [z]
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu3, hu3',
            hu4, smul_smul]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
          field_simp [hl1]; ring
        have hzne : z ≠ 0 := by
          intro h0
          have hrel : (1 : ℂ) • u + (-l₁⁻¹) • (u * u) = 0 := by
            simpa [z, sub_eq_add_neg, neg_smul] using h0
          have := Fintype.linearIndependent_iff.mp hli ![1, -l₁⁻¹]
            (by simpa [Fin.sum_univ_two] using hrel) 0
          simp at this
        have hsp' : W.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := by
          rw [hsp]
          apply le_antisymm
          · rw [Submodule.span_le]
            intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hw | hw
            · rw [hw]; have : u = z + l₁ • e := by
                dsimp [e, z]; rw [smul_smul]
                have : l₁ * (l₁ ^ 2)⁻¹ = l₁⁻¹ := by field_simp [hl1]
                rw [this]; abel
              rw [this]
              exact Submodule.add_mem _ (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            · rw [hw]; have : u * u = (l₁ ^ 2) • e := by
                dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hl12, one_smul]
              rw [this]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · rw [Submodule.span_le]
            rintro _ (rfl | rfl)
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        exact mem_closure_typeA5 W e z he hene hez hze hz2 hzne hsp'
      · have hu3' : u * (u * u) = (l₁ + l₂) • (u * u) - (l₁ * l₂) • u := by
          rw [← mul_assoc, hcub]
        have hu4 : (u * u) * (u * u) =
            ((l₁ + l₂) ^ 2 - l₁ * l₂) • (u * u) - ((l₁ + l₂) * (l₁ * l₂)) • u := by
          calc
            (u * u) * (u * u) = (u * u * u) * u := by simp only [mul_assoc]
            _ = (l₁ + l₂) • (u * u * u) - (l₁ * l₂) • (u * u) := by
              conv_lhs => rw [hcub, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
            _ = ((l₁ + l₂) ^ 2 - l₁ * l₂) • (u * u) - ((l₁ + l₂) * (l₁ * l₂)) • u := by
              rw [hcub]; ext i j; simp; ring
        have linMul : ∀ p₁ q₁ p₂ q₂ : ℂ,
            (p₁ • (u * u) + q₁ • u) * (p₂ • (u * u) + q₂ • u) =
              (p₁ * p₂ * ((l₁ + l₂) ^ 2 - l₁ * l₂) + (p₁ * q₂ + q₁ * p₂) * (l₁ + l₂) +
                q₁ * q₂) • (u * u) +
              (-(p₁ * p₂ * ((l₁ + l₂) * (l₁ * l₂))) - (p₁ * q₂ + q₁ * p₂) * (l₁ * l₂)) • u := by
          intro p₁ q₁ p₂ q₂
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu4, hcub,
            hu3']
          ext i j; simp; ring
        by_cases h12eq : l₁ = l₂
        · subst h12eq
          have hl12 : l₁ ^ 2 ≠ 0 := pow_ne_zero 2 hl1
          let e : Mat n := (-(l₁ ^ 2)⁻¹) • (u * u) + (2 * l₁⁻¹) • u
          let η : Mat n := (l₁ ^ 2)⁻¹ • (u * u) + (-l₁⁻¹) • u
          have he : e * e = e := by
            dsimp [e]; rw [linMul]
            exact congr_arg₂ (· + ·) (congr_arg (· • (u * u)) (by field_simp [hl1]; ring))
              (congr_arg (· • u) (by field_simp [hl1]; ring))
          have heη : e * η = η := by
            dsimp [e, η]; rw [linMul]
            exact congr_arg₂ (· + ·) (congr_arg (· • (u * u)) (by field_simp [hl1]; ring))
              (congr_arg (· • u) (by field_simp [hl1]; ring))
          have hηe : η * e = η := by
            dsimp [e, η]; rw [linMul]
            exact congr_arg₂ (· + ·) (congr_arg (· • (u * u)) (by field_simp [hl1]; ring))
              (congr_arg (· • u) (by field_simp [hl1]; ring))
          have hη2 : η * η = 0 := by
            dsimp [η]; rw [linMul]
            have hc1 : (l₁ ^ 2)⁻¹ * (l₁ ^ 2)⁻¹ * ((l₁ + l₁) ^ 2 - l₁ * l₁) +
                ((l₁ ^ 2)⁻¹ * -l₁⁻¹ + -l₁⁻¹ * (l₁ ^ 2)⁻¹) * (l₁ + l₁) + -l₁⁻¹ * -l₁⁻¹ = 0 := by
              field_simp [hl1]; ring
            have hc2 : -((l₁ ^ 2)⁻¹ * (l₁ ^ 2)⁻¹ * ((l₁ + l₁) * (l₁ * l₁))) -
                ((l₁ ^ 2)⁻¹ * -l₁⁻¹ + -l₁⁻¹ * (l₁ ^ 2)⁻¹) * (l₁ * l₁) = 0 := by
              field_simp [hl1]; ring
            rw [hc1, hc2, zero_smul, zero_smul, add_zero]
          have hηne : η ≠ 0 := by
            intro h0
            have := Fintype.linearIndependent_iff.mp hli ![-l₁⁻¹, (l₁ ^ 2)⁻¹]
              (by simpa [Fin.sum_univ_two, η, add_comm] using h0) 1
            simp [hl1] at this
          have hsp' : W.1.1 = Submodule.span ℂ ({e, η} : Set (Mat n)) := by
            rw [hsp]
            apply le_antisymm
            · rw [Submodule.span_le]
              intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with hw | hw
              · rw [hw]; have : u = l₁ • e + l₁ • η := by
                  dsimp [e, η]; ext i j; simp; field_simp [hl1]; ring
                rw [this]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              · rw [hw]; have : u * u = (l₁ ^ 2) • e + (2 * l₁ ^ 2) • η := by
                  dsimp [e, η]; ext i j; simp; field_simp [hl1]; ring
                rw [this]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            · rw [Submodule.span_le]
              rintro _ (rfl | rfl) <;>
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          exact mem_closure_typeA2 W e η he heη hηe hη2 hηne hsp'
        · have hd1 : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr h12eq
          have hd2 : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12eq)
          let c₁ := (l₁ * (l₁ - l₂))⁻¹
          let c₂ := (l₂ * (l₂ - l₁))⁻¹
          let e₁ : Mat n := c₁ • (u * u) + (-(c₁ * l₂)) • u
          let e₂ : Mat n := c₂ • (u * u) + (-(c₂ * l₁)) • u
          have he₁ : e₁ * e₁ = e₁ := by
            dsimp [e₁, c₁]; rw [linMul]
            exact congr_arg₂ (· + ·)
              (congr_arg (· • (u * u)) (by field_simp [hl1, hl2, hd1]; ring))
              (congr_arg (· • u) (by field_simp [hl1, hl2, hd1]; ring))
          have he₂ : e₂ * e₂ = e₂ := by
            dsimp [e₂, c₂]; rw [linMul]
            exact congr_arg₂ (· + ·)
              (congr_arg (· • (u * u)) (by field_simp [hl1, hl2, hd2]; ring))
              (congr_arg (· • u) (by field_simp [hl1, hl2, hd2]; ring))
          have h12 : e₁ * e₂ = 0 := by
            dsimp [e₁, e₂, c₁, c₂]; rw [linMul]
            have hc1 : (l₁ * (l₁ - l₂))⁻¹ * (l₂ * (l₂ - l₁))⁻¹ * ((l₁ + l₂) ^ 2 - l₁ * l₂) +
                ((l₁ * (l₁ - l₂))⁻¹ * -((l₂ * (l₂ - l₁))⁻¹ * l₁) +
                  -((l₁ * (l₁ - l₂))⁻¹ * l₂) * (l₂ * (l₂ - l₁))⁻¹) * (l₁ + l₂) +
                -((l₁ * (l₁ - l₂))⁻¹ * l₂) * -((l₂ * (l₂ - l₁))⁻¹ * l₁) = 0 := by
              field_simp [hl1, hl2, hd1, hd2]; ring
            have hc2 : -((l₁ * (l₁ - l₂))⁻¹ * (l₂ * (l₂ - l₁))⁻¹ * ((l₁ + l₂) * (l₁ * l₂))) -
                ((l₁ * (l₁ - l₂))⁻¹ * -((l₂ * (l₂ - l₁))⁻¹ * l₁) +
                  -((l₁ * (l₁ - l₂))⁻¹ * l₂) * (l₂ * (l₂ - l₁))⁻¹) * (l₁ * l₂) = 0 := by
              field_simp [hl1, hl2, hd1, hd2]; ring
            rw [hc1, hc2, zero_smul, zero_smul, add_zero]
          have h21 : e₂ * e₁ = 0 := by
            dsimp [e₁, e₂, c₁, c₂]; rw [linMul]
            have hc1 : (l₂ * (l₂ - l₁))⁻¹ * (l₁ * (l₁ - l₂))⁻¹ * ((l₁ + l₂) ^ 2 - l₁ * l₂) +
                ((l₂ * (l₂ - l₁))⁻¹ * -((l₁ * (l₁ - l₂))⁻¹ * l₂) +
                  -((l₂ * (l₂ - l₁))⁻¹ * l₁) * (l₁ * (l₁ - l₂))⁻¹) * (l₁ + l₂) +
                -((l₂ * (l₂ - l₁))⁻¹ * l₁) * -((l₁ * (l₁ - l₂))⁻¹ * l₂) = 0 := by
              field_simp [hl1, hl2, hd1, hd2]; ring
            have hc2 : -((l₂ * (l₂ - l₁))⁻¹ * (l₁ * (l₁ - l₂))⁻¹ * ((l₁ + l₂) * (l₁ * l₂))) -
                ((l₂ * (l₂ - l₁))⁻¹ * -((l₁ * (l₁ - l₂))⁻¹ * l₂) +
                  -((l₂ * (l₂ - l₁))⁻¹ * l₁) * (l₁ * (l₁ - l₂))⁻¹) * (l₁ * l₂) = 0 := by
              field_simp [hl1, hl2, hd1, hd2]; ring
            rw [hc1, hc2, zero_smul, zero_smul, add_zero]
          have hne₁ : e₁ ≠ 0 := by
            intro h0
            have := Fintype.linearIndependent_iff.mp hli ![-(c₁ * l₂), c₁]
              (by simpa [Fin.sum_univ_two, e₁, add_comm] using h0) 1
            simp [c₁, hl1, hd1] at this
          have hne₂ : e₂ ≠ 0 := by
            intro h0
            have := Fintype.linearIndependent_iff.mp hli ![-(c₂ * l₁), c₂]
              (by simpa [Fin.sum_univ_two, e₂, add_comm] using h0) 1
            simp [c₂, hl2, hd2] at this
          have hsp' : W.1.1 = Submodule.span ℂ ({e₁, e₂} : Set (Mat n)) := by
            rw [hsp]
            apply le_antisymm
            · rw [Submodule.span_le]
              intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with hw | hw
              · rw [hw]; have : u = l₁ • e₁ + l₂ • e₂ := by
                  dsimp [e₁, e₂, c₁, c₂]; ext i j; simp
                  have hsub : l₂ - l₁ = -(l₁ - l₂) := by ring
                  rw [hsub]; field_simp [hl1, hl2, hd1]; ring
                rw [this]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              · rw [hw]; have : u * u = (l₁ ^ 2) • e₁ + (l₂ ^ 2) • e₂ := by
                  dsimp [e₁, e₂, c₁, c₂]; ext i j; simp
                  have hsub : l₂ - l₁ = -(l₁ - l₂) := by ring
                  rw [hsub]; field_simp [hl1, hl2, hd1]; ring
                rw [this]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            · rw [Submodule.span_le]
              rintro _ (rfl | rfl) <;>
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          exact mem_orthIdemp_symm W e₁ e₂ he₁ he₂ h12 h21 hne₁ hne₂ hsp'
  · have hdep : ∀ x ∈ W.1.1, ∃ c : ℂ, x * x = c • x := by
      intro x hx
      by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      · have hnli : ¬ LinearIndependent ℂ ![x, x * x] := fun h => hA ⟨x, hx, h⟩
        rw [Fintype.linearIndependent_iff] at hnli
        simp only [not_forall] at hnli
        rcases hnli with ⟨g, hg, i, hgi⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg1 : g 1 ≠ 0 := by
          intro h1
          simp only [h1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hx0
          fin_cases i
          · exact hgi hg0
          · exact hgi h1
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        apply smul_right_injective (Mat n) hg1
        simp only [smul_smul]
        have : g 1 * (-(g 1)⁻¹ * g 0) = -g 0 := by field_simp [hg1]
        rw [this, neg_smul]
        exact add_eq_zero_iff_eq_neg.mp (add_comm (g 0 • x) (g 1 • (x * x)) ▸ hg)
    by_cases hsq : ∀ x ∈ W.1.1, x * x = 0
    · exact mem_closure_sq_zero W hsq
    · simp only [not_forall] at hsq
      rcases hsq with ⟨x, hx, hx2ne⟩
      rcases hdep x hx with ⟨c, hxc⟩
      have hc : c ≠ 0 := by rintro rfl; simp at hxc; exact hx2ne hxc
      let e : Mat n := c⁻¹ • x
      have hem : e ∈ W.1.1 := W.1.1.smul_mem _ hx
      have he : e * e = e := by
        dsimp [e]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hxc, smul_smul, smul_smul,
          mul_assoc,
          inv_mul_cancel₀ hc, mul_one]
      have hene : e ≠ 0 := by
        intro h0; apply hx2ne; rw [hxc]
        have : x = c • e := by dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        rw [this, h0, smul_zero, smul_zero]
      rcases exists_frame W.1 with ⟨v, hliv, hv⟩
      have hex_y : ∃ y ∈ W.1.1, LinearIndependent ℂ ![e, y] := by
        have hnot : ¬ (v 0 ∈ Submodule.span ℂ ({e} : Set (Mat n)) ∧
            v 1 ∈ Submodule.span ℂ ({e} : Set (Mat n))) := by
          rintro ⟨h0, h1⟩
          have hle : W.1.1 ≤ Submodule.span ℂ ({e} : Set (Mat n)) := by
            rw [← hv, Submodule.span_le]
            rintro _ ⟨i, rfl⟩; fin_cases i; exact h0; exact h1
          have hfr := Submodule.finrank_mono hle
          rw [W.1.2, finrank_span_singleton hene] at hfr
          omega
        have mkLI : ∀ y : Mat n, y ∉ Submodule.span ℂ ({e} : Set (Mat n)) →
            LinearIndependent ℂ ![e, y] := by
          intro y hy
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hg1 : g 1 = 0 := by
            by_contra h1
            apply hy
            rw [Submodule.mem_span_singleton]
            refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
            apply smul_right_injective (Mat n) h1
            simp only [smul_smul]
            have : g 1 * (-(g 1)⁻¹ * g 0) = -g 0 := by field_simp [h1]
            rw [this, neg_smul]
            exact (add_eq_zero_iff_eq_neg.mp (add_comm (g 0 • e) (g 1 • y) ▸ hg)).symm
          fin_cases i
          · simp only [hg1, zero_smul, add_zero] at hg
            exact (smul_eq_zero.mp hg).resolve_right hene
          · exact hg1
        by_cases h0 : v 0 ∈ Submodule.span ℂ ({e} : Set (Mat n))
        · have h1 : v 1 ∉ Submodule.span ℂ ({e} : Set (Mat n)) := fun h1 => hnot ⟨h0, h1⟩
          exact ⟨v 1, hv ▸ Submodule.subset_span ⟨1, rfl⟩, mkLI (v 1) h1⟩
        · exact ⟨v 0, hv ▸ Submodule.subset_span ⟨0, rfl⟩, mkLI (v 0) h0⟩
      rcases hex_y with ⟨y, hy, hliy⟩
      have shiftLI : ∀ (z : Mat n) (s : ℂ), LinearIndependent ℂ ![e, z] →
          LinearIndependent ℂ ![e, z - s • e] ∧
          Submodule.span ℂ ({e, z - s • e} : Set (Mat n)) =
            Submodule.span ℂ ({e, z} : Set (Mat n)) := by
        intro z s hlz
        refine ⟨?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro g hg i
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hrel : (g 0 - g 1 * s) • e + g 1 • z = 0 := by
            rw [← hg]; ext i' j'; simp; ring
          have hall := Fintype.linearIndependent_iff.mp hlz ![g 0 - g 1 * s, g 1]
            (by simpa [Fin.sum_univ_two] using hrel)
          have h1 : g 1 = 0 := by simpa using hall 1
          have h0 : g 0 - g 1 * s = 0 := by simpa using hall 0
          fin_cases i
          · simpa [h1] using h0
          · exact h1
        · refine le_antisymm (Submodule.span_le.mpr fun w hw => ?_)
            (Submodule.span_le.mpr fun w hw => ?_)
          · rcases Set.mem_insert_iff.mp hw with rfl | hw
            · exact Submodule.subset_span (by simp)
            · rw [Set.mem_singleton_iff.mp hw]
              exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · rcases Set.mem_insert_iff.mp hw with rfl | hw
            · exact Submodule.subset_span (by simp)
            · rw [Set.mem_singleton_iff.mp hw]
              have hz' : z - s • e ∈ Submodule.span ℂ ({e, z - s • e} : Set (Mat n)) :=
                Submodule.subset_span (by simp)
              have he' : s • e ∈ Submodule.span ℂ ({e, z - s • e} : Set (Mat n)) :=
                Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
              simpa using Submodule.add_mem _ hz' he'
      have hsp_of_li : ∀ z ∈ W.1.1, LinearIndependent ℂ ![e, z] →
          W.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := by
        intro z hz hlz; symm
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; rintro _ (rfl | rfl); exact hem; exact hz
        · rw [← span_pair_eq_range, finrank_span_eq_card hlz, Fintype.card_fin, W.1.2]
      have hspy := hsp_of_li y hy hliy
      rcases Submodule.mem_span_pair.mp (hspy ▸ W.2 e hem y hy) with ⟨a, b, hey⟩
      have hpeirceL : (b = 0 ∧ e * y = a • e) ∨ (b = 1 ∧ a = 0 ∧ e * y = y) := by
        have h1 : e * (a • e + b • y) = a • e + b • y := by rw [hey, ← mul_assoc, he]
        rw [mul_add, Algebra.mul_smul_comm a e e, Algebra.mul_smul_comm b e y, he, ← hey] at h1
        have hrel : (a + b * a - a) • e + (b * b - b) • y = 0 := by
          have h2 := sub_eq_zero.mpr h1; rw [← h2]; ext i j; simp; ring
        have hall := Fintype.linearIndependent_iff.mp hliy ![a + b * a - a, b * b - b]
          (by simpa [Fin.sum_univ_two] using hrel)
        have hall1 : b * b - b = 0 := by simpa using hall 1
        have hall0 : a + b * a - a = 0 := by simpa using hall 0
        have hb : b * (b - 1) = 0 := by linear_combination hall1
        have hab : b * a = 0 := by linear_combination hall0
        rcases mul_eq_zero.mp hb with rfl | hb1
        · exact Or.inl ⟨rfl, by simpa using hey.symm⟩
        · have hb' : b = 1 := sub_eq_zero.mp hb1
          subst hb'
          have ha' : a = 0 := by simpa using hab
          subst ha'
          exact Or.inr ⟨rfl, rfl, by simpa using hey.symm⟩
      have hrk_pos : 1 ≤ e.rank := by
        by_contra h0; exact hene (mat_eq_zero_of_rank_zero (by omega))
      have hrk_lt : ∀ z : Mat n, z ≠ 0 → (e * z = 0 ∨ z * e = 0) → e.rank < n := by
        intro z hzne hzero
        rcases idemp_conj e he rfl with ⟨hle, g, hg, heeq⟩
        refine lt_of_le_of_ne hle fun hrn => hzne ?_
        have hdb : diagBlock n 0 e.rank = 1 := by
          rw [hrn]; ext i j
          by_cases hij : i = j
          · subst hij; simp [diagBlock]
          · simp [diagBlock, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        have he1 : e = 1 := by
          rw [heeq, hdb, mul_one, Matrix.mul_nonsing_inv g (Ne.isUnit hg)]
        rcases hzero with h | h <;> simpa [he1] using h
      rcases hpeirceL with ⟨_, hey'⟩ | ⟨_, _, hey'⟩
      · let z := y - a • e
        have hzm : z ∈ W.1.1 := W.1.1.sub_mem hy (W.1.1.smul_mem _ hem)
        have hliz : LinearIndependent ℂ ![e, z] := (shiftLI y a hliy).1
        have hspz : W.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := hsp_of_li z hzm hliz
        have hzne : z ≠ 0 := hliz.ne_zero 1
        have hez : e * z = 0 := by
          dsimp [z]; rw [mul_sub, hey', Algebra.mul_smul_comm, he, sub_self]
        rcases Submodule.mem_span_pair.mp (hspz ▸ W.2 z hzm e hem) with ⟨a', b', hze⟩
        have ha'0 : a' = 0 := by
          have := congr_arg (e * ·) hze
          rw [← mul_assoc, hez, zero_mul, mul_add, Algebra.mul_smul_comm a' e e,
            Algebra.mul_smul_comm b' e z, he, hez, smul_zero, add_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hene
        subst ha'0
        have hze' : z * e = b' • z := by simpa using hze.symm
        clear hze; rename' hze' => hze
        have hb' : b' = 0 ∨ b' = 1 := by
          have h1 : (z * e) * e = z * e := by rw [mul_assoc, he]
          rw [hze, Algebra.smul_mul_assoc, hze, smul_smul] at h1
          have h2 : (b' * b' - b') • z = 0 := by rw [sub_smul, h1, sub_self]
          have h3 : b' * (b' - 1) = 0 := by
            linear_combination (smul_eq_zero.mp h2).resolve_right hzne
          exact (mul_eq_zero.mp h3).imp id sub_eq_zero.mp
        rcases hb' with rfl | rfl
        · rw [zero_smul] at hze
          rcases hdep z hzm with ⟨μ, hzμ⟩
          by_cases hμ : μ = 0
          · subst hμ; rw [zero_smul] at hzμ
            exact mem_closure_typeA5 W e z he hene hez hze hzμ hzne hspz
          · let e₂ := μ⁻¹ • z
            have he₂ : e₂ * e₂ = e₂ := by
              dsimp [e₂]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hzμ, smul_smul,
                smul_smul, mul_assoc,
                inv_mul_cancel₀ hμ, mul_one]
            have h12 : e * e₂ = 0 := by dsimp [e₂]; rw [Algebra.mul_smul_comm, hez, smul_zero]
            have h21 : e₂ * e = 0 := by dsimp [e₂]; rw [Algebra.smul_mul_assoc, hze, smul_zero]
            have hsp2 : W.1.1 = Submodule.span ℂ ({e, e₂} : Set (Mat n)) := by
              rw [hspz]; refine le_antisymm (Submodule.span_le.mpr fun w hw => ?_)
                (Submodule.span_le.mpr fun w hw => ?_)
              · rcases Set.mem_insert_iff.mp hw with rfl | hw
                · exact Submodule.subset_span (by simp)
                · rw [Set.mem_singleton_iff.mp hw]
                  have : z = μ • e₂ := by dsimp [e₂]; rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
                  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
              · rcases Set.mem_insert_iff.mp hw with rfl | hw
                · exact Submodule.subset_span (by simp)
                · rw [Set.mem_singleton_iff.mp hw]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            exact mem_orthIdemp_symm W e e₂ he he₂ h12 h21 hene
              (smul_ne_zero (inv_ne_zero hμ) hzne) hsp2
        · rw [one_smul] at hze
          refine ⟨.rightUnit e.rank hrk_pos (hrk_lt z hzne (Or.inl hez)), subset_closure ?_⟩
          exact ⟨e, z, he, hze, hez, hzne, rfl, hspz⟩
      · rcases Submodule.mem_span_pair.mp (hspy ▸ W.2 y hy e hem) with ⟨a', b', hye⟩
        have hpeirceR : (b' = 0 ∧ y * e = a' • e) ∨ (b' = 1 ∧ a' = 0 ∧ y * e = y) := by
          have h1 : (a' • e + b' • y) * e = a' • e + b' • y := by rw [hye, mul_assoc, he]
          rw [add_mul, Algebra.smul_mul_assoc a' e e, Algebra.smul_mul_assoc b' y e, he,
            ← hye] at h1
          have hrel : (a' + b' * a' - a') • e + (b' * b' - b') • y = 0 := by
            have h2 := sub_eq_zero.mpr h1; rw [← h2]; ext i j; simp; ring
          have hall := Fintype.linearIndependent_iff.mp hliy ![a' + b' * a' - a', b' * b' - b']
            (by simpa [Fin.sum_univ_two] using hrel)
          have hall1 : b' * b' - b' = 0 := by simpa using hall 1
          have hall0 : a' + b' * a' - a' = 0 := by simpa using hall 0
          have hb : b' * (b' - 1) = 0 := by linear_combination hall1
          have hab : b' * a' = 0 := by linear_combination hall0
          rcases mul_eq_zero.mp hb with rfl | hb1
          · exact Or.inl ⟨rfl, by simpa using hye.symm⟩
          · have hb' : b' = 1 := sub_eq_zero.mp hb1
            subst hb'
            have ha' : a' = 0 := by simpa using hab
            subst ha'
            exact Or.inr ⟨rfl, rfl, by simpa using hye.symm⟩
        rcases hpeirceR with ⟨_, hye'⟩ | ⟨_, _, hye'⟩
        · let z := y - a' • e
          have hzm : z ∈ W.1.1 := W.1.1.sub_mem hy (W.1.1.smul_mem _ hem)
          have hliz : LinearIndependent ℂ ![e, z] := (shiftLI y a' hliy).1
          have hspz : W.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) := hsp_of_li z hzm hliz
          have hzne : z ≠ 0 := hliz.ne_zero 1
          have hze : z * e = 0 := by
            dsimp [z]; rw [sub_mul, hye', Algebra.smul_mul_assoc, he, sub_self]
          have hez : e * z = z := by dsimp [z]; rw [mul_sub, hey', Algebra.mul_smul_comm, he]
          refine ⟨.leftUnit e.rank hrk_pos (hrk_lt z hzne (Or.inr hze)), subset_closure ?_⟩
          exact ⟨e, z, he, hez, hze, hzne, rfl, hspz⟩
        · rcases hdep y hy with ⟨μ, hyμ⟩
          have hyne : y ≠ 0 := hliy.ne_zero 1
          by_cases hμ : μ = 0
          · subst hμ; rw [zero_smul] at hyμ
            exact mem_closure_typeA2 W e y he hey' hye' hyμ hyne hspy
          · let f₂ := μ⁻¹ • y
            let f₁ := e - f₂
            have hf₂ : f₂ * f₂ = f₂ := by
              dsimp [f₂]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hyμ, smul_smul,
                smul_smul, mul_assoc,
                inv_mul_cancel₀ hμ, mul_one]
            have hef₂ : e * f₂ = f₂ := by dsimp [f₂]; rw [Algebra.mul_smul_comm, hey']
            have hf₂e : f₂ * e = f₂ := by dsimp [f₂]; rw [Algebra.smul_mul_assoc, hye']
            have hf₁ : f₁ * f₁ = f₁ := by
              dsimp [f₁]; rw [sub_mul, mul_sub, mul_sub, he, hef₂, hf₂e, hf₂]; abel
            have h12 : f₁ * f₂ = 0 := by dsimp [f₁]; rw [sub_mul, hef₂, hf₂, sub_self]
            have h21 : f₂ * f₁ = 0 := by dsimp [f₁]; rw [mul_sub, hf₂e, hf₂, sub_self]
            have hne₁ : f₁ ≠ 0 := by
              intro h0
              have hrel : (1 : ℂ) • e + (-μ⁻¹) • y = 0 := by
                simpa [f₁, f₂, sub_eq_add_neg, neg_smul] using h0
              have := Fintype.linearIndependent_iff.mp hliy ![1, -μ⁻¹]
                (by simpa [Fin.sum_univ_two] using hrel) 0
              simp at this
            have hne₂ : f₂ ≠ 0 := smul_ne_zero (inv_ne_zero hμ) hyne
            have hsp2 : W.1.1 = Submodule.span ℂ ({f₁, f₂} : Set (Mat n)) := by
              rw [hspy]; refine le_antisymm (Submodule.span_le.mpr fun w hw => ?_)
                (Submodule.span_le.mpr fun w hw => ?_)
              · rcases Set.mem_insert_iff.mp hw with hw | hw
                · rw [hw, show e = f₁ + f₂ by dsimp [f₁]; abel]
                  exact Submodule.add_mem _ (Submodule.subset_span (by simp))
                    (Submodule.subset_span (by simp))
                · rw [Set.mem_singleton_iff.mp hw,
                    show y = μ • f₂ by dsimp [f₂]; rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
              · rcases Set.mem_insert_iff.mp hw with rfl | hw
                · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
                    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                · rw [Set.mem_singleton_iff.mp hw]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            exact mem_orthIdemp_symm W f₁ f₂ hf₁ hf₂ h12 h21 hne₁ hne₂ hsp2

private lemma unital2_exhaustion (n : ℕ) (W : unitalSubalgebraVariety n 2) :
    ∃ idx : UnitalComponentIndex n, W ∈ unitalComponentClosure n idx := by
  have hn2 : 2 ≤ n := by
    have hfr : Module.finrank ℂ W.1.1 ≤ Module.finrank ℂ (Mat n) := W.1.1.finrank_le
    rw [W.1.2, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hfr
    by_contra hlt
    interval_cases n <;> omega
  have h1ne : (1 : Mat n) ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at this
  have h1m : (1 : Mat n) ∈ W.1.1 := W.2.2
  rcases exists_frame W.1 with ⟨v, _, hv⟩
  have hex_u : ∃ u ∈ W.1.1, LinearIndependent ℂ ![(1 : Mat n), u] := by
    have hnot : ¬ (v 0 ∈ Submodule.span ℂ ({(1 : Mat n)} : Set (Mat n)) ∧
        v 1 ∈ Submodule.span ℂ ({(1 : Mat n)} : Set (Mat n))) := by
      rintro ⟨h0, h1⟩
      have hle : W.1.1 ≤ Submodule.span ℂ ({(1 : Mat n)} : Set (Mat n)) := by
        rw [← hv, Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact h0; exact h1
      have hfr := Submodule.finrank_mono hle
      rw [W.1.2, finrank_span_singleton h1ne] at hfr
      omega
    have mkLI : ∀ u : Mat n, u ∉ Submodule.span ℂ ({(1 : Mat n)} : Set (Mat n)) →
        LinearIndependent ℂ ![(1 : Mat n), u] := by
      intro u hu
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1; apply hu; rw [Submodule.mem_span_singleton]
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        apply smul_right_injective (Mat n) h1
        simp only [smul_smul]
        have : g 1 * (-(g 1)⁻¹ * g 0) = -g 0 := by field_simp [h1]
        rw [this, neg_smul]
        exact (add_eq_zero_iff_eq_neg.mp (add_comm (g 0 • (1 : Mat n)) (g 1 • u) ▸ hg)).symm
      fin_cases i
      · simp only [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right h1ne
      · exact hg1
    by_cases h0 : v 0 ∈ Submodule.span ℂ ({(1 : Mat n)} : Set (Mat n))
    · exact ⟨v 1, hv ▸ Submodule.subset_span ⟨1, rfl⟩, mkLI (v 1) fun h1 => hnot ⟨h0, h1⟩⟩
    · exact ⟨v 0, hv ▸ Submodule.subset_span ⟨0, rfl⟩, mkLI (v 0) h0⟩
  rcases hex_u with ⟨u, hu, hli⟩
  have hsp : W.1.1 = Submodule.span ℂ ({(1 : Mat n), u} : Set (Mat n)) := by
    symm; apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ (rfl | rfl); exact h1m; exact hu
    · rw [← span_pair_eq_range, finrank_span_eq_card hli, Fintype.card_fin, W.1.2]
  rcases Submodule.mem_span_pair.mp (hsp ▸ W.2.1 u hu u hu) with ⟨α, β, hu2⟩
  rcases exists_quad_roots α β with ⟨l₁, l₂, hsum, hprod⟩
  have hu2' : u * u = (l₁ + l₂) • u - (l₁ * l₂) • (1 : Mat n) := by
    have hα : α = -(l₁ * l₂) := by linear_combination hprod
    rw [← hu2, hα, ← hsum, neg_smul]; abel
  by_cases h12 : l₁ = l₂
  · subst h12
    let η : Mat n := u - l₁ • (1 : Mat n)
    have hη2 : η * η = 0 := by
      dsimp [η]
      simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
        hu2']
      ext i j; simp; ring
    have hηne : η ≠ 0 := by
      intro h0
      have hrel : (-l₁) • (1 : Mat n) + (1 : ℂ) • u = 0 := by
        rw [← h0]; dsimp [η]; ext i j; simp; ring
      have := Fintype.linearIndependent_iff.mp hli ![-l₁, 1]
        (by simpa [Fin.sum_univ_two] using hrel) 1
      simp at this
    have hsp' : W.1.1 = Submodule.span ℂ ({(1 : Mat n), η} : Set (Mat n)) := by
      rw [hsp]; apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · have h1' : η ∈ Submodule.span ℂ ({(1 : Mat n), η} : Set (Mat n)) :=
          Submodule.subset_span (by simp)
        have h2' : l₁ • (1 : Mat n) ∈ Submodule.span ℂ ({(1 : Mat n), η} : Set (Mat n)) :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        simpa [η] using Submodule.add_mem _ h1' h2'
      · exact Submodule.subset_span (by simp)
      · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    exact mem_closure_unitalA2 W η hη2 hηne hsp'
  · have hd : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr h12
    let e₁ : Mat n := (l₁ - l₂)⁻¹ • (u - l₂ • (1 : Mat n))
    let e₂ : Mat n := (1 : Mat n) - e₁
    have hfac : (u - l₂ • (1 : Mat n)) * (u - l₂ • (1 : Mat n)) =
        (l₁ - l₂) • (u - l₂ • (1 : Mat n)) := by
      simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
        hu2']
      ext i j; simp; ring
    have he₁ : e₁ * e₁ = e₁ := by
      dsimp [e₁]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hfac, smul_smul, smul_smul,
        mul_assoc,
        inv_mul_cancel₀ hd, mul_one]
    have he₂ : e₂ * e₂ = e₂ := by
      dsimp [e₂]; simp only [sub_mul, mul_sub, mul_one, one_mul, he₁]; abel
    have h12m : e₁ * e₂ = 0 := by dsimp [e₂]; rw [mul_sub, mul_one, he₁, sub_self]
    have h21m : e₂ * e₁ = 0 := by dsimp [e₂]; rw [sub_mul, one_mul, he₁, sub_self]
    have hsumE : e₁ + e₂ = 1 := by simp [e₂]
    have hne₁ : e₁ ≠ 0 := by
      intro h0
      have hsub0 : u - l₂ • (1 : Mat n) = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hd)
      have hrel : (-l₂) • (1 : Mat n) + (1 : ℂ) • u = 0 := by rw [← hsub0]; ext i j; simp; ring
      have := Fintype.linearIndependent_iff.mp hli ![-l₂, 1]
        (by simpa [Fin.sum_univ_two] using hrel) 1
      simp at this
    have hne₂ : e₂ ≠ 0 := by
      intro h0
      have he11 : e₁ = 1 := (sub_eq_zero.mp h0).symm
      have : u - l₂ • (1 : Mat n) = (l₁ - l₂) • (1 : Mat n) := by
        calc
          u - l₂ • (1 : Mat n) = (l₁ - l₂) • e₁ := by
            dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
          _ = (l₁ - l₂) • (1 : Mat n) := by rw [he11]
      have hrel : (-l₁) • (1 : Mat n) + (1 : ℂ) • u = 0 := by
        have h2 := sub_eq_zero.mpr this; rw [← h2]; ext i j; simp; ring
      have := Fintype.linearIndependent_iff.mp hli ![-l₁, 1]
        (by simpa [Fin.sum_univ_two] using hrel) 1
      simp at this
    have hr₁ : 1 ≤ e₁.rank := by
      by_contra h0; exact hne₁ (mat_eq_zero_of_rank_zero (by omega))
    have hr₂ : 1 ≤ e₂.rank := by
      by_contra h0; exact hne₂ (mat_eq_zero_of_rank_zero (by omega))
    have hrsum : e₁.rank + e₂.rank = n := by
      have htr1 : e₁.trace = (e₁.rank : ℂ) := by
        rcases idemp_conj e₁ he₁ rfl with ⟨hle, g, hg, heq⟩
        conv_lhs => rw [heq]
        rw [trace_conj g _ (Ne.isUnit hg), trace_diagBlock0 hle]
      have htr2 : e₂.trace = (e₂.rank : ℂ) := by
        rcases idemp_conj e₂ he₂ rfl with ⟨hle, g, hg, heq⟩
        conv_lhs => rw [heq]
        rw [trace_conj g _ (Ne.isUnit hg), trace_diagBlock0 hle]
      have htrn : (e₁ + e₂).trace = (n : ℂ) := by
        rw [hsumE, Matrix.trace_one, Fintype.card_fin]
      rw [Matrix.trace_add, htr1, htr2, ← Nat.cast_add] at htrn
      exact Nat.cast_injective htrn
    have hu_lin : u = l₁ • e₁ + l₂ • e₂ := by
      dsimp [e₂, e₁]; ext i j; simp; field_simp [hd]; ring
    have hspE : W.1.1 = Submodule.span ℂ ({e₁, e₂} : Set (Mat n)) := by
      rw [hsp]; apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ (rfl | rfl)
      · rw [← hsumE]; exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hu_lin];
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · dsimp only [e₁]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      · dsimp only [e₂, e₁]
        exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
    by_cases hle : e₁.rank ≤ e₂.rank
    · refine ⟨⟨e₁.rank, hr₁, by omega⟩, subset_closure ?_⟩
      exact ⟨e₁, e₂, he₁, he₂, h12m, h21m, hsumE, rfl, by dsimp; omega, hspE⟩
    · refine ⟨⟨e₂.rank, hr₂, by omega⟩, subset_closure ?_⟩
      exact ⟨e₂, e₁, he₂, he₁, h21m, h12m, by rw [add_comm, hsumE], rfl, by dsimp; omega,
        by rw [Set.pair_comm, hspE]⟩

/-! ### Section 6: Zariski-closed invariants and pairwise non-inclusion -/

private lemma closure_subset_closed_prop {n : ℕ} {X : Set (Grassmannian n 2)}
    {Y : Set X} {Z : Set (Grassmannian n 2)} (hZ : IsClosed Z)
    (hY : ∀ y ∈ Y, y.1 ∈ Z) : ∀ w ∈ closure Y, w.1 ∈ Z := by
  have hcl : IsClosed (Subtype.val ⁻¹' Z : Set X) := hZ.preimage continuous_subtype_val
  exact closure_minimal hY hcl

private lemma isClosed_comm (n : ℕ) :
    IsClosed {W : Grassmannian n 2 | ∀ A ∈ W.1, ∀ B ∈ W.1, A * B = B * A} := by
  let poly (a b : Fin n) : MvPolynomial (Fin 2 × Fin n × Fin n) ℂ :=
    (∑ l : Fin n, (MvPolynomial.X (0, a, l) : MvPolynomial _ ℂ) * (MvPolynomial.X (1, l,
      b) : MvPolynomial _ ℂ)) -
      (∑ l : Fin n, (MvPolynomial.X (1, a, l) : MvPolynomial _ ℂ) * (MvPolynomial.X (0, l,
        b) : MvPolynomial _ ℂ))
  have hcl := isClosed_forall_homog (n := n) (k := 2) {G | ∃ a b, G = poly a b} (by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨2, ?_⟩
    exact (isHomog_sum fun l _ =>
      (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      (isHomog_sum fun l _ =>
        (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)))
  convert hcl using 1
  ext W
  constructor
  · rintro hW _ ⟨a, b, rfl⟩ u hu
    have h := congr_fun (congr_fun (hW (u 0) (hu 0) (u 1) (hu 1)) a) b
    simpa [poly, Matrix.mul_apply, sub_eq_zero] using h
  · intro hW A hA B hB
    ext a b
    have h := hW (poly a b) ⟨a, b, rfl⟩ ![A, B] (fun i => by fin_cases i; exact hA; exact hB)
    simpa [poly, Matrix.mul_apply, sub_eq_zero] using h

private lemma isClosed_rightAnnComm (n : ℕ) :
    IsClosed {W : Grassmannian n 2 |
      ∀ A ∈ W.1, ∀ B ∈ W.1, ∀ C ∈ W.1, (A * B - B * A) * C = 0} := by
  let poly (a b : Fin n) : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
    ∑ m : Fin n, ((∑ l : Fin n, (MvPolynomial.X (0, a, l) : MvPolynomial _ ℂ) * MvPolynomial.X (1,
      l, m)) -
      (∑ l : Fin n, (MvPolynomial.X (1, a, l) : MvPolynomial _ ℂ) * MvPolynomial.X (0, l, m))) *
      MvPolynomial.X (2, m, b)
  have hcl := isClosed_forall_homog (n := n) (k := 3) {G | ∃ a b, G = poly a b} (by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨2 + 1, isHomog_sum fun m _ => ?_⟩
    exact ((isHomog_sum fun l _ =>
      (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      (isHomog_sum fun l _ =>
        (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))).mul
      (MvPolynomial.isHomogeneous_X _ _))
  convert hcl using 1
  ext W
  constructor
  · rintro hW _ ⟨a, b, rfl⟩ u hu
    have h := congr_fun (congr_fun (hW (u 0) (hu 0) (u 1) (hu 1) (u 2) (hu 2)) a) b
    simpa [poly, Matrix.mul_apply] using h
  · intro hW A hA B hB C hC
    ext a b
    have h := hW (poly a b) ⟨a, b, rfl⟩ ![A, B, C]
      (fun i => by fin_cases i; exact hA; exact hB; exact hC)
    simpa [poly, Matrix.mul_apply] using h

private lemma isClosed_leftAnnComm (n : ℕ) :
    IsClosed {W : Grassmannian n 2 |
      ∀ A ∈ W.1, ∀ B ∈ W.1, ∀ C ∈ W.1, C * (A * B - B * A) = 0} := by
  let poly (a b : Fin n) : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
    ∑ m : Fin n, MvPolynomial.X (2, a, m) *
      ((∑ l : Fin n, MvPolynomial.X (0, m, l) * (MvPolynomial.X (1, l, b) : MvPolynomial _ ℂ)) -
        (∑ l : Fin n, MvPolynomial.X (1, m, l) * (MvPolynomial.X (0, l, b) : MvPolynomial _ ℂ)))
  have hcl := isClosed_forall_homog (n := n) (k := 3) {G | ∃ a b, G = poly a b} (by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨1 + 2, isHomog_sum fun m _ => ?_⟩
    exact (MvPolynomial.isHomogeneous_X _ _).mul
      ((isHomog_sum fun l _ =>
        (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      (isHomog_sum fun l _ =>
        (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))))
  convert hcl using 1
  ext W
  constructor
  · rintro hW _ ⟨a, b, rfl⟩ u hu
    have h := congr_fun (congr_fun (hW (u 0) (hu 0) (u 1) (hu 1) (u 2) (hu 2)) a) b
    simpa [poly, Matrix.mul_apply] using h
  · intro hW A hA B hB C hC
    ext a b
    have h := hW (poly a b) ⟨a, b, rfl⟩ ![A, B, C]
      (fun i => by fin_cases i; exact hA; exact hB; exact hC)
    simpa [poly, Matrix.mul_apply] using h

private noncomputable def univCharpoly (n : ℕ) :
    Polynomial (MvPolynomial (Fin 1 × Fin n × Fin n) ℂ) :=
  (Matrix.of fun i j : Fin n =>
    if i = j then Polynomial.X - Polynomial.C ((MvPolynomial.X ((0 : Fin 1), i,
      i) : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ))
    else -Polynomial.C ((MvPolynomial.X ((0 : Fin 1), i,
      j) : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ))).det

private lemma eval_univCharpoly_coeff {n : ℕ} (A : Mat n) (k : ℕ) :
    MvPolynomial.eval (fun t : Fin 1 × Fin n × Fin n => A t.2.1 t.2.2)
      ((univCharpoly n).coeff k) = A.charpoly.coeff k := by
  let φ : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ →+* ℂ :=
    MvPolynomial.eval fun t => A t.2.1 t.2.2
  have hmap : (univCharpoly n).map φ = A.charpoly := by
    unfold univCharpoly Matrix.charpoly
    change (Polynomial.mapRingHom φ) _ = _; rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix, Matrix.diagonal_apply_eq, φ]
    · simp [Matrix.charmatrix, hij, φ]
  rw [← hmap, Polynomial.coeff_map]

private lemma univCharpoly_coeff_homog (n : ℕ) :
    (∀ k ≤ n, ((univCharpoly n).coeff k).IsHomogeneous (n - k)) ∧
    (∀ k > n, (univCharpoly n).coeff k = 0) := by
  let entry (i j : Fin n) : Polynomial (MvPolynomial (Fin 1 × Fin n × Fin n) ℂ) :=
    if i = j then Polynomial.X - Polynomial.C ((MvPolynomial.X ((0 : Fin 1), i,
      i) : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ))
    else -Polynomial.C ((MvPolynomial.X ((0 : Fin 1), i,
      j) : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ))
  have hentry : ∀ i j : Fin n,
      (∀ k ≤ 1, ((entry i j).coeff k).IsHomogeneous (1 - k)) ∧
      (∀ k > 1, (entry i j).coeff k = 0) := by
    intro i j
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · interval_cases k
      · by_cases hij : i = j
        · subst hij; simpa [entry] using (MvPolynomial.isHomogeneous_X ℂ ((0 : Fin 1), i, i)).neg
        · simpa [entry, hij] using (MvPolynomial.isHomogeneous_X ℂ ((0 : Fin 1), i, j)).neg
      · by_cases hij : i = j
        · subst hij; simpa [entry] using MvPolynomial.isHomogeneous_one _ ℂ
        · simpa [entry, hij] using MvPolynomial.isHomogeneous_zero _ ℂ 0
    · by_cases hij : i = j
      · subst hij
        simp [entry, Polynomial.coeff_X, show ¬ 1 = k by omega, Polynomial.coeff_C,
          show k ≠ 0 by omega]
      · simp [entry, hij, Polynomial.coeff_C, show k ≠ 0 by omega]
  have hprod : ∀ (S : Finset (Fin n))
      (f : Fin n → Polynomial (MvPolynomial (Fin 1 × Fin n × Fin n) ℂ)),
      (∀ a ∈ S, (∀ k ≤ 1, ((f a).coeff k).IsHomogeneous (1 - k)) ∧
        (∀ k > 1, (f a).coeff k = 0)) →
      (∀ k ≤ S.card, ((∏ a ∈ S, f a).coeff k).IsHomogeneous (S.card - k)) ∧
      (∀ k > S.card, (∏ a ∈ S, f a).coeff k = 0) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f _
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hk0 : k = 0 := by simp at hk; exact hk
        subst hk0; simpa using MvPolynomial.isHomogeneous_one _ ℂ
      · simp [Polynomial.coeff_one, show k ≠ 0 by omega]
    | insert a S ha ih =>
      intro f hf
      have hfa := hf a (Finset.mem_insert_self a S)
      have hS := ih f (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [Polynomial.coeff_mul]
        refine isHomog_sum fun p hp => ?_
        have hpsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 ≤ 1
        · by_cases hp2 : p.2 ≤ S.card
          · have hdeg : (1 - p.1) + (S.card - p.2) = S.card + 1 - k := by omega
            exact hdeg ▸ (hfa.1 p.1 hp1).mul (hS.1 p.2 hp2)
          · rw [hS.2 p.2 (by omega), mul_zero]
            exact MvPolynomial.isHomogeneous_zero _ ℂ _
        · rw [hfa.2 p.1 (by omega), zero_mul]
          exact MvPolynomial.isHomogeneous_zero _ ℂ _
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 ≤ 1
        · rw [hS.2 p.2 (by omega), mul_zero]
        · rw [hfa.2 p.1 (by omega), zero_mul]
  unfold univCharpoly
  rw [Matrix.det_apply]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine isHomog_sum fun σ _ => ?_
    have hk' : k ≤ (Finset.univ : Finset (Fin n)).card := by rwa [hcard]
    have hp := (hprod Finset.univ (fun i => entry (σ i) i) (fun i _ => hentry (σ i) i)).1 k hk'
    rw [hcard] at hp
    let Pσ := ∏ i : Fin n, entry (σ i) i
    change ((Equiv.Perm.sign σ : ℤ) • Pσ).coeff k |>.IsHomogeneous (n - k)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, Units.val_one, one_zsmul]; exact hp
    · rw [hs, Units.val_neg, Units.val_one, neg_smul, one_zsmul, Polynomial.coeff_neg]
      exact hp.neg
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hk' : k > (Finset.univ : Finset (Fin n)).card := by rwa [hcard]
    have hp := (hprod Finset.univ (fun i => entry (σ i) i) (fun i _ => hentry (σ i) i)).2 k hk'
    let Pσ := ∏ i : Fin n, entry (σ i) i
    change ((Equiv.Perm.sign σ : ℤ) • Pσ).coeff k = 0
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, Units.val_one, one_zsmul]; exact hp
    · rw [hs, Units.val_neg, Units.val_one, neg_smul, one_zsmul, Polynomial.coeff_neg, hp,
        neg_zero]

private def oneEigProp (n r : ℕ) (W : Grassmannian n 2) : Prop :=
  ∀ A ∈ W.1, (r : ℂ) ^ r • A.charpoly =
    Polynomial.X ^ (n - r) * (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C A.trace) ^ r

private lemma isClosed_oneEig (n r : ℕ) (hr : r ≤ n) :
    IsClosed {W : Grassmannian n 2 | oneEigProp n r W} := by
  let trP : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ :=
    ∑ i : Fin n, (MvPolynomial.X ((0 : Fin 1), i, i) : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ)
  have htrH : trP.IsHomogeneous 1 :=
    isHomog_sum fun i _ => MvPolynomial.isHomogeneous_X _ _
  let rhs : Polynomial (MvPolynomial (Fin 1 × Fin n × Fin n) ℂ) :=
    Polynomial.X ^ (n - r) *
      (Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X - Polynomial.C trP) ^ r
  have hrhsH : ∀ k ≤ n, (rhs.coeff k).IsHomogeneous (n - k) := by
    have hpow : ∀ m : ℕ, ∀ j ≤ m,
        (((Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X - Polynomial.C trP) ^ m).coeff
          j).IsHomogeneous (m - j) ∧
        ∀ j' > m,
          ((Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X - Polynomial.C trP) ^ m).coeff j' =
            0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨by simpa using MvPolynomial.isHomogeneous_one _ ℂ,
          fun j' hj' => by simp [Polynomial.coeff_one, show j' ≠ 0 by omega]⟩
      | succ m ih =>
        intro j hj
        have hstep : ∀ q ≤ m + 1,
            (((Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X - Polynomial.C trP) ^ (m +
              1)).coeff q).IsHomogeneous (m + 1 - q) := by
          intro q hq
          rw [pow_succ, Polynomial.coeff_mul]
          refine isHomog_sum fun p hp => ?_
          have hps : p.1 + p.2 = q := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 ≤ m
          · by_cases hp2 : p.2 ≤ 1
            · have h1 := (ih p.1 hp1).1
              have h2 : ((Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X -
                  Polynomial.C trP).coeff p.2).IsHomogeneous (1 - p.2) := by
                interval_cases p.2
                · simpa using htrH.neg
                · simpa using MvPolynomial.isHomogeneous_C _ (r : ℂ)
              have hd : (m - p.1) + (1 - p.2) = m + 1 - q := by omega
              exact hd ▸ h1.mul h2
            · have hz : (Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X -
                  Polynomial.C trP).coeff p.2 = 0 := by
                simp [Polynomial.coeff_X, show ¬ 1 = p.2 by omega,
                  Polynomial.coeff_C, show p.2 ≠ 0 by omega]
              rw [hz, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ ℂ _
          · rw [(ih 0 (Nat.zero_le _)).2 p.1 (by omega), zero_mul]
            exact MvPolynomial.isHomogeneous_zero _ ℂ _
        refine ⟨hstep j hj, fun j' hj' => ?_⟩
        rw [pow_succ, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hps : p.1 + p.2 = j' := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 ≤ m
        · have hz : (Polynomial.C (MvPolynomial.C (r : ℂ)) * Polynomial.X -
              Polynomial.C trP).coeff p.2 = 0 := by
            simp [Polynomial.coeff_X, show ¬ 1 = p.2 by omega,
              Polynomial.coeff_C, show p.2 ≠ 0 by omega]
          rw [hz, mul_zero]
        · rw [(ih 0 (Nat.zero_le _)).2 p.1 (by omega), zero_mul]
    intro k hk
    dsimp [rhs]
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hkr : n - r ≤ k
    · have hle : k - (n - r) ≤ r := by omega
      have h1 := (hpow r (k - (n - r)) hle).1
      have hd : r - (k - (n - r)) = n - k := by omega
      simpa [hkr, hd] using h1
    · simpa [hkr] using MvPolynomial.isHomogeneous_zero _ ℂ (n - k)
  let eqP (k : Fin (n + 1)) : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ :=
    MvPolynomial.C ((r : ℂ) ^ r) * (univCharpoly n).coeff k.1 - rhs.coeff k.1
  have hcl := isClosed_forall_homog (n := n) (k := 1) {G | ∃ k, G = eqP k} (by
    rintro _ ⟨k, rfl⟩
    refine ⟨n - k.1, ?_⟩
    have h1 : (MvPolynomial.C ((r : ℂ) ^ r) * (univCharpoly n).coeff k.1).IsHomogeneous (n - k.1)
      := by
      simpa using (MvPolynomial.isHomogeneous_C _ ((r : ℂ) ^ r)).mul
        ((univCharpoly_coeff_homog n).1 k.1 (Nat.lt_succ_iff.mp k.2))
    exact h1.sub (hrhsH k.1 (Nat.lt_succ_iff.mp k.2)))
  convert hcl using 1
  ext W
  have hevRhs : ∀ (A : Mat n) (k : ℕ),
      MvPolynomial.eval (fun t : Fin 1 × Fin n × Fin n => A t.2.1 t.2.2) (rhs.coeff k) =
        (Polynomial.X ^ (n - r) *
          (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C A.trace) ^ r).coeff k := by
    intro A k
    let φ : MvPolynomial (Fin 1 × Fin n × Fin n) ℂ →+* ℂ :=
      MvPolynomial.eval fun t => A t.2.1 t.2.2
    have hmap : rhs.map φ = Polynomial.X ^ (n - r) *
        (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C A.trace) ^ r := by
      dsimp [rhs]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sum,
        φ, trP, Matrix.trace, Matrix.diag]
    rw [← hmap, Polynomial.coeff_map]
  constructor
  · rintro hW _ ⟨k, rfl⟩ u hu
    have h := congr_arg (fun p => p.coeff k.1) (hW (u 0) (hu 0))
    have hfn : (fun t : Fin 1 × Fin n × Fin n => u t.1 t.2.1 t.2.2) =
        (fun t : Fin 1 × Fin n × Fin n => u 0 t.2.1 t.2.2) := by
      funext t; rw [Fin.eq_zero t.1]
    rw [hfn]
    simp only [eqP, map_sub, map_mul, MvPolynomial.eval_C, eval_univCharpoly_coeff, hevRhs]
    simp only [Polynomial.coeff_smul, smul_eq_mul] at h
    exact sub_eq_zero.mpr h
  · intro hW A hA
    ext k
    by_cases hk : k ≤ n
    · have h := hW (eqP ⟨k, Nat.lt_succ_of_le hk⟩) ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
        (fun _ => A) (fun _ => hA)
      simp only [eqP, map_sub, map_mul, MvPolynomial.eval_C, eval_univCharpoly_coeff, hevRhs,
        sub_eq_zero] at h
      simpa only [Polynomial.coeff_smul, smul_eq_mul] using h
    · have hgt : k > n := by omega
      have h1 : A.charpoly.coeff k = 0 := by
        rw [← eval_univCharpoly_coeff, (univCharpoly_coeff_homog n).2 k hgt, map_zero]
      have h2 : (Polynomial.X ^ (n - r) *
          (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C A.trace) ^ r).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hd : (Polynomial.X ^ (n - r) *
            (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C A.trace) ^ r).natDegree ≤ n := by
          calc
            _ ≤ (Polynomial.X ^ (n - r) : Polynomial ℂ).natDegree +
                ((Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C A.trace) ^ r).natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ (n - r) + r * 1 := by
              refine add_le_add (by simp) (le_trans (Polynomial.natDegree_pow_le)
                (Nat.mul_le_mul_left r ?_))
              compute_degree
            _ ≤ n := by omega
        omega
      rw [Polynomial.coeff_smul, smul_eq_mul, h1, h2, mul_zero]

private lemma charpoly_conj {n : ℕ} (g A : Mat n) (hg : g.det ≠ 0) :
    (g * A * g⁻¹).charpoly = A.charpoly := by
  let u : (Mat n)ˣ := Matrix.nonsingInvUnit g (Ne.isUnit hg)
  exact Matrix.charpoly_units_conj u A

private lemma charpoly_twoBlock {n r₁ r₂ : ℕ} (hsum : r₁ + r₂ ≤ n) (a b : ℂ) :
    (a • diagBlock n 0 r₁ + b • diagBlock n r₁ (r₁ + r₂)).charpoly =
      Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
        (Polynomial.X - Polynomial.C b) ^ r₂ := by
  let d : Fin n → ℂ := fun i =>
    if i.1 < r₁ then a else if i.1 < r₁ + r₂ then b else 0
  have hmat : a • diagBlock n 0 r₁ + b • diagBlock n r₁ (r₁ + r₂) = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagBlock,
        Matrix.diagonal_apply_eq, Nat.zero_le, true_and, d]
      by_cases h1 : i.1 < r₁
      · have h2 : ¬ (r₁ ≤ i.1 ∧ i.1 < r₁ + r₂) := by omega
        simp [h1, h2]
      · by_cases h2 : i.1 < r₁ + r₂
        · have h2' : r₁ ≤ i.1 ∧ i.1 < r₁ + r₂ := ⟨by omega, h2⟩
          simp [h1, h2]
        · have h2' : ¬ (r₁ ≤ i.1 ∧ i.1 < r₁ + r₂) := by omega
          simp [h1, h2]
    · simp [diagBlock, Matrix.diagonal_apply_ne _ hij]
  rw [hmat, Matrix.charpoly_diagonal]
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r₁
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => r₁ ≤ i.1 ∧ i.1 < r₁ + r₂
  let S₃ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => r₁ + r₂ ≤ i.1
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun i h12 h3 => by
    have := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have huniv : (S₁ ∪ S₂) ∪ S₃ = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S₁, S₂, S₃]; omega
  have hc1 : S₁.card = r₁ := by
    let f : Fin r₁ → S₁ := fun s => ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      s.2⟩⟩
    have hb : Function.Bijective f :=
      ⟨fun x y he => Fin.ext (congr_arg (fun s : S₁ => s.1.1) he),
        fun s => ⟨⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
    rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
  have hc2 : S₂.card = r₂ := by
    let f : Fin r₂ → S₂ := fun s =>
      ⟨⟨r₁ + s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have hb : Function.Bijective f :=
      ⟨fun x y he => Fin.ext (by
          have := congr_arg (fun s : S₂ => s.1.1) he; dsimp [f] at this; omega),
        fun s => ⟨⟨s.1.1 - r₁, by have := (Finset.mem_filter.mp s.2).2; omega⟩,
          Subtype.ext (Fin.ext (by have := (Finset.mem_filter.mp s.2).2; dsimp [f]; omega))⟩⟩
    rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
  have hc3 : S₃.card = n - r₁ - r₂ := by
    have := congr_arg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hc1, hc2, Finset.card_fin] at this
    omega
  rw [← huniv, Finset.prod_union hd123, Finset.prod_union hd12]
  have hp1 : ∏ i ∈ S₁, (Polynomial.X - Polynomial.C (d i)) =
      (Polynomial.X - Polynomial.C a) ^ r₁ := by
    have he : ∀ i ∈ S₁, Polynomial.X - Polynomial.C (d i) = Polynomial.X - Polynomial.C a :=
      fun i hi => by simp [d, (Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl he, Finset.prod_const, hc1]
  have hp2 : ∏ i ∈ S₂, (Polynomial.X - Polynomial.C (d i)) =
      (Polynomial.X - Polynomial.C b) ^ r₂ := by
    have he : ∀ i ∈ S₂, Polynomial.X - Polynomial.C (d i) = Polynomial.X - Polynomial.C b :=
      fun i hi => by
        have h2 := (Finset.mem_filter.mp hi).2
        have h1 : ¬ i.1 < r₁ := by omega
        simp [d, h1, h2.2]
    rw [Finset.prod_congr rfl he, Finset.prod_const, hc2]
  have hp3 : ∏ i ∈ S₃, (Polynomial.X - Polynomial.C (d i)) =
      Polynomial.X ^ (n - r₁ - r₂) := by
    have he : ∀ i ∈ S₃, Polynomial.X - Polynomial.C (d i) = Polynomial.X := fun i hi => by
      have h3 := (Finset.mem_filter.mp hi).2
      have h1 : ¬ i.1 < r₁ := by omega
      have h2 : ¬ i.1 < r₁ + r₂ := by omega
      simp [d, h1, h2]
    rw [Finset.prod_congr rfl he, Finset.prod_const, hc3]
  rw [hp1, hp2, hp3]; ring

private lemma charpoly_upper_leftUnit {n r : ℕ} (hr : r ≤ n) (a : ℂ) (Z : Mat n)
    (hZ : ∀ i j : Fin n, ¬ (i.1 < r ∧ r ≤ j.1) → Z i j = 0) :
    (a • diagBlock n 0 r + Z).charpoly =
      Polynomial.X ^ (n - r) * (Polynomial.X - Polynomial.C a) ^ r := by
  let M := a • diagBlock n 0 r + Z
  have htri : M.charmatrix.BlockTriangular id := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    have hnot : ¬ (i.1 < r ∧ r ≤ j.1) := by omega
    simp [Matrix.charmatrix, Matrix.diagonal_apply_ne _ hne, M, diagBlock, hZ i j hnot]
  have htri0 : (a • diagBlock n 0 r).charmatrix.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := Fin.ne_of_val_ne (ne_of_gt hij)
    simp [Matrix.charmatrix, diagBlock, Matrix.diagonal_apply_ne _ hne]
  have hdiag : M.charpoly = (a • diagBlock n 0 r + (0 : ℂ) • diagBlock n r (r + 0)).charpoly := by
    rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular htri,
      show a • diagBlock n 0 r + (0 : ℂ) • diagBlock n r (r + 0) = a • diagBlock n 0 r by simp,
      Matrix.charpoly, Matrix.det_of_isUpperTriangular htri0]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hZii : Z i i = 0 := hZ i i (by omega)
    simp [Matrix.charmatrix, M, hZii]
  rw [hdiag, charpoly_twoBlock (by omega) a 0]
  simp

private lemma leftUnit_oneEig {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    ∀ y ∈ leftUnitLocus n r, oneEigProp n r y.1 := by
  rintro y ⟨e, z, he, hez, hze, _, her, hyW⟩ A hA
  rw [hyW, Submodule.mem_span_pair] at hA
  rcases hA with ⟨a, b, rfl⟩
  rcases idemp_conj e he her with ⟨_, g, hg, heeq⟩
  have hu : IsUnit g.det := Ne.isUnit hg
  let z' := g⁻¹ * z * g
  have hZ : ∀ i j : Fin n, ¬ (i.1 < r ∧ r ≤ j.1) → (b • z') i j = 0 := by
    intro i j hnot
    by_cases hi : i.1 < r
    · have hj : j.1 < r := by omega
      have hz'E : z' * diagBlock n 0 r = 0 := by
        calc
          (g⁻¹ * z * g) * diagBlock n 0 r = g⁻¹ * (z * (g * diagBlock n 0 r * g⁻¹)) * g := by
            simp only [mul_assoc, Matrix.nonsing_inv_mul g hu, mul_one]
          _ = 0 := by rw [← heeq, hze, mul_zero, zero_mul]
      have h0 := congr_fun (congr_fun hz'E i) j
      simp [diagBlock, Matrix.mul_diagonal, hj] at h0
      simp [h0]
    · have hEz' : diagBlock n 0 r * z' = z' := by
        calc
          diagBlock n 0 r * (g⁻¹ * z * g) = g⁻¹ * (g * diagBlock n 0 r * g⁻¹) * z * g := by
            simp only [← mul_assoc, Matrix.nonsing_inv_mul g hu, one_mul]
          _ = z' := by rw [← heeq, mul_assoc g⁻¹ e z, hez]
      have h0 := congr_fun (congr_fun hEz' i) j
      simp [diagBlock, Matrix.diagonal_mul, hi] at h0
      simp [← h0]
  have hAeq : a • e + b • z = g * (a • diagBlock n 0 r + b • z') * g⁻¹ := by
    have hz : z = g * z' * g⁻¹ := (conj_inv_cancel g z hu).symm
    rw [heeq, hz, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hcp : (a • e + b • z).charpoly =
      Polynomial.X ^ (n - r) * (Polynomial.X - Polynomial.C a) ^ r := by
    rw [hAeq, charpoly_conj g _ hg, charpoly_upper_leftUnit (by omega) a (b • z') hZ]
  have htr : (a • e + b • z).trace = (r : ℂ) * a := by
    rw [hAeq, trace_conj g _ hu,
      Matrix.trace_add, Matrix.trace_smul]
    have htrz : (b • z').trace = 0 :=
      Finset.sum_eq_zero fun i _ => hZ i i (by omega)
    have htrd : (diagBlock n 0 r).trace = (r : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, diagBlock, Matrix.diagonal_apply_eq,
        Nat.zero_le, true_and]
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r
      rw [← Finset.sum_filter]
      have hc : S.card = r := by
        let fn : Fin r → S := fun s =>
          ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
        have hb : Function.Bijective fn :=
          ⟨fun x y he => Fin.ext (congr_arg (fun s : S => s.1.1) he),
            fun s => ⟨⟨s.1.1, (Finset.mem_filter.mp s.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
        rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
      simpa [S] using congr_arg (Nat.cast (R := ℂ)) hc
    rw [htrz, add_zero, htrd, smul_eq_mul, mul_comm]
  have _ := h1
  rw [hcp, htr, Algebra.smul_def, Polynomial.algebraMap_eq, map_pow]
  have hfac : Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C ((r : ℂ) * a) =
      Polynomial.C (r : ℂ) * (Polynomial.X - Polynomial.C a) := by
    rw [Polynomial.C_mul]; ring
  rw [hfac, mul_pow]; ring

private lemma rightUnit_oneEig {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    ∀ y ∈ rightUnitLocus n r, oneEigProp n r y.1 := by
  rintro y ⟨e, z, he, hze, hez, hz, her, hyW⟩ A hA
  have hAt : Aᵀ ∈ Submodule.span ℂ ({eᵀ, zᵀ} : Set (Mat n)) := by
    rw [hyW, Submodule.mem_span_pair] at hA
    rcases hA with ⟨a, b, rfl⟩
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have het : eᵀ * eᵀ = eᵀ := by rw [← Matrix.transpose_mul, he]
  have hezt : eᵀ * zᵀ = zᵀ := by rw [← Matrix.transpose_mul, hze]
  have hzet : zᵀ * eᵀ = 0 := by rw [← Matrix.transpose_mul, hez, Matrix.transpose_zero]
  have hzt : zᵀ ≠ 0 := fun h0 => hz (by simpa using congr_arg Matrix.transpose h0)
  have hert : eᵀ.rank = r := by rw [Matrix.rank_transpose, her]
  rcases mk_leftUnit_mem eᵀ zᵀ het hezt hzet hzt hert h1 with ⟨y', hy', hy'W⟩
  have h := leftUnit_oneEig h1 hr y' hy' Aᵀ (hy'W.symm ▸ hAt)
  rwa [Matrix.charpoly_transpose, Matrix.trace_transpose] at h

private def twoEigProp (n r₁ r₂ : ℕ) (W : Grassmannian n 2) : Prop :=
  ∀ A ∈ W.1, ∃ a b : ℂ, A.charpoly =
    Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
      (Polynomial.X - Polynomial.C b) ^ r₂

private def powSumPoly {R : Type*} [CommRing R] : ℕ → R → R → R
  | 0, _, _ => 2
  | 1, s₁, _ => s₁
  | m + 2, s₁, s₂ => s₁ * powSumPoly (m + 1) s₁ s₂ - s₂ * powSumPoly m s₁ s₂

private lemma powSumPoly_spec {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    powSumPoly m (a + b) (a * b) = a ^ m + b ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [powSumPoly]; ring
    | 1 => simp [powSumPoly]
    | m + 2 =>
      simp only [powSumPoly, ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma powSumPoly_homog {σ : Type*} (m : ℕ) (s₁ s₂ : MvPolynomial σ ℂ)
    (hs₁ : MvPolynomial.IsHomogeneous s₁ 1) (hs₂ : MvPolynomial.IsHomogeneous s₂ 2) :
    (powSumPoly m s₁ s₂).IsHomogeneous m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      change (MvPolynomial.C (2 : ℂ) : MvPolynomial σ ℂ).IsHomogeneous 0
      exact MvPolynomial.isHomogeneous_C σ (2 : ℂ)
    | 1 => simpa [powSumPoly] using hs₁
    | m + 2 =>
      simp only [powSumPoly]
      have h1 : (s₁ * powSumPoly (m + 1) s₁ s₂).IsHomogeneous (m + 2) := by
        simpa [Nat.add_comm 1 (m + 1)] using hs₁.mul (ih (m + 1) (by omega))
      have h2 : (s₂ * powSumPoly m s₁ s₂).IsHomogeneous (m + 2) := by
        simpa [Nat.add_comm 2 m] using hs₂.mul (ih m (by omega))
      exact h1.sub h2

private def symMonoPoly {R : Type*} [CommRing R] (p q : ℕ) (s₁ s₂ : R) : R :=
  if p ≤ q then s₂ ^ p * powSumPoly (q - p) s₁ s₂
  else s₂ ^ q * powSumPoly (p - q) s₁ s₂

private lemma symMonoPoly_spec {R : Type*} [CommRing R] (p q : ℕ) (a b : R) :
    symMonoPoly p q (a + b) (a * b) = a ^ p * b ^ q + a ^ q * b ^ p := by
  unfold symMonoPoly
  by_cases hpq : p ≤ q
  · rw [if_pos hpq, powSumPoly_spec, mul_pow, mul_add]
    have hq : p + (q - p) = q := by omega
    have t1 : a ^ p * b ^ p * a ^ (q - p) = a ^ q * b ^ p := by
      calc
        a ^ p * b ^ p * a ^ (q - p) = (a ^ p * a ^ (q - p)) * b ^ p := by ring
        _ = a ^ q * b ^ p := by rw [← pow_add, hq]
    have t2 : a ^ p * b ^ p * b ^ (q - p) = a ^ p * b ^ q := by
      calc
        a ^ p * b ^ p * b ^ (q - p) = a ^ p * (b ^ p * b ^ (q - p)) := by ring
        _ = a ^ p * b ^ q := by rw [← pow_add, hq]
    rw [t1, t2, add_comm]
  · rw [if_neg hpq, powSumPoly_spec, mul_pow, mul_add]
    have hp : q + (p - q) = p := by omega
    have t1 : a ^ q * b ^ q * a ^ (p - q) = a ^ p * b ^ q := by
      calc
        a ^ q * b ^ q * a ^ (p - q) = (a ^ q * a ^ (p - q)) * b ^ q := by ring
        _ = a ^ p * b ^ q := by rw [← pow_add, hp]
    have t2 : a ^ q * b ^ q * b ^ (p - q) = a ^ q * b ^ p := by
      calc
        a ^ q * b ^ q * b ^ (p - q) = a ^ q * (b ^ q * b ^ (p - q)) := by ring
        _ = a ^ q * b ^ p := by rw [← pow_add, hp]
    rw [t1, t2]

private lemma symMonoPoly_homog {σ : Type*} (p q : ℕ) (s₁ s₂ : MvPolynomial σ ℂ)
    (hs₁ : MvPolynomial.IsHomogeneous s₁ 1) (hs₂ : MvPolynomial.IsHomogeneous s₂ 2) :
    (symMonoPoly p q s₁ s₂).IsHomogeneous (p + q) := by
  unfold symMonoPoly
  by_cases hpq : p ≤ q
  · rw [if_pos hpq]
    have hd : 2 * p + (q - p) = p + q := by omega
    exact hd ▸ (hs₂.pow p).mul (powSumPoly_homog (q - p) s₁ s₂ hs₁ hs₂)
  · rw [if_neg hpq]
    have hd : 2 * q + (p - q) = p + q := by omega
    exact hd ▸ (hs₂.pow q).mul (powSumPoly_homog (p - q) s₁ s₂ hs₁ hs₂)

private lemma linear_pow_top2 (m : ℕ) (a : ℂ) :
    ((Polynomial.X - Polynomial.C a) ^ m).coeff m = 1 ∧
    (1 ≤ m → ((Polynomial.X - Polynomial.C a) ^ m).coeff (m - 1) = -(m : ℂ) * a) ∧
    (2 ≤ m → 2 * ((Polynomial.X - Polynomial.C a) ^ m).coeff (m - 2) =
      ((m : ℂ) * a) ^ 2 - (m : ℂ) * a ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hgt : ∀ j > m, ((Polynomial.X - Polynomial.C a) ^ m).coeff j = 0 := fun j hj =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have : ((Polynomial.X - Polynomial.C a) ^ m).natDegree ≤ m := by
          calc ((Polynomial.X - Polynomial.C a) ^ m).natDegree
              ≤ m * (Polynomial.X - Polynomial.C a).natDegree := Polynomial.natDegree_pow_le
              _ = m := by rw [Polynomial.natDegree_X_sub_C, mul_one]
        omega)
    have hmul : ∀ k : ℕ, ((Polynomial.X - Polynomial.C a) ^ (m + 1)).coeff (k + 1) =
        ((Polynomial.X - Polynomial.C a) ^ m).coeff k -
          a * ((Polynomial.X - Polynomial.C a) ^ m).coeff (k + 1) := by
      intro k
      rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, mul_comm]
    refine ⟨?_, fun _ => ?_, fun hm2 => ?_⟩
    · rw [hmul m, h0, hgt (m + 1) (by omega), mul_zero, sub_zero]
    · simp only [Nat.add_sub_cancel]
      cases m with
      | zero => simp [pow_one]
      | succ m' =>
        have h1' := h1 (by omega); simp only [Nat.add_sub_cancel] at h1'
        rw [hmul m', h1', h0]; simp only [Nat.cast_add, Nat.cast_one]; ring
    · cases m with
      | zero => omega
      | succ m' =>
        have hsub : m' + 1 + 1 - 2 = m' := by omega
        rw [hsub]
        cases m' with
        | zero =>
          simp [pow_succ, pow_zero, sub_mul, mul_sub]; ring
        | succ m'' =>
          rw [hmul m'']
          have hm1 : ((Polynomial.X - Polynomial.C a) ^ (m'' + 1 + 1)).coeff (m'' + 1) =
              -((m'' + 1 + 1 : ℕ) : ℂ) * a := by simpa using h1 (by omega)
          have hm2' : 2 * ((Polynomial.X - Polynomial.C a) ^ (m'' + 1 + 1)).coeff m'' =
              (((m'' + 1 + 1 : ℕ) : ℂ) * a) ^ 2 - ((m'' + 1 + 1 : ℕ) : ℂ) * a ^ 2 := by
            simpa using h2 (by omega)
          have _ := hm2
          simp only [Nat.cast_succ] at hm1 hm2' ⊢
          linear_combination hm2' - 2 * a * hm1

private lemma twoEig_top2 {n r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂) (hsum : r₁ + r₂ ≤ n)
    (a b : ℂ) :
    let q := Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
      (Polynomial.X - Polynomial.C b) ^ r₂;
    -q.coeff (n - 1) = (r₁ : ℂ) * a + (r₂ : ℂ) * b ∧
    (-q.coeff (n - 1)) ^ 2 - 2 * q.coeff (n - 2) =
      (r₁ : ℂ) * a ^ 2 + (r₂ : ℂ) * b ^ 2 := by
  intro q
  let P := (Polynomial.X - Polynomial.C a) ^ r₁
  let Q := (Polynomial.X - Polynomial.C b) ^ r₂
  have hP := linear_pow_top2 r₁ a
  have hQ := linear_pow_top2 r₂ b
  have hPgt : ∀ j > r₁, P.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have : P.natDegree ≤ r₁ := le_trans Polynomial.natDegree_pow_le (by simp)
      omega)
  have hQgt : ∀ j > r₂, Q.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have : Q.natDegree ≤ r₂ := le_trans Polynomial.natDegree_pow_le (by simp)
      omega)
  have hqeq : q = Polynomial.X ^ (n - r₁ - r₂) * (P * Q) := by dsimp [q, P, Q]; ring
  have hc1 : q.coeff (n - 1) = (P * Q).coeff (r₁ + r₂ - 1) := by
    rw [hqeq, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
    congr 1; omega
  have hc2 : q.coeff (n - 2) = (P * Q).coeff (r₁ + r₂ - 2) := by
    rw [hqeq, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
    congr 1; omega
  have hPQ1 : (P * Q).coeff (r₁ + r₂ - 1) = -((r₁ : ℂ) * a + (r₂ : ℂ) * b) := by
    rw [Polynomial.coeff_mul]
    let p₁ : ℕ × ℕ := (r₁ - 1, r₂)
    let p₂ : ℕ × ℕ := (r₁, r₂ - 1)
    have hne : p₁ ≠ p₂ := fun he => by have := congr_arg Prod.fst he; dsimp [p₁, p₂] at this; omega
    have hsub : ({p₁, p₂} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (r₁ + r₂ - 1) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · simp [Finset.mem_antidiagonal, p₁]; omega
      · rw [Finset.mem_singleton.mp hp']; simp [Finset.mem_antidiagonal, p₂]; omega
    rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
    · dsimp [p₁, p₂]; rw [hP.2.1 h1, hQ.1, hP.1, hQ.2.1 h2]; ring
    · intro p hp hpn
      have hps : p.1 + p.2 = r₁ + r₂ - 1 := Finset.mem_antidiagonal.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpn
      by_cases hp1 : p.1 > r₁
      · rw [hPgt p.1 hp1, zero_mul]
      · have hp2 : p.2 > r₂ := by
          by_contra hle
          rcases p with ⟨x, y⟩; dsimp at hps hp1 hle
          by_cases he : x = r₁
          · exact hpn.2 (Prod.ext he (by dsimp [p₂]; omega))
          · exact hpn.1 (Prod.ext (by dsimp [p₁]; omega) (by dsimp [p₁]; omega))
        rw [hQgt p.2 hp2, mul_zero]
  have h2P : 2 * (if 2 ≤ r₁ then P.coeff (r₁ - 2) else 0) =
      ((r₁ : ℂ) * a) ^ 2 - (r₁ : ℂ) * a ^ 2 := by
    by_cases hr : 2 ≤ r₁
    · rw [if_pos hr]; exact hP.2.2 hr
    · have hr1 : r₁ = 1 := by omega
      subst hr1; simp
  have h2Q : 2 * (if 2 ≤ r₂ then Q.coeff (r₂ - 2) else 0) =
      ((r₂ : ℂ) * b) ^ 2 - (r₂ : ℂ) * b ^ 2 := by
    by_cases hr : 2 ≤ r₂
    · rw [if_pos hr]; exact hQ.2.2 hr
    · have hr1 : r₂ = 1 := by omega
      subst hr1; simp
  have hPQ2 : (P * Q).coeff (r₁ + r₂ - 2) =
      (if 2 ≤ r₁ then P.coeff (r₁ - 2) else 0) +
      P.coeff (r₁ - 1) * Q.coeff (r₂ - 1) +
      (if 2 ≤ r₂ then Q.coeff (r₂ - 2) else 0) := by
    rw [Polynomial.coeff_mul]
    let p_mid : ℕ × ℕ := (r₁ - 1, r₂ - 1)
    by_cases hr1' : 2 ≤ r₁ <;> by_cases hr2' : 2 ≤ r₂
    · let p_l : ℕ × ℕ := (r₁ - 2, r₂)
      let p_r : ℕ × ℕ := (r₁, r₂ - 2)
      have hsub : ({p_l, p_mid, p_r} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (r₁ + r₂ - 2) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> (simp [Finset.mem_antidiagonal, p_l, p_mid, p_r]; omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [p_l, p_mid, p_r]; omega),
          Finset.sum_pair (by
            intro he; have := congr_arg Prod.fst he; dsimp [p_mid, p_r] at this; omega)]
        have hPt : P.coeff r₁ = 1 := hP.1
        have hQt : Q.coeff r₂ = 1 := hQ.1
        simp [hr1', hr2', p_l, p_mid, p_r, hPt, hQt, add_assoc]
      · intro p hp hpn
        have hps := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpn
        by_cases hgt1 : p.1 > r₁
        · rw [hPgt p.1 hgt1, zero_mul]
        · have hgt2 : p.2 > r₂ := by
            by_contra hle
            have : p = p_l ∨ p = p_mid ∨ p = p_r := by
              rcases p with ⟨x, y⟩
              simp only [p_l, p_mid, p_r, Prod.mk.injEq]; dsimp at hps hgt1 hle; omega
            rcases this with h | h | h
            · exact hpn.1 h
            · exact hpn.2.1 h
            · exact hpn.2.2 h
          rw [hQgt p.2 hgt2, mul_zero]
    · have hr21 : r₂ = 1 := by omega
      let p_l : ℕ × ℕ := (r₁ - 2, r₂)
      have hsub : ({p_l, p_mid} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (r₁ + r₂ - 2) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> (simp [Finset.mem_antidiagonal, p_l, p_mid]; omega)
      rw [← Finset.sum_subset hsub, Finset.sum_pair (by
        intro he; have := congr_arg Prod.fst he; dsimp [p_l, p_mid] at this; omega)]
      · have hQt : Q.coeff r₂ = 1 := hQ.1
        simp [hr1', hr2', p_l, p_mid, hQt]
      · intro p hp hpn
        have hps := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpn
        by_cases hgt1 : p.1 > r₁
        · rw [hPgt p.1 hgt1, zero_mul]
        · have hgt2 : p.2 > r₂ := by
            by_contra hle
            rcases p with ⟨x, y⟩; dsimp at hps hgt1 hle
            have : (x = r₁ - 2 ∧ y = r₂) ∨ (x = r₁ - 1 ∧ y = r₂ - 1) := by omega
            rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact hpn.1 (Prod.ext hx hy)
            · exact hpn.2 (Prod.ext hx hy)
          rw [hQgt p.2 hgt2, mul_zero]
    · have hr11 : r₁ = 1 := by omega
      let p_r : ℕ × ℕ := (r₁, r₂ - 2)
      have hsub : ({p_mid, p_r} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (r₁ + r₂ - 2) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> (simp [Finset.mem_antidiagonal, p_mid, p_r]; omega)
      rw [← Finset.sum_subset hsub, Finset.sum_pair (by
        intro he; have := congr_arg Prod.fst he; dsimp [p_mid, p_r] at this; omega)]
      · have hPt : P.coeff r₁ = 1 := hP.1
        simp [hr1', hr2', p_mid, p_r, hPt]
      · intro p hp hpn
        have hps := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpn
        by_cases hgt1 : p.1 > r₁
        · rw [hPgt p.1 hgt1, zero_mul]
        · have hgt2 : p.2 > r₂ := by
            by_contra hle
            rcases p with ⟨x, y⟩; dsimp at hps hgt1 hle
            have : (x = r₁ - 1 ∧ y = r₂ - 1) ∨ (x = r₁ ∧ y = r₂ - 2) := by omega
            rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact hpn.1 (Prod.ext hx hy)
            · exact hpn.2 (Prod.ext hx hy)
          rw [hQgt p.2 hgt2, mul_zero]
    · have hr11 : r₁ = 1 := by omega
      have hr21 : r₂ = 1 := by omega
      subst hr11; subst hr21
      simp [hr1']
  refine ⟨by rw [hc1, hPQ1, neg_neg], ?_⟩
  rw [hc1, hPQ1, neg_neg, hc2, hPQ2, hP.2.1 h1, hQ.2.1 h2]
  linear_combination -h2P - h2Q

private lemma isClosed_twoEig (n r₁ r₂ : ℕ) (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂) (hsum : r₁ + r₂ ≤ n) :
    IsClosed {W : Grassmannian n 2 | twoEigProp n r₁ r₂ W} := by
  let σ := Fin 1 × Fin n × Fin n
  let R := MvPolynomial σ ℂ
  have hr1ne : (r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr2ne : (r₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr12ne : ((r₁ : ℂ) + (r₂ : ℂ)) ≠ 0 := by exact_mod_cast (show r₁ + r₂ ≠ 0 by omega)
  let cp := univCharpoly n
  have hcpH := (univCharpoly_coeff_homog n).1
  let p₁ : R := -cp.coeff (n - 1)
  let p₂ : R := p₁ * p₁ - MvPolynomial.C 2 * cp.coeff (n - 2)
  have hp₁H : MvPolynomial.IsHomogeneous p₁ 1 := by
    have hd : n - (n - 1) = 1 := by omega
    exact hd ▸ (hcpH (n - 1) (by omega)).neg
  have hp₂H : MvPolynomial.IsHomogeneous p₂ 2 := by
    have hd : n - (n - 2) = 2 := by omega
    have h1' : (p₁ * p₁).IsHomogeneous 2 := hp₁H.mul hp₁H
    have h2' : (MvPolynomial.C 2 * cp.coeff (n - 2)).IsHomogeneous 2 := by
      have hcp2 := hcpH (n - 2) (by omega)
      rw [hd] at hcp2
      simpa using (MvPolynomial.isHomogeneous_C σ (2 : ℂ)).mul hcp2
    exact h1'.sub h2'
  let s₁ : R := MvPolynomial.C (2 * ((r₁ : ℂ) + (r₂ : ℂ))⁻¹) * p₁
  let s₂ : R := MvPolynomial.C (((r₁ : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)))⁻¹) *
    (p₁ * p₁ - MvPolynomial.C (r₂ : ℂ) * p₂)
  have hs₁H : MvPolynomial.IsHomogeneous s₁ 1 := by
    simpa using (MvPolynomial.isHomogeneous_C σ _).mul hp₁H
  have hs₂H : MvPolynomial.IsHomogeneous s₂ 2 := by
    have hr2p : MvPolynomial.IsHomogeneous (MvPolynomial.C (r₂ : ℂ) * p₂) 2 := by
      have hm := (MvPolynomial.isHomogeneous_C σ (r₂ : ℂ)).mul hp₂H
      rwa [zero_add] at hm
    have hsub : MvPolynomial.IsHomogeneous (p₁ * p₁ - MvPolynomial.C (r₂ : ℂ) * p₂) 2 :=
      MvPolynomial.IsHomogeneous.sub (hp₁H.mul hp₁H) hr2p
    have hm := (MvPolynomial.isHomogeneous_C σ (((r₁ : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)))⁻¹)).mul hsub
    rwa [zero_add] at hm
  let facA : Polynomial (Polynomial R) :=
    Polynomial.X - Polynomial.C Polynomial.X
  let facB : Polynomial (Polynomial R) :=
    Polynomial.X - Polynomial.C
      (Polynomial.C (MvPolynomial.C (r₂ : ℂ)⁻¹ * p₁) -
        Polynomial.C (MvPolynomial.C ((r₂ : ℂ)⁻¹ * (r₁ : ℂ))) * Polynomial.X)
  let rhsU : Polynomial (Polynomial R) :=
    Polynomial.X ^ (n - r₁ - r₂) * facA ^ r₁ * facB ^ r₂
  let uPoly (k : ℕ) : Polynomial R := Polynomial.C (cp.coeff k) - rhsU.coeff k
  let wHom (d : ℕ) (f : Polynomial R) : Prop :=
    (∀ p ≤ d, (f.coeff p).IsHomogeneous (d - p)) ∧ (∀ p > d, f.coeff p = 0)
  have hwMul : ∀ {d₁ d₂ : ℕ} {f g : Polynomial R}, wHom d₁ f → wHom d₂ g →
      wHom (d₁ + d₂) (f * g) := by
    intro d₁ d₂ f g hf hg
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [Polynomial.coeff_mul]
      refine isHomog_sum fun ab hab => ?_
      have hs := Finset.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ≤ d₁
      · by_cases hb : ab.2 ≤ d₂
        · have hd : (d₁ - ab.1) + (d₂ - ab.2) = d₁ + d₂ - p := by omega
          exact hd ▸ (hf.1 ab.1 ha).mul (hg.1 ab.2 hb)
        · rw [hg.2 ab.2 (by omega), mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [hf.2 ab.1 (by omega), zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hs := Finset.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ≤ d₁
      · rw [hg.2 ab.2 (by omega), mul_zero]
      · rw [hf.2 ab.1 (by omega), zero_mul]
  have hwAdd : ∀ {d : ℕ} {f g : Polynomial R}, wHom d f → wHom d g → wHom d (f + g) :=
    fun hf hg => ⟨fun p hp => by rw [Polynomial.coeff_add]; exact (hf.1 p hp).add (hg.1 p hp),
      fun p hp => by rw [Polynomial.coeff_add, hf.2 p hp, hg.2 p hp, add_zero]⟩
  have hwNeg : ∀ {d : ℕ} {f : Polynomial R}, wHom d f → wHom d (-f) :=
    fun hf => ⟨fun p hp => by rw [Polynomial.coeff_neg]; exact (hf.1 p hp).neg,
      fun p hp => by rw [Polynomial.coeff_neg, hf.2 p hp, neg_zero]⟩
  have hwZero : ∀ d : ℕ, wHom d 0 :=
    fun d => ⟨fun p _ => by simpa using MvPolynomial.isHomogeneous_zero σ ℂ (d - p),
      fun _ _ => by simp⟩
  have hwOne : wHom 0 1 :=
    ⟨fun p hp => by
      have hp0 : p = 0 := by omega
      subst hp0; simpa using MvPolynomial.isHomogeneous_one σ ℂ,
      fun p hp => by simp [Polynomial.coeff_one, show p ≠ 0 by omega]⟩
  let ppHom (m : ℕ) (F : Polynomial (Polynomial R)) : Prop :=
    (∀ k ≤ m, wHom (m - k) (F.coeff k)) ∧ (∀ k > m, F.coeff k = 0)
  have hppMul : ∀ {m₁ m₂ : ℕ} {F G : Polynomial (Polynomial R)},
      ppHom m₁ F → ppHom m₂ G → ppHom (m₁ + m₂) (F * G) := by
    intro m₁ m₂ F G hF hG
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [Polynomial.coeff_mul]
      have hsumW : ∀ (S : Finset (ℕ × ℕ)),
          (∀ ab ∈ S, wHom (m₁ + m₂ - k) (F.coeff ab.1 * G.coeff ab.2)) →
          wHom (m₁ + m₂ - k) (∑ ab ∈ S, F.coeff ab.1 * G.coeff ab.2) := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simpa using hwZero _
        | insert x S hx ih =>
          intro hS; rw [Finset.sum_insert hx]
          exact hwAdd (hS x (Finset.mem_insert_self x S))
            (ih fun y hy => hS y (Finset.mem_insert_of_mem hy))
      apply hsumW
      intro ab hab
      have hs := Finset.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ≤ m₁
      · by_cases hb : ab.2 ≤ m₂
        · have hd : (m₁ - ab.1) + (m₂ - ab.2) = m₁ + m₂ - k := by omega
          exact hd ▸ hwMul (hF.1 ab.1 ha) (hG.1 ab.2 hb)
        · rw [hG.2 ab.2 (by omega), mul_zero]; exact hwZero _
      · rw [hF.2 ab.1 (by omega), zero_mul]; exact hwZero _
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hs := Finset.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ≤ m₁
      · rw [hG.2 ab.2 (by omega), mul_zero]
      · rw [hF.2 ab.1 (by omega), zero_mul]
  have hppPow : ∀ {F : Polynomial (Polynomial R)}, ppHom 1 F → ∀ m : ℕ, ppHom m (F ^ m) := by
    intro F hF m
    induction m with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk => by simp [Polynomial.coeff_one, show k ≠ 0 by omega]⟩
      have hk0 : k = 0 := by omega
      subst hk0; simpa using hwOne
    | succ m ih => rw [pow_succ]; exact hppMul ih hF
  have hfacX : ppHom 1 Polynomial.X := by
    refine ⟨fun k hk => ?_, fun k hk => by simp [Polynomial.coeff_X, show ¬ 1 = k by omega]⟩
    interval_cases k
    · simpa using hwZero 1
    · simpa using hwOne
  have hfacA : ppHom 1 facA := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · interval_cases k
      · simp only [facA, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Nat.sub_zero]
        apply hwNeg
        refine ⟨fun p hp => ?_, fun p hp => by simp [Polynomial.coeff_X, show ¬ 1 = p by omega]⟩
        interval_cases p
        · simpa using MvPolynomial.isHomogeneous_zero σ ℂ 1
        · simpa using MvPolynomial.isHomogeneous_one σ ℂ
      · simpa [facA] using hwOne
    · simp [facA, Polynomial.coeff_X, show ¬ 1 = k by omega, Polynomial.coeff_C,
        show k ≠ 0 by omega]
  have hfacB : ppHom 1 facB := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · interval_cases k
      · simp only [facB, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Nat.sub_zero]
        apply hwNeg
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · interval_cases p
          · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_zero, mul_zero, sub_zero, Nat.sub_zero]
            simpa using (MvPolynomial.isHomogeneous_C σ (r₂ : ℂ)⁻¹).mul hp₁H
          · simp only [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg one_ne_zero,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, zero_sub, Nat.sub_self]
            exact (MvPolynomial.isHomogeneous_C σ _).neg
        · have hp0 : p ≠ 0 := by omega
          have hp1 : ¬ 1 = p := by omega
          simp [mul_assoc, Polynomial.coeff_C, Polynomial.coeff_X, hp0, hp1]
      · simpa [facB] using hwOne
    · simp [facB, Polynomial.coeff_X, show ¬ 1 = k by omega, Polynomial.coeff_C,
        show k ≠ 0 by omega]
  have hrhsU : ppHom n rhsU := by
    have hd : (n - r₁ - r₂) + r₁ + r₂ = n := by omega
    exact hd ▸ hppMul (hppMul (hppPow hfacX (n - r₁ - r₂)) (hppPow hfacA r₁)) (hppPow hfacB r₂)
  have huH : ∀ k ≤ n, wHom (n - k) (uPoly k) := by
    intro k hk
    have hC : wHom (n - k) (Polynomial.C (cp.coeff k)) :=
      ⟨fun p hp => by
        by_cases hp0 : p = 0
        · subst hp0; simpa using hcpH k hk
        · simp [Polynomial.coeff_C, hp0]; exact MvPolynomial.isHomogeneous_zero σ ℂ _,
        fun p hp => by simp [Polynomial.coeff_C, show p ≠ 0 by omega]⟩
    simpa [uPoly, sub_eq_add_neg] using hwAdd hC (hwNeg (hrhsU.1 k hk))
  let symPair (k j : Fin (n + 1)) : R :=
    ∑ p ∈ Finset.range (n - k.1 + 1), ∑ q ∈ Finset.range (n - j.1 + 1),
      (uPoly k.1).coeff p * (uPoly j.1).coeff q * symMonoPoly p q s₁ s₂
  have hsymH : ∀ k j : Fin (n + 1),
    MvPolynomial.IsHomogeneous (symPair k j) ((n - k.1) + (n - j.1)) := by
    intro k j
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    refine isHomog_sum fun p hp =>
      isHomog_sum fun q hq => ?_
    have hple : p ≤ n - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hqle : q ≤ n - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hd : (n - k.1 - p) + (n - j.1 - q) + (p + q) = (n - k.1) + (n - j.1) := by omega
    exact hd ▸ (((huH k.1 hk).1 p hple).mul ((huH j.1 hj).1 q hqle)).mul
      (symMonoPoly_homog p q s₁ s₂ hs₁H hs₂H)
  have hcl := isClosed_forall_homog (n := n) (k := 1)
    {G | ∃ k j : Fin (n + 1), G = symPair k j}
    (by rintro _ ⟨k, j, rfl⟩; exact ⟨_, hsymH k j⟩)
  convert hcl using 1
  ext W
  have hevSym : ∀ (A : Mat n) (a₁ a₂ : ℂ),
      let φ : R →+* ℂ := MvPolynomial.eval fun t => A t.2.1 t.2.2
      a₁ + a₂ = φ s₁ → a₁ * a₂ = φ s₂ →
      let bOf (a : ℂ) : ℂ := (r₂ : ℂ)⁻¹ * (φ p₁ - (r₁ : ℂ) * a)
      let uVal (k : ℕ) (a : ℂ) : ℂ := A.charpoly.coeff k -
        (Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
          (Polynomial.X - Polynomial.C (bOf a)) ^ r₂).coeff k
      ∀ k j : Fin (n + 1),
        φ (symPair k j) = uVal k.1 a₁ * uVal j.1 a₂ + uVal k.1 a₂ * uVal j.1 a₁ := by
    intro A a₁ a₂ φ hsumA hprodA bOf uVal k j
    have hevU : ∀ (m : ℕ), m ≤ n → ∀ a : ℂ,
        ∑ p ∈ Finset.range (n - m + 1), φ ((uPoly m).coeff p) * a ^ p = uVal m a := by
      intro m hm a
      let ψ : Polynomial R →+* ℂ := (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom φ)
      have hψu : ψ (uPoly m) = ∑ p ∈ Finset.range (n - m + 1), φ ((uPoly m).coeff p) * a ^ p := by
        change ((uPoly m).map φ).eval a = _
        rw [Polynomial.eval_eq_sum_range' (n := n - m + 1)]
        · exact Finset.sum_congr rfl fun p _ => by rw [Polynomial.coeff_map]
        · refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun p hp => ?_)
          rw [Polynomial.coeff_map, (huH m hm).2 p hp, map_zero]
      rw [← hψu]
      have hψc : ψ (Polynomial.C (cp.coeff m)) = A.charpoly.coeff m := by
        change ((Polynomial.C (cp.coeff m)).map φ).eval a = A.charpoly.coeff m
        rw [Polynomial.map_C, Polynomial.eval_C]
        exact eval_univCharpoly_coeff A m
      have hψr : ψ (rhsU.coeff m) =
          (Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
            (Polynomial.X - Polynomial.C (bOf a)) ^ r₂).coeff m := by
        rw [← Polynomial.coeff_map]
        congr 1
        dsimp [rhsU, facA, facB]
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
        have hψX : ψ Polynomial.X = a := by
          change ((Polynomial.X : Polynomial R).map φ).eval a = a
          rw [Polynomial.map_X, Polynomial.eval_X]
        rw [hψX]
        congr 4
        let linB : Polynomial R :=
          Polynomial.C (MvPolynomial.C (r₂ : ℂ)⁻¹ * p₁) -
            Polynomial.C (MvPolynomial.C ((r₂ : ℂ)⁻¹ * (r₁ : ℂ))) * Polynomial.X
        change (linB.map φ).eval a = bOf a
        dsimp only [linB, bOf, φ]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_mul]
        rw [MvPolynomial.eval_C, MvPolynomial.eval_C]; ring
      dsimp [uPoly, uVal]
      rw [map_sub, hψc, hψr]
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    have hsym_ev : ∀ p q : ℕ, φ (symMonoPoly p q s₁ s₂) = a₁ ^ p * a₂ ^ q + a₁ ^ q * a₂ ^ p := by
      intro p q
      have hmap : φ (symMonoPoly p q s₁ s₂) = symMonoPoly p q (φ s₁) (φ s₂) := by
        have hps : ∀ m : ℕ, φ (powSumPoly m s₁ s₂) = powSumPoly m (φ s₁) (φ s₂) := by
          intro m; induction m using Nat.strong_induction_on with
          | h m ih =>
            match m with
            | 0 => simp [powSumPoly, map_ofNat]
            | 1 => simp [powSumPoly]
            | m + 2 => simp [powSumPoly, ih (m + 1) (by omega), ih m (by omega)]
        unfold symMonoPoly
        split_ifs <;> simp [hps]
      rw [hmap, ← hsumA, ← hprodA, symMonoPoly_spec]
    dsimp only [symPair]
    simp only [map_sum, map_mul, hsym_ev, mul_add]
    simp_rw [Finset.sum_add_distrib]
    rw [← hevU k.1 hk a₁, ← hevU j.1 hj a₂, ← hevU k.1 hk a₂, ← hevU j.1 hj a₁]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
  constructor
  · rintro hW _ ⟨k, j, rfl⟩ u hu
    let A := u 0
    have hu_fn : (fun t : Fin 1 × Fin n × Fin n => u t.1 t.2.1 t.2.2) =
        (fun t : Fin 1 × Fin n × Fin n => A t.2.1 t.2.2) := by
      funext t; rw [Fin.eq_zero t.1]
    rw [hu_fn]
    let φ : R →+* ℂ := MvPolynomial.eval fun t => A t.2.1 t.2.2
    rcases exists_quad_roots (-φ s₂) (φ s₁) with ⟨a₁, a₂, hsA, hpA⟩
    rw [neg_neg] at hpA
    have hsp := hevSym A a₁ a₂ hsA hpA k j
    rcases hW A (hu 0) with ⟨a, b, hcpA⟩
    rcases twoEig_top2 h1 h2 hsum a b with ⟨ht1, ht2⟩
    have hp1v : φ p₁ = (r₁ : ℂ) * a + (r₂ : ℂ) * b := by
      dsimp [p₁, cp]; rw [map_neg, eval_univCharpoly_coeff, hcpA]; exact ht1
    have hp2v : φ p₂ = (r₁ : ℂ) * a ^ 2 + (r₂ : ℂ) * b ^ 2 := by
      change φ (p₁ * p₁ - MvPolynomial.C 2 * cp.coeff (n - 2)) = _
      rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, ← sq]
      have hc1 : φ p₁ = -A.charpoly.coeff (n - 1) := by
        change φ (-cp.coeff (n - 1)) = _; rw [map_neg, eval_univCharpoly_coeff]
      have hc2 : φ (cp.coeff (n - 2)) = A.charpoly.coeff (n - 2) :=
        eval_univCharpoly_coeff A (n - 2)
      rw [hc1, hc2, hcpA]; exact ht2
    have hquad : (a - a₁) * (a - a₂) = 0 := by
      have h1' : (a - a₁) * (a - a₂) = a ^ 2 - φ s₁ * a + φ s₂ := by
        rw [← hsA, ← hpA]; ring
      rw [h1']
      have hs1v : φ s₁ = 2 * ((r₁ : ℂ) + (r₂ : ℂ))⁻¹ * ((r₁ : ℂ) * a + (r₂ : ℂ) * b) := by
        change φ (MvPolynomial.C _ * p₁) = _; rw [map_mul, MvPolynomial.eval_C, hp1v]
      have hs2v : φ s₂ = ((r₁ : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)))⁻¹ *
          (((r₁ : ℂ) * a + (r₂ : ℂ) * b) ^ 2 -
            (r₂ : ℂ) * ((r₁ : ℂ) * a ^ 2 + (r₂ : ℂ) * b ^ 2)) := by
        change φ (MvPolynomial.C _ * (p₁ * p₁ - MvPolynomial.C (r₂ : ℂ) * p₂)) = _
        rw [map_mul, MvPolynomial.eval_C, map_sub, map_mul, map_mul, MvPolynomial.eval_C,
          hp1v, hp2v, ← sq]
      rw [hs1v, hs2v]; field_simp [hr1ne, hr12ne]; ring
    have hb_eq : (r₂ : ℂ)⁻¹ * (φ p₁ - (r₁ : ℂ) * a) = b := by
      rw [hp1v]; field_simp [hr2ne]; ring
    rcases mul_eq_zero.mp hquad with ha1 | ha2
    · have ha : a₁ = a := (sub_eq_zero.mp ha1).symm
      change φ (symPair k j) = 0
      rw [hsp]; subst ha
      have hu1 : ∀ m : ℕ, A.charpoly.coeff m -
          (Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a₁) ^ r₁ *
            (Polynomial.X - Polynomial.C ((r₂ : ℂ)⁻¹ * (φ p₁ - (r₁ : ℂ) * a₁))) ^ r₂).coeff m =
          0 := fun m => by rw [hb_eq, ← hcpA, sub_self]
      dsimp only; rw [hu1, hu1]; ring
    · have ha : a₂ = a := (sub_eq_zero.mp ha2).symm
      change φ (symPair k j) = 0
      rw [hsp]; subst ha
      have hu2 : ∀ m : ℕ, A.charpoly.coeff m -
          (Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a₂) ^ r₁ *
            (Polynomial.X - Polynomial.C ((r₂ : ℂ)⁻¹ * (φ p₁ - (r₁ : ℂ) * a₂))) ^ r₂).coeff m =
          0 := fun m => by rw [hb_eq, ← hcpA, sub_self]
      dsimp only; rw [hu2, hu2]; ring
  · intro hW A hA
    let φ : R →+* ℂ := MvPolynomial.eval fun t => A t.2.1 t.2.2
    rcases exists_quad_roots (-φ s₂) (φ s₁) with ⟨a₁, a₂, hsA, hpA⟩
    rw [neg_neg] at hpA
    let bOf (a : ℂ) : ℂ := (r₂ : ℂ)⁻¹ * (φ p₁ - (r₁ : ℂ) * a)
    let uVal (k : ℕ) (a : ℂ) : ℂ := A.charpoly.coeff k -
      (Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
        (Polynomial.X - Polynomial.C (bOf a)) ^ r₂).coeff k
    have hall : ∀ k j : Fin (n + 1),
        uVal k.1 a₁ * uVal j.1 a₂ + uVal k.1 a₂ * uVal j.1 a₁ = 0 := fun k j => by
      rw [← hevSym A a₁ a₂ hsA hpA k j]
      exact hW (symPair k j) ⟨k, j, rfl⟩ (fun _ => A) (fun _ => hA)
    have hor : (∀ k : Fin (n + 1), uVal k.1 a₁ = 0) ∨ (∀ k : Fin (n + 1), uVal k.1 a₂ = 0) := by
      by_cases h1all : ∀ k : Fin (n + 1), uVal k.1 a₁ = 0
      · exact Or.inl h1all
      · right
        simp only [not_forall] at h1all
        rcases h1all with ⟨k₀, hk₀⟩
        have hk02 : uVal k₀.1 a₂ = 0 := by
          have hkk := hall k₀ k₀
          have h2m : (2 : ℂ) * (uVal k₀.1 a₁ * uVal k₀.1 a₂) = 0 := by linear_combination hkk
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h2m).resolve_left two_ne_zero)).resolve_left hk₀
        intro j
        have hkj := hall k₀ j
        rw [hk02, zero_mul, add_zero] at hkj
        exact (mul_eq_zero.mp hkj).resolve_left hk₀
    have mkEq : ∀ a : ℂ, (∀ k : Fin (n + 1), uVal k.1 a = 0) →
        A.charpoly = Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
          (Polynomial.X - Polynomial.C (bOf a)) ^ r₂ := by
      intro a ha
      ext m
      by_cases hm : m ≤ n
      · exact sub_eq_zero.mp (ha ⟨m, Nat.lt_succ_of_le hm⟩)
      · have h1m : A.charpoly.coeff m = 0 := by
          rw [← eval_univCharpoly_coeff, (univCharpoly_coeff_homog n).2 m (by omega), map_zero]
        have h2m : (Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
            (Polynomial.X - Polynomial.C (bOf a)) ^ r₂).coeff m = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hd1 : (Polynomial.X ^ (n - r₁ - r₂) : Polynomial ℂ).natDegree ≤ n - r₁ - r₂ := by
            simp
          have hd2 : ((Polynomial.X - Polynomial.C a) ^ r₁).natDegree ≤ r₁ :=
            le_trans Polynomial.natDegree_pow_le (by simp)
          have hd3 : ((Polynomial.X - Polynomial.C (bOf a)) ^ r₂).natDegree ≤ r₂ :=
            le_trans Polynomial.natDegree_pow_le (by simp)
          have hd := le_trans Polynomial.natDegree_mul_le
            (add_le_add (le_trans Polynomial.natDegree_mul_le (add_le_add hd1 hd2)) hd3)
          omega
        rw [h1m, h2m]
    rcases hor with h1' | h2'
    · exact ⟨a₁, bOf a₁, mkEq a₁ h1'⟩
    · exact ⟨a₂, bOf a₂, mkEq a₂ h2'⟩

private lemma orthIdemp_twoEig {n r₁ r₂ : ℕ} (hsum : r₁ + r₂ ≤ n) :
    ∀ y ∈ orthIdempLocus n r₁ r₂, twoEigProp n r₁ r₂ y.1 := by
  rintro y ⟨e₁, e₂, he₁, he₂, h12, h21, hr₁, hr₂, hyW⟩ A hA
  rw [hyW, Submodule.mem_span_pair] at hA
  rcases hA with ⟨a, b, rfl⟩
  rcases orth_idemp_conj e₁ e₂ he₁ he₂ h12 h21 hr₁ hr₂ with ⟨_, g, hg, rfl, rfl⟩
  refine ⟨a, b, ?_⟩
  have heq : a • (g * diagBlock n 0 r₁ * g⁻¹) + b • (g * diagBlock n r₁ (r₁ + r₂) * g⁻¹) =
      g * (a • diagBlock n 0 r₁ + b • diagBlock n r₁ (r₁ + r₂)) * g⁻¹ := by
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, charpoly_conj g _ hg, charpoly_twoBlock hsum]

private lemma orthIdemp_sample {n r₁ r₂ : ℕ}
    (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) (hsum : r₁ + r₂ ≤ n) :
    ∃ y ∈ orthIdempLocus n r₁ r₂,
      y.1.1 = Submodule.span ℂ ({diagBlock n 0 r₁, diagBlock n r₁ (r₁ + r₂)} : Set (Mat n)) := by
  have h21 : diagBlock n r₁ (r₁ + r₂) * diagBlock n 0 r₁ = 0 := by
    rw [diagBlock_mul]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagBlock, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      rw [if_neg (by omega)]
    · simp [diagBlock, Matrix.diagonal_apply_ne _ hij]
  exact mk_orthIdemp_mem (diagBlock n 0 r₁) (diagBlock n r₁ (r₁ + r₂))
    (diagBlock_idemp _ _ _) (diagBlock_idemp _ _ _) (diagBlock_orth le_rfl) h21
    (by rw [diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero])
    (by rw [diagBlock_rank (by omega) hsum, Nat.add_sub_cancel_left])
    h1 (by omega)

private lemma leftUnit_sample {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    let e := diagBlock n 0 r
    let z := Matrix.single (⟨0, by omega⟩ : Fin n) ⟨r, hr⟩ (1 : ℂ)
    ∃ y ∈ leftUnitLocus n r, y.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) ∧
      e * z = z ∧ z * e = 0 ∧ z ≠ 0 := by
  intro e z
  have hez : e * z = z := by
    ext i j
    simp only [e, z, diagBlock, Matrix.diagonal_mul, Matrix.single_apply, Nat.zero_le, true_and]
    by_cases hij : (⟨0, by omega⟩ : Fin n) = i ∧ (⟨r, hr⟩ : Fin n) = j
    · rcases hij with ⟨rfl, rfl⟩; simp [show 0 < r by omega]
    · simp [hij]
  have hze : z * e = 0 := by
    ext i j
    simp only [e, z, diagBlock, Matrix.mul_diagonal, Matrix.single_apply, Nat.zero_le, true_and,
      Matrix.zero_apply]
    by_cases hij : (⟨0, by omega⟩ : Fin n) = i ∧ (⟨r, hr⟩ : Fin n) = j
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [hij]
  have hzne : z ≠ 0 := fun h0 =>
    (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [z] using congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨r, hr⟩)
  rcases mk_leftUnit_mem e z (diagBlock_idemp _ _ _) hez hze hzne
    (by rw [diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero]) h1 with ⟨y, hy, hyW⟩
  exact ⟨y, hy, hyW, hez, hze, hzne⟩

private lemma rightUnit_sample {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    let e := diagBlock n 0 r
    let z := Matrix.single (⟨r, hr⟩ : Fin n) ⟨0, by omega⟩ (1 : ℂ)
    ∃ y ∈ rightUnitLocus n r, y.1.1 = Submodule.span ℂ ({e, z} : Set (Mat n)) ∧
      z * e = z ∧ e * z = 0 ∧ z ≠ 0 := by
  intro e z
  have hze : z * e = z := by
    ext i j
    simp only [e, z, diagBlock, Matrix.mul_diagonal, Matrix.single_apply, Nat.zero_le, true_and]
    by_cases hij : (⟨r, hr⟩ : Fin n) = i ∧ (⟨0, by omega⟩ : Fin n) = j
    · rcases hij with ⟨rfl, rfl⟩; simp [show 0 < r by omega]
    · simp [hij]
  have hez : e * z = 0 := by
    ext i j
    simp only [e, z, diagBlock, Matrix.diagonal_mul, Matrix.single_apply, Nat.zero_le, true_and,
      Matrix.zero_apply]
    by_cases hij : (⟨r, hr⟩ : Fin n) = i ∧ (⟨0, by omega⟩ : Fin n) = j
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [hij]
  have hzne : z ≠ 0 := fun h0 =>
    (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [z] using congr_fun (congr_fun h0 ⟨r, hr⟩) ⟨0, by omega⟩)
  rcases mk_rightUnit_mem e z (diagBlock_idemp _ _ _) hze hez hzne
    (by rw [diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero]) h1 with ⟨y, hy, hyW⟩
  exact ⟨y, hy, hyW, hze, hez, hzne⟩

private lemma twoEig_eq_of_poly {n r₁ r₂ s₁ s₂ : ℕ}
    (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hrsum : r₁ + r₂ ≤ n)
    (hs1 : 1 ≤ s₁) (hs12 : s₁ ≤ s₂) (hssum : s₁ + s₂ ≤ n)
    (a b : ℂ)
    (heq : Polynomial.X ^ (n - s₁ - s₂) * (Polynomial.X - Polynomial.C 1) ^ s₁ *
        (Polynomial.X - Polynomial.C 2) ^ s₂ =
      Polynomial.X ^ (n - r₁ - r₂) * (Polynomial.X - Polynomial.C a) ^ r₁ *
        (Polynomial.X - Polynomial.C b) ^ r₂) :
    r₁ = s₁ ∧ r₂ = s₂ := by
  have _ := hr1; have _ := hrsum; have _ := hssum
  have multAt : ∀ (k p q : ℕ) (u v x : ℂ),
      (Polynomial.X ^ k * (Polynomial.X - Polynomial.C u) ^ p *
        (Polynomial.X - Polynomial.C v) ^ q).rootMultiplicity x =
        (if x = 0 then k else 0) + (if x = u then p else 0) + (if x = v then q else 0) := by
    intro k p q u v x
    have hX : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
    have hL : ∀ c : ℂ, (Polynomial.X - Polynomial.C c) ≠ 0 := Polynomial.X_sub_C_ne_zero
    have hmL : ∀ (c : ℂ) (m : ℕ),
        ((Polynomial.X - Polynomial.C c) ^ m).rootMultiplicity x = if x = c then m else 0 := by
      intro c m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m (hL c)) (hL c)),
          ih]
        by_cases hxc : x = c
        · subst hxc; simp [Polynomial.rootMultiplicity_X_sub_C]
        · have hnr : ¬ Polynomial.IsRoot (Polynomial.X - Polynomial.C c) x := by
            simp [Polynomial.IsRoot, sub_eq_zero, hxc]
          simp [hxc, Polynomial.rootMultiplicity_eq_zero hnr]
    rw [Polynomial.rootMultiplicity_mul
        (mul_ne_zero (mul_ne_zero (pow_ne_zero k hX) (pow_ne_zero p (hL u)))
          (pow_ne_zero q (hL v))),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hX) (pow_ne_zero p (hL u))),
      hmL u p, hmL v q]
    have hm0 : (Polynomial.X ^ k : Polynomial ℂ).rootMultiplicity x = if x = 0 then k else 0 := by
      simpa using hmL 0 k
    rw [hm0]
  have hm1 := congr_arg (fun f => f.rootMultiplicity 1) heq
  have hm2 := congr_arg (fun f => f.rootMultiplicity 2) heq
  simp only [multAt, one_ne_zero, (show (1 : ℂ) ≠ 2 by norm_num),
    (show (2 : ℂ) ≠ 0 by norm_num), (show (2 : ℂ) ≠ 1 by norm_num), if_false, if_true,
    zero_add, add_zero] at hm1 hm2
  have ha1 : (1 : ℂ) = a ∨ (1 : ℂ) = b := by
    by_contra h; rw [not_or] at h; simp [h.1, h.2] at hm1; omega
  have ha2 : (2 : ℂ) = a ∨ (2 : ℂ) = b := by
    by_contra h; rw [not_or] at h; simp [h.1, h.2] at hm2; omega
  rcases ha1 with rfl | rfl <;> rcases ha2 with h2a | h2b
  · exact absurd h2a (by norm_num)
  · subst h2b
    simp [(show (1 : ℂ) ≠ 2 by norm_num), (show (2 : ℂ) ≠ 1 by norm_num)] at hm1 hm2
    exact ⟨hm1.symm, hm2.symm⟩
  · subst h2a
    simp [(show (1 : ℂ) ≠ 2 by norm_num), (show (2 : ℂ) ≠ 1 by norm_num)] at hm1 hm2
    omega
  · exact absurd h2b (by norm_num)

private lemma componentClosure_noninc (n : ℕ) (i j : ComponentIndex n)
    (hsub : componentClosure n i ⊆ componentClosure n j) : i = j := by
  cases j with
  | orthIdemp r₁ r₂ hr1 hr12 hrsum =>
    have hcomm : ∀ w ∈ componentClosure n i, ∀ A ∈ w.1.1, ∀ B ∈ w.1.1, A * B = B * A := by
      intro w hw
      refine closure_subset_closed_prop (isClosed_comm n) ?_ w (hsub hw)
      rintro y ⟨e₁, e₂, he₁, he₂, h12, h21, _, _, hyW⟩ A hA B hB
      rw [hyW, Submodule.mem_span_pair] at hA hB
      rcases hA with ⟨a₁, a₂, rfl⟩; rcases hB with ⟨b₁, b₂, rfl⟩
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        he₁, he₂, h12, h21, smul_zero, add_zero, zero_add]
      rw [mul_comm a₁ b₁, mul_comm a₂ b₂]
    cases i with
    | orthIdemp s₁ s₂ hs1 hs12 hssum =>
      rcases orthIdemp_sample hs1 hs12 hssum with ⟨y, hy, hyW⟩
      have htwo : twoEigProp n r₁ r₂ y.1 :=
        closure_subset_closed_prop (isClosed_twoEig n r₁ r₂ hr1 (le_trans hr1 hr12) hrsum)
          (orthIdemp_twoEig hrsum) y (hsub (subset_closure hy))
      let A : Mat n := (1 : ℂ) • diagBlock n 0 s₁ + (2 : ℂ) • diagBlock n s₁ (s₁ + s₂)
      have hAm : A ∈ y.1.1 := by
        rw [hyW]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rcases htwo A hAm with ⟨a, b, hab⟩
      rw [charpoly_twoBlock hssum] at hab
      rcases twoEig_eq_of_poly hr1 hr12 hrsum hs1 hs12 hssum a b hab with ⟨rfl, rfl⟩
      rfl
    | leftUnit s hs1 hsn =>
      rcases leftUnit_sample hs1 hsn with ⟨y, hy, hyW, hez, hze, hzne⟩
      have hc := hcomm y (subset_closure hy) _
        (hyW ▸ Submodule.subset_span (Set.mem_insert _ _)) _
        (hyW ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [hez, hze] at hc
      exact (hzne hc).elim
    | rightUnit s hs1 hsn =>
      rcases rightUnit_sample hs1 hsn with ⟨y, hy, hyW, hze, hez, hzne⟩
      have hc := hcomm y (subset_closure hy) _
        (hyW ▸ Submodule.subset_span (Set.mem_insert _ _)) _
        (hyW ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [hez, hze] at hc
      exact (hzne hc.symm).elim
  | leftUnit r hr1 hrn =>
    have hone : ∀ w ∈ componentClosure n i, oneEigProp n r w.1 := fun w hw =>
      closure_subset_closed_prop (isClosed_oneEig n r (by omega))
        (leftUnit_oneEig hr1 hrn) w (hsub hw)
    have hrann : ∀ w ∈ componentClosure n i,
        ∀ A ∈ w.1.1, ∀ B ∈ w.1.1, ∀ C ∈ w.1.1, (A * B - B * A) * C = 0 := by
      intro w hw
      refine closure_subset_closed_prop (isClosed_rightAnnComm n) ?_ w (hsub hw)
      rintro y ⟨e, z, he, hez, hze, _, _, hyW⟩ A hA B hB C hC
      have hzz : z * z = 0 := by
        have : z * (e * z) = 0 := by rw [← mul_assoc, hze, zero_mul]
        rwa [hez] at this
      rw [hyW, Submodule.mem_span_pair] at hA hB hC
      rcases hA with ⟨a₁, a₂, rfl⟩; rcases hB with ⟨b₁, b₂, rfl⟩; rcases hC with ⟨c₁, c₂, rfl⟩
      have hcm : (a₁ • e + a₂ • z) * (b₁ • e + b₂ • z) -
          (b₁ • e + b₂ • z) * (a₁ • e + a₂ • z) = (a₁ * b₂ - b₁ * a₂) • z := by
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he, hez, hze,
          hzz]
        ext u v; simp; ring
      rw [hcm]; simp [mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hze, hzz]
    cases i with
    | orthIdemp s₁ s₂ hs1 hs12 hssum =>
      rcases orthIdemp_sample hs1 hs12 hssum with ⟨y, hy, hyW⟩
      let A : Mat n := (1 : ℂ) • diagBlock n 0 s₁ + (2 : ℂ) • diagBlock n s₁ (s₁ + s₂)
      have hAm : A ∈ y.1.1 := by
        rw [hyW]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have h1e := hone y (subset_closure hy) A hAm
      rw [charpoly_twoBlock hssum] at h1e
      have hev1 := congr_arg (Polynomial.eval 1) h1e
      have hev2 := congr_arg (Polynomial.eval 2) h1e
      simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_self, zero_pow (show s₁ ≠ 0 by omega), zero_pow (show s₂ ≠ 0 by omega),
        mul_zero, zero_mul, one_pow, one_mul, mul_one] at hev1 hev2
      have h1' : (r : ℂ) - A.trace = 0 :=
        eq_zero_of_pow_eq_zero hev1.symm
      have h2' : (r : ℂ) * 2 - A.trace = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev2.symm).resolve_left
          (pow_ne_zero _ two_ne_zero))
      have hr0 : (r : ℂ) = 0 := by linear_combination h2' - h1'
      exact absurd (Nat.cast_eq_zero.mp hr0) (by omega)
    | leftUnit s hs1 hsn =>
      rcases leftUnit_sample hs1 hsn with ⟨y, hy, hyW, _, _, _⟩
      let e := diagBlock n 0 s
      have hem : e ∈ y.1.1 := hyW ▸ Submodule.subset_span (Set.mem_insert _ _)
      have h1e := hone y (subset_closure hy) e hem
      have hcp : e.charpoly = Polynomial.X ^ (n - s) * (Polynomial.X - Polynomial.C 1) ^ s := by
        have := charpoly_twoBlock (n := n) (r₁ := s) (r₂ := 0) (by omega) 1 0
        simpa [e] using this
      have htre : e.trace = (s : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, e, diagBlock, Matrix.diagonal_apply_eq,
          Nat.zero_le, true_and]
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < s
        rw [← Finset.sum_filter]
        have hc : S.card = s := by
          let fn : Fin s → S := fun k =>
            ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
          have hb : Function.Bijective fn :=
            ⟨fun x y he => Fin.ext (congr_arg (fun u : S => u.1.1) he),
              fun u => ⟨⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
          rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
        simpa [S] using congr_arg (Nat.cast (R := ℂ)) hc
      rw [hcp, htre] at h1e
      have hev1 := congr_arg (Polynomial.eval 1) h1e
      simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_self, zero_pow (show s ≠ 0 by omega), mul_zero, one_pow, one_mul, mul_one] at hev1
      have hrs : (r : ℂ) = (s : ℂ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev1.symm)
      have : s = r := Nat.cast_injective hrs.symm
      subst this; rfl
    | rightUnit s hs1 hsn =>
      rcases rightUnit_sample hs1 hsn with ⟨y, hy, hyW, hze, hez, hzne⟩
      let e : Mat n := diagBlock n 0 s
      let z : Mat n := Matrix.single (⟨s, hsn⟩ : Fin n) ⟨0, by omega⟩ (1 : ℂ)
      have hm1 : e ∈ y.1.1 := hyW ▸ Submodule.subset_span (Set.mem_insert e {z})
      have hm2 : z ∈ y.1.1 :=
        hyW ▸ Submodule.subset_span (Set.mem_insert_of_mem e (Set.mem_singleton z))
      have h0 := hrann y (subset_closure hy) z hm2 e hm1 e hm1
      rw [hze, hez, sub_zero, hze] at h0
      exact (hzne h0).elim
  | rightUnit r hr1 hrn =>
    have hone : ∀ w ∈ componentClosure n i, oneEigProp n r w.1 := fun w hw =>
      closure_subset_closed_prop (isClosed_oneEig n r (by omega))
        (rightUnit_oneEig hr1 hrn) w (hsub hw)
    have hlann : ∀ w ∈ componentClosure n i,
        ∀ A ∈ w.1.1, ∀ B ∈ w.1.1, ∀ C ∈ w.1.1, C * (A * B - B * A) = 0 := by
      intro w hw
      refine closure_subset_closed_prop (isClosed_leftAnnComm n) ?_ w (hsub hw)
      rintro y ⟨e, z, he, hze, hez, _, _, hyW⟩ A hA B hB C hC
      have hzz : z * z = 0 := by
        have : (z * e) * z = 0 := by rw [mul_assoc, hez, mul_zero]
        rwa [hze] at this
      rw [hyW, Submodule.mem_span_pair] at hA hB hC
      rcases hA with ⟨a₁, a₂, rfl⟩; rcases hB with ⟨b₁, b₂, rfl⟩; rcases hC with ⟨c₁, c₂, rfl⟩
      have hcm : (a₁ • e + a₂ • z) * (b₁ • e + b₂ • z) -
          (b₁ • e + b₂ • z) * (a₁ • e + a₂ • z) = (a₂ * b₁ - b₂ * a₁) • z := by
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he, hze, hez,
          hzz]
        ext u v; simp; ring
      rw [hcm]; simp [add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hez, hzz]
    cases i with
    | orthIdemp s₁ s₂ hs1 hs12 hssum =>
      rcases orthIdemp_sample hs1 hs12 hssum with ⟨y, hy, hyW⟩
      let A : Mat n := (1 : ℂ) • diagBlock n 0 s₁ + (2 : ℂ) • diagBlock n s₁ (s₁ + s₂)
      have hAm : A ∈ y.1.1 := by
        rw [hyW]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have h1e := hone y (subset_closure hy) A hAm
      rw [charpoly_twoBlock hssum] at h1e
      have hev1 := congr_arg (Polynomial.eval 1) h1e
      have hev2 := congr_arg (Polynomial.eval 2) h1e
      simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_self, zero_pow (show s₁ ≠ 0 by omega), zero_pow (show s₂ ≠ 0 by omega),
        mul_zero, zero_mul, one_pow, one_mul, mul_one] at hev1 hev2
      have h1' : (r : ℂ) - A.trace = 0 := eq_zero_of_pow_eq_zero hev1.symm
      have h2' : (r : ℂ) * 2 - A.trace = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev2.symm).resolve_left (pow_ne_zero _ two_ne_zero))
      have hr0 : (r : ℂ) = 0 := by linear_combination h2' - h1'
      exact absurd (Nat.cast_eq_zero.mp hr0) (by omega)
    | leftUnit s hs1 hsn =>
      rcases leftUnit_sample hs1 hsn with ⟨y, hy, hyW, hez, hze, hzne⟩
      let e : Mat n := diagBlock n 0 s
      let z : Mat n := Matrix.single (⟨0, by omega⟩ : Fin n) ⟨s, hsn⟩ (1 : ℂ)
      have hm1 : e ∈ y.1.1 := hyW ▸ Submodule.subset_span (Set.mem_insert e {z})
      have hm2 : z ∈ y.1.1 :=
        hyW ▸ Submodule.subset_span (Set.mem_insert_of_mem e (Set.mem_singleton z))
      have h0 := hlann y (subset_closure hy) e hm1 z hm2 e hm1
      rw [hez, hze, sub_zero, hez] at h0
      exact (hzne h0).elim
    | rightUnit s hs1 hsn =>
      rcases rightUnit_sample hs1 hsn with ⟨y, hy, hyW, _, _, _⟩
      let e := diagBlock n 0 s
      have hem : e ∈ y.1.1 := hyW ▸ Submodule.subset_span (Set.mem_insert _ _)
      have h1e := hone y (subset_closure hy) e hem
      have hcp : e.charpoly = Polynomial.X ^ (n - s) * (Polynomial.X - Polynomial.C 1) ^ s := by
        have := charpoly_twoBlock (n := n) (r₁ := s) (r₂ := 0) (by omega) 1 0
        simpa [e] using this
      have htre : e.trace = (s : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, e, diagBlock, Matrix.diagonal_apply_eq,
          Nat.zero_le, true_and]
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < s
        rw [← Finset.sum_filter]
        have hc : S.card = s := by
          let fn : Fin s → S := fun k =>
            ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
          have hb : Function.Bijective fn :=
            ⟨fun x y he => Fin.ext (congr_arg (fun u : S => u.1.1) he),
              fun u => ⟨⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
          rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
        simpa [S] using congr_arg (Nat.cast (R := ℂ)) hc
      rw [hcp, htre] at h1e
      have hev1 := congr_arg (Polynomial.eval 1) h1e
      simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_self, zero_pow (show s ≠ 0 by omega), mul_zero, one_pow, one_mul, mul_one] at hev1
      have hrs : (r : ℂ) = (s : ℂ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev1.symm)
      have : s = r := Nat.cast_injective hrs.symm
      subst this; rfl

private lemma unitalComponentClosure_noninc (n : ℕ) (i j : UnitalComponentIndex n)
    (hsub : unitalComponentClosure n i ⊆ unitalComponentClosure n j) : i = j := by
  rcases i with ⟨s, hs1, hs2⟩
  rcases j with ⟨r, hr1, hr2⟩
  have h21 : diagBlock n s n * diagBlock n 0 s = 0 := by
    rw [diagBlock_mul]; ext u v
    by_cases huv : u = v
    · subst huv; simp only [diagBlock, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      rw [if_neg (by omega)]
    · exact Matrix.diagonal_apply_ne _ huv
  rcases mk_unitalIdemp_mem (diagBlock n 0 s) (diagBlock n s n)
    (diagBlock_idemp _ _ _) (diagBlock_idemp _ _ _) (diagBlock_orth le_rfl) h21
    (diagBlock_add_compl (by omega))
    (by rw [diagBlock_rank (Nat.zero_le _) (by omega), Nat.sub_zero])
    (by rw [diagBlock_rank (by omega) le_rfl]) hs1 hs2 with ⟨y, hy, hyW⟩
  have htwo : twoEigProp n r (n - r) y.1 := by
    refine closure_subset_closed_prop
      (isClosed_twoEig n r (n - r) hr1 (by omega) (by omega)) ?_ y (hsub (subset_closure hy))
    rintro z ⟨e₁, e₂, he₁, he₂, h12, h21', _, hr₁, hr₂', hzW⟩
    exact orthIdemp_twoEig (n := n) (r₁ := r) (r₂ := n - r) (by omega) ⟨z.1, z.2.1⟩
      ⟨e₁, e₂, he₁, he₂, h12, h21', hr₁, hr₂', hzW⟩
  let A : Mat n := (1 : ℂ) • diagBlock n 0 s + (2 : ℂ) • diagBlock n s (s + (n - s))
  have hsn : s + (n - s) = n := by omega
  have hAm : A ∈ y.1.1 := by
    dsimp [A]; rw [hsn, hyW]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rcases htwo A hAm with ⟨a, b, hab⟩
  rw [charpoly_twoBlock (by omega)] at hab
  rcases twoEig_eq_of_poly hr1 (by omega) (by omega) hs1 (by omega) (by omega) a b hab with
    ⟨hrs, _⟩
  exact Subtype.ext hrs.symm

/-! ### Section 7: Irreducible-component enumeration and exact counts -/

private lemma subset_single_of_finite_closed_cover {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] {C : ι → Set X} (hcl : ∀ i, IsClosed (C i))
    {T : Set X} (hT : IsIrreducible T) (hcov : T ⊆ ⋃ i, C i) :
    ∃ i, T ⊆ C i := by
  classical
  have hfin : ∀ S : Finset ι, T ⊆ (⋃ i ∈ S, C i) → ∃ i ∈ S, T ⊆ C i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro h
      rcases hT.nonempty with ⟨x, hx⟩
      simpa using h hx
    | insert a S _ ih =>
      intro h
      have hun : T ⊆ C a ∪ ⋃ i ∈ S, C i := by simpa [Finset.set_biUnion_insert] using h
      have hclS : IsClosed (⋃ i ∈ S, C i) := S.finite_toSet.isClosed_biUnion fun i _ => hcl i
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hT.isPreirreducible
        (C a) (⋃ i ∈ S, C i) (hcl a) hclS hun with ha | hS
      · exact ⟨a, Finset.mem_insert_self a S, ha⟩
      · rcases ih hS with ⟨i, hi, hTi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hTi⟩
  rcases hfin Finset.univ (by simpa using hcov) with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private lemma irreducibleComponents_of_family {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (C : ι → Set X) (hcl : ∀ i, IsClosed (C i)) (hirr : ∀ i, IsIrreducible (C i))
    (hcov : ∀ x : X, ∃ i, x ∈ C i) (hnoninc : ∀ i j, C i ⊆ C j → i = j) :
    irreducibleComponents X = Set.range C ∧
    Function.Injective C ∧
    (irreducibleComponents X).ncard = Fintype.card ι := by
  have hcovU : ∀ T : Set X, T ⊆ ⋃ i, C i := fun T x _ => Set.mem_iUnion.mpr (hcov x)
  have hrange : irreducibleComponents X = Set.range C := by
    ext T
    simp only [irreducibleComponents, Set.mem_ofPred, Set.mem_range]
    constructor
    · rintro ⟨hT, hmax⟩
      rcases subset_single_of_finite_closed_cover hcl hT (hcovU T) with ⟨i, hTi⟩
      exact ⟨i, Set.Subset.antisymm (hmax (hirr i) hTi) hTi⟩
    · rintro ⟨i, rfl⟩
      refine ⟨hirr i, fun S hS hiS => ?_⟩
      rcases subset_single_of_finite_closed_cover hcl hS (hcovU S) with ⟨j, hSj⟩
      have hij : i = j := hnoninc i j (le_trans hiS hSj)
      subst hij
      exact hSj
  have hinj : Function.Injective C := fun i j hij => hnoninc i j (le_of_eq hij)
  refine ⟨hrange, hinj, ?_⟩
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

private def orthPairSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => 1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 ∧ p.1.1 + p.2.1 ≤ n

private lemma card_orthPairSet (n : ℕ) : (orthPairSet n).card = n ^ 2 / 4 := by
  induction n with
  | zero =>
    have : orthPairSet 0 = ∅ := by ext p; exact Fin.elim0 p.1
    simp [this]
  | succ m ih =>
    let S_old : Finset (Fin (m + 1) × Fin (m + 1)) :=
      Finset.univ.filter fun p => 1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 ∧ p.1.1 + p.2.1 ≤ m
    let S_new : Finset (Fin (m + 1) × Fin (m + 1)) :=
      Finset.univ.filter fun p => 1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 ∧ p.1.1 + p.2.1 = m + 1
    have hdisj : Disjoint S_old S_new := Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : orthPairSet (m + 1) = S_old ∪ S_new := by
      ext p; simp only [orthPairSet, S_old, S_new, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    have hold : S_old.card = (orthPairSet m).card := by
      let f : orthPairSet m → S_old := fun x =>
        have hx := (Finset.mem_filter.mp x.2).2
        ⟨(⟨x.1.1.1, by omega⟩, ⟨x.1.2.1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have hb : Function.Bijective f := by
        refine ⟨fun x y he => Subtype.ext (Prod.ext
          (Fin.ext (congr_arg (fun z : S_old => z.1.1.1) he))
          (Fin.ext (congr_arg (fun z : S_old => z.1.2.1) he))), fun z => ?_⟩
        have hz := (Finset.mem_filter.mp z.2).2
        exact ⟨⟨(⟨z.1.1.1, by omega⟩, ⟨z.1.2.1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩, Subtype.ext (Prod.ext rfl rfl)⟩
      rw [← Fintype.card_coe, ← Fintype.card_coe, Fintype.card_of_bijective hb]
    have hnew : S_new.card = (m + 1) / 2 := by
      let f : Fin ((m + 1) / 2) → S_new := fun k =>
        ⟨(⟨k.1 + 1, by omega⟩, ⟨m - k.1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      have hb : Function.Bijective f := by
        refine ⟨fun x y he => Fin.ext (by
          have := congr_arg (fun z : S_new => z.1.1.1) he; dsimp [f] at this; omega), fun z => ?_⟩
        have hz := (Finset.mem_filter.mp z.2).2
        refine ⟨⟨z.1.1.1 - 1, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
          (dsimp [f]; omega)
      rw [← Fintype.card_coe, ← Fintype.card_of_bijective hb, Fintype.card_fin]
    rw [hun, Finset.card_union_of_disjoint hdisj, hold, ih, hnew]
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have h1 : (2 * q) ^ 2 = 4 * (q * q) := by ring
      have h2 : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by ring
      rw [h1, h2]; omega
    · have h1 : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by ring
      have h2 : (2 * q + 1 + 1) ^ 2 = 4 * (q * q + 2 * q + 1) := by ring
      rw [h1, h2]; omega

private def componentIndexEquiv (n : ℕ) :
    ComponentIndex n ≃ orthPairSet n ⊕ Fin (n - 1) ⊕ Fin (n - 1) where
  toFun
    | .orthIdemp r₁ r₂ h₁ h₁₂ hsum =>
      .inl ⟨(⟨r₁, by omega⟩, ⟨r₂, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₁₂, hsum⟩⟩
    | .leftUnit r h₁ hr => .inr (.inl ⟨r - 1, by omega⟩)
    | .rightUnit r h₁ hr => .inr (.inr ⟨r - 1, by omega⟩)
  invFun
    | .inl p =>
      let hp := (Finset.mem_filter.mp p.2).2
      .orthIdemp p.1.1.1 p.1.2.1 hp.1 hp.2.1 hp.2.2
    | .inr (.inl k) => .leftUnit (k.1 + 1) (by omega) (by omega)
    | .inr (.inr k) => .rightUnit (k.1 + 1) (by omega) (by omega)
  left_inv idx := by
    cases idx with
    | orthIdemp r₁ r₂ h₁ h₁₂ hsum => rfl
    | leftUnit r h₁ hr =>
      have he : r - 1 + 1 = r := by omega
      dsimp; simp only [he]
    | rightUnit r h₁ hr =>
      have he : r - 1 + 1 = r := by omega
      dsimp; simp only [he]
  right_inv x := by
    rcases x with p | (k | k)
    · rfl
    · exact congr_arg (fun z => Sum.inr (Sum.inl z)) (Fin.ext (by dsimp))
    · exact congr_arg (fun z => Sum.inr (Sum.inr z)) (Fin.ext (by dsimp))

private def unitalIndexEquiv (n : ℕ) : UnitalComponentIndex n ≃ Fin (n / 2) where
  toFun r := ⟨r.1 - 1, by have := r.2; omega⟩
  invFun k := ⟨k.1 + 1, by omega, by omega⟩
  left_inv r := Subtype.ext (by dsimp; have := r.2; omega)
  right_inv k := Fin.ext (by dsimp)

private theorem main_proof : ∀ n : ℕ,
    IsClosed (subalgebraVariety n 2) ∧
    irreducibleComponents (subalgebraVariety n 2) = Set.range (componentClosure n) ∧
    Function.Injective (componentClosure n) ∧
    (irreducibleComponents (subalgebraVariety n 2)).ncard =
      (if n = 0 then 0 else n ^ 2 / 4 + 2 * (n - 1)) ∧
    IsClosed (unitalSubalgebraVariety n 2) ∧
    irreducibleComponents (unitalSubalgebraVariety n 2) =
      Set.range (unitalComponentClosure n) ∧
    Function.Injective (unitalComponentClosure n) ∧
    (irreducibleComponents (unitalSubalgebraVariety n 2)).ncard = n / 2 := by
  intro n
  let _ : Fintype (ComponentIndex n) := Fintype.ofEquiv _ (componentIndexEquiv n).symm
  let _ : Fintype (UnitalComponentIndex n) := Fintype.ofEquiv _ (unitalIndexEquiv n).symm
  have hcl : ∀ i : ComponentIndex n, IsClosed (componentClosure n i) := fun i => by
    cases i <;> exact isClosed_closure
  rcases irreducibleComponents_of_family (componentClosure n) hcl
    (isIrreducible_componentClosure n) (subalgebra2_exhaustion n)
    (componentClosure_noninc n) with ⟨hrng, hinj, hcard⟩
  have hcard' : (irreducibleComponents (subalgebraVariety n 2)).ncard =
      if n = 0 then 0 else n ^ 2 / 4 + 2 * (n - 1) := by
    rw [hcard, Fintype.card_congr (componentIndexEquiv n), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_coe, card_orthPairSet, Fintype.card_fin]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn]; omega
  have hucl : ∀ i : UnitalComponentIndex n, IsClosed (unitalComponentClosure n i) :=
    fun _ => isClosed_closure
  rcases irreducibleComponents_of_family (unitalComponentClosure n) hucl
    (isIrreducible_unitalComponentClosure n) (unital2_exhaustion n)
    (unitalComponentClosure_noninc n) with ⟨hurng, huinj, hucard⟩
  have hucard' : (irreducibleComponents (unitalSubalgebraVariety n 2)).ncard = n / 2 := by
    rw [hucard, Fintype.card_congr (unitalIndexEquiv n), Fintype.card_fin]
  exact ⟨isClosed_subalgebraVariety n, hrng, hinj, hcard',
    isClosed_unitalSubalgebraVariety n, hurng, huinj, hucard'⟩

end Mo27652Proof

theorem OMA.solution : type_of% @OMA.S_mo_27652.main :=
  Mo27652Proof.main_proof
