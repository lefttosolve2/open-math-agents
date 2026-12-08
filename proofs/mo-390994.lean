import OMAStatements.S_mo_390994
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.SetTheory.Cardinal.Continuum

namespace Mo390994Proof

open OMA.S_mo_390994 MvPolynomial Matrix
open scoped Cardinal

/-! ### 1. Transcendence-degree obstruction and existence of generic complex tuples -/

/-- Over any field `K`, a finite subset `S` of a domain `L` cannot algebraically generate `m`
`K`-algebraically independent elements when `S.card < m`. -/
lemma card_le_of_algIndep_mem_adjoin {K L : Type} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {x : Fin m → L} (hx : AlgebraicIndependent K x)
    (S : Finset L) (hmem : ∀ i : Fin m, x i ∈ Algebra.adjoin K (S : Set L)) :
    m ≤ S.card := by
  classical
  let A := Algebra.adjoin K (S : Set L)
  let xA : Fin m → A := fun i => ⟨x i, hmem i⟩
  have hxA : AlgebraicIndependent K xA := by
    rw [algebraicIndependent_iff] at hx ⊢
    intro p hp
    apply hx p
    have := congrArg Subtype.val hp
    simpa [xA, aeval_def, eval₂_eq] using this
  let sFin : Finset A := S.attach.image fun z : {z // z ∈ S} => ⟨z.1, Algebra.subset_adjoin z.2⟩
  let sA : Set A := (sFin : Set A)
  have hsA_top : Algebra.adjoin K sA = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hmemA : ∀ (w : L) (hw : w ∈ Algebra.adjoin K (S : Set L)),
        (⟨w, hw⟩ : A) ∈ Algebra.adjoin K sA := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem s hs =>
        exact Algebra.subset_adjoin
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨s, hs⟩)))
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
      | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
    exact hmemA y hy
  have _ : Algebra.IsAlgebraic (Algebra.adjoin K sA) A := by
    constructor
    intro a
    refine ⟨Polynomial.X - Polynomial.C ⟨a, by rw [hsA_top]; trivial⟩,
      Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp [Polynomial.aeval_def]
  have hup : Algebra.trdeg K A ≤ #sA := Algebra.IsAlgebraic.trdeg_le_cardinalMk K sA
  have hlow : #(Fin m) ≤ Algebra.trdeg K A := hxA.cardinalMk_le_trdeg
  have hscard : #sA ≤ (S.card : Cardinal) := by
    have h1 : sFin.card ≤ S.card := le_trans Finset.card_image_le (by rw [Finset.card_attach])
    have h2 : #sA = (sFin.card : Cardinal) := Cardinal.mk_coe_finset
    rw [h2]; exact Nat.cast_le.mpr h1
  have htot : (m : Cardinal.{0}) ≤ (S.card : Cardinal.{0}) := by
    simpa using le_trans hlow (le_trans hup hscard)
  exact_mod_cast htot

/-- Over any countable subfield `K₀` of `ℂ`, any finite index type `ι` has an algebraically
independent family `u : ι → ℂ`. -/
lemma exists_algIndep_complex (K₀ : IntermediateField ℚ ℂ) (hcnt : Countable K₀)
    (ι : Type) [Fintype ι] :
    ∃ u : ι → ℂ, AlgebraicIndependent K₀ u := by
  have _ : Countable K₀ := hcnt
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (R := K₀) (A := ℂ)
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have _ : Finite s := hfin
    have hK : #K₀ ≤ ℵ₀ := Cardinal.mk_le_aleph0
    have hR_le : #ℝ ≤ #ℂ :=
      Cardinal.mk_le_of_injective (f := Complex.ofReal) Complex.ofReal_injective
    have hR_gt : ℵ₀ < #ℝ := by rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum
    have hC_le : #ℂ ≤ ℵ₀ := by
      by_cases hne : Nonempty s
      · have _ : Nonempty s := hne
        have hcard := hs.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at hcard
        have hs0 : #s ≤ ℵ₀ := le_of_lt (Cardinal.lt_aleph0_of_finite s)
        exact hcard ▸ max_le (max_le hK hs0) le_rfl
      · have _ : Algebra.IsAlgebraic (Algebra.adjoin K₀ s) ℂ := by
          have halg := hs.isAlgebraic
          rwa [Subtype.range_coe_subtype, Set.setOf_mem_eq] at halg
        have hsub_cnt : Countable (Algebra.adjoin K₀ s) := by
          have hs_empty : s = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ => hne ⟨⟨x, hx⟩⟩
          have hbot : Algebra.adjoin K₀ s = ⊥ := by rw [hs_empty, Algebra.adjoin_empty]
          have hsurj : Function.Surjective (fun x : K₀ =>
              (⟨algebraMap K₀ ℂ x, by rw [hbot]; exact Algebra.mem_bot.mpr ⟨x, rfl⟩⟩ :
                Algebra.adjoin K₀ s)) := by
            rintro ⟨z, hz⟩
            rw [hbot, Algebra.mem_bot] at hz
            obtain ⟨x, rfl⟩ := hz
            exact ⟨x, rfl⟩
          exact hsurj.countable
        have _ : Countable (Algebra.adjoin K₀ s) := hsub_cnt
        exact le_trans (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K₀ s) ℂ)
          (max_le Cardinal.mk_le_aleph0 le_rfl)
    exact not_lt_of_ge (le_trans hR_le hC_le) hR_gt
  have _ : Infinite s := hinf
  let emb : ℕ ↪ s := Infinite.natEmbedding s
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let idx : ι ↪ s := ⟨fun i => emb (eqv i).1, fun a b h =>
    eqv.injective (Fin.ext (emb.injective h))⟩
  exact ⟨fun i => (idx i).1, hs.1.comp idx idx.injective⟩

/-- Any subfield `IntermediateField.adjoin ℚ S` of `ℂ` generated by a finite set `S` is countable. -/
lemma countable_adjoin_finset (S : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (S : Set ℂ)) := by
  let g0 : Set ℂ := Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)
  have hg0 : g0.Countable := (Set.countable_range _).union S.countable_toSet
  -- Stratify field operations starting from `g0 ∪ {0, 1}` in `n` steps; each stratum is countable.
  let stepSet (U : Set ℂ) : Set ℂ :=
    U ∪ (Set.image (fun x => -x) U) ∪ (Set.image (fun x => x⁻¹) U) ∪
      (Set.image (fun p : ℂ × ℂ => p.1 + p.2) (U ×ˢ U)) ∪
      (Set.image (fun p : ℂ × ℂ => p.1 * p.2) (U ×ˢ U))
  have hstep_cnt : ∀ {U : Set ℂ}, U.Countable → (stepSet U).Countable := by
    intro U hU
    exact ((((hU.union (hU.image _)).union (hU.image _)).union
      ((hU.prod hU).image _)).union ((hU.prod hU).image _))
  let U : ℕ → Set ℂ := fun n => stepSet^[n] (insert 0 (insert 1 g0))
  have hU_mono : ∀ n, U n ⊆ U (n + 1) := by
    intro n z hz
    rw [show U (n + 1) = stepSet (U n) from Function.iterate_succ_apply' stepSet n _]
    exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
  have hU_le : ∀ {a b}, a ≤ b → U a ⊆ U b := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (hU_mono m)
  have hU_cnt : (⋃ n, U n).Countable := Set.countable_iUnion fun n => by
    induction n with
    | zero => exact (hg0.insert 1).insert 0
    | succ n ih =>
      rw [show U (n + 1) = stepSet (U n) from Function.iterate_succ_apply' stepSet n _]
      exact hstep_cnt ih
  let F : IntermediateField ℚ ℂ :=
    { carrier := ⋃ n, U n
      algebraMap_mem' := fun q =>
        Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ⟨q, rfl⟩))⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_insert 0 _⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem 0 (Set.mem_insert 1 _)⟩
      add_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max a b + 1, ?_⟩
        rw [show U (max a b + 1) = stepSet (U (max a b)) from
          Function.iterate_succ_apply' stepSet _ _]
        exact Or.inl (Or.inr ⟨(x, y), ⟨hU_le (le_max_left a b) ha, hU_le (le_max_right a b) hb⟩, rfl⟩)
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max a b + 1, ?_⟩
        rw [show U (max a b + 1) = stepSet (U (max a b)) from
          Function.iterate_succ_apply' stepSet _ _]
        exact Or.inr ⟨(x, y), ⟨hU_le (le_max_left a b) ha, hU_le (le_max_right a b) hb⟩, rfl⟩
      inv_mem' := fun {x} hx => by
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨a + 1, ?_⟩
        rw [show U (a + 1) = stepSet (U a) from Function.iterate_succ_apply' stepSet _ _]
        exact Or.inl (Or.inl (Or.inr ⟨x, ha, rfl⟩)) }
  have hle : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    exact Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hs))⟩
  exact (hU_cnt.mono hle).to_subtype

/-! ### 2. The algebraic Jacobian criterion in characteristic zero -/

lemma pderiv_aeval {K : Type} [CommRing K] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) (R : MvPolynomial (Fin m) K) (j : Fin n) :
    pderiv j (aeval f R) = ∑ i : Fin m, aeval f (pderiv i R) * pderiv j (f i) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, ih, smul_eq_mul, map_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; rw [pderiv_X_of_ne (Ne.symm hai)]; simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring

lemma totalDegree_pderiv_lt {K : Type} [CommRing K] {m : ℕ}
    (R : MvPolynomial (Fin m) K) (i : Fin m) (h : pderiv i R ≠ 0) :
    (pderiv i R).totalDegree < R.totalDegree := by
  classical
  have hpos : 0 < R.totalDegree := by
    obtain ⟨d, hd⟩ := support_nonempty.mpr h
    rw [mem_support_iff, coeff_pderiv] at hd
    have hds : d + Finsupp.single i 1 ∈ R.support := by
      rw [mem_support_iff]; intro hc; simp [hc] at hd
    have hle : ((d + Finsupp.single i 1).sum fun _ e => e) ≤ R.totalDegree :=
      Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hds
    have h1 : 0 < ((d + Finsupp.single i 1).sum fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    exact lt_of_lt_of_le h1 hle
  rw [totalDegree]
  refine (Finset.sup_lt_iff (show (⊥ : ℕ) < R.totalDegree from hpos)).mpr ?_
  intro d hd
  rw [mem_support_iff, coeff_pderiv] at hd
  have hds : d + Finsupp.single i 1 ∈ R.support := by
    rw [mem_support_iff]; intro hc; simp [hc] at hd
  have hle : ((d + Finsupp.single i 1).sum fun _ e => e) ≤ R.totalDegree :=
    Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hds
  have hlt : (d.sum fun _ e => e) < ((d + Finsupp.single i 1).sum fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  exact lt_of_lt_of_le hlt hle

lemma exists_pderiv_ne_zero {K : Type} [Field K] [CharZero K] {m : ℕ}
    {R : MvPolynomial (Fin m) K} (hdeg : 0 < R.totalDegree) :
    ∃ i : Fin m, pderiv i R ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hsupp : ∀ d ∈ R.support, d = 0 := by
    intro d hd
    ext i
    by_contra hdi
    have hpos : 0 < d i := Nat.pos_of_ne_zero hdi
    let d' : Fin m →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d' + Finsupp.single i 1 = d := by
      ext a
      by_cases ha : a = i
      · subst ha; simp [d']; omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne ha,
          Nat.sub_zero, Nat.add_zero]
    have hpc : coeff d' (pderiv i R) = 0 := by rw [hall i, coeff_zero]
    rw [coeff_pderiv, hd_eq] at hpc
    have hknz : ((d' i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrc : coeff d R ≠ 0 := mem_support_iff.mp hd
    exact mul_ne_zero hknz hrc (by simpa [mul_comm] using hpc)
  have htd0 : R.totalDegree ≤ 0 :=
    Finset.sup_le fun d hd => by simp [hsupp d hd]
  omega

/-- Algebraic Jacobian criterion: over a field `K` of characteristic `0`, polynomials
`f : Fin m → MvPolynomial (Fin m) K` with non-vanishing Jacobian determinant are algebraically
independent over `K`. -/
lemma algIndep_of_jacobian_det_ne_zero {K : Type} [Field K] [CharZero K] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin m) K)
    (hdet : (Matrix.of fun i j : Fin m => pderiv j (f i)).det ≠ 0) :
    AlgebraicIndependent K f := by
  classical
  rw [algebraicIndependent_iff]
  by_contra hnot
  push Not at hnot
  have hex : ∃ d : ℕ, ∃ R : MvPolynomial (Fin m) K, R ≠ 0 ∧ aeval f R = 0 ∧ R.totalDegree = d := by
    obtain ⟨R, hRf, hR⟩ := hnot
    exact ⟨R.totalDegree, R, hR, hRf, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨R, hR, hRf, hRd⟩ := Nat.find_spec hex
  have hd_pos : 0 < R.totalDegree := by
    by_contra h0
    have htd : R.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp htd] at hR hRf
    simp only [aeval_C, algebraMap_eq] at hRf
    exact hR hRf
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero hd_pos
  have hvi₀ : aeval f (pderiv i₀ R) ≠ 0 := by
    intro hzero
    have hlt : (pderiv i₀ R).totalDegree < d₀ :=
      lt_of_lt_of_eq (totalDegree_pderiv_lt R i₀ hi₀) hRd
    exact Nat.find_min hex hlt ⟨pderiv i₀ R, hi₀, hzero, rfl⟩
  let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) K) :=
    Matrix.of fun i j => pderiv j (f i)
  let v : Fin m → MvPolynomial (Fin m) K := fun i => aeval f (pderiv i R)
  have hvJ : vecMul v J = 0 := by
    ext j
    simp only [vecMul, dotProduct, v, J, Matrix.of_apply, Pi.zero_apply]
    rw [← pderiv_aeval, hRf, map_zero]
  have hmul : vecMul (vecMul v J) J.adjugate = 0 := by simp [hvJ]
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] at hmul
  have h0 : J.det * v i₀ = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul i₀
  exact mul_ne_zero hdet hvi₀ h0

/-! ### 3. Unimodular `15 × 15` Jacobian witness for ternary determinantal quartics (`n = 4, r = 3`) -/

def qMonVec : Fin 15 → Fin 3 → ℕ
  | 0 => ![0, 0, 4]
  | 1 => ![0, 1, 3]
  | 2 => ![0, 2, 2]
  | 3 => ![0, 3, 1]
  | 4 => ![0, 4, 0]
  | 5 => ![1, 0, 3]
  | 6 => ![1, 1, 2]
  | 7 => ![1, 2, 1]
  | 8 => ![1, 3, 0]
  | 9 => ![2, 0, 2]
  | 10 => ![2, 1, 1]
  | 11 => ![2, 2, 0]
  | 12 => ![3, 0, 1]
  | 13 => ![3, 1, 0]
  | 14 => ![4, 0, 0]

noncomputable def qMon (i : Fin 15) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (qMonVec i)

lemma qMon_surj (d : Fin 3 →₀ ℕ) (hd : (d.sum fun _ e => e) = 4) :
    ∃ i : Fin 15, qMon i = d := by
  have hsum : d 0 + d 1 + d 2 = 4 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    simpa [Fin.sum_univ_three, add_assoc] using hd
  have hmatch : ∃ i : Fin 15, qMonVec i 0 = d 0 ∧ qMonVec i 1 = d 1 ∧ qMonVec i 2 = d 2 := by
    have h0 : d 0 ≤ 4 := by omega
    have h1 : d 1 ≤ 4 := by omega
    interval_cases h_0 : d 0 <;> interval_cases h_1 : d 1 <;> try omega
    · exact ⟨0, by simp [qMonVec]; omega⟩
    · exact ⟨1, by simp [qMonVec]; omega⟩
    · exact ⟨2, by simp [qMonVec]; omega⟩
    · exact ⟨3, by simp [qMonVec]; omega⟩
    · exact ⟨4, by simp [qMonVec]; omega⟩
    · exact ⟨5, by simp [qMonVec]; omega⟩
    · exact ⟨6, by simp [qMonVec]; omega⟩
    · exact ⟨7, by simp [qMonVec]; omega⟩
    · exact ⟨8, by simp [qMonVec]; omega⟩
    · exact ⟨9, by simp [qMonVec]; omega⟩
    · exact ⟨10, by simp [qMonVec]; omega⟩
    · exact ⟨11, by simp [qMonVec]; omega⟩
    · exact ⟨12, by simp [qMonVec]; omega⟩
    · exact ⟨13, by simp [qMonVec]; omega⟩
    · exact ⟨14, by simp [qMonVec]; omega⟩
  obtain ⟨i, h0, h1, h2⟩ := hmatch
  refine ⟨i, ?_⟩
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

def b0Mat : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 1, 0; 0, 1, 0, 0]
  | 2 => !![0, 1, 0, 1; 0, 0, 0, 1; 0, 0, 0, 0; 1, 0, 0, 0]

def pivCoord : Fin 15 → Fin 3 × Fin 4 × Fin 4
  | 0 => (0, 0, 0)
  | 1 => (0, 0, 1)
  | 2 => (0, 0, 2)
  | 3 => (0, 0, 3)
  | 4 => (0, 1, 0)
  | 5 => (0, 1, 1)
  | 6 => (0, 1, 2)
  | 7 => (0, 2, 0)
  | 8 => (0, 2, 2)
  | 9 => (0, 3, 0)
  | 10 => (1, 0, 0)
  | 11 => (1, 0, 1)
  | 12 => (1, 1, 0)
  | 13 => (1, 2, 2)
  | 14 => (2, 2, 2)

lemma pivCoord_inj : Function.Injective pivCoord := by decide

/-- Explicit Jacobian entry `(∂ / ∂t_l) coeff_{qMon i}(det(∑_j x_j (b0_j + ∑_m t_m E_{piv m})))|_{t=0}`
computed directly over `ℤ`. -/
def jacEntry (i l : Fin 15) : ℤ :=
  let c := pivCoord l
  ∑ σ : Equiv.Perm (Fin 4),
    if σ c.2.1 = c.2.2 then
      (Equiv.Perm.sign σ : ℤ) *
        ∑ jf : Fin 4 → Fin 3,
          if jf c.2.1 = c.1 ∧
              (∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = qMonVec i a) then
            ∏ r ∈ Finset.univ.erase c.2.1, b0Mat (jf r) r (σ r)
          else 0
    else 0

def jMat : Matrix (Fin 15) (Fin 15) ℤ := !![
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0, -1;
   0,  1, -1,  0,  0, -1,  1,  0,  0,  1,  0,  1,  0, -1, -1;
  -1,  0,  0,  1,  1, -1,  1, -1,  0,  1,  0,  0, -1, -1,  0;
   0,  0,  0,  0,  1,  0,  0, -1,  0,  1, -1,  0,  0,  0,  0;
   0,  1,  0,  0,  0, -1,  0, -1, -1,  1,  0,  0,  0,  0,  0;
   0,  0,  0, -1, -1, -1,  0,  1, -1, -1,  0,  0, -1,  0,  0;
  -1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0;
   0,  0,  0, -1, -1,  0,  0,  1,  0, -1,  0,  0,  0,  0,  0;
   1,  0,  0,  0,  0,  0,  0,  1,  0, -1,  1,  0,  0,  0,  0;
   1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0]

def jInv : Matrix (Fin 15) (Fin 15) ℤ := !![
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1;
   0,  0,  0,  1, -2,  0,  0,  0,  0,  1, -1,  0,  1,  1, -1;
  -1,  0,  1,  0,  0,  0, -1,  1,  0,  1, -1, -1,  2,  1, -1;
   0,  0,  0,  1, -1,  0,  0,  0, -1,  0,  0,  0, -1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  1, -1;
  -1,  0,  0,  0, -1, -1,  0,  0,  0,  0, -1,  0,  1,  0,  0;
  -1,  1,  0,  0,  0, -1,  0,  1,  0,  0, -1,  0,  2,  0,  1;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  1, -2;
   1,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0, -1,  0,  0, -1;
   0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0]

lemma jMat_mul_jInv : jMat * jInv = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> decide

lemma jMat_det_ne_zero : jMat.det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det jMat_mul_jInv
  rw [det_mul, h0, zero_mul, det_one] at h1
  exact zero_ne_one h1

/-- Explicit expansion of `coeff d (detForm B)` for any `B : Fin 3 → Matrix (Fin 4) (Fin 4) R`. -/
lemma coeff_detForm_eq {R : Type*} [CommRing R] (B : Fin 3 → Matrix (Fin 4) (Fin 4) R)
    (d : Fin 3 →₀ ℕ) :
    coeff d (detForm B) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : R) *
        ∑ jf : Fin 4 → Fin 3,
          if ∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = d a then
            ∏ r : Fin 4, B (jf r) r (σ r)
          else 0 := by
  have hprod : ∀ (σ : Equiv.Perm (Fin 4)),
      ∏ r : Fin 4, (∑ j : Fin 3, C (B j r (σ r)) * (X j : MvPolynomial (Fin 3) R)) =
        ∑ jf : Fin 4 → Fin 3,
          C (∏ r : Fin 4, B (jf r) r (σ r)) * ∏ r : Fin 4, (X (jf r) : MvPolynomial (Fin 3) R) := by
    intro σ
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun jf _ => ?_
    simp [Finset.prod_mul_distrib, map_prod]
  have hmon : ∀ jf : Fin 4 → Fin 3,
      (∏ r : Fin 4, (X (jf r) : MvPolynomial (Fin 3) R)) =
        monomial (∑ r : Fin 4, Finsupp.single (jf r) 1) (1 : R) := by
    intro jf
    have haux : ∀ s : Finset (Fin 4),
        (∏ r ∈ s, (X (jf r) : MvPolynomial (Fin 3) R)) =
          monomial (∑ r ∈ s, Finsupp.single (jf r) 1) (1 : R) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hrs ih =>
        rw [Finset.prod_insert hrs, ih, Finset.sum_insert hrs, X, monomial_mul, one_mul]
    exact haux Finset.univ
  have hdeg_eq : ∀ jf : Fin 4 → Fin 3,
      (∑ r : Fin 4, Finsupp.single (jf r) 1) = d ↔
        ∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = d a := by
    intro jf
    rw [DFunLike.ext_iff]
    refine forall_congr' fun a => ?_
    rw [Finsupp.finsetSum_apply, Finset.card_filter]
    have hsum_eq : (∑ x : Fin 4, (Finsupp.single (jf x) 1) a) =
        ∑ x : Fin 4, if jf x = a then 1 else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases h : jf x = a <;> simp [h]
    rw [hsum_eq]
  have hdetT : detForm B =
      (Matrix.of fun p q : Fin 4 =>
        ∑ j : Fin 3, C (B j q p) * (X j : MvPolynomial (Fin 3) R)).det := by
    rw [detForm, ← det_transpose]; rfl
  rw [hdetT, det_apply', coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have h1 : coeff d ((Equiv.Perm.sign σ : MvPolynomial (Fin 3) R) *
      ∏ r : Fin 4, ∑ j : Fin 3, C (B j r (σ r)) * (X j : MvPolynomial (Fin 3) R)) =
      (Equiv.Perm.sign σ : R) *
        coeff d (∏ r : Fin 4, ∑ j : Fin 3, C (B j r (σ r)) * X j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine h1.trans (congrArg ((Equiv.Perm.sign σ : R) * ·)
    (((congrArg (coeff d) (hprod σ)).trans (coeff_sum _ _ _)).trans ?_))
  refine Finset.sum_congr rfl fun jf _ => ?_
  refine ((congrArg (coeff d) (congrArg (C (∏ r : Fin 4, B (jf r) r (σ r)) * ·) (hmon jf))).trans
    ((coeff_C_mul _ _ _).trans (congrArg _ (coeff_monomial _ _ _)))).trans ?_
  by_cases h : (∑ r : Fin 4, Finsupp.single (jf r) 1) = d
  · rw [if_pos h, if_pos ((hdeg_eq jf).mp h), mul_one]
  · rw [if_neg h, if_neg (fun hc => h ((hdeg_eq jf).mpr hc)), mul_zero]

/-- Sparse triple-product evaluator for the complementary `3` rows `(r₁, r₂, r₃)` of `c.2.1`. -/
def rowTerm (r s : Fin 4) : List (Fin 3 × ℤ) :=
  ([0, 1, 2] : List (Fin 3)).filterMap fun j =>
    let v := b0Mat j r s
    if v = 0 then none else some (j, v)

lemma rowTerm_sum (r s : Fin 4) (g : Fin 3 → ℤ) :
    ((rowTerm r s).map fun p => p.2 * g p.1).sum = ∑ j : Fin 3, b0Mat j r s * g j := by
  rw [Fin.sum_univ_three]
  have h1 : rowTerm r s =
      (if b0Mat 0 r s = 0 then [] else [(0, b0Mat 0 r s)]) ++
      (if b0Mat 1 r s = 0 then [] else [(1, b0Mat 1 r s)]) ++
      (if b0Mat 2 r s = 0 then [] else [(2, b0Mat 2 r s)]) := by
    by_cases h0 : b0Mat 0 r s = 0 <;> by_cases h1 : b0Mat 1 r s = 0 <;>
      by_cases h2 : b0Mat 2 r s = 0 <;> simp [rowTerm, h0, h1, h2]
  rw [h1]
  by_cases h0 : b0Mat 0 r s = 0 <;> by_cases h1 : b0Mat 1 r s = 0 <;>
    by_cases h2 : b0Mat 2 r s = 0 <;> simp [h0, h1, h2, add_assoc]

def other3 : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

def degHit (j0 j1 j2 j3 : Fin 3) (m : Fin 3 → ℕ) : Bool :=
  let cnt (a : Fin 3) : ℕ :=
    (if j0 = a then 1 else 0) + (if j1 = a then 1 else 0) +
      (if j2 = a then 1 else 0) + (if j3 = a then 1 else 0)
  (cnt 0 == m 0) && (cnt 1 == m 1) && (cnt 2 == m 2)

def fastJac (i l : Fin 15) : ℤ :=
  let c := pivCoord l
  let (r1, r2, r3) := other3 c.2.1
  ∑ σ : Equiv.Perm (Fin 4),
    if σ c.2.1 = c.2.2 then
      (Equiv.Perm.sign σ : ℤ) *
        ((rowTerm r1 (σ r1)).map fun p1 => p1.2 *
          ((rowTerm r2 (σ r2)).map fun p2 => p2.2 *
            ((rowTerm r3 (σ r3)).map fun p3 => p3.2 *
              if degHit c.1 p1.1 p2.1 p3.1 (qMonVec i) then 1 else 0).sum).sum).sum
    else 0

lemma jacEntry_eq_fastJac (i l : Fin 15) : jacEntry i l = fastJac i l := by
  dsimp only [jacEntry, fastJac]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · congr 1
    have hrhs : ∀ (r1 r2 r3 : Fin 4) (j0 : Fin 3),
        ((rowTerm r1 (σ r1)).map fun p1 => p1.2 *
          ((rowTerm r2 (σ r2)).map fun p2 => p2.2 *
            ((rowTerm r3 (σ r3)).map fun p3 => p3.2 *
              if degHit j0 p1.1 p2.1 p3.1 (qMonVec i) then 1 else 0).sum).sum).sum =
        ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
          b0Mat j1 r1 (σ r1) * b0Mat j2 r2 (σ r2) * b0Mat j3 r3 (σ r3) *
            if degHit j0 j1 j2 j3 (qMonVec i) = true then 1 else 0 := by
      intro r1 r2 r3 j0
      let g3 (j1 j2 j3 : Fin 3) : ℤ :=
        if degHit j0 j1 j2 j3 (qMonVec i) = true then 1 else 0
      let g2 (j1 j2 : Fin 3) : ℤ :=
        ((rowTerm r3 (σ r3)).map fun p3 => p3.2 * g3 j1 j2 p3.1).sum
      let g1 (j1 : Fin 3) : ℤ :=
        ((rowTerm r2 (σ r2)).map fun p2 => p2.2 * g2 j1 p2.1).sum
      refine (rowTerm_sum r1 (σ r1) g1).trans (Finset.sum_congr rfl fun j1 _ => ?_)
      refine ((congrArg (b0Mat j1 r1 (σ r1) * ·) (rowTerm_sum r2 (σ r2) (g2 j1))).trans
        (Finset.mul_sum _ _ _)).trans (Finset.sum_congr rfl fun j2 _ => ?_)
      refine ((congrArg (b0Mat j1 r1 (σ r1) * ·)
        ((congrArg (b0Mat j2 r2 (σ r2) * ·) (rowTerm_sum r3 (σ r3) (g3 j1 j2))).trans
          (Finset.mul_sum _ _ _))).trans (Finset.mul_sum _ _ _)).trans
        (Finset.sum_congr rfl fun j3 _ => ?_)
      dsimp only [g3]
      ring
    refine Eq.trans ?_ (hrhs (other3 (pivCoord l).2.1).1 (other3 (pivCoord l).2.1).2.1
      (other3 (pivCoord l).2.1).2.2 (pivCoord l).1).symm
    have hsplit : ∀ (p : Fin 4) (j0 : Fin 3),
        let (r1, r2, r3) := other3 p
        (∑ jf : Fin 4 → Fin 3,
          if jf p = j0 ∧
              (∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = qMonVec i a) then
            ∏ r ∈ Finset.univ.erase p, b0Mat (jf r) r (σ r)
          else 0) =
        ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
          b0Mat j1 r1 (σ r1) * b0Mat j2 r2 (σ r2) * b0Mat j3 r3 (σ r3) *
            if degHit j0 j1 j2 j3 (qMonVec i) = true then 1 else 0 := by
      intro p j0
      have hterm : ∀ (j0' j1' j2' j3' : Fin 3),
          let jf : Fin 4 → Fin 3 := ![j0', j1', j2', j3']
          (∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = qMonVec i a) ↔
            degHit j0' j1' j2' j3' (qMonVec i) = true := by
        intro j0' j1' j2' j3'
        simp only [Finset.card_filter, Fin.sum_univ_four, degHit,
          Bool.and_eq_true, beq_iff_eq, add_assoc]
        exact ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ a => by fin_cases a <;> assumption⟩
      let eqv : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 4 → Fin 3) :=
        { toFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
          invFun := fun f => (f 0, f 1, f 2, f 3)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun f => by ext r; fin_cases r <;> rfl }
      have hdeg_comm : ∀ a b c d : Fin 3,
          degHit a b c d (qMonVec i) = degHit b a c d (qMonVec i) ∧
          degHit a b c d (qMonVec i) = degHit c a b d (qMonVec i) ∧
          degHit a b c d (qMonVec i) = degHit d a b c (qMonVec i) := by
        intro a b c d
        have h1 : ∀ x : Fin 3, (if a = x then 1 else 0) + (if b = x then 1 else 0) =
            (if b = x then 1 else 0) + (if a = x then 1 else 0) := fun _ => by omega
        have h2 : ∀ x : Fin 3,
            (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0) =
            (if c = x then 1 else 0) + (if a = x then 1 else 0) + (if b = x then 1 else 0) :=
          fun _ => by omega
        have h3 : ∀ x : Fin 3,
            (if a = x then 1 else 0) + (if b = x then 1 else 0) +
              (if c = x then 1 else 0) + (if d = x then 1 else 0) =
            (if d = x then 1 else 0) + (if a = x then 1 else 0) +
              (if b = x then 1 else 0) + (if c = x then 1 else 0) := fun _ => by omega
        exact ⟨by simp only [degHit, h1], by simp only [degHit, h2], by simp only [degHit, h3]⟩
      rw [← Equiv.sum_comp eqv]
      simp only [Fintype.sum_prod_type, eqv, Equiv.coe_fn_mk, hterm]
      have herase : ∀ (jf : Fin 4 → Fin 3),
          (∏ r ∈ Finset.univ.erase (0 : Fin 4), b0Mat (jf r) r (σ r)) =
            b0Mat (jf 1) 1 (σ 1) * b0Mat (jf 2) 2 (σ 2) * b0Mat (jf 3) 3 (σ 3) ∧
          (∏ r ∈ Finset.univ.erase (1 : Fin 4), b0Mat (jf r) r (σ r)) =
            b0Mat (jf 0) 0 (σ 0) * b0Mat (jf 2) 2 (σ 2) * b0Mat (jf 3) 3 (σ 3) ∧
          (∏ r ∈ Finset.univ.erase (2 : Fin 4), b0Mat (jf r) r (σ r)) =
            b0Mat (jf 0) 0 (σ 0) * b0Mat (jf 1) 1 (σ 1) * b0Mat (jf 3) 3 (σ 3) ∧
          (∏ r ∈ Finset.univ.erase (3 : Fin 4), b0Mat (jf r) r (σ r)) =
            b0Mat (jf 0) 0 (σ 0) * b0Mat (jf 1) 1 (σ 1) * b0Mat (jf 2) 2 (σ 2) := by
        intro jf
        have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
        have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
        have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
        have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
        simp [h0, h1, h2, h3, mul_assoc]
      fin_cases p
      · dsimp only [other3]
        rw [Finset.sum_eq_single j0 (fun x _ hx => by simp [hx]) (by simp)]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ =>
          Finset.sum_congr rfl fun j3 _ => ?_
        by_cases hd : degHit j0 j1 j2 j3 (qMonVec i) = true
        · rw [if_pos ⟨rfl, hd⟩, if_pos hd, mul_one]; exact (herase ![j0, j1, j2, j3]).1
        · rw [if_neg (fun h => hd h.2), if_neg hd, mul_zero]
      · dsimp only [other3]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_eq_single j0 (fun x _ hx => by simp [hx]) (by simp)]
        refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
        have hd1 := (hdeg_comm j1 j0 j2 j3).1
        by_cases hd : degHit j0 j1 j2 j3 (qMonVec i) = true
        · rw [if_pos ⟨rfl, hd1.trans hd⟩, if_pos hd, mul_one]; exact (herase ![j1, j0, j2, j3]).2.1
        · rw [if_neg (fun h => hd (hd1.symm.trans h.2)), if_neg hd, mul_zero]
      · dsimp only [other3]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.sum_eq_single j0 (fun x _ hx => by simp [hx]) (by simp)]
        refine Finset.sum_congr rfl fun j3 _ => ?_
        have hd2 := (hdeg_comm j1 j2 j0 j3).2.1
        by_cases hd : degHit j0 j1 j2 j3 (qMonVec i) = true
        · rw [if_pos ⟨rfl, hd2.trans hd⟩, if_pos hd, mul_one]
          exact (herase ![j1, j2, j0, j3]).2.2.1
        · rw [if_neg (fun h => hd (hd2.symm.trans h.2)), if_neg hd, mul_zero]
      · dsimp only [other3]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ =>
          Finset.sum_congr rfl fun j3 _ => ?_
        rw [Finset.sum_eq_single j0 (fun x _ hx => by simp [hx]) (by simp)]
        have hd3 := (hdeg_comm j1 j2 j3 j0).2.2
        by_cases hd : degHit j0 j1 j2 j3 (qMonVec i) = true
        · rw [if_pos ⟨rfl, hd3.trans hd⟩, if_pos hd, mul_one]
          exact (herase ![j1, j2, j3, j0]).2.2.2
        · rw [if_neg (fun h => hd (hd3.symm.trans h.2)), if_neg hd, mul_zero]
    exact hsplit (pivCoord l).2.1 (pivCoord l).1
  · rfl

lemma fastJac_eq_jMat : ∀ l i : Fin 15, fastJac i l = jMat i l := by decide

lemma jacEntry_eq_jMat (i l : Fin 15) : jacEntry i l = jMat i l :=
  (jacEntry_eq_fastJac i l).trans (fastJac_eq_jMat l i)

/-- For any field `K` of characteristic `0` and any `K`-algebraically independent tuple
`u : (Fin 3 × Fin 4 × Fin 4) → ℂ`, the `15` quartic coefficients of `detForm B_u` are
algebraically independent over `K`. -/
lemma algIndep_quartic_coeffs {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {u : Fin 3 × Fin 4 × Fin 4 → ℂ} (hu : AlgebraicIndependent K u) :
    let Bu : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := fun j => Matrix.of fun p q => u (j, p, q)
    AlgebraicIndependent K (fun i : Fin 15 => coeff (qMon i) (detForm Bu)) := by
  classical
  intro Bu
  -- Define the 15-parameter specialized matrix pencil over `MvPolynomial (Fin 15) K`.
  let Bspec : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) K) := fun j =>
    Matrix.of fun p q =>
      C (b0Mat j p q : K) +
        ∑ l : Fin 15, if pivCoord l = (j, p, q) then (X l : MvPolynomial (Fin 15) K) else 0
  let f : Fin 15 → MvPolynomial (Fin 15) K := fun i => coeff (qMon i) (detForm Bspec)
  -- Show `eval 0 (pderiv l (f i)) = (jMat i l : K)`!
  have hpderiv_entry : ∀ (l : Fin 15) (j : Fin 3) (p q : Fin 4),
      eval 0 (pderiv l (Bspec j p q)) = if pivCoord l = (j, p, q) then (1 : K) else 0 := by
    intro l j p q
    have hc0 : pderiv l (C (b0Mat j p q : K) : MvPolynomial (Fin 15) K) = 0 := pderiv_C
    simp only [Bspec, Matrix.of_apply, map_add, hc0, zero_add, map_sum]
    rw [Finset.sum_eq_single l]
    · by_cases h : pivCoord l = (j, p, q) <;> simp [h]
    · intro m _ hml
      by_cases h : pivCoord m = (j, p, q) <;> simp [h, pderiv_X_of_ne hml]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have heval0_entry : ∀ (j : Fin 3) (p q : Fin 4),
      eval 0 (Bspec j p q) = (b0Mat j p q : K) := by
    intro j p q
    simp only [Bspec, Matrix.of_apply, map_add, eval_C, map_sum]
    convert add_zero _
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : pivCoord l = (j, p, q) <;> simp [h]
  have hjac0 : ∀ i l : Fin 15, eval 0 (pderiv l (f i)) = (jacEntry i l : K) := by
    intro i l
    simp only [f, coeff_detForm_eq, map_sum]
    rw [jacEntry, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hconst : pderiv l ((Equiv.Perm.sign σ : MvPolynomial (Fin 15) K)) = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    have hev_sgn : eval (0 : Fin 15 → K) (Equiv.Perm.sign σ : MvPolynomial (Fin 15) K) =
        (Equiv.Perm.sign σ : K) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    have hpull : eval 0 (pderiv l ((Equiv.Perm.sign σ : MvPolynomial (Fin 15) K) *
        ∑ jf : Fin 4 → Fin 3,
          if ∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = (qMon i) a then
            ∏ r : Fin 4, Bspec (jf r) r (σ r)
          else 0)) =
        (Equiv.Perm.sign σ : K) * ∑ jf : Fin 4 → Fin 3,
          if ∀ a : Fin 3, (Finset.univ.filter fun r : Fin 4 => jf r = a).card = qMonVec i a then
            eval 0 (pderiv l (∏ r : Fin 4, Bspec (jf r) r (σ r)))
          else 0 := by
      rw [Derivation.leibniz, hconst]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, hev_sgn, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun jf _ => ?_
      have hqm : ∀ a, (qMon i) a = qMonVec i a := fun _ => rfl
      simp only [hqm]
      split_ifs <;> simp
    rw [hpull]
    have hleib_prod : ∀ (s : Finset (Fin 4)) (g : Fin 4 → MvPolynomial (Fin 15) K),
        pderiv l (∏ r ∈ s, g r) =
          ∑ r ∈ s, (∏ t ∈ s.erase r, g t) * pderiv l (g r) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
          Finset.sum_insert has, Finset.erase_insert has, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.erase_insert_of_ne (by intro h; subst h; exact has hr),
          Finset.prod_insert (fun h => has (Finset.mem_of_mem_erase h)), mul_assoc]
    have hprod_d : ∀ jf : Fin 4 → Fin 3,
        eval 0 (pderiv l (∏ r : Fin 4, Bspec (jf r) r (σ r))) =
          if σ (pivCoord l).2.1 = (pivCoord l).2.2 ∧ jf (pivCoord l).2.1 = (pivCoord l).1 then
            ∏ r ∈ Finset.univ.erase (pivCoord l).2.1, (b0Mat (jf r) r (σ r) : K)
          else 0 := by
      intro jf
      rw [hleib_prod, map_sum]
      rw [Finset.sum_eq_single (pivCoord l).2.1]
      · simp only [map_mul, map_prod, heval0_entry, hpderiv_entry]
        have hcond : (pivCoord l = (jf (pivCoord l).2.1, (pivCoord l).2.1, σ (pivCoord l).2.1)) ↔
            (σ (pivCoord l).2.1 = (pivCoord l).2.2 ∧ jf (pivCoord l).2.1 = (pivCoord l).1) := by
          rcases h : pivCoord l with ⟨jl, pl, ql⟩
          simp [eq_comm, and_comm]
        by_cases hc : σ (pivCoord l).2.1 = (pivCoord l).2.2 ∧ jf (pivCoord l).2.1 = (pivCoord l).1
        · rw [if_pos hc, if_pos (hcond.mpr hc), mul_one]
        · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h)), mul_zero]
      · intro r _ hne
        simp only [map_mul, hpderiv_entry]
        have hne' : pivCoord l ≠ (jf r, r, σ r) := fun h => hne (congrArg (fun x => x.2.1) h).symm
        rw [if_neg hne', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hprod_d]
    by_cases hσ : σ (pivCoord l).2.1 = (pivCoord l).2.2
    · rw [if_pos hσ]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun jf _ => ?_
      by_cases hj : jf (pivCoord l).2.1 = (pivCoord l).1 <;>
        by_cases hd : ∀ a : Fin 3,
          (Finset.univ.filter fun r : Fin 4 => jf r = a).card = qMonVec i a <;>
        simp [hσ, hj, hd]
    · rw [if_neg hσ, Int.cast_zero]
      convert mul_zero _
      refine Finset.sum_eq_zero fun jf _ => ?_
      simp [hσ]
  have hdet_nz : (Matrix.of fun i l : Fin 15 => pderiv l (f i)).det ≠ 0 := by
    intro h0
    have hev : (eval (0 : Fin 15 → K)) (Matrix.of fun i l : Fin 15 => pderiv l (f i)).det = 0 := by
      rw [h0, map_zero]
    have hmap : (eval (0 : Fin 15 → K)) (Matrix.of fun i l : Fin 15 => pderiv l (f i)).det =
        (jMat.det : K) := by
      rw [RingHom.map_det (eval (0 : Fin 15 → K))]
      have h2 : (eval (0 : Fin 15 → K)).mapMatrix
          (Matrix.of fun i l : Fin 15 => pderiv l (f i)) =
          (Int.castRingHom K).mapMatrix jMat := by
        ext i l
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast]
        rw [hjac0 i l, jacEntry_eq_jMat i l]
      rw [h2, ← RingHom.map_det (Int.castRingHom K), eq_intCast]
    rw [hmap] at hev
    exact jMat_det_ne_zero (Int.cast_eq_zero.mp hev)
  have hf_ind : AlgebraicIndependent K f := algIndep_of_jacobian_det_ne_zero f hdet_nz
  -- Lift `AlgebraicIndependent K f` to universal polynomial entries and then apply `aeval u`.
  let Buniv : Fin 3 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4 × Fin 4) K) :=
    fun j => Matrix.of fun p q => X (j, p, q)
  let F : Fin 15 → MvPolynomial (Fin 3 × Fin 4 × Fin 4) K :=
    fun i => coeff (qMon i) (detForm Buniv)
  let specMap : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K →ₐ[K] MvPolynomial (Fin 15) K :=
    aeval fun t => Bspec t.1 t.2.1 t.2.2
  have hspecX : ∀ (j : Fin 3) (p q : Fin 4), specMap (Buniv j p q) = Bspec j p q :=
    fun j p q => aeval_X _ (j, p, q)
  have hspecF : ∀ i : Fin 15, specMap (F i) = f i := by
    intro i
    dsimp only [F, f]
    rw [coeff_detForm_eq, coeff_detForm_eq, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul]
    have hsgn : specMap (Equiv.Perm.sign σ : MvPolynomial _ K) =
        (Equiv.Perm.sign σ : MvPolynomial (Fin 15) K) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsgn, map_sum]
    refine congrArg ((Equiv.Perm.sign σ : MvPolynomial (Fin 15) K) * ·)
      (Finset.sum_congr rfl fun jf _ => ?_)
    split_ifs
    · rw [map_prod]; exact Finset.prod_congr rfl fun r _ => hspecX (jf r) r (σ r)
    · exact map_zero specMap
  have haevalF : ∀ i : Fin 15, aeval u (F i) = coeff (qMon i) (detForm Bu) := by
    intro i
    simp only [F, coeff_detForm_eq, map_sum, map_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsgn : aeval u (Equiv.Perm.sign σ : MvPolynomial _ K) = (Equiv.Perm.sign σ : ℂ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsgn]
    congr 1
    refine Finset.sum_congr rfl fun jf _ => ?_
    split_ifs
    · rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => by simp only [Bu, Buniv, Matrix.of_apply, aeval_X]
    · simp
  rw [algebraicIndependent_iff] at hu hf_ind ⊢
  intro R hR
  have h1 : aeval u (aeval F R) = 0 := by
    have hcomp : ∀ Q : MvPolynomial (Fin 15) K,
        aeval u (aeval F Q) = aeval (fun i => aeval u (F i)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i ih => rw [map_mul, map_mul, map_mul, ih, aeval_X, aeval_X]
    rw [hcomp R]
    simpa [haevalF] using hR
  have h2 : aeval F R = 0 := hu _ h1
  have h3 : aeval f R = 0 := by
    have hcomp : ∀ Q : MvPolynomial (Fin 15) K, specMap (aeval F Q) = aeval f Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i ih => rw [map_mul, map_mul, map_mul, ih, aeval_X, aeval_X, hspecF]
    rw [← hcomp R, h2, map_zero]
  exact hf_ind R h3

/-! ### 4. Homogeneity, irreducibility of a generic ternary quartic, and final disproof -/

lemma isHomogeneous_detForm {R : Type*} [CommRing R] {n m : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) :
    (detForm B).IsHomogeneous n := by
  have hent : ∀ p q : Fin n,
      (∑ j : Fin m, C (B j p q) * (X j : MvPolynomial (Fin m) R)).IsHomogeneous 1 := fun p q =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B j p q) j
  rw [detForm, det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hpr : (∏ r : Fin n,
      ∑ j : Fin m, C (B j (σ r) r) * (X j : MvPolynomial (Fin m) R)).IsHomogeneous n := by
    have haux : ∀ s : Finset (Fin n),
        (∏ r ∈ s, ∑ j : Fin m, C (B j (σ r) r) * (X j : MvPolynomial (Fin m) R)).IsHomogeneous
          s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin m) R
      | @insert r s hrs ih =>
        rw [Finset.prod_insert hrs, Finset.card_insert_of_notMem hrs, Nat.add_comm]
        exact (hent (σ r) r).mul ih
    simpa using haux Finset.univ
  simp only [Matrix.of_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simp [hs, hpr]
  · simp [hs, hpr.neg]

/-- Count of homogeneous monomials of degree `d` in `3` variables is `(d + 2) * (d + 1) / 2`. -/
noncomputable def homMons3 (d : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun ab => ab.1 + ab.2 ≤ d).image
    fun ab => Finsupp.equivFunOnFinite.symm ![ab.1, ab.2, d - ab.1 - ab.2]

lemma mem_homMons3 (d : ℕ) (s : Fin 3 →₀ ℕ) :
    s ∈ homMons3 d ↔ (s.sum fun _ e => e) = d := by
  simp only [homMons3, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨_, _⟩, hab⟩, rfl⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    have h0 : (Finsupp.equivFunOnFinite.symm ![a, b, d - a - b] : Fin 3 →₀ ℕ) 0 = a := rfl
    have h1 : (Finsupp.equivFunOnFinite.symm ![a, b, d - a - b] : Fin 3 →₀ ℕ) 1 = b := rfl
    have h2 : (Finsupp.equivFunOnFinite.symm ![a, b, d - a - b] : Fin 3 →₀ ℕ) 2 = d - a - b := rfl
    rw [h0, h1, h2]; omega
  · intro hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
    have h012 : s 0 + s 1 + s 2 = d := by simpa [Fin.sum_univ_three, add_assoc] using hs
    refine ⟨s 0, s 1, ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    ext k; fin_cases k
    · rfl
    · rfl
    · change d - s 0 - s 1 = s 2; omega

lemma card_homMons3_pair_le {d₁ d₂ : ℕ} (hsum : d₁ + d₂ = 4) (h1 : 0 < d₁) (h2 : 0 < d₂) :
    (homMons3 d₁).card + (homMons3 d₂).card ≤ 13 := by
  have hbound : ∀ d : ℕ,
      (homMons3 d).card ≤
        (((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun ab => ab.1 + ab.2 ≤ d)).card :=
    fun _ => Finset.card_image_le
  have hc1 : (((Finset.range 2 ×ˢ Finset.range 2).filter fun ab => ab.1 + ab.2 ≤ 1)).card = 3 := by
    decide
  have hc2 : (((Finset.range 3 ×ˢ Finset.range 3).filter fun ab => ab.1 + ab.2 ≤ 2)).card = 6 := by
    decide
  have hc3 : (((Finset.range 4 ×ˢ Finset.range 4).filter fun ab => ab.1 + ab.2 ≤ 3)).card = 10 := by
    decide
  have hd1_le : d₁ ≤ 3 := by omega
  interval_cases d₁
  · have : d₂ = 3 := by omega
    subst this; linarith [hbound 1, hbound 3]
  · have : d₂ = 2 := by omega
    subst this; linarith [hbound 2]
  · have : d₂ = 1 := by omega
    subst this; linarith [hbound 3, hbound 1]

lemma weight_one_eq_sum (s : Fin 3 →₀ ℕ) :
    (Finsupp.weight (1 : Fin 3 → ℕ)) s = s.sum fun _ e => e := by
  simp [Finsupp.weight_apply]

lemma degree_eq_sum (s : Fin 3 →₀ ℕ) : s.degree = s.sum fun _ e => e := by
  simp only [Finsupp.degree, Finsupp.sum]; rfl

/-- Any factor of a nonzero homogeneous polynomial in `MvPolynomial (Fin 3) ℂ` is homogeneous. -/
lemma isHomogeneous_of_mul_isHomogeneous {n : ℕ} {g h : MvPolynomial (Fin 3) ℂ}
    (hg : g ≠ 0) (hh : h ≠ 0) (hgh : (g * h).IsHomogeneous n) :
    g.IsHomogeneous g.totalDegree ∧ h.IsHomogeneous h.totalDegree ∧
      g.totalDegree + h.totalDegree = n := by
  classical
  let degFn : (Fin 3 →₀ ℕ) → ℕ := fun s => s.sum fun _ e => e
  let dg := g.totalDegree
  let dh := h.totalDegree
  have hg_ne : (g.support.image degFn).Nonempty :=
    Finset.image_nonempty.mpr (support_nonempty.mpr hg)
  have hh_ne : (h.support.image degFn).Nonempty :=
    Finset.image_nonempty.mpr (support_nonempty.mpr hh)
  let gmin := (g.support.image degFn).min' hg_ne
  let hmin := (h.support.image degFn).min' hh_ne
  have hcomp_ne : ∀ (p : MvPolynomial (Fin 3) ℂ) (k : ℕ),
      (∃ s ∈ p.support, degFn s = k) → homogeneousComponent k p ≠ 0 := by
    rintro p k ⟨s, hs, hsk⟩ h0
    have hc := congrArg (coeff s) h0
    rw [coeff_homogeneousComponent, if_pos (by rw [degree_eq_sum]; exact hsk), coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  have hmax_mem : ∀ (p : MvPolynomial (Fin 3) ℂ) (hp : p ≠ 0),
      ∃ s ∈ p.support, degFn s = p.totalDegree := by
    intro p hp
    have hne : (p.support.image degFn).Nonempty :=
      Finset.image_nonempty.mpr (support_nonempty.mpr hp)
    have hmax : (p.support.image degFn).max' hne = p.totalDegree :=
      le_antisymm
        (Finset.max'_le _ _ _ fun x hx => by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx; exact Finset.le_sup (f := degFn) hs)
        (Finset.sup_le fun s hs => Finset.le_max' _ _ (Finset.mem_image_of_mem degFn hs))
    have hmem : p.totalDegree ∈ p.support.image degFn := by
      rw [← hmax]; exact Finset.max'_mem (p.support.image degFn) hne
    exact Finset.mem_image.mp hmem
  have hg_top : homogeneousComponent dg g ≠ 0 := hcomp_ne g dg (hmax_mem g hg)
  have hh_top : homogeneousComponent dh h ≠ 0 := hcomp_ne h dh (hmax_mem h hh)
  have hg_bot : homogeneousComponent gmin g ≠ 0 :=
    hcomp_ne g gmin (Finset.mem_image.mp (Finset.min'_mem _ hg_ne))
  have hh_bot : homogeneousComponent hmin h ≠ 0 :=
    hcomp_ne h hmin (Finset.mem_image.mp (Finset.min'_mem _ hh_ne))
  have hdeg_add : ∀ a b : Fin 3 →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
    simp only [degree_eq_sum]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hcomp_top : homogeneousComponent (dg + dh) (g * h) =
      homogeneousComponent dg g * homogeneousComponent dh h := by
    ext s
    rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
    by_cases hs : s.degree = dg + dh
    · rw [if_pos hs]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      have hsum_ab : ab.1.degree + ab.2.degree = dg + dh := by rw [← hdeg_add, hab, hs]
      by_cases hca : coeff ab.1 g = 0
      · simp [hca]
      · by_cases hcb : coeff ab.2 h = 0
        · simp [hcb]
        · have hla : ab.1.degree ≤ dg := by
            rw [degree_eq_sum]; exact Finset.le_sup (f := degFn) (mem_support_iff.mpr hca)
          have hlb : ab.2.degree ≤ dh := by
            rw [degree_eq_sum]; exact Finset.le_sup (f := degFn) (mem_support_iff.mpr hcb)
          rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg hs]
      symm
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split_ifs with ha hb
      · exact absurd (by rw [← hab, hdeg_add, ha, hb]) hs
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  have hcomp_bot : homogeneousComponent (gmin + hmin) (g * h) =
      homogeneousComponent gmin g * homogeneousComponent hmin h := by
    ext s
    rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
    by_cases hs : s.degree = gmin + hmin
    · rw [if_pos hs]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      have hsum_ab : ab.1.degree + ab.2.degree = gmin + hmin := by rw [← hdeg_add, hab, hs]
      by_cases hca : coeff ab.1 g = 0
      · simp [hca]
      · by_cases hcb : coeff ab.2 h = 0
        · simp [hcb]
        · have hla : gmin ≤ ab.1.degree := by
            rw [degree_eq_sum]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem degFn (mem_support_iff.mpr hca))
          have hlb : hmin ≤ ab.2.degree := by
            rw [degree_eq_sum]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem degFn (mem_support_iff.mpr hcb))
          rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg hs]
      symm
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split_ifs with ha hb
      · exact absurd (by rw [← hab, hdeg_add, ha, hb]) hs
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  have hcomp_zero : ∀ k : ℕ, k ≠ n → homogeneousComponent k (g * h) = 0 := by
    intro k hne
    ext s
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with hs
    · by_contra hc
      have h1 : s.degree = n := by rw [degree_eq_sum, ← weight_one_eq_sum]; exact hgh hc
      exact hne (hs.symm.trans h1)
    · rfl
  have htop_n : dg + dh = n := by
    by_contra hne
    exact mul_ne_zero hg_top hh_top (hcomp_top ▸ hcomp_zero (dg + dh) hne)
  have hbot_n : gmin + hmin = n := by
    by_contra hne
    exact mul_ne_zero hg_bot hh_bot (hcomp_bot ▸ hcomp_zero (gmin + hmin) hne)
  have hgle : gmin ≤ dg := by
    obtain ⟨s, hs, hsd⟩ := Finset.mem_image.mp (Finset.min'_mem _ hg_ne)
    change degFn s = gmin at hsd
    rw [← hsd]; exact Finset.le_sup (f := degFn) hs
  have hhle : hmin ≤ dh := by
    obtain ⟨s, hs, hsd⟩ := Finset.mem_image.mp (Finset.min'_mem _ hh_ne)
    change degFn s = hmin at hsd
    rw [← hsd]; exact Finset.le_sup (f := degFn) hs
  refine ⟨?_, ?_, htop_n⟩
  · intro s hs
    have h1 : degFn s ≤ dg := Finset.le_sup (f := degFn) (mem_support_iff.mpr hs)
    have h2 : gmin ≤ degFn s :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem degFn (mem_support_iff.mpr hs))
    rw [weight_one_eq_sum]; change degFn s = dg; omega
  · intro s hs
    have h1 : degFn s ≤ dh := Finset.le_sup (f := degFn) (mem_support_iff.mpr hs)
    have h2 : hmin ≤ degFn s :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem degFn (mem_support_iff.mpr hs))
    rw [weight_one_eq_sum]; change degFn s = dh; omega

/-- A homogeneous ternary quartic over `ℂ` whose `15` coefficients are algebraically independent
over a subfield `K` is irreducible in `MvPolynomial (Fin 3) ℂ`. -/
lemma irreducible_of_algIndep_quartic {K : Type} [Field K] [Algebra K ℂ]
    {F : MvPolynomial (Fin 3) ℂ} (hF_hom : F.IsHomogeneous 4)
    (hind : AlgebraicIndependent K (fun i : Fin 15 => coeff (qMon i) F)) :
    Irreducible F := by
  classical
  have hcoeff_nz : ∀ i : Fin 15, coeff (qMon i) F ≠ 0 := by
    intro i h0
    rw [algebraicIndependent_iff] at hind
    have hX : (X i : MvPolynomial (Fin 15) K) ≠ 0 := X_ne_zero i
    exact hX (hind (X i) (by simp [h0]))
  have hF_nz : F ≠ 0 := fun h => hcoeff_nz 0 (by simp [h])
  have hF_nunit : ¬ IsUnit F := by
    intro hu
    rw [isUnit_iff_exists] at hu
    obtain ⟨G, hFG, _⟩ := hu
    have hG_nz : G ≠ 0 := fun h => by simp [h] at hFG
    have h1hom : (F * G).IsHomogeneous 0 := by
      rw [hFG]; exact isHomogeneous_one (Fin 3) ℂ
    obtain ⟨_, _, htd⟩ := isHomogeneous_of_mul_isHomogeneous hF_nz hG_nz h1hom
    rw [hF_hom.totalDegree hF_nz] at htd
    omega
  refine ⟨hF_nunit, ?_⟩
  intro g h hgh
  have hg_nz : g ≠ 0 := fun h0 => hF_nz (by simp [hgh, h0])
  have hh_nz : h ≠ 0 := fun h0 => hF_nz (by simp [hgh, h0])
  obtain ⟨hg_hom, hh_hom, hdeg⟩ :=
    isHomogeneous_of_mul_isHomogeneous hg_nz hh_nz (hgh ▸ hF_hom)
  by_cases hg0 : g.totalDegree = 0
  · left
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, C c = g := ⟨coeff 0 g, (totalDegree_eq_zero_iff_eq_C.mp hg0).symm⟩
    have hc : c ≠ 0 := fun h0 => hg_nz (by simp [h0])
    exact (Units.mk0 c hc).isUnit.map C
  · by_cases hh0 : h.totalDegree = 0
    · right
      obtain ⟨c, rfl⟩ : ∃ c : ℂ, C c = h := ⟨coeff 0 h, (totalDegree_eq_zero_iff_eq_C.mp hh0).symm⟩
      have hc : c ≠ 0 := fun h0 => hh_nz (by simp [h0])
      exact (Units.mk0 c hc).isUnit.map C
    · exfalso
      let S : Finset ℂ :=
        (homMons3 g.totalDegree).image (fun s => coeff s g) ∪
          (homMons3 h.totalDegree).image (fun s => coeff s h)
      have hScard : S.card ≤ 13 :=
        calc S.card
            ≤ ((homMons3 g.totalDegree).image (fun s => coeff s g)).card +
                ((homMons3 h.totalDegree).image (fun s => coeff s h)).card :=
              Finset.card_union_le _ _
          _ ≤ (homMons3 g.totalDegree).card + (homMons3 h.totalDegree).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ 13 := card_homMons3_pair_le hdeg (by omega) (by omega)
      have hmem : ∀ i : Fin 15, coeff (qMon i) F ∈ Algebra.adjoin K (S : Set ℂ) := by
        intro i
        rw [hgh, coeff_mul]
        refine Subalgebra.sum_mem _ fun ab _ => Subalgebra.mul_mem _ ?_ ?_
        · by_cases ha : coeff ab.1 g = 0
          · rw [ha]; exact Subalgebra.zero_mem _
          · have hda : (ab.1.sum fun _ e => e) = g.totalDegree := by
              have := hg_hom ha
              simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
            refine Algebra.subset_adjoin ?_
            exact Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ ((mem_homMons3 _ _).mpr hda)))
        · by_cases hb : coeff ab.2 h = 0
          · rw [hb]; exact Subalgebra.zero_mem _
          · have hdb : (ab.2.sum fun _ e => e) = h.totalDegree := by
              have := hh_hom hb
              simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
            refine Algebra.subset_adjoin ?_
            exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ ((mem_homMons3 _ _).mpr hdb)))
      have h15 : 15 ≤ S.card := card_le_of_algIndep_mem_adjoin hind S hmem
      omega

/-- Disproof of `OMA.S_mo_390994.main` at `k = ℂ`, `n = 4`, `r = 3`: for EVERY quadruple
`(A₁, A₂, A₃, A₄)` of `4 × 4` complex matrices and EVERY non-empty Zariski open set of triples
`(B₁, B₂, B₃)`, there exists `(B₁, B₂, B₃)` in the open set whose determinantal plane quartic is
not a linear section of `V(det(∑ y_i A_i))`. -/
lemma disproof_main : ¬ (type_of% @OMA.S_mo_390994.main) := by
  classical
  intro hmain
  obtain ⟨A, _, P, hP_nz, hP⟩ := hmain ℂ 4 3 (by decide) (by decide)
  -- Generate a countable subfield `K₀ ⊆ ℂ` containing all entries of `A` and coefficients of `P`.
  let genSet : Finset ℂ :=
    (Finset.univ.image fun t : Fin 4 × Fin 4 × Fin 4 => A t.1 t.2.1 t.2.2) ∪
      P.support.image (fun s => coeff s P)
  let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (genSet : Set ℂ)
  have hA_mem : ∀ i p q : Fin 4, A i p q ∈ K₀ := fun i p q =>
    IntermediateField.subset_adjoin ℚ (genSet : Set ℂ)
      (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, p, q)))))
  have hP_mem : ∀ s, coeff s P ∈ K₀ := by
    intro s
    by_cases hs : s ∈ P.support
    · exact IntermediateField.subset_adjoin ℚ (genSet : Set ℂ)
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)))
    · rw [notMem_support_iff.mp hs]; exact K₀.zero_mem
  obtain ⟨u, hu⟩ :=
    exists_algIndep_complex K₀ (countable_adjoin_finset genSet) (Fin 3 × Fin 4 × Fin 4)
  let Bu : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := fun j => Matrix.of fun p q => u (j, p, q)
  -- Verify `eval u P ≠ 0` since `P` descends to a non-zero polynomial over `K₀`.
  have hPu_nz : eval u P ≠ 0 := by
    let PK : MvPolynomial (Fin 3 × Fin 4 × Fin 4) K₀ :=
      ∑ s ∈ P.support, monomial s ⟨coeff s P, hP_mem s⟩
    have hmap : MvPolynomial.map (algebraMap K₀ ℂ) PK = P := by
      conv_rhs => rw [P.as_sum]
      simp [PK, map_sum]
    have hPK_nz : PK ≠ 0 := fun h0 => hP_nz (by rw [← hmap, h0, map_zero])
    intro hev
    have haev : aeval u PK = 0 := by
      rw [aeval_def, ← eval_map, hmap]; exact hev
    exact hPK_nz ((algebraicIndependent_iff.mp hu) PK haev)
  -- The `15` quartic coefficients of `F = detForm Bu` are algebraically independent over `K₀`.
  let F : MvPolynomial (Fin 3) ℂ := detForm Bu
  have hind : AlgebraicIndependent K₀ (fun i : Fin 15 => coeff (qMon i) F) :=
    algIndep_quartic_coeffs hu
  have hF_hom : F.IsHomogeneous 4 := isHomogeneous_detForm Bu
  have hF_irr : Irreducible F := irreducible_of_algIndep_quartic hF_hom hind
  have hF14_nz : coeff (qMon 14) F ≠ 0 := by
    intro h0
    exact (X_ne_zero (R := K₀) (14 : Fin 15))
      ((algebraicIndependent_iff.mp hind) (X 14) (by simp [h0]))
  have hF_nz : F ≠ 0 := fun h0 => hF14_nz (by simp [h0])
  -- Apply the linear-section hypothesis to `Bu`.
  obtain ⟨G, _, hsame⟩ := hP Bu hPu_nz hF_nz
  let Q : MvPolynomial (Fin 3) ℂ := detForm (pullbackPencil A G)
  have hQ_hom : Q.IsHomogeneous 4 := isHomogeneous_detForm (pullbackPencil A G)
  -- By Hilbert's Nullstellensatz, `F ∣ Q`.
  have hQ_rad : Q ∈ (Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℂ))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    simp only [mem_zeroLocus_iff, aeval_eq_eval] at hx ⊢
    by_cases hx0 : x = 0
    · subst hx0
      change (eval (0 : Fin 3 → ℂ)) Q = 0
      rw [eval_eq']
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsd : (s.sum fun _ e => e) = 4 := by
        rw [← weight_one_eq_sum]; exact hQ_hom (mem_support_iff.mp hs)
      have hne0 : s 0 ≠ 0 ∨ s 1 ≠ 0 ∨ s 2 ≠ 0 := by
        by_contra hall; push Not at hall
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsd
        simp [Fin.sum_univ_three, hall] at hsd
      rcases hne0 with h0 | h1 | h2 <;> simp [Fin.prod_univ_three, zero_pow, *]
    · exact (hsame x hx0).mp (hx F (Ideal.subset_span (Set.mem_singleton F)))
  obtain ⟨m, hm⟩ := hQ_rad
  rw [Ideal.mem_span_singleton] at hm
  have hF_dvd_Q : F ∣ Q := hF_irr.prime.dvd_of_dvd_pow hm
  obtain ⟨R, hQR⟩ := hF_dvd_Q
  -- Verify `Q ≠ 0` by evaluating at `![1, 0, 0] ≠ 0`.
  have hQ_nz : Q ≠ 0 := by
    let e0 : Fin 3 → ℂ := ![1, 0, 0]
    have he0 : e0 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hFe0 : eval e0 F = coeff (qMon 14) F := by
      rw [eval_eq']
      rw [Finset.sum_eq_single (qMon 14)]
      · have hp : ∏ i : Fin 3, e0 i ^ (qMon 14) i = 1 := by
          simp [Fin.prod_univ_three, e0, qMon, qMonVec]
        rw [hp, mul_one]
      · intro s hs hne
        have hsd : (s.sum fun _ e => e) = 4 := by
          have := hF_hom (mem_support_iff.mp hs)
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
        have h12 : s 1 ≠ 0 ∨ s 2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsd
          simp only [Fin.sum_univ_three, hall.1, hall.2, add_zero] at hsd
          ext k; fin_cases k <;> simp [qMon, qMonVec, hsd, hall.1, hall.2]
        rcases h12 with h1 | h2
        · simp [Fin.prod_univ_three, e0, zero_pow h1]
        · simp [Fin.prod_univ_three, e0, zero_pow h2]
      · intro hns; rw [notMem_support_iff.mp hns, zero_mul]
    intro hQ0
    have hQe0 : eval e0 Q = 0 := by simp [hQ0]
    exact hF14_nz (hFe0 ▸ (hsame e0 he0).mpr hQe0)
  have hR_nz : R ≠ 0 := fun h0 => hQ_nz (by simp [hQR, h0])
  have hR_deg : R.totalDegree = 0 := by
    obtain ⟨_, _, htd⟩ := isHomogeneous_of_mul_isHomogeneous hF_nz hR_nz (hQR ▸ hQ_hom)
    rw [hF_hom.totalDegree hF_nz] at htd
    omega
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, C c = R := ⟨coeff 0 R, (totalDegree_eq_zero_iff_eq_C.mp hR_deg).symm⟩
  have hc_nz : c ≠ 0 := fun h0 => hR_nz (by simp [h0])
  -- Hence every `coeff (qMon i) F = c⁻¹ * coeff (qMon i) Q` lies in the `K₀`-subalgebra generated
  -- by `{c⁻¹} ∪ {G a b | a : Fin 4, b : Fin 3}`, which has at most `13 < 15` generators!
  let T : Finset ℂ := insert c⁻¹ (Finset.univ.image fun ab : Fin 4 × Fin 3 => G ab.1 ab.2)
  have hT_card : T.card ≤ 13 :=
    calc T.card
        ≤ (Finset.univ.image fun ab : Fin 4 × Fin 3 => G ab.1 ab.2).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin 4 × Fin 3)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = 13 := by decide
  have hF_in_T : ∀ i : Fin 15, coeff (qMon i) F ∈ Algebra.adjoin K₀ (T : Set ℂ) := by
    intro i
    have hci : coeff (qMon i) F = c⁻¹ * coeff (qMon i) Q := by
      have := congrArg (coeff (qMon i)) hQR
      rw [mul_comm, coeff_C_mul] at this
      rw [this, inv_mul_cancel_left₀ hc_nz]
    rw [hci]
    refine Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) ?_
    rw [show Q = detForm (pullbackPencil A G) from rfl, coeff_detForm_eq]
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ ?_ ?_
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    · refine Subalgebra.sum_mem _ fun jf _ => ?_
      split_ifs
      · refine Subalgebra.prod_mem _ fun r _ => ?_
        simp only [pullbackPencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
        · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ (a, jf r)))))
        · exact Subalgebra.algebraMap_mem _ (⟨A a r (σ r), hA_mem a r (σ r)⟩ : K₀)
      · exact Subalgebra.zero_mem _
  have h15 : 15 ≤ T.card := card_le_of_algIndep_mem_adjoin hind T hF_in_T
  omega

end Mo390994Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390994.main) :=
  Mo390994Proof.disproof_main
