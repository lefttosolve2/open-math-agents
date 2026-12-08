import OMAStatements.S_mo_327888
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Data.Nat.Nth

noncomputable section

namespace MO327888Disproof

open Classical Filter Set Topology
open OMA.S_mo_327888

/-! ### Section 1: The complex Banach space `ℓ^∞(ℕ, ℂ)` and indicator vectors -/

abbrev LInfty : Type := lp (fun _ : ℕ => ℂ) ⊤

lemma memℓp_of_bound {g : ℕ → ℂ} {C : ℝ} (h : ∀ n : ℕ, ‖g n‖ ≤ C) :
    Memℓp g ⊤ :=
  memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact h n⟩

def mkLInfty (g : ℕ → ℂ) {C : ℝ} (h : ∀ n : ℕ, ‖g n‖ ≤ C) : LInfty :=
  ⟨g, memℓp_of_bound h⟩

lemma norm_coord_le (x : LInfty) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x n

lemma norm_le_of_coord {x : LInfty} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n : ℕ, ‖x n‖ ≤ C) :
    ‖x‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

/-- Indicator vector `1_D ∈ ℓ^∞(ℕ, ℂ)` of a subset `D ⊆ ℕ`. -/
def indVec (D : Set ℕ) : LInfty :=
  mkLInfty (fun n => if n ∈ D then (1 : ℂ) else 0) (C := 1) fun n => by
    by_cases hn : n ∈ D <;> simp [hn]

lemma indVec_apply (D : Set ℕ) (n : ℕ) :
    indVec D n = if n ∈ D then (1 : ℂ) else 0 := rfl

lemma norm_indVec_le (D : Set ℕ) : ‖indVec D‖ ≤ 1 :=
  norm_le_of_coord (by norm_num) fun n => by
    by_cases hn : n ∈ D <;> simp [indVec_apply, hn]

/-- Standard unit vector `eₙ = 1_{n} ∈ ℓ^∞(ℕ, ℂ)`. -/
def basisVec (n : ℕ) : LInfty := indVec {n}

lemma basisVec_apply (n m : ℕ) :
    basisVec n m = if m = n then (1 : ℂ) else 0 := by
  simp [basisVec, indVec_apply]

lemma indVec_disjoint_union {D₁ D₂ : Set ℕ} (h : Disjoint D₁ D₂) :
    indVec (D₁ ∪ D₂) = indVec D₁ + indVec D₂ := by
  ext n
  rw [lp.coeFn_add, Pi.add_apply, indVec_apply, indVec_apply, indVec_apply]
  by_cases h1 : n ∈ D₁
  · have h2 : n ∉ D₂ := fun h2 => h.le_bot ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : n ∈ D₂ <;> simp [h1, h2]

lemma indVec_biUnion_finset {ι : Type*} (F : Finset ι) (D : ι → Set ℕ)
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i) (D j)) :
    indVec (⋃ i ∈ F, D i) = ∑ i ∈ F, indVec (D i) := by
  induction F using Finset.induction_on with
  | empty =>
      ext n; simp [indVec_apply]
  | insert a F ha ih =>
      have hdisj : Disjoint (D a) (⋃ i ∈ F, D i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hd a (Finset.mem_insert_self a F) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      have hsub : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i) (D j) :=
        fun i hi j hj hij =>
          hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hunion : (⋃ i ∈ insert a F, D i) = D a ∪ ⋃ i ∈ F, D i := by
        ext n; simp
      rw [hunion, indVec_disjoint_union hdisj, ih hsub, Finset.sum_insert ha]

lemma indVec_image_finset {f : ℕ → ℕ} (hf : Function.Injective f) (F : Finset ℕ) :
    indVec (f '' (F : Set ℕ)) = ∑ c ∈ F, basisVec (f c) := by
  have heq : f '' (F : Set ℕ) = ⋃ c ∈ F, ({f c} : Set ℕ) := by
    ext n; simp [eq_comm]
  rw [heq, indVec_biUnion_finset]
  · rfl
  · intro i _ j _ hij
    rw [Set.disjoint_singleton]
    exact fun h => hij (hf h)

/-! ### Section 2: Grothendieck's approximation property for `ℓ^∞(ℕ, ℂ)` -/

lemma hasApproximationProperty_lInfty : HasApproximationProperty LInfty := by
  intro K hK ε hε
  by_cases hKne : K.Nonempty
  · have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover (fun y => Metric.ball y (ε / 3))
      (fun y _ => Metric.ball_mem_nhds y hε3)
    rcases t.finite_toSet.exists_equiv_fin with ⟨m, ⟨e⟩⟩
    let y : Fin m → LInfty := fun j => (e.symm j).1
    let M : ℝ := 1 + ∑ j : Fin m, ‖y j‖
    have hM_pos : 0 < M := by
      have hs : 0 ≤ ∑ j : Fin m, ‖y j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
      linarith
    have hy_le : ∀ (j : Fin m) (n : ℕ), ‖y j n‖ ≤ M := fun j n => by
      have h1 : ‖y j n‖ ≤ ‖y j‖ := norm_coord_le (y j) n
      have h2 : ‖y j‖ ≤ ∑ i : Fin m, ‖y i‖ :=
        Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ j)
      linarith
    let Φ : ℕ → (Fin m → ℂ) := fun n j => y j n
    let box : Set (Fin m → ℂ) := Metric.closedBall 0 M
    have hbox : IsCompact box := isCompact_closedBall (0 : Fin m → ℂ) M
    have hΦ_mem : ∀ n : ℕ, Φ n ∈ box := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_pos.le]
      exact fun j => hy_le j n
    obtain ⟨w, -, hwcov⟩ := hbox.elim_nhds_subcover (fun z => Metric.ball z (ε / 6))
      (fun z _ => Metric.ball_mem_nhds z (by linarith))
    rcases w.finite_toSet.exists_equiv_fin with ⟨L, ⟨ew⟩⟩
    have hcell : ∀ n : ℕ, ∃ l : Fin L, Φ n ∈ Metric.ball (ew.symm l).1 (ε / 6) := fun n => by
      have hm := hwcov (hΦ_mem n)
      rw [Set.mem_iUnion₂] at hm
      rcases hm with ⟨z, hz, hnz⟩
      exact ⟨ew ⟨z, hz⟩, by simpa using hnz⟩
    let idx : ℕ → Fin L := fun n => Classical.choose (hcell n)
    have hidx : ∀ n : ℕ, dist (Φ n) (ew.symm (idx n)).1 < ε / 6 :=
      fun n => Metric.mem_ball.mp (Classical.choose_spec (hcell n))
    let P : Fin L → Set ℕ := fun l => {n : ℕ | idx n = l}
    let S : Finset (Fin L) := Finset.univ.filter fun l => (P l).Nonempty
    let rep : Fin L → ℕ := fun l =>
      if h : (P l).Nonempty then Classical.choose h else 0
    have hrep : ∀ l ∈ S, idx (rep l) = l := fun l hl => by
      have hne : (P l).Nonempty := (Finset.mem_filter.mp hl).2
      have hm : rep l ∈ P l := by simp only [rep, dif_pos hne]; exact Classical.choose_spec hne
      exact hm
    let evalCLM : ℕ → (LInfty →L[ℂ] ℂ) := fun r =>
      LinearMap.mkContinuous
        { toFun := fun x => x r
          map_add' := fun x₁ x₂ => rfl
          map_smul' := fun c x => rfl }
        1 (fun x => by change ‖x r‖ ≤ 1 * ‖x‖; simpa using norm_coord_le x r)
    let F : LInfty →L[ℂ] LInfty :=
      ∑ l ∈ S, (evalCLM (rep l)).smulRight (indVec (P l))
    have hF_apply : ∀ (x : LInfty) (n : ℕ), F x n = x (rep (idx n)) := fun x n => by
      have hmem : idx n ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n, rfl⟩⟩
      have hsum : F x = ∑ l ∈ S, x (rep l) • indVec (P l) := by
        rw [FunLike.coe_sum, Finset.sum_apply]; rfl
      rw [hsum]
      have hcoord : (∑ l ∈ S, x (rep l) • indVec (P l)) n =
          ∑ l ∈ S, x (rep l) * indVec (P l) n := by
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (x (rep a) • indVec (P a)) n + (∑ l ∈ s, x (rep l) • indVec (P l)) n = _
            rw [ihs]; rfl
      rw [hcoord, Finset.sum_eq_single (idx n)]
      · simp [indVec_apply, P]
      · intro l _ hln
        have hnP : n ∉ P l := fun h => hln h.symm
        simp [indVec_apply, hnP]
      · intro h; exact absurd hmem h
    have hF_norm : ∀ x : LInfty, ‖F x‖ ≤ ‖x‖ := fun x =>
      norm_le_of_coord (norm_nonneg x) fun n => by
        rw [hF_apply]; exact norm_coord_le x _
    have hF_fin : Module.Finite ℂ (LinearMap.range F.toLinearMap) := by
      let sub : Submodule ℂ LInfty :=
        Submodule.span ℂ ((fun l => indVec (P l)) '' (S : Set (Fin L)))
      have hsub_fin : Module.Finite ℂ sub :=
        Module.Finite.span_of_finite ℂ (S.finite_toSet.image _)
      have hle : LinearMap.range F.toLinearMap ≤ sub := by
        rintro _ ⟨x, rfl⟩
        have hsum : F.toLinearMap x = ∑ l ∈ S, x (rep l) • indVec (P l) := by
          change F x = _; rw [FunLike.coe_sum, Finset.sum_apply]; rfl
        rw [hsum]
        refine Submodule.sum_mem sub fun l hl => Submodule.smul_mem sub _ ?_
        exact Submodule.subset_span ⟨l, hl, rfl⟩
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
    have hF_y : ∀ j : Fin m, ‖F (y j) - y j‖ ≤ ε / 3 := fun j => by
      refine norm_le_of_coord (by linarith) fun n => ?_
      change ‖F (y j) n - y j n‖ ≤ ε / 3
      rw [hF_apply]
      have hmem : idx n ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n, rfl⟩⟩
      let r := rep (idx n)
      have hr : idx r = idx n := hrep (idx n) hmem
      have hd1 : dist (Φ r) (ew.symm (idx n)).1 < ε / 6 := by rw [← hr]; exact hidx r
      have hd2 : dist (Φ n) (ew.symm (idx n)).1 < ε / 6 := hidx n
      have hdt : dist (Φ r) (Φ n) < ε / 3 := by
        have htr := dist_triangle_right (Φ r) (Φ n) (ew.symm (idx n)).1
        linarith
      have hcj : dist (Φ r j) (Φ n j) ≤ dist (Φ r) (Φ n) := dist_le_pi_dist (Φ r) (Φ n) j
      rw [← dist_eq_norm]
      exact hcj.trans hdt.le
    refine ⟨F, hF_fin, fun x hx => ?_⟩
    have hm := hcov hx
    rw [Set.mem_iUnion₂] at hm
    rcases hm with ⟨z, hz, hxz⟩
    let j : Fin m := e ⟨z, hz⟩
    have hyj : y j = z := by simp [y, j]
    have hxy : ‖x - y j‖ < ε / 3 := by
      rw [hyj, ← dist_eq_norm]; exact Metric.mem_ball.mp hxz
    have hdecomp : F x - x = F (x - y j) + (F (y j) - y j) - (x - y j) := by
      rw [map_sub]; abel
    rw [hdecomp]
    have h1 : ‖F (x - y j) + (F (y j) - y j) - (x - y j)‖ ≤
        ‖F (x - y j)‖ + ‖F (y j) - y j‖ + ‖x - y j‖ := by
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_add_le (F (x - y j)) (F (y j) - y j)]
    have h2 : ‖F (x - y j)‖ ≤ ‖x - y j‖ := hF_norm (x - y j)
    linarith [hF_y j]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨0, ?_, by simp [hKne]⟩
    have hr0 : LinearMap.range (0 : LInfty →L[ℂ] LInfty).toLinearMap = ⊥ := LinearMap.range_zero
    rw [hr0]; infer_instance

/-! ### Section 3: The free-ultrafilter diagonal functional on `B(ℓ^∞)` -/

/-- A fixed non-principal ultrafilter on `ℕ` extending `Filter.cofinite`. -/
def freeU : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite

lemma freeU_le_cofinite : (freeU : Filter ℕ) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

lemma cofinite_mem_freeU {s : Set ℕ} (hs : s.Finite) : sᶜ ∈ (freeU : Filter ℕ) :=
  freeU_le_cofinite hs.compl_mem_cofinite

lemma exists_tendsto_bdd {g : ℕ → ℂ} {C : ℝ} (hg : ∀ n : ℕ, ‖g n‖ ≤ C) :
    ∃ z : ℂ, ‖z‖ ≤ C ∧ Tendsto g (freeU : Filter ℕ) (nhds z) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  have hmem : ∀ n : ℕ, g n ∈ Metric.closedBall (0 : ℂ) C := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hg n
  obtain ⟨z, hz, hlim⟩ := hK.ultrafilter_le_nhds (freeU.map g)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem)))
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact ⟨z, hz, hlim⟩

/-- Ultrafilter limit of a bounded complex sequence `g` along `freeU`. -/
def uLimSeq (g : ℕ → ℂ) : ℂ :=
  if h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C then
    Classical.choose (exists_tendsto_bdd (Classical.choose_spec h).2)
  else 0

lemma tendsto_uLimSeq {g : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ n : ℕ, ‖g n‖ ≤ C) :
    Tendsto g (freeU : Filter ℕ) (nhds (uLimSeq g)) := by
  have hex : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, ‖g n‖ ≤ C' := ⟨C, hC, hg⟩
  simp only [uLimSeq, dif_pos hex]
  exact (Classical.choose_spec
    (exists_tendsto_bdd (Classical.choose_spec hex).2)).2

lemma uLimSeq_eq_of_tendsto {g : ℕ → ℂ} {z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n : ℕ, ‖g n‖ ≤ C) (ht : Tendsto g (freeU : Filter ℕ) (nhds z)) :
    uLimSeq g = z :=
  tendsto_nhds_unique (tendsto_uLimSeq hC hg) ht

lemma norm_uLimSeq_le {g : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ n : ℕ, ‖g n‖ ≤ C) :
    ‖uLimSeq g‖ ≤ C := by
  obtain ⟨z, hz, hzt⟩ := exists_tendsto_bdd hg
  rw [uLimSeq_eq_of_tendsto hC hg hzt]
  exact hz

lemma uLimSeq_eq_of_eventually {g : ℕ → ℂ} {z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n : ℕ, ‖g n‖ ≤ C) (hev : ∀ᶠ n in (freeU : Filter ℕ), g n = z) :
    uLimSeq g = z :=
  uLimSeq_eq_of_tendsto hC hg (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

/-- Continuous linear functional `δ_U(x) = lim_{n → freeU} xₙ` on `ℓ^∞(ℕ, ℂ)`. -/
def deltaU : LInfty →ₗ[ℂ] ℂ where
  toFun x := uLimSeq (fun n => x n)
  map_add' x y :=
    uLimSeq_eq_of_tendsto (add_nonneg (norm_nonneg x) (norm_nonneg y))
      (fun n => (norm_add_le (x n) (y n)).trans
        (add_le_add (norm_coord_le x n) (norm_coord_le y n)))
      ((tendsto_uLimSeq (norm_nonneg x) (norm_coord_le x)).add
        (tendsto_uLimSeq (norm_nonneg y) (norm_coord_le y)))
  map_smul' c x :=
    uLimSeq_eq_of_tendsto (mul_nonneg (norm_nonneg c) (norm_nonneg x))
      (fun n => by rw [lp.coeFn_smul, Pi.smul_apply, norm_smul]; exact
        mul_le_mul_of_nonneg_left (norm_coord_le x n) (norm_nonneg c))
      ((tendsto_uLimSeq (norm_nonneg x) (norm_coord_le x)).const_smul c)

lemma norm_deltaU_le (x : LInfty) : ‖deltaU x‖ ≤ ‖x‖ :=
  norm_uLimSeq_le (norm_nonneg x) (norm_coord_le x)

lemma deltaU_basisVec (n : ℕ) : deltaU (basisVec n) = 0 := by
  refine uLimSeq_eq_of_eventually (norm_nonneg _) (norm_coord_le _) ?_
  filter_upwards [cofinite_mem_freeU (Set.finite_singleton n)] with m hm
  have hmn : m ≠ n := by simpa using hm
  simp [basisVec_apply, hmn]

lemma diag_norm_le (A : LInfty →L[ℂ] LInfty) (n : ℕ) :
    ‖A (basisVec n) n‖ ≤ ‖A‖ := by
  calc ‖A (basisVec n) n‖ ≤ ‖A (basisVec n)‖ := norm_coord_le _ n
    _ ≤ ‖A‖ * ‖basisVec n‖ := A.le_opNorm _
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (norm_indVec_le _) (norm_nonneg A)
    _ = ‖A‖ := mul_one _

/-- The non-nuclear linear functional `u(A) = lim_{n → freeU} (A eₙ)ₙ` on `B(ℓ^∞)`. -/
def uFunc : (LInfty →L[ℂ] LInfty) →ₗ[ℂ] ℂ where
  toFun A := uLimSeq (fun n => A (basisVec n) n)
  map_add' A B :=
    uLimSeq_eq_of_tendsto (add_nonneg (norm_nonneg A) (norm_nonneg B))
      (fun n => (norm_add_le (A (basisVec n) n) (B (basisVec n) n)).trans
        (add_le_add (diag_norm_le A n) (diag_norm_le B n)))
      ((tendsto_uLimSeq (norm_nonneg A) (diag_norm_le A)).add
        (tendsto_uLimSeq (norm_nonneg B) (diag_norm_le B)))
  map_smul' c A :=
    uLimSeq_eq_of_tendsto (mul_nonneg (norm_nonneg c) (norm_nonneg A))
      (fun n => by
        change ‖c * A (basisVec n) n‖ ≤ ‖c‖ * ‖A‖
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (diag_norm_le A n) (norm_nonneg c))
      ((tendsto_uLimSeq (norm_nonneg A) (diag_norm_le A)).const_smul c)

/-! ### Section 4: `uFunc` is not a nuclear functional -/

/-- Test operator `A_W(x)_m = 1_{m ∈ W} (x_m - δ_U(x))` of operator norm at most `2`. -/
def testOp (W : Set ℕ) : LInfty →L[ℂ] LInfty :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        mkLInfty (fun m => if m ∈ W then x m - deltaU x else 0) (C := 2 * ‖x‖) fun m => by
          by_cases hm : m ∈ W
          · simp only [hm, ↓reduceIte]
            have h1 := norm_coord_le x m
            have h2 := norm_deltaU_le x
            linarith [norm_sub_le (x m) (deltaU x)]
          · simp only [hm, ↓reduceIte, norm_zero]; positivity
      map_add' := fun x y => by
        ext m
        change (if m ∈ W then (x m + y m) - deltaU (x + y) else 0) =
          (if m ∈ W then x m - deltaU x else 0) + (if m ∈ W then y m - deltaU y else 0)
        rw [map_add]
        by_cases hm : m ∈ W <;> simp [hm]; ring
      map_smul' := fun c x => by
        ext m
        change (if m ∈ W then c * x m - deltaU (c • x) else 0) =
          c * (if m ∈ W then x m - deltaU x else 0)
        rw [map_smul, smul_eq_mul]
        by_cases hm : m ∈ W <;> simp [hm]; ring }
    2 fun x => norm_le_of_coord (by positivity) fun m => by
      change ‖if m ∈ W then x m - deltaU x else 0‖ ≤ 2 * ‖x‖
      by_cases hm : m ∈ W
      · simp only [hm, ↓reduceIte]
        linarith [norm_sub_le (x m) (deltaU x), norm_coord_le x m, norm_deltaU_le x]
      · simp only [hm, ↓reduceIte, norm_zero]; positivity

lemma norm_testOp_le (W : Set ℕ) : ‖testOp W‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

lemma uFunc_testOp {W : Set ℕ} (hW : W ∈ (freeU : Filter ℕ)) :
    uFunc (testOp W) = 1 := by
  refine uLimSeq_eq_of_eventually (norm_nonneg _) (diag_norm_le _) ?_
  filter_upwards [hW] with n hn
  change (if n ∈ W then basisVec n n - deltaU (basisVec n) else 0) = 1
  simp [hn, basisVec_apply, deltaU_basisVec]

lemma not_isNuclear_uFunc : ¬ IsNuclearFunctional uFunc := by
  rintro ⟨lam, x, f, hsum, hx, hf, hrep⟩
  let S : ℝ := ∑' k : ℕ, ‖lam k‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => norm_nonneg (lam k)
  have htail_tend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ‖lam k‖) atTop (nhds S) :=
    hsum.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ : ∃ K : ℕ, S - ∑ k ∈ Finset.range K, ‖lam k‖ < 1 / 6 := by
    have hev := (Metric.tendsto_atTop.mp htail_tend) (1 / 6) (by norm_num)
    rcases hev with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    have hd := hK K (le_refl K)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  let η : ℝ := 1 / (3 * (1 + S))
  have hη_pos : 0 < η := by positivity
  have hWk : ∀ k : ℕ, {n : ℕ | ‖x k n - deltaU (x k)‖ < η} ∈ (freeU : Filter ℕ) := fun k => by
    have ht : Tendsto (fun n => x k n) (freeU : Filter ℕ) (nhds (deltaU (x k))) :=
      tendsto_uLimSeq (norm_nonneg (x k)) (norm_coord_le (x k))
    have hb : Metric.ball (deltaU (x k)) η ∈ nhds (deltaU (x k)) :=
      Metric.ball_mem_nhds _ hη_pos
    exact Filter.mem_of_superset (ht hb) fun n hn => by
      simpa [Metric.mem_ball, dist_eq_norm] using hn
  let W : Set ℕ := ⋂ k ∈ Finset.range K, {n : ℕ | ‖x k n - deltaU (x k)‖ < η}
  have hW : W ∈ (freeU : Filter ℕ) :=
    (Filter.biInter_finset_mem (Finset.range K)).mpr fun k _ => hWk k
  let A : LInfty →L[ℂ] LInfty := testOp W
  have hAx_small : ∀ k ∈ Finset.range K, ‖A (x k)‖ ≤ η := fun k hk =>
    norm_le_of_coord hη_pos.le fun m => by
      change ‖if m ∈ W then x k m - deltaU (x k) else 0‖ ≤ η
      by_cases hm : m ∈ W
      · simp only [hm, ↓reduceIte]
        have hmk : m ∈ {n : ℕ | ‖x k n - deltaU (x k)‖ < η} :=
          (Set.mem_iInter₂.mp hm) k hk
        exact le_of_lt hmk
      · simp only [hm, ↓reduceIte, norm_zero]; exact hη_pos.le
  let term : ℕ → ℂ := fun k => lam k * f k (A (x k))
  have hterm_le : ∀ k : ℕ, ‖term k‖ ≤ 2 * ‖lam k‖ := fun k => by
    rw [norm_mul]
    have hfA : ‖f k (A (x k))‖ ≤ 2 := by
      calc ‖f k (A (x k))‖ ≤ ‖f k‖ * ‖A (x k)‖ := (f k).le_opNorm _
        _ ≤ 1 * (‖A‖ * ‖x k‖) :=
            mul_le_mul (hf k) (A.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (2 * 1) := by
            gcongr
            · exact norm_testOp_le W
            · exact hx k
        _ = 2 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hfA (norm_nonneg (lam k))]
  have hterm_small : ∀ k ∈ Finset.range K, ‖term k‖ ≤ η * ‖lam k‖ := fun k hk => by
    rw [norm_mul]
    have hfA : ‖f k (A (x k))‖ ≤ η := by
      calc ‖f k (A (x k))‖ ≤ ‖f k‖ * ‖A (x k)‖ := (f k).le_opNorm _
        _ ≤ 1 * η := mul_le_mul (hf k) (hAx_small k hk) (norm_nonneg _) zero_le_one
        _ = η := one_mul η
    linarith [mul_le_mul_of_nonneg_left hfA (norm_nonneg (lam k))]
  have hterm_norm_sum : Summable (fun k => ‖term k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsum.mul_left 2)
  have huA : uFunc A = ∑' k : ℕ, term k := (hrep A).tsum_eq.symm
  have h1 : (1 : ℝ) ≤ ∑' k : ℕ, ‖term k‖ := by
    have hnorm : ‖uFunc A‖ = 1 := by rw [uFunc_testOp hW]; simp
    rw [← hnorm, huA]
    exact norm_tsum_le_tsum_norm hterm_norm_sum
  have hsplit_t : (∑' k : ℕ, ‖term k‖) =
      (∑ k ∈ Finset.range K, ‖term k‖) + ∑' k : ℕ, ‖term (k + K)‖ :=
    (hterm_norm_sum.sum_add_tsum_nat_add K).symm
  have hsplit_l : S = (∑ k ∈ Finset.range K, ‖lam k‖) + ∑' k : ℕ, ‖lam (k + K)‖ :=
    (hsum.sum_add_tsum_nat_add K).symm
  have hhead : ∑ k ∈ Finset.range K, ‖term k‖ < 1 / 3 := by
    have hle1 : ∑ k ∈ Finset.range K, ‖term k‖ ≤ η * ∑ k ∈ Finset.range K, ‖lam k‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hterm_small k hk
    have hle2 : ∑ k ∈ Finset.range K, ‖lam k‖ ≤ S :=
      hsum.sum_le_tsum (Finset.range K) (fun _ _ => norm_nonneg _)
    have hle3 : η * S < 1 / 3 := by
      have hpos : (0 : ℝ) < 3 * (1 + S) := by positivity
      show 1 / (3 * (1 + S)) * S < 1 / 3
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    exact (hle1.trans (mul_le_mul_of_nonneg_left hle2 hη_pos.le)).trans_lt hle3
  have htail : ∑' k : ℕ, ‖term (k + K)‖ < 1 / 3 := by
    have hle1 : ∑' k : ℕ, ‖term (k + K)‖ ≤ 2 * ∑' k : ℕ, ‖lam (k + K)‖ := by
      rw [← tsum_mul_left]
      exact ((hterm_norm_sum.comp_injective (add_left_injective K)).tsum_le_tsum
        (fun k => hterm_le (k + K))
        ((hsum.comp_injective (add_left_injective K)).mul_left 2))
    linarith
  linarith

/-! ### Section 5: Disjoint-indicator row bounds and Kupka-Rosenthal diagonalization -/

lemma row_disjoint_sum_le {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    (r : ℕ) {ι : Type*} (F : Finset ι) (D : ι → Set ℕ)
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i) (D j)) :
    ∑ i ∈ F, ‖B (indVec (D i)) r‖ ≤ M := by
  let θ : ι → ℂ := fun i =>
    if B (indVec (D i)) r = 0 then 0
    else (‖B (indVec (D i)) r‖ : ℂ) / B (indVec (D i)) r
  have hθ_norm : ∀ i : ι, ‖θ i‖ ≤ 1 := fun i => by
    by_cases hz : B (indVec (D i)) r = 0
    · simp [θ, hz]
    · simp [θ, hz]
  have hθ_mul : ∀ i : ι, θ i * B (indVec (D i)) r = (‖B (indVec (D i)) r‖ : ℂ) := fun i => by
    by_cases hz : B (indVec (D i)) r = 0
    · simp [θ, hz]
    · simp [θ, hz, div_mul_cancel₀ _ hz]
  let y : LInfty := ∑ i ∈ F, θ i • indVec (D i)
  have hy_apply : ∀ (s : Finset ι) (m : ℕ),
      (∑ i ∈ s, θ i • indVec (D i)) m = ∑ i ∈ s, θ i * indVec (D i) m := fun s m => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (θ a • indVec (D a)) m + (∑ i ∈ s, θ i • indVec (D i)) m = _
        rw [ih]; rfl
  have hy_norm : ‖y‖ ≤ 1 := by
    refine norm_le_of_coord zero_le_one fun m => ?_
    change ‖(∑ i ∈ F, θ i • indVec (D i)) m‖ ≤ 1
    rw [hy_apply]
    by_cases hex : ∃ i ∈ F, m ∈ D i
    · rcases hex with ⟨i₀, hi₀, hm₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [indVec_apply, hm₀, ↓reduceIte, mul_one]; exact hθ_norm i₀
      · intro j hj hji
        have hmj : m ∉ D j := fun h => (hd i₀ hi₀ j hj hji.symm).le_bot ⟨hm₀, h⟩
        simp [indVec_apply, hmj]
      · intro h; exact absurd hi₀ h
    · push Not at hex
      have hz : ∑ i ∈ F, θ i * indVec (D i) m = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [indVec_apply, hex i hi]
      rw [hz, norm_zero]; exact zero_le_one
  have hBy : B y r = ((∑ i ∈ F, ‖B (indVec (D i)) r‖ : ℝ) : ℂ) := by
    have hmap : B y = ∑ i ∈ F, θ i • B (indVec (D i)) := by simp [y, map_sum, map_smul]
    have hcoord : ∀ s : Finset ι,
        (∑ i ∈ s, θ i • B (indVec (D i))) r = ∑ i ∈ s, θ i * B (indVec (D i)) r := fun s => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (θ a • B (indVec (D a))) r + (∑ i ∈ s, θ i • B (indVec (D i))) r = _
          rw [ih]; rfl
    rw [hmap, hcoord, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hθ_mul i
  have hsum_nn : 0 ≤ ∑ i ∈ F, ‖B (indVec (D i)) r‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnorm_eq : ‖B y r‖ = ∑ i ∈ F, ‖B (indVec (D i)) r‖ := by
    rw [hBy, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
  rw [← hnorm_eq]
  calc ‖B y r‖ ≤ ‖B y‖ := norm_coord_le _ r
    _ ≤ ‖B‖ * ‖y‖ := B.le_opNorm y
    _ ≤ M * 1 := mul_le_mul hB hy_norm (norm_nonneg y) hM
    _ = M := mul_one M

lemma finite_large_entry {B : LInfty →L[ℂ] LInfty} {M δ : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    (hδ : 0 < δ) (r : ℕ) :
    {n : ℕ | δ ≤ ‖B (basisVec n) r‖}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hle : ∑ n ∈ F, ‖B (indVec {n}) r‖ ≤ M :=
    row_disjoint_sum_le hM hB r F (fun n => {n})
      (fun i _ j _ hij => Set.disjoint_singleton.mpr hij)
  have hge : (N : ℝ) * δ ≤ ∑ n ∈ F, ‖B (indVec {n}) r‖ := by
    calc (N : ℝ) * δ = ∑ _n ∈ F, δ := by simp [hFcard]
      _ ≤ ∑ n ∈ F, ‖B (indVec {n}) r‖ := Finset.sum_le_sum fun n hn => hFsub hn
  have hlt : M < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  linarith

/-- Partition any infinite subset of `ℕ` into `R` pairwise disjoint infinite subsets. -/
lemma infinite_partition (I : Set ℕ) (hI : I.Infinite) (R : ℕ) (hR : 0 < R) :
    ∃ part : Fin R → Set ℕ,
      (∀ s : Fin R, part s ⊆ I) ∧
      (∀ s : Fin R, (part s).Infinite) ∧
      (∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → Disjoint (part s₁) (part s₂)) := by
  let enum := Nat.nth (· ∈ I)
  have henum_mem : ∀ k : ℕ, enum k ∈ I := fun k => Nat.nth_mem_of_infinite hI k
  have henum_inj : Function.Injective enum := (Nat.nth_strictMono hI).injective
  let part : Fin R → Set ℕ := fun s => Set.range fun t : ℕ => enum (R * t + s.1)
  refine ⟨part, ?_, ?_, ?_⟩
  · rintro s _ ⟨t, rfl⟩; exact henum_mem _
  · intro s
    refine Set.infinite_range_of_injective fun t₁ t₂ h => ?_
    have heq : R * t₁ = R * t₂ := by linarith [henum_inj h]
    exact Nat.eq_of_mul_eq_mul_left hR heq
  · intro s₁ s₂ hs
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, h2⟩
    have hmod : (R * t₁ + s₁.1) % R = (R * t₂ + s₂.1) % R :=
      congrArg (· % R) (henum_inj h2.symm)
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt s₁.2, Nat.mod_eq_of_lt s₂.2] at hmod
    exact hs (Fin.ext hmod)

/-- Pass-1 pigeonhole: extract an infinite subset `I' ⊆ I` with small sub-indicators. -/
lemma exists_small_subindicator {B : LInfty →L[ℂ] LInfty} {M η : ℝ} (hM : 0 ≤ M)
    (hB : ‖B‖ ≤ M) (hη : 0 < η) (r : ℕ) {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    {I : Set ℕ} (hI : I.Infinite) :
    ∃ I' : Set ℕ, I' ⊆ I ∧ I'.Infinite ∧
      ∀ C : Set ℕ, C ⊆ I' → ‖B (indVec (φ '' C)) r‖ < η := by
  obtain ⟨R, hRgt⟩ := exists_nat_gt (M / η)
  have hR_pos : 0 < R := by
    have hnn : 0 ≤ M / η := div_nonneg hM hη.le
    exact Nat.cast_pos.mp (hnn.trans_lt hRgt)
  obtain ⟨part, hsub, hinf, hdisj⟩ := infinite_partition I hI R hR_pos
  by_contra hall
  push Not at hall
  have hbad : ∀ s : Fin R, ∃ C : Set ℕ, C ⊆ part s ∧ η ≤ ‖B (indVec (φ '' C)) r‖ :=
    fun s => hall (part s) (hsub s) (hinf s)
  let C : Fin R → Set ℕ := fun s => Classical.choose (hbad s)
  have hCsub : ∀ s : Fin R, C s ⊆ part s := fun s => (Classical.choose_spec (hbad s)).1
  have hCge : ∀ s : Fin R, η ≤ ‖B (indVec (φ '' C s)) r‖ :=
    fun s => (Classical.choose_spec (hbad s)).2
  have hDdisj : ∀ s₁ ∈ (Finset.univ : Finset (Fin R)), ∀ s₂ ∈ (Finset.univ : Finset (Fin R)),
      s₁ ≠ s₂ → Disjoint (φ '' C s₁) (φ '' C s₂) := by
    intro s₁ _ s₂ _ hs
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx := hφ heq; subst hx
    exact (hdisj s₁ s₂ hs).le_bot ⟨hCsub s₁ hx₁, hCsub s₂ hx₂⟩
  have hle := row_disjoint_sum_le hM hB r Finset.univ (fun s => φ '' C s) hDdisj
  have hge : (R : ℝ) * η ≤ ∑ s : Fin R, ‖B (indVec (φ '' C s)) r‖ := by
    calc (R : ℝ) * η = ∑ _s : Fin R, η := by simp
      _ ≤ ∑ s : Fin R, ‖B (indVec (φ '' C s)) r‖ := Finset.sum_le_sum fun s _ => hCge s
  have hlt : M < (R : ℝ) * η := (div_lt_iff₀ hη).mp hRgt
  linarith

/-- Finitely additive total variation of `C ↦ B (indVec (φ '' C)) r` over subsets of `E ⊆ ℕ`. -/
def rowVar (B : LInfty →L[ℂ] LInfty) (φ : ℕ → ℕ) (r : ℕ) (E : Set ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℕ) (C : Fin k → Set ℕ),
    (∀ i : Fin k, C i ⊆ E) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j)) ∧
    v = ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖}

lemma rowVar_bddAbove {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) (E : Set ℕ) :
    BddAbove {v : ℝ | ∃ (k : ℕ) (C : Fin k → Set ℕ),
      (∀ i : Fin k, C i ⊆ E) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j)) ∧
      v = ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖} := by
  refine ⟨M, ?_⟩
  rintro _ ⟨k, C, -, hd, rfl⟩
  refine row_disjoint_sum_le hM hB r Finset.univ (fun i => φ '' C i) ?_
  intro i _ j _ hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  cases hφ heq
  exact (hd i j hij).le_bot ⟨hx, hy⟩

lemma rowVar_nonempty (B : LInfty →L[ℂ] LInfty) (φ : ℕ → ℕ) (r : ℕ) (E : Set ℕ) :
    {v : ℝ | ∃ (k : ℕ) (C : Fin k → Set ℕ),
      (∀ i : Fin k, C i ⊆ E) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j)) ∧
      v = ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖}.Nonempty :=
  ⟨0, 0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

lemma rowVar_le_M {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) (E : Set ℕ) :
    rowVar B φ r E ≤ M := by
  refine csSup_le (rowVar_nonempty B φ r E) ?_
  rintro _ ⟨k, C, -, hd, rfl⟩
  refine row_disjoint_sum_le hM hB r Finset.univ (fun i => φ '' C i) ?_
  intro i _ j _ hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  cases hφ heq
  exact (hd i j hij).le_bot ⟨hx, hy⟩

lemma norm_le_rowVar {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) {C E : Set ℕ} (hCE : C ⊆ E) :
    ‖B (indVec (φ '' C)) r‖ ≤ rowVar B φ r E :=
  le_csSup (rowVar_bddAbove hM hB hφ r E)
    ⟨1, fun _ => C, fun _ => hCE, fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩

lemma rowVar_mono {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) {E₁ E₂ : Set ℕ} (h : E₁ ⊆ E₂) :
    rowVar B φ r E₁ ≤ rowVar B φ r E₂ := by
  refine csSup_le (rowVar_nonempty B φ r E₁) ?_
  rintro _ ⟨k, C, hC, hd, rfl⟩
  exact le_csSup (rowVar_bddAbove hM hB hφ r E₂) ⟨k, C, fun i => (hC i).trans h, hd, rfl⟩

lemma rowVar_disjoint_add_le {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) {E₁ E₂ : Set ℕ} (hd12 : Disjoint E₁ E₂) :
    rowVar B φ r E₁ + rowVar B φ r E₂ ≤ rowVar B φ r (E₁ ∪ E₂) := by
  have hstep : ∀ v₁ ∈ {v : ℝ | ∃ (k : ℕ) (C : Fin k → Set ℕ),
      (∀ i : Fin k, C i ⊆ E₁) ∧ (∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j)) ∧
      v = ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖},
      ∀ v₂ ∈ {v : ℝ | ∃ (k : ℕ) (C : Fin k → Set ℕ),
      (∀ i : Fin k, C i ⊆ E₂) ∧ (∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j)) ∧
      v = ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖},
      v₁ + v₂ ≤ rowVar B φ r (E₁ ∪ E₂) := by
    rintro _ ⟨k₁, C₁, hC₁, hd₁, rfl⟩ _ ⟨k₂, C₂, hC₂, hd₂, rfl⟩
    let C : Fin (k₁ + k₂) → Set ℕ := Fin.addCases C₁ C₂
    refine le_csSup (rowVar_bddAbove hM hB hφ r (E₁ ∪ E₂)) ⟨k₁ + k₂, C, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left i₁ => simpa [C] using (hC₁ i₁).trans Set.subset_union_left
      | right i₂ => simpa [C] using (hC₂ i₂).trans Set.subset_union_right
    · intro i j hij
      induction i using Fin.addCases with
      | left i₁ =>
          induction j using Fin.addCases with
          | left j₁ =>
              simp only [C, Fin.addCases_left]
              exact hd₁ i₁ j₁ fun h => hij (h ▸ rfl)
          | right j₂ =>
              simp only [C, Fin.addCases_left, Fin.addCases_right]
              exact hd12.mono (hC₁ i₁) (hC₂ j₂)
      | right i₂ =>
          induction j using Fin.addCases with
          | left j₁ =>
              simp only [C, Fin.addCases_left, Fin.addCases_right]
              exact hd12.symm.mono (hC₂ i₂) (hC₁ j₁)
          | right j₂ =>
              simp only [C, Fin.addCases_right]
              exact hd₂ i₂ j₂ fun h => hij (h ▸ rfl)
    · rw [Fin.sum_univ_add]; simp [C]
  have h1 : rowVar B φ r E₁ ≤ rowVar B φ r (E₁ ∪ E₂) - rowVar B φ r E₂ := by
    refine csSup_le (rowVar_nonempty B φ r E₁) fun v₁ hv₁ => ?_
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (rowVar_nonempty B φ r E₂) fun v₂ hv₂ => ?_
    rw [le_sub_iff_add_le, add_comm]; exact hstep v₁ hv₁ v₂ hv₂
  linarith

lemma rowVar_union_le {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) (E₁ E₂ : Set ℕ) :
    rowVar B φ r (E₁ ∪ E₂) ≤ rowVar B φ r E₁ + rowVar B φ r E₂ := by
  refine csSup_le (rowVar_nonempty B φ r (E₁ ∪ E₂)) ?_
  rintro _ ⟨k, C, hC, hd, rfl⟩
  let C₁ : Fin k → Set ℕ := fun i => C i ∩ E₁
  let C₂ : Fin k → Set ℕ := fun i => C i ∩ (E₂ \ E₁)
  have hsplit : ∀ i : Fin k, ‖B (indVec (φ '' C i)) r‖ ≤
      ‖B (indVec (φ '' C₁ i)) r‖ + ‖B (indVec (φ '' C₂ i)) r‖ := fun i => by
    have hunion : C i = C₁ i ∪ C₂ i := by
      ext x; simp only [C₁, C₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      constructor
      · intro hx
        rcases hC i hx with h1 | h2
        · exact Or.inl ⟨hx, h1⟩
        · by_cases h1 : x ∈ E₁
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, h2, h1⟩
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    have hdisj : Disjoint (φ '' C₁ i) (φ '' C₂ i) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      cases hφ heq
      exact hy.2.2 hx.2
    have himg : φ '' C i = φ '' C₁ i ∪ φ '' C₂ i := by rw [hunion, Set.image_union]
    rw [himg, indVec_disjoint_union hdisj, map_add]
    exact norm_add_le (B (indVec (φ '' C₁ i)) r) (B (indVec (φ '' C₂ i)) r)
  have hsum : ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖ ≤
      (∑ i : Fin k, ‖B (indVec (φ '' C₁ i)) r‖) +
        ∑ i : Fin k, ‖B (indVec (φ '' C₂ i)) r‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hsplit i
  have hle1 : ∑ i : Fin k, ‖B (indVec (φ '' C₁ i)) r‖ ≤ rowVar B φ r E₁ :=
    le_csSup (rowVar_bddAbove hM hB hφ r E₁)
      ⟨k, C₁, fun _ => Set.inter_subset_right,
        fun i j hij => (hd i j hij).mono Set.inter_subset_left Set.inter_subset_left, rfl⟩
  have hle2 : ∑ i : Fin k, ‖B (indVec (φ '' C₂ i)) r‖ ≤ rowVar B φ r E₂ :=
    le_csSup (rowVar_bddAbove hM hB hφ r E₂)
      ⟨k, C₂, fun _ => Set.inter_subset_right.trans Set.sdiff_subset,
        fun i j hij => (hd i j hij).mono Set.inter_subset_left Set.inter_subset_left, rfl⟩
  linarith

lemma rowVar_singleton_le {B : LInfty →L[ℂ] LInfty} (φ : ℕ → ℕ) (r c : ℕ) :
    rowVar B φ r {c} ≤ ‖B (basisVec (φ c)) r‖ := by
  refine csSup_le (rowVar_nonempty B φ r {c}) ?_
  rintro _ ⟨k, C, hC, hd, rfl⟩
  by_cases hex : ∃ i : Fin k, (C i).Nonempty
  · rcases hex with ⟨i₀, x₀, hx₀⟩
    have hx₀c : x₀ = c := hC i₀ hx₀
    subst hx₀c
    have hCi₀ : C i₀ = {x₀} :=
      Set.Subset.antisymm (hC i₀) (Set.singleton_subset_iff.mpr hx₀)
    rw [Finset.sum_eq_single i₀]
    · have himg : φ '' C i₀ = {φ x₀} := by rw [hCi₀, Set.image_singleton]
      rw [himg]; exact le_refl _
    · intro j _ hji
      have hCj : C j = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]
        intro hy
        have hyx : y = x₀ := hC j hy
        subst hyx
        exact (hd i₀ j hji.symm).le_bot ⟨hx₀, hy⟩
      have hz : indVec (φ '' C j) = 0 := by ext m; simp [hCj, indVec_apply]
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · have hz : ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hCi : C i = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h => hex ⟨i, h⟩
      have hv : indVec (φ '' C i) = 0 := by ext m; simp [hCi, indVec_apply]
      simp [hv]
    rw [hz]; exact norm_nonneg _

lemma rowVar_finset_le {B : LInfty →L[ℂ] LInfty} {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) (r : ℕ) (F : Finset ℕ) :
    rowVar B φ r (F : Set ℕ) ≤ ∑ c ∈ F, ‖B (basisVec (φ c)) r‖ := by
  induction F using Finset.induction_on with
  | empty =>
      have h0 : rowVar B φ r ∅ ≤ 0 := by
        refine csSup_le (rowVar_nonempty B φ r ∅) ?_
        rintro _ ⟨k, C, hC, -, rfl⟩
        have hz : ∑ i : Fin k, ‖B (indVec (φ '' C i)) r‖ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hCi : C i = ∅ := Set.subset_eq_empty (hC i) rfl
          have hv : indVec (φ '' C i) = 0 := by ext m; simp [hCi, indVec_apply]
          simp [hv]
        linarith
      simpa using h0
  | insert a F ha ih =>
      have hunion : ((insert a F : Finset ℕ) : Set ℕ) = {a} ∪ (F : Set ℕ) := by
        ext x; simp
      rw [hunion, Finset.sum_insert ha]
      exact (rowVar_union_le hM hB hφ r {a} (F : Set ℕ)).trans
        (add_le_add (rowVar_singleton_le φ r a) ih)

/-- Kupka-Rosenthal subsequence extraction: given uniformly bounded operators `op b` with small
values on earlier basis vectors `basisVec (φ c)` (`c < b`), every infinite set contains an infinite
subset `L'` with `rowVar (op b) φ r (L' \ {b}) ≤ η` for all `b ∈ L'`. -/
lemma kupka_rosenthal {op : ℕ → LInfty →L[ℂ] LInfty} {M η : ℝ} (hM : 0 ≤ M)
    (hop : ∀ b : ℕ, ‖op b‖ ≤ M) (hη : 0 < η) {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    (hprev : ∀ b c : ℕ, c < b → ‖op b (basisVec (φ c))‖ ≤ η / (2 * ((b : ℝ) + 1)))
    (r : ℕ) {H : Set ℕ} (hH : H.Infinite) :
    ∃ H' : Set ℕ, H' ⊆ H ∧ H'.Infinite ∧
      ∀ b ∈ H', rowVar (op b) φ r (H' \ {b}) ≤ η := by
  have hstep : ∀ m : ℕ, ∀ L : Set ℕ, L.Infinite →
      (∀ b ∈ L, rowVar (op b) φ r (L \ {b}) ≤ (m : ℝ) * (η / 2)) →
      ∃ L' : Set ℕ, L' ⊆ L ∧ L'.Infinite ∧
        ∀ b ∈ L', rowVar (op b) φ r (L' \ {b}) ≤ η := by
    intro m
    induction m with
    | zero =>
        intro L hL hbd
        exact ⟨L, Set.Subset.rfl, hL, fun b hb => (hbd b hb).trans (by simpa using hη.le)⟩
    | succ m ih =>
        intro L hL hbd
        by_cases hle1 : m = 0 ∨ m = 1
        · refine ⟨L, Set.Subset.rfl, hL, fun b hb => (hbd b hb).trans ?_⟩
          rcases hle1 with rfl | rfl <;> push_cast <;> linarith
        · by_cases hex : ∃ L₁ : Set ℕ, L₁ ⊆ L ∧ L₁.Infinite ∧
              ∀ b ∈ L₁, rowVar (op b) φ r (L₁ \ {b}) ≤ (m : ℝ) * (η / 2)
          · rcases hex with ⟨L₁, hL₁sub, hL₁inf, hL₁bd⟩
            obtain ⟨L', hL'sub, hL'inf, hL'bd⟩ := ih L₁ hL₁inf hL₁bd
            exact ⟨L', hL'sub.trans hL₁sub, hL'inf, hL'bd⟩
          · have hbig : ∀ P : Set ℕ, P ⊆ L → P.Infinite →
                ∃ b ∈ P, (m : ℝ) * (η / 2) < rowVar (op b) φ r (P \ {b}) := by
              intro P hPL hPinf
              by_contra hno
              push Not at hno
              exact hex ⟨P, hPL, hPinf, hno⟩
            have hsplit : ∀ (Q : Set ℕ) (bound : ℕ), Q ⊆ L → Q.Infinite →
                ∃ (b : ℕ) (Q' : Set ℕ), bound ≤ b ∧ b ∈ Q ∧ Q' ⊆ Q ∧ Q'.Infinite ∧
                  rowVar (op b) φ r Q' ≤ η / 2 := by
              intro Q bound hQL hQinf
              let Qt : Set ℕ := Q \ Set.Iio bound
              have hQt_inf : Qt.Infinite := hQinf.sdiff (Set.finite_Iio bound)
              have hQt_sub : Qt ⊆ Q := Set.sdiff_subset
              obtain ⟨part, hpsub, hpinf, hpdisj⟩ := infinite_partition Qt hQt_inf 2 (by norm_num)
              let P₀ := part 0
              let Q' := part 1
              have hP₀L : P₀ ⊆ L := (hpsub 0).trans (hQt_sub.trans hQL)
              obtain ⟨b, hbP₀, hbbig⟩ := hbig P₀ hP₀L (hpinf 0)
              have hbQt : b ∈ Qt := hpsub 0 hbP₀
              have hbQ : b ∈ Q := hQt_sub hbQt
              have hbge : bound ≤ b := not_lt.mp hbQt.2
              have hdisj : Disjoint (P₀ \ {b}) Q' :=
                (hpdisj 0 1 (by intro h; cases h)).mono_left Set.sdiff_subset
              have hunion_sub : (P₀ \ {b}) ∪ Q' ⊆ L \ {b} := by
                rintro x (⟨hxP, hxb⟩ | hxQ')
                · exact ⟨hP₀L hxP, hxb⟩
                · refine ⟨hQL (hQt_sub (hpsub 1 hxQ')), ?_⟩
                  intro hxb
                  rw [Set.mem_singleton_iff] at hxb; subst hxb
                  exact (hpdisj 0 1 (by intro h; cases h)).le_bot ⟨hbP₀, hxQ'⟩
              have hadd : rowVar (op b) φ r (P₀ \ {b}) + rowVar (op b) φ r Q' ≤
                  ((m + 1 : ℕ) : ℝ) * (η / 2) :=
                (rowVar_disjoint_add_le hM (hop b) hφ r hdisj).trans
                  ((rowVar_mono hM (hop b) hφ r hunion_sub).trans (hbd b (hQL hbQ)))
              have hQ'le : rowVar (op b) φ r Q' ≤ η / 2 := by push_cast at hadd; linarith
              exact ⟨b, Q', hbge, hbQ, (hpsub 1).trans hQt_sub, hpinf 1, hQ'le⟩
            let state : ℕ → {p : ℕ × Set ℕ // p.2 ⊆ L ∧ p.2.Infinite} :=
              Nat.rec
                (let s0 := hsplit L 0 Set.Subset.rfl hL
                 let b0 := Classical.choose s0
                 let Q1 := Classical.choose (Classical.choose_spec s0)
                 have hs0 := Classical.choose_spec (Classical.choose_spec s0)
                 ⟨(b0, Q1), hs0.2.2.1, hs0.2.2.2.1⟩)
                fun _ prev =>
                  let sk := hsplit prev.1.2 (prev.1.1 + 1) prev.2.1 prev.2.2
                  let bk := Classical.choose sk
                  let Qnext := Classical.choose (Classical.choose_spec sk)
                  have hsk := Classical.choose_spec (Classical.choose_spec sk)
                  ⟨(bk, Qnext), hsk.2.2.1.trans prev.2.1, hsk.2.2.2.1⟩
            let bseq : ℕ → ℕ := fun k => (state k).1.1
            let Qseq : ℕ → Set ℕ := fun k => (state k).1.2
            have hb_mem : ∀ k : ℕ, bseq k ∈ L := by
              intro k; cases k with
              | zero =>
                  exact (Classical.choose_spec
                    (Classical.choose_spec (hsplit L 0 Set.Subset.rfl hL))).2.1
              | succ k =>
                  have hsk := Classical.choose_spec (Classical.choose_spec
                    (hsplit (state k).1.2 ((state k).1.1 + 1) (state k).2.1 (state k).2.2))
                  exact (state k).2.1 hsk.2.1
            have hb_step : ∀ k : ℕ, bseq k < bseq (k + 1) := fun k => by
              have hsk := Classical.choose_spec (Classical.choose_spec
                (hsplit (state k).1.2 ((state k).1.1 + 1) (state k).2.1 (state k).2.2))
              exact Nat.lt_of_succ_le hsk.1
            have hb_mono : StrictMono bseq := strictMono_nat_of_lt_succ hb_step
            have hQ_anti : ∀ k : ℕ, Qseq (k + 1) ⊆ Qseq k := fun k =>
              (Classical.choose_spec (Classical.choose_spec
                (hsplit (state k).1.2 ((state k).1.1 + 1) (state k).2.1 (state k).2.2))).2.2.1
            have hb_in_Q : ∀ k : ℕ, bseq (k + 1) ∈ Qseq k := fun k =>
              (Classical.choose_spec (Classical.choose_spec
                (hsplit (state k).1.2 ((state k).1.1 + 1) (state k).2.1 (state k).2.2))).2.1
            have hQ_tail : ∀ k l : ℕ, k < l → bseq l ∈ Qseq k := by
              intro k l hkl
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkl
              clear hkl
              induction d with
              | zero => simpa using hb_in_Q k
              | succ d ihd =>
                  have hmem : bseq (k + d + 2) ∈ Qseq (k + d + 1) := hb_in_Q (k + d + 1)
                  have hsub : ∀ m : ℕ, Qseq (k + m + 1) ⊆ Qseq k := fun m => by
                    induction m with
                    | zero => exact hQ_anti k
                    | succ m ih2 => exact (hQ_anti (k + m + 1)).trans ih2
                  have hsub' := hsub d
                  simpa [Nat.add_assoc] using hsub' hmem
            have hQ_small : ∀ k : ℕ, rowVar (op (bseq k)) φ r (Qseq k) ≤ η / 2 := by
              intro k; cases k with
              | zero =>
                  exact (Classical.choose_spec
                    (Classical.choose_spec (hsplit L 0 Set.Subset.rfl hL))).2.2.2.2
              | succ k =>
                  exact (Classical.choose_spec (Classical.choose_spec
                    (hsplit (state k).1.2 ((state k).1.1 + 1)
                      (state k).2.1 (state k).2.2))).2.2.2.2
            let L' : Set ℕ := Set.range bseq
            refine ⟨L', ?_, Set.infinite_range_of_injective hb_mono.injective, ?_⟩
            · rintro _ ⟨k, rfl⟩; exact hb_mem k
            · rintro _ ⟨k, rfl⟩
              let Fprev : Finset ℕ := (Finset.range k).image bseq
              have hsub : L' \ {bseq k} ⊆ (Fprev : Set ℕ) ∪ Qseq k := by
                rintro _ ⟨⟨l, rfl⟩, hne⟩
                rcases lt_trichotomy l k with hlt | rfl | hgt
                · exact Or.inl (Finset.mem_coe.mpr
                    (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hlt, rfl⟩))
                · exact absurd rfl hne
                · exact Or.inr (hQ_tail k l hgt)
              have hprev_le : rowVar (op (bseq k)) φ r (Fprev : Set ℕ) ≤ η / 2 := by
                have h1 := rowVar_finset_le hM (hop (bseq k)) hφ r Fprev
                have h2 : ∑ c ∈ Fprev, ‖op (bseq k) (basisVec (φ c)) r‖ ≤
                    ∑ _c ∈ Fprev, (η / (2 * ((bseq k : ℝ) + 1))) := by
                  refine Finset.sum_le_sum fun c hc => ?_
                  rcases Finset.mem_image.mp hc with ⟨l, hl, rfl⟩
                  exact (norm_coord_le _ r).trans
                    (hprev (bseq k) (bseq l) (hb_mono (Finset.mem_range.mp hl)))
                have hcard : (Fprev.card : ℝ) ≤ (bseq k : ℝ) := by
                  have hc1 : Fprev.card ≤ k :=
                    Finset.card_image_le.trans (by simp)
                  have hc2 : k ≤ bseq k := hb_mono.id_le k
                  exact_mod_cast hc1.trans hc2
                have h3 : ∑ _c ∈ Fprev, (η / (2 * ((bseq k : ℝ) + 1))) ≤ η / 2 := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  have hpos : (0 : ℝ) < (bseq k : ℝ) + 1 := by positivity
                  have hpos2 : (0 : ℝ) < 2 * ((bseq k : ℝ) + 1) := by positivity
                  rw [mul_div_assoc', div_le_div_iff₀ hpos2 (by norm_num)]
                  nlinarith
                exact h1.trans (h2.trans h3)
              calc rowVar (op (bseq k)) φ r (L' \ {bseq k})
                  ≤ rowVar (op (bseq k)) φ r ((Fprev : Set ℕ) ∪ Qseq k) :=
                    rowVar_mono hM (hop (bseq k)) hφ r hsub
                _ ≤ rowVar (op (bseq k)) φ r (Fprev : Set ℕ) +
                      rowVar (op (bseq k)) φ r (Qseq k) :=
                    rowVar_union_le hM (hop (bseq k)) hφ r _ _
                _ ≤ η / 2 + η / 2 := add_le_add hprev_le (hQ_small k)
                _ = η := add_halves η
  obtain ⟨m, hm⟩ := exists_nat_gt (M / (η / 2))
  refine hstep m H hH fun b _ => (rowVar_le_M hM (hop b) hφ r _).trans ?_
  have hlt : M < (m : ℝ) * (η / 2) := (div_lt_iff₀ (half_pos hη)).mp hm
  exact hlt.le

/-! ### Section 6: Continuity of `uFunc` on every totally bounded set in `B_pc(ℓ^∞)` -/

lemma eval_totallyBounded {T : Set (LInfty →L[ℂ] LInfty)}
    (hT : @TotallyBounded (LInfty →L[ℂ] LInfty)
      (UniformSpace.comap (fun (A : LInfty →L[ℂ] LInfty) (y : LInfty) => A y)
        (Pi.uniformSpace fun _ : LInfty => LInfty)) T)
    (x : LInfty) :
    TotallyBounded ((fun A : LInfty →L[ℂ] LInfty => A x) '' T) := by
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  have hent : {q : LInfty × LInfty | dist q.1 q.2 < δ} ∈ uniformity LInfty :=
    Metric.dist_mem_uniformity hδ
  have hpi : {p : (LInfty → LInfty) × (LInfty → LInfty) | dist (p.1 x) (p.2 x) < δ} ∈
      @uniformity (LInfty → LInfty) (Pi.uniformSpace fun _ : LInfty => LInfty) :=
    (Pi.uniformContinuous_proj (fun _ : LInfty => LInfty) x) hent
  have hcom : {p : (LInfty →L[ℂ] LInfty) × (LInfty →L[ℂ] LInfty) | dist (p.1 x) (p.2 x) < δ} ∈
      @uniformity (LInfty →L[ℂ] LInfty)
        (UniformSpace.comap (fun (A : LInfty →L[ℂ] LInfty) (y : LInfty) => A y)
          (Pi.uniformSpace fun _ : LInfty => LInfty)) := by
    rw [uniformity_comap]
    exact Filter.preimage_mem_comap hpi
  obtain ⟨t, htfin, hcov⟩ := hT _ hcom
  refine ⟨(fun A : LInfty →L[ℂ] LInfty => A x) '' t, htfin.image _, ?_⟩
  rintro _ ⟨A, hAT, rfl⟩
  have hm := hcov hAT
  rw [Set.mem_iUnion₂] at hm
  rcases hm with ⟨C, hCt, hAC⟩
  rw [Set.mem_iUnion₂]
  refine ⟨C x, ⟨C, hCt, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  have hd : dist (A x) (C x) < δ := hAC
  rwa [dist_comm] at hd

lemma uniform_norm_bound {S : Set (LInfty →L[ℂ] LInfty)}
    (hS : ∀ x : LInfty, TotallyBounded ((fun B : LInfty →L[ℂ] LInfty => B x) '' S)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ B ∈ S, ‖B‖ ≤ M := by
  let fam : S → (LInfty →L[ℂ] LInfty) := fun b => b.1
  have hpt : ∀ x : LInfty, ∃ C : ℝ, ∀ b : S, ‖fam b x‖ ≤ C := fun x => by
    obtain ⟨C, hC⟩ := (hS x).isBounded.exists_norm_le
    exact ⟨C, fun b => hC (b.1 x) ⟨b.1, b.2, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨max 1 C, le_max_left 1 C, fun B hB => (hC ⟨B, hB⟩).trans (le_max_right 1 C)⟩

lemma not_totallyBounded_of_separated {E : Set LInfty} {g : ℕ → LInfty} {δ : ℝ}
    (hδ : 0 < δ) (hmem : ∀ p : ℕ, g p ∈ E) (hsep : ∀ p q : ℕ, p < q → δ < ‖g p - g q‖) :
    ¬ TotallyBounded E := by
  intro htb
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp htb (δ / 2) (half_pos hδ)
  have hpick : ∀ p : ℕ, ∃ z ∈ t, g p ∈ Metric.ball z (δ / 2) := fun p => by
    have hm := hcov (hmem p)
    simpa using hm
  let zof : ℕ → t := fun p =>
    ⟨Classical.choose (hpick p), (Classical.choose_spec (hpick p)).1⟩
  have : Finite t := htfin
  obtain ⟨p, q, hpq, heq⟩ := Finite.exists_ne_map_eq_of_infinite zof
  have hdist : ∀ k : ℕ, dist (g k) (zof k).1 < δ / 2 := fun k =>
    Metric.mem_ball.mp (Classical.choose_spec (hpick k)).2
  have hclose : ‖g p - g q‖ < δ := by
    rw [← dist_eq_norm]
    have htr := dist_triangle_right (g p) (g q) (zof p).1
    have hdq : dist (g q) (zof p).1 < δ / 2 := by rw [heq]; exact hdist q
    linarith [hdist p]
  rcases lt_trichotomy p q with hlt | h | hgt
  · linarith [hsep p q hlt]
  · exact hpq h
  · rw [norm_sub_rev] at hclose; linarith [hsep q p hgt]

lemma absurd_of_pointwise_small_large_uFunc {S : Set (LInfty →L[ℂ] LInfty)}
    (hS_tb : ∀ x : LInfty, TotallyBounded ((fun B : LInfty →L[ℂ] LInfty => B x) '' S))
    {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ (F : Finset LInfty) (δ : ℝ), 0 < δ →
      ∃ B ∈ S, (∀ x ∈ F, ‖B x‖ < δ) ∧ ε ≤ ‖uFunc B‖) : False := by
  obtain ⟨M, hM1, hM⟩ := uniform_norm_bound hS_tb
  have hM0 : 0 ≤ M := by linarith
  -- Step 1: Inductive construction of (B_k, n_k)
  have hnext : ∀ (k : ℕ) (prev : Fin k → ℕ),
      ∃ (B : LInfty →L[ℂ] LInfty) (n : ℕ),
        B ∈ S ∧
        (∀ i : Fin k, ‖B (basisVec (prev i))‖ < ε / (20 * ((k : ℝ) + 1))) ∧
        (∀ i : Fin k, prev i < n) ∧
        (9 / 10 : ℝ) * ε < ‖B (basisVec n) n‖ ∧
        (∀ i : Fin k, ‖B (basisVec n) (prev i)‖ < ε / 10) := by
    intro k prev
    let F : Finset LInfty := Finset.univ.image fun i : Fin k => basisVec (prev i)
    have hδ : 0 < ε / (20 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨B, hBS, hBF, hBu⟩ := hbad F _ hδ
    have hE_diag : {n : ℕ | (9 / 10 : ℝ) * ε < ‖B (basisVec n) n‖} ∈ (freeU : Filter ℕ) := by
      have ht : Tendsto (fun n => ‖B (basisVec n) n‖) (freeU : Filter ℕ) (nhds ‖uFunc B‖) :=
        (tendsto_uLimSeq (norm_nonneg B) (diag_norm_le B)).norm
      have hgt : (9 / 10 : ℝ) * ε < ‖uFunc B‖ := by linarith
      exact ht (Ioi_mem_nhds hgt)
    have hE_gt : ∀ i : Fin k, {n : ℕ | prev i < n} ∈ (freeU : Filter ℕ) := fun i => by
      have hsub : (Set.Iic (prev i))ᶜ ⊆ {n : ℕ | prev i < n} := fun n hn =>
        not_le.mp (show ¬ n ≤ prev i from hn)
      exact Filter.mem_of_superset (cofinite_mem_freeU (Set.finite_Iic (prev i))) hsub
    have hE_off : ∀ i : Fin k,
        {n : ℕ | ‖B (basisVec n) (prev i)‖ < ε / 10} ∈ (freeU : Filter ℕ) := fun i => by
      have hfin := finite_large_entry hM0 (hM B hBS) (show 0 < ε / 10 by positivity) (prev i)
      exact Filter.mem_of_superset (cofinite_mem_freeU hfin) fun n hn =>
        not_le.mp (show ¬ ε / 10 ≤ ‖B (basisVec n) (prev i)‖ from hn)
    have hall_mem : ({n : ℕ | (9 / 10 : ℝ) * ε < ‖B (basisVec n) n‖} ∩
        (⋂ i ∈ (Finset.univ : Finset (Fin k)), {n : ℕ | prev i < n}) ∩
        (⋂ i ∈ (Finset.univ : Finset (Fin k)),
          {n : ℕ | ‖B (basisVec n) (prev i)‖ < ε / 10})) ∈ (freeU : Filter ℕ) :=
      Filter.inter_mem
        (Filter.inter_mem hE_diag ((Filter.biInter_finset_mem _).mpr fun i _ => hE_gt i))
        ((Filter.biInter_finset_mem _).mpr fun i _ => hE_off i)
    obtain ⟨n, ⟨⟨hnd, hngt⟩, hnoff⟩⟩ := Filter.nonempty_of_mem hall_mem
    refine ⟨B, n, hBS, ?_, ?_, hnd, ?_⟩
    · intro i; exact hBF _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · intro i; exact (Set.mem_iInter₂.mp hngt) i (Finset.mem_univ i)
    · intro i; exact (Set.mem_iInter₂.mp hnoff) i (Finset.mem_univ i)
  let stepB : ∀ (k : ℕ), (Fin k → ℕ) → (LInfty →L[ℂ] LInfty) :=
    fun k prev => Classical.choose (hnext k prev)
  let stepN : ∀ (k : ℕ), (Fin k → ℕ) → ℕ :=
    fun k prev => Classical.choose (Classical.choose_spec (hnext k prev))
  have hstep_spec : ∀ (k : ℕ) (prev : Fin k → ℕ),
      stepB k prev ∈ S ∧
      (∀ i : Fin k, ‖stepB k prev (basisVec (prev i))‖ < ε / (20 * ((k : ℝ) + 1))) ∧
      (∀ i : Fin k, prev i < stepN k prev) ∧
      (9 / 10 : ℝ) * ε < ‖stepB k prev (basisVec (stepN k prev)) (stepN k prev)‖ ∧
      (∀ i : Fin k, ‖stepB k prev (basisVec (stepN k prev)) (prev i)‖ < ε / 10) :=
    fun k prev => Classical.choose_spec (Classical.choose_spec (hnext k prev))
  let prevN : ∀ k : ℕ, Fin k → ℕ :=
    Nat.rec Fin.elim0 fun k ih => Fin.snoc ih (stepN k ih)
  have hprev_succ : ∀ (k : ℕ) (i : Fin k), prevN (k + 1) i.castSucc = prevN k i :=
    fun k i => @Fin.snoc_castSucc k (fun _ => ℕ) (stepN k (prevN k)) (prevN k) i
  have hprev_last : ∀ k : ℕ, prevN (k + 1) (Fin.last k) = stepN k (prevN k) :=
    fun k => @Fin.snoc_last k (fun _ => ℕ) (stepN k (prevN k)) (prevN k)
  let Bseq : ℕ → LInfty →L[ℂ] LInfty := fun k => stepB k (prevN k)
  let nseq : ℕ → ℕ := fun k => stepN k (prevN k)
  have hprev_eq : ∀ (i k : ℕ) (hik : i < k), prevN k ⟨i, hik⟩ = nseq i := by
    intro i k hik
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hik
    have haux : ∀ m : ℕ, prevN (i + m + 1) ⟨i, by omega⟩ = nseq i := fun m => by
      induction m with
      | zero => exact hprev_last i
      | succ m ihm => exact (hprev_succ (i + m + 1) ⟨i, by omega⟩).trans ihm
    exact haux d
  have hB_mem : ∀ k : ℕ, Bseq k ∈ S := fun k => (hstep_spec k (prevN k)).1
  have hB_prev : ∀ i k : ℕ, i < k →
      ‖Bseq k (basisVec (nseq i))‖ < ε / (20 * ((k : ℝ) + 1)) := fun i k hik => by
    rw [← hprev_eq i k hik]; exact (hstep_spec k (prevN k)).2.1 ⟨i, hik⟩
  have hn_mono : StrictMono nseq := fun i k hik => by
    rw [← hprev_eq i k hik]; exact (hstep_spec k (prevN k)).2.2.1 ⟨i, hik⟩
  have hB_diag : ∀ k : ℕ, (9 / 10 : ℝ) * ε < ‖Bseq k (basisVec (nseq k)) (nseq k)‖ :=
    fun k => (hstep_spec k (prevN k)).2.2.2.1
  have hB_off : ∀ i k : ℕ, i < k →
      ‖Bseq k (basisVec (nseq k)) (nseq i)‖ < ε / 10 := fun i k hik => by
    rw [← hprev_eq i k hik]; exact (hstep_spec k (prevN k)).2.2.2.2 ⟨i, hik⟩
  -- Step 2: Pass-1 diagonalization (diagonal tail smallness)
  let pass1 : ℕ → {J : Set ℕ // J.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun _ ih =>
      let ta := Nat.find ih.2.nonempty
      let ex := exists_small_subindicator hM0 (hM (Bseq ta) (hB_mem ta))
        (show 0 < ε / 10 by positivity) (nseq ta) hn_mono.injective
        (ih.2.sdiff (Set.finite_Iic ta))
      ⟨Classical.choose ex, (Classical.choose_spec ex).2.1⟩
  let tseq : ℕ → ℕ := fun a => Nat.find (pass1 a).2.nonempty
  have hpass1_sub : ∀ a : ℕ, (pass1 (a + 1)).1 ⊆ (pass1 a).1 \ Set.Iic (tseq a) := fun a =>
    (Classical.choose_spec (exists_small_subindicator hM0
      (hM (Bseq (tseq a)) (hB_mem (tseq a))) (show 0 < ε / 10 by positivity)
      (nseq (tseq a)) hn_mono.injective ((pass1 a).2.sdiff (Set.finite_Iic (tseq a))))).1
  have hpass1_small : ∀ (a : ℕ) (C : Set ℕ), C ⊆ (pass1 (a + 1)).1 →
      ‖Bseq (tseq a) (indVec (nseq '' C)) (nseq (tseq a))‖ < ε / 10 := fun a =>
    (Classical.choose_spec (exists_small_subindicator hM0
      (hM (Bseq (tseq a)) (hB_mem (tseq a))) (show 0 < ε / 10 by positivity)
      (nseq (tseq a)) hn_mono.injective ((pass1 a).2.sdiff (Set.finite_Iic (tseq a))))).2.2
  have ht_mem_next : ∀ a b : ℕ, a < b → tseq b ∈ (pass1 (a + 1)).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have hsub : ∀ m : ℕ, (pass1 (a + 1 + m)).1 ⊆ (pass1 (a + 1)).1 := fun m => by
      induction m with
      | zero => exact Set.Subset.rfl
      | succ m ihm => exact (hpass1_sub (a + 1 + m)).trans (Set.sdiff_subset.trans ihm)
    have heq : a + d + 1 = a + 1 + d := by omega
    rw [heq]; exact hsub d (Nat.find_spec _)
  have ht_mono : StrictMono tseq := fun a b hab =>
    not_le.mp ((hpass1_sub a) (ht_mem_next a b hab)).2
  -- Step 3: Pass-2 Kupka-Rosenthal diagonalization (off-diagonal tail smallness)
  have hkr_prev : ∀ b c : ℕ, c < b →
      ‖Bseq (tseq b) (basisVec (nseq (tseq c)))‖ ≤ (ε / 10) / (2 * ((b : ℝ) + 1)) := by
    intro b c hcb
    have h1 := (hB_prev (tseq c) (tseq b) (ht_mono hcb)).le
    have hle : (b : ℝ) ≤ (tseq b : ℝ) := by exact_mod_cast ht_mono.id_le b
    have h2 : ε / (20 * ((tseq b : ℝ) + 1)) ≤ ε / (20 * ((b : ℝ) + 1)) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [div_div]; congr 1; ring
  let pass2 : ℕ → {H : Set ℕ // H.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun _ ih =>
      let ap := Nat.find ih.2.nonempty
      let ex := kupka_rosenthal hM0 (fun b => hM (Bseq (tseq b)) (hB_mem (tseq b)))
        (show 0 < ε / 10 by positivity) (hn_mono.comp ht_mono).injective hkr_prev
        (nseq (tseq ap)) (ih.2.sdiff (Set.finite_Iic ap))
      ⟨Classical.choose ex, (Classical.choose_spec ex).2.1⟩
  let aseq : ℕ → ℕ := fun p => Nat.find (pass2 p).2.nonempty
  have hpass2_sub : ∀ p : ℕ, (pass2 (p + 1)).1 ⊆ (pass2 p).1 \ Set.Iic (aseq p) := fun p =>
    (Classical.choose_spec (kupka_rosenthal hM0
      (fun b => hM (Bseq (tseq b)) (hB_mem (tseq b)))
      (show 0 < ε / 10 by positivity) (hn_mono.comp ht_mono).injective hkr_prev
      (nseq (tseq (aseq p))) ((pass2 p).2.sdiff (Set.finite_Iic (aseq p))))).1
  have hpass2_small : ∀ p b : ℕ, b ∈ (pass2 (p + 1)).1 →
      rowVar (Bseq (tseq b)) (nseq ∘ tseq) (nseq (tseq (aseq p)))
        ((pass2 (p + 1)).1 \ {b}) ≤ ε / 10 := fun p =>
    (Classical.choose_spec (kupka_rosenthal hM0
      (fun b => hM (Bseq (tseq b)) (hB_mem (tseq b)))
      (show 0 < ε / 10 by positivity) (hn_mono.comp ht_mono).injective hkr_prev
      (nseq (tseq (aseq p))) ((pass2 p).2.sdiff (Set.finite_Iic (aseq p))))).2.2
  have ha_mem_next : ∀ p q : ℕ, p < q → aseq q ∈ (pass2 (p + 1)).1 := by
    intro p q hpq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    have hsub : ∀ m : ℕ, (pass2 (p + 1 + m)).1 ⊆ (pass2 (p + 1)).1 := fun m => by
      induction m with
      | zero => exact Set.Subset.rfl
      | succ m ihm => exact (hpass2_sub (p + 1 + m)).trans (Set.sdiff_subset.trans ihm)
    have heq : p + d + 1 = p + 1 + d := by omega
    rw [heq]; exact hsub d (Nat.find_spec _)
  have ha_mono : StrictMono aseq := fun p q hpq =>
    not_le.mp ((hpass2_sub p) (ha_mem_next p q hpq)).2
  -- Step 4: Evaluate along the single indicator vector xStar ∈ ℓ^∞
  let sseq : ℕ → ℕ := fun p => tseq (aseq p)
  have hs_mono : StrictMono sseq := ht_mono.comp ha_mono
  let mseq : ℕ → ℕ := fun p => nseq (sseq p)
  have hm_mono : StrictMono mseq := hn_mono.comp hs_mono
  let xStar : LInfty := indVec (Set.range mseq)
  have hdiag_est : ∀ p : ℕ, (3 / 4 : ℝ) * ε < ‖Bseq (sseq p) xStar (mseq p)‖ := fun p => by
    let D₁ : Set ℕ := mseq '' ((Finset.range p : Finset ℕ) : Set ℕ)
    let D₂ : Set ℕ := {mseq p}
    let D₃ : Set ℕ := mseq '' {c : ℕ | p < c}
    have hunion : Set.range mseq = (D₁ ∪ D₂) ∪ D₃ := by
      ext n; simp only [Set.mem_range, D₁, D₂, D₃, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, rfl⟩
        rcases lt_trichotomy c p with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨c, hlt, rfl⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨c, hgt, rfl⟩
      · rintro ((⟨c, -, rfl⟩ | rfl) | ⟨c, -, rfl⟩)
        · exact ⟨c, rfl⟩
        · exact ⟨p, rfl⟩
        · exact ⟨c, rfl⟩
    have hd12 : Disjoint D₁ D₂ := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨c, hc, heq⟩
      exact (ne_of_lt (Finset.mem_range.mp hc)) (hm_mono.injective heq)
    have hd123 : Disjoint (D₁ ∪ D₂) D₃ := by
      rw [Set.disjoint_left]
      rintro _ (⟨c₁, hc₁, rfl⟩ | rfl) ⟨c₃, hc₃, heq⟩
      · have := hm_mono.injective heq
        have h1 : c₁ < p := Finset.mem_range.mp hc₁
        have h3 : p < c₃ := hc₃
        omega
      · have := hm_mono.injective heq
        have h3 : p < c₃ := hc₃
        omega
    have hx_split : xStar = indVec D₁ + basisVec (mseq p) + indVec D₃ := by
      show indVec (Set.range mseq) = _
      rw [hunion, indVec_disjoint_union hd123, indVec_disjoint_union hd12]; rfl
    have he1 : ‖Bseq (sseq p) (indVec D₁) (mseq p)‖ ≤ ε / 20 := by
      rw [indVec_image_finset hm_mono.injective (Finset.range p), map_sum]
      have hcoord : (∑ c ∈ Finset.range p, Bseq (sseq p) (basisVec (mseq c))) (mseq p) =
          ∑ c ∈ Finset.range p, Bseq (sseq p) (basisVec (mseq c)) (mseq p) := by
        induction (Finset.range p) using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change Bseq (sseq p) (basisVec (mseq a)) (mseq p) +
              (∑ c ∈ s, Bseq (sseq p) (basisVec (mseq c))) (mseq p) = _
            rw [ih]
      rw [hcoord]
      have h1 := norm_sum_le (Finset.range p)
        (fun c => Bseq (sseq p) (basisVec (mseq c)) (mseq p))
      have h2 : ∑ c ∈ Finset.range p, ‖Bseq (sseq p) (basisVec (mseq c)) (mseq p)‖ ≤
          ∑ _c ∈ Finset.range p, (ε / (20 * ((sseq p : ℝ) + 1))) :=
        Finset.sum_le_sum fun c hc =>
          (norm_coord_le _ _).trans
            (hB_prev (sseq c) (sseq p) (hs_mono (Finset.mem_range.mp hc))).le
      have hp_le : (p : ℝ) ≤ (sseq p : ℝ) := by exact_mod_cast hs_mono.id_le p
      have h3 : ∑ _c ∈ Finset.range p, (ε / (20 * ((sseq p : ℝ) + 1))) ≤ ε / 20 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hpos : (0 : ℝ) < 20 * ((sseq p : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
        nlinarith
      exact h1.trans (h2.trans h3)
    have he2 : (9 / 10 : ℝ) * ε < ‖Bseq (sseq p) (basisVec (mseq p)) (mseq p)‖ :=
      hB_diag (sseq p)
    have he3 : ‖Bseq (sseq p) (indVec D₃) (mseq p)‖ < ε / 10 := by
      let C : Set ℕ := sseq '' {c : ℕ | p < c}
      have hD3 : D₃ = nseq '' C := (Set.image_image nseq sseq _).symm
      have hCsub : C ⊆ (pass1 (aseq p + 1)).1 := by
        rintro _ ⟨c, hc, rfl⟩
        exact ht_mem_next (aseq p) (aseq c) (ha_mono hc)
      rw [hD3]
      exact hpass1_small (aseq p) C hCsub
    have hval : Bseq (sseq p) xStar (mseq p) =
        Bseq (sseq p) (basisVec (mseq p)) (mseq p) +
          (Bseq (sseq p) (indVec D₁) (mseq p) + Bseq (sseq p) (indVec D₃) (mseq p)) := by
      rw [hx_split, map_add, map_add]
      change (Bseq (sseq p) (indVec D₁) (mseq p) +
        Bseq (sseq p) (basisVec (mseq p)) (mseq p)) +
        Bseq (sseq p) (indVec D₃) (mseq p) = _
      ring
    have htri : ‖Bseq (sseq p) (basisVec (mseq p)) (mseq p)‖ ≤
        ‖Bseq (sseq p) xStar (mseq p)‖ +
          (‖Bseq (sseq p) (indVec D₁) (mseq p)‖ + ‖Bseq (sseq p) (indVec D₃) (mseq p)‖) := by
      have heq : Bseq (sseq p) (basisVec (mseq p)) (mseq p) =
          Bseq (sseq p) xStar (mseq p) -
            (Bseq (sseq p) (indVec D₁) (mseq p) + Bseq (sseq p) (indVec D₃) (mseq p)) := by
        rw [hval]; ring
      calc ‖Bseq (sseq p) (basisVec (mseq p)) (mseq p)‖
          ≤ ‖Bseq (sseq p) xStar (mseq p)‖ +
              ‖Bseq (sseq p) (indVec D₁) (mseq p) + Bseq (sseq p) (indVec D₃) (mseq p)‖ := by
            simpa [heq] using norm_sub_le (Bseq (sseq p) xStar (mseq p))
              (Bseq (sseq p) (indVec D₁) (mseq p) + Bseq (sseq p) (indVec D₃) (mseq p))
        _ ≤ _ := add_le_add_right (norm_add_le _ _) _
    linarith
  have hoff_est : ∀ p q : ℕ, p < q → ‖Bseq (sseq q) xStar (mseq p)‖ ≤ (1 / 4 : ℝ) * ε := by
    intro p q hpq
    let D₁ : Set ℕ := mseq '' ((Finset.range (p + 1) : Finset ℕ) : Set ℕ)
    let D₂ : Set ℕ := {mseq q}
    let D₃ : Set ℕ := mseq '' {c : ℕ | p < c ∧ c ≠ q}
    have hunion : Set.range mseq = (D₁ ∪ D₂) ∪ D₃ := by
      ext n; simp only [Set.mem_range, D₁, D₂, D₃, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, rfl⟩
        by_cases hle : c < p + 1
        · exact Or.inl (Or.inl ⟨c, hle, rfl⟩)
        · by_cases hcq : c = q
          · subst hcq; exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨c, ⟨by omega, hcq⟩, rfl⟩
      · rintro ((⟨c, -, rfl⟩ | rfl) | ⟨c, -, rfl⟩)
        · exact ⟨c, rfl⟩
        · exact ⟨q, rfl⟩
        · exact ⟨c, rfl⟩
    have hd12 : Disjoint D₁ D₂ := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨c, hc, heq⟩
      have h1 : c < p + 1 := Finset.mem_range.mp hc
      have h2 := hm_mono.injective heq
      omega
    have hd123 : Disjoint (D₁ ∪ D₂) D₃ := by
      rw [Set.disjoint_left]
      rintro _ (⟨c₁, hc₁, rfl⟩ | rfl) ⟨c₃, hc₃, heq⟩
      · have h1 : c₁ < p + 1 := Finset.mem_range.mp hc₁
        have h2 := hm_mono.injective heq
        have h3 : p < c₃ := hc₃.1
        omega
      · exact hc₃.2 (hm_mono.injective heq)
    have hx_split : xStar = indVec D₁ + basisVec (mseq q) + indVec D₃ := by
      show indVec (Set.range mseq) = _
      rw [hunion, indVec_disjoint_union hd123, indVec_disjoint_union hd12]; rfl
    have he1 : ‖Bseq (sseq q) (indVec D₁) (mseq p)‖ ≤ ε / 20 := by
      rw [indVec_image_finset hm_mono.injective (Finset.range (p + 1)), map_sum]
      have hcoord : (∑ c ∈ Finset.range (p + 1), Bseq (sseq q) (basisVec (mseq c))) (mseq p) =
          ∑ c ∈ Finset.range (p + 1), Bseq (sseq q) (basisVec (mseq c)) (mseq p) := by
        induction (Finset.range (p + 1)) using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change Bseq (sseq q) (basisVec (mseq a)) (mseq p) +
              (∑ c ∈ s, Bseq (sseq q) (basisVec (mseq c))) (mseq p) = _
            rw [ih]
      rw [hcoord]
      have h1 := norm_sum_le (Finset.range (p + 1))
        (fun c => Bseq (sseq q) (basisVec (mseq c)) (mseq p))
      have h2 : ∑ c ∈ Finset.range (p + 1), ‖Bseq (sseq q) (basisVec (mseq c)) (mseq p)‖ ≤
          ∑ _c ∈ Finset.range (p + 1), (ε / (20 * ((sseq q : ℝ) + 1))) :=
        Finset.sum_le_sum fun c hc => by
          have hcq : c < q := Nat.lt_of_lt_of_le (Finset.mem_range.mp hc) hpq
          exact (norm_coord_le _ _).trans (hB_prev (sseq c) (sseq q) (hs_mono hcq)).le
      have hpq_le : ((p + 1 : ℕ) : ℝ) ≤ (sseq q : ℝ) := by
        have hnat : p + 1 ≤ sseq q := (Nat.succ_le_of_lt hpq).trans (hs_mono.id_le q)
        exact_mod_cast hnat
      have h3 : ∑ _c ∈ Finset.range (p + 1), (ε / (20 * ((sseq q : ℝ) + 1))) ≤ ε / 20 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hpos : (0 : ℝ) < 20 * ((sseq q : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
        nlinarith
      exact h1.trans (h2.trans h3)
    have he2 : ‖Bseq (sseq q) (basisVec (mseq q)) (mseq p)‖ < ε / 10 :=
      hB_off (sseq p) (sseq q) (hs_mono hpq)
    have he3 : ‖Bseq (sseq q) (indVec D₃) (mseq p)‖ ≤ ε / 10 := by
      let C : Set ℕ := aseq '' {c : ℕ | p < c ∧ c ≠ q}
      have hD3 : D₃ = (nseq ∘ tseq) '' C := (Set.image_image (nseq ∘ tseq) aseq _).symm
      have hCsub : C ⊆ (pass2 (p + 1)).1 \ {aseq q} := by
        rintro _ ⟨c, ⟨hpc, hcq⟩, rfl⟩
        exact ⟨ha_mem_next p c hpc, fun h => hcq (ha_mono.injective h)⟩
      rw [hD3]
      exact (norm_le_rowVar hM0 (hM _ (hB_mem (sseq q))) (hn_mono.comp ht_mono).injective
        (mseq p) hCsub).trans (hpass2_small p (aseq q) (ha_mem_next p q hpq))
    have hval : Bseq (sseq q) xStar (mseq p) =
        (Bseq (sseq q) (indVec D₁) (mseq p) + Bseq (sseq q) (basisVec (mseq q)) (mseq p)) +
          Bseq (sseq q) (indVec D₃) (mseq p) := by
      rw [hx_split, map_add, map_add]; rfl
    have htri : ‖Bseq (sseq q) xStar (mseq p)‖ ≤
        ‖Bseq (sseq q) (indVec D₁) (mseq p)‖ +
          ‖Bseq (sseq q) (basisVec (mseq q)) (mseq p)‖ +
          ‖Bseq (sseq q) (indVec D₃) (mseq p)‖ := by
      rw [hval]
      refine (norm_add_le _ _).trans ?_
      linarith [norm_add_le (Bseq (sseq q) (indVec D₁) (mseq p))
        (Bseq (sseq q) (basisVec (mseq q)) (mseq p))]
    linarith
  refine not_totallyBounded_of_separated (E := (fun B : LInfty →L[ℂ] LInfty => B xStar) '' S)
    (g := fun p => Bseq (sseq p) xStar) (δ := ε / 2) (half_pos hε)
    (fun p => ⟨Bseq (sseq p), hB_mem (sseq p), rfl⟩) ?_ (hS_tb xStar)
  intro p q hpq
  have hcoord : ‖Bseq (sseq p) xStar (mseq p) - Bseq (sseq q) xStar (mseq p)‖ ≤
      ‖Bseq (sseq p) xStar - Bseq (sseq q) xStar‖ :=
    norm_coord_le (Bseq (sseq p) xStar - Bseq (sseq q) xStar) (mseq p)
  have hlow : ε / 2 < ‖Bseq (sseq p) xStar (mseq p) - Bseq (sseq q) xStar (mseq p)‖ := by
    have htri := norm_sub_norm_le (Bseq (sseq p) xStar (mseq p)) (Bseq (sseq q) xStar (mseq p))
    linarith [hdiag_est p, hoff_est p q hpq]
  exact hlow.trans_le hcoord

lemma continuousOnPointwiseTotallyBounded_uFunc :
    ContinuousOnPointwiseTotallyBounded uFunc := by
  let uPc : UniformSpace (LInfty →L[ℂ] LInfty) :=
    UniformSpace.comap (fun (A : LInfty →L[ℂ] LInfty) (x : LInfty) => A x)
      (Pi.uniformSpace fun _ : LInfty => LInfty)
  let tPc : TopologicalSpace (LInfty →L[ℂ] LInfty) := uPc.toTopologicalSpace
  intro T hT A₀ hA₀
  change Tendsto uFunc (@nhdsWithin (LInfty →L[ℂ] LInfty) tPc A₀ T) (nhds (uFunc A₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hfail
  let S : Set (LInfty →L[ℂ] LInfty) := (fun A => A - A₀) '' T
  have hS_tb : ∀ x : LInfty, TotallyBounded ((fun B : LInfty →L[ℂ] LInfty => B x) '' S) := by
    intro x
    have heq : (fun B : LInfty →L[ℂ] LInfty => B x) '' S =
        (fun y : LInfty => y - A₀ x) '' ((fun A : LInfty →L[ℂ] LInfty => A x) '' T) := by
      ext z; simp [S]
    rw [heq]
    exact (eval_totallyBounded hT x).image (uniformContinuous_id.sub uniformContinuous_const)
  refine absurd_of_pointwise_small_large_uFunc hS_tb hε fun F δ hδ => ?_
  let U : Set (LInfty →L[ℂ] LInfty) := {A | ∀ x ∈ F, ‖(A - A₀) x‖ < δ}
  have hU_nhds : U ∈ @nhds (LInfty →L[ℂ] LInfty) tPc A₀ := by
    have htop : tPc = TopologicalSpace.induced
        (fun (A : LInfty →L[ℂ] LInfty) (x : LInfty) => A x) Pi.topologicalSpace := rfl
    rw [htop, nhds_induced, Filter.mem_comap]
    refine ⟨{f : LInfty → LInfty | ∀ x ∈ F, f x ∈ Metric.ball (A₀ x) δ}, ?_, ?_⟩
    · have heq : {f : LInfty → LInfty | ∀ x ∈ F, f x ∈ Metric.ball (A₀ x) δ} =
          ⋂ x ∈ F, (fun f : LInfty → LInfty => f x) ⁻¹' Metric.ball (A₀ x) δ := by
        ext f; simp
      rw [heq]
      exact (Filter.biInter_finset_mem F).mpr fun x _ =>
        (continuousAt_apply x _).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
    · intro A hA x hx
      simpa [Metric.mem_ball, dist_eq_norm] using hA x hx
  have hU_within : U ∩ T ∈ @nhdsWithin (LInfty →L[ℂ] LInfty) tPc A₀ T :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hU_nhds) self_mem_nhdsWithin
  have hex : ∃ A ∈ U ∩ T, ε ≤ dist (uFunc A) (uFunc A₀) := by
    by_contra hno
    push Not at hno
    exact hfail (Filter.mem_of_superset hU_within fun A hA => hno A hA)
  rcases hex with ⟨A, ⟨hAU, hAT⟩, hdist⟩
  refine ⟨A - A₀, ⟨A, hAT, rfl⟩, hAU, ?_⟩
  rwa [dist_eq_norm, ← map_sub] at hdist

end MO327888Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327888.main) := by
  intro hmain
  exact MO327888Disproof.not_isNuclear_uFunc
    ((hmain MO327888Disproof.LInfty MO327888Disproof.hasApproximationProperty_lInfty
      MO327888Disproof.uFunc).mpr
      MO327888Disproof.continuousOnPointwiseTotallyBounded_uFunc)
