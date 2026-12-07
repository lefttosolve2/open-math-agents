import OMAStatements.S_mo_348679

open OMA.S_mo_348679
open scoped TensorProduct Topology Pointwise ComplexOrder NNReal Uniformity

namespace OMA.P_mo_348679

section LocallyConvexComplex

lemma locallyConvexSpace_complex (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [LocallyConvexSpace ℝ E] : LocallyConvexSpace ℂ E :=
  LocallyConvexSpace.ofBases (𝕜 := ℂ) (E := E) (fun _ s => s) (fun x s => s ∈ 𝓝 x ∧ Convex ℝ s)
    (fun x => LocallyConvexSpace.convex_basis x)
    (fun _ _ hs => convex_of_nonneg_surjective_algebraMap ℂ
      (fun _ hz => by
        obtain ⟨r, hr, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp (Set.mem_Ici.mp hz)
        exact ⟨r, hr, rfl⟩) hs.2)

lemma polynormableSpace_complex (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace ℂ E := by
  have : ContinuousSMul ℝ E :=
    ⟨by
      have h : (fun p : ℝ × E => p.1 • p.2) = fun p => (p.1 : ℂ) • p.2 := rfl
      rw [h]
      exact continuous_smul.comp (Complex.continuous_ofReal.prodMap continuous_id)⟩
  have : LocallyConvexSpace ℂ E := locallyConvexSpace_complex E
  exact LocallyConvexSpace.toPolynormableSpace

lemma exists_continuous_seminorm_ball_subset {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ p : Seminorm ℂ E, Continuous p ∧ {x : E | p x < 1} ⊆ U := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex E
  have hw := PolynormableSpace.withSeminorms ℂ E
  rcases (hw.mem_nhds_iff 0 U).mp hU with ⟨s, ε, hε, hsub⟩
  let c : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  let q0 : Seminorm ℂ E := s.sup (fun p : {p : Seminorm ℂ E // Continuous p} => p.1)
  let q : Seminorm ℂ E := c • q0
  have hsup_cont : ∀ t : Finset {p : Seminorm ℂ E // Continuous p},
      Continuous ((t.sup (fun p => p.1) : Seminorm ℂ E) : E → ℝ) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      have h0 : ((∅ : Finset {p : Seminorm ℂ E // Continuous p}).sup (fun p => p.1) : Seminorm ℂ E) =
          (0 : Seminorm ℂ E) := Finset.sup_empty
      rw [h0]
      exact continuous_const
    | insert a t ha ih =>
      rw [Finset.sup_insert]
      exact a.2.max ih
  have hq0_cont : Continuous q0 := hsup_cont s
  have hq_cont : Continuous q := hq0_cont.const_smul c
  refine ⟨q, hq_cont, fun x hx => hsub ?_⟩
  rw [Seminorm.mem_ball_zero]
  change (ε⁻¹ : ℝ) * q0 x < 1 at hx
  have h1 := mul_lt_mul_of_pos_left hx hε
  rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at h1

lemma smul_seminorm_bound {A N : Type*}
    [Ring A] [Algebra ℂ A] [UniformSpace A] [IsUniformAddGroup A] [ContinuousSMul ℂ A]
    [LocallyConvexSpace ℝ A]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
    [UniformSpace N] [IsUniformAddGroup N] [ContinuousSMul ℂ N] [LocallyConvexSpace ℝ N]
    [ContinuousSMul A N]
    (q : Seminorm ℂ N) (hq : Continuous q) :
    ∃ (r : Seminorm ℂ A) (q' : Seminorm ℂ N),
      Continuous r ∧ Continuous q' ∧ ∀ (a : A) (n : N), q (a • n) ≤ r a * q' n := by
  have hq_nhds : {n : N | q n < 1} ∈ 𝓝 (0 : N) := by
    have hopen : IsOpen {n : N | q n < 1} := isOpen_lt hq continuous_const
    exact hopen.mem_nhds (by simp)
  have hcont0 : ContinuousAt (fun p : A × N => p.1 • p.2) (0, 0) :=
    continuous_smul.continuousAt
  have hpre : (fun p : A × N => p.1 • p.2) ⁻¹' {n : N | q n < 1} ∈ 𝓝 ((0 : A), (0 : N)) := by
    refine hcont0.preimage_mem_nhds ?_
    simpa using hq_nhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨r, hr_cont, hr_sub⟩ := exists_continuous_seminorm_ball_subset hU
  obtain ⟨q', hq'_cont, hq'_sub⟩ := exists_continuous_seminorm_ball_subset hV
  refine ⟨r, q', hr_cont, hq'_cont, fun a n => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_le_simple : ∀ δ : ℝ, 0 < δ → q (a • n) ≤ (r a + δ) * (q' n + δ) := by
    intro δ hδ
    have h1 : 0 < r a + δ := by linarith [apply_nonneg r a]
    have h2 : 0 < q' n + δ := by linarith [apply_nonneg q' n]
    have ha' : r (((r a + δ)⁻¹ : ℂ) • a) < 1 := by
      rw [map_smul_eq_mul, norm_inv, ← Complex.ofReal_add, Complex.norm_of_nonneg h1.le,
        inv_mul_lt_iff₀ h1, mul_one]
      linarith
    have hn' : q' (((q' n + δ)⁻¹ : ℂ) • n) < 1 := by
      rw [map_smul_eq_mul, norm_inv, ← Complex.ofReal_add, Complex.norm_of_nonneg h2.le,
        inv_mul_lt_iff₀ h2, mul_one]
      linarith
    have hq'lt : q ((((r a + δ)⁻¹ : ℂ) • a) • (((q' n + δ)⁻¹ : ℂ) • n)) < 1 :=
      hUV (Set.mk_mem_prod (hr_sub ha') (hq'_sub hn'))
    have hseq : ((((r a + δ)⁻¹ : ℂ) • a) • (((q' n + δ)⁻¹ : ℂ) • n)) =
        (((r a + δ)⁻¹ * (q' n + δ)⁻¹ : ℂ)) • (a • n) := by
      rw [smul_assoc, smul_comm a ((q' n + δ)⁻¹ : ℂ) n, ← smul_assoc]
      simp [smul_eq_mul]
    rw [hseq, map_smul_eq_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr h1.le),
      Complex.norm_of_nonneg (inv_nonneg.mpr h2.le)] at hq'lt
    have hmul := mul_lt_mul_of_pos_left hq'lt (mul_pos h1 h2)
    have hcancel : (r a + δ) * (q' n + δ) * ((r a + δ)⁻¹ * (q' n + δ)⁻¹ * q (a • n)) = q (a • n) := by
      field_simp [h1.ne', h2.ne']
    rw [hcancel, mul_one] at hmul
    exact hmul.le
  let δ : ℝ := min 1 (ε / (r a + q' n + 1))
  have hden : 0 < r a + q' n + 1 := by linarith [apply_nonneg r a, apply_nonneg q' n]
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hden)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (r a + q' n + 1) := min_le_right _ _
  have hstep1 := h_le_simple δ hδ_pos
  have hstep2 : δ * (r a + q' n + δ) ≤ ε := by
    calc δ * (r a + q' n + δ)
        ≤ δ * (r a + q' n + 1) := by gcongr
      _ ≤ (ε / (r a + q' n + 1)) * (r a + q' n + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε hden.ne'
  nlinarith

end LocallyConvexComplex

section FrechetOpenMapping

lemma exists_closed_nhds_basis_zero {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [FirstCountableTopology E] {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    ∃ U : ℕ → Set E,
      U 0 ⊆ V ∧
      IsClosed (U 0) ∧
      (∀ n, U n ∈ 𝓝 (0 : E)) ∧
      (∀ n, -U n = U n) ∧
      (∀ n, U (n + 1) + U (n + 1) ⊆ U n) ∧
      (𝓝 (0 : E)).HasAntitoneBasis U := by
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 (0 : E))
  obtain ⟨U0, hU0_nhds, hU0_closed, hU0_sub⟩ := exists_mem_nhds_isClosed_subset hV
  let U0sym : Set E := U0 ∩ -U0
  have hU0sym_nhds : U0sym ∈ 𝓝 (0 : E) :=
    Filter.inter_mem hU0_nhds (neg_mem_nhds_zero E hU0_nhds)
  have hU0sym_closed : IsClosed U0sym := hU0_closed.inter hU0_closed.neg
  have hU0sym_sym : -U0sym = U0sym := by
    ext x
    simp [U0sym, and_comm]
  have hstep : ∀ (W : Set E) (n : ℕ), W ∈ 𝓝 (0 : E) →
      ∃ W' : Set E, W' ∈ 𝓝 (0 : E) ∧ -W' = W' ∧ W' + W' ⊆ W ∩ B n := by
    intro W n hW
    have hWB : W ∩ B n ∈ 𝓝 (0 : E) := Filter.inter_mem hW (hB.mem n)
    obtain ⟨S, hS_nhds, hS_add⟩ := exists_nhds_zero_half hWB
    refine ⟨S ∩ -S, Filter.inter_mem hS_nhds (neg_mem_nhds_zero E hS_nhds), ?_, ?_⟩
    · ext x; simp [and_comm]
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hS_add a ha.1 b hb.1
  let build : ℕ → {S : Set E // S ∈ 𝓝 (0 : E) ∧ -S = S} := fun n =>
    Nat.rec (motive := fun _ => {S : Set E // S ∈ 𝓝 (0 : E) ∧ -S = S})
      ⟨U0sym, hU0sym_nhds, hU0sym_sym⟩
      (fun n prev => by
        have h := hstep prev.1 n prev.2.1
        exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩)
      n
  let U : ℕ → Set E := fun n => (build n).1
  have hU_nhds : ∀ n, U n ∈ 𝓝 (0 : E) := fun n => (build n).2.1
  have hU_sym : ∀ n, -U n = U n := fun n => (build n).2.2
  have hU_add_inter : ∀ n, U (n + 1) + U (n + 1) ⊆ U n ∩ B n := fun n =>
    (Classical.choose_spec (hstep (build n).1 n (build n).2.1)).2.2
  have hU_add : ∀ n, U (n + 1) + U (n + 1) ⊆ U n := fun n =>
    (hU_add_inter n).trans Set.inter_subset_left
  have h0_mem : ∀ n, (0 : E) ∈ U n := fun n => mem_of_mem_nhds (hU_nhds n)
  have hU_sub : ∀ n, U (n + 1) ⊆ U n ∩ B n := fun n x hx => by
    have h : x + 0 ∈ U (n + 1) + U (n + 1) := Set.add_mem_add hx (h0_mem (n + 1))
    simpa using hU_add_inter n h
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun n =>
    (hU_sub n).trans Set.inter_subset_left
  have hU_basis : (𝓝 (0 : E)).HasAntitoneBasis U := by
    refine ⟨⟨fun s => ?_⟩, hU_anti⟩
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := hB.mem_iff.mp hs
      exact ⟨n + 1, trivial, (hU_sub n).trans (Set.inter_subset_right.trans hn)⟩
    · rintro ⟨n, -, hn⟩
      exact Filter.mem_of_superset (hU_nhds n) hn
  exact ⟨U, Set.inter_subset_left.trans hU0_sub, hU0sym_closed, hU_nhds, hU_sym, hU_add, hU_basis⟩

lemma sum_mem_of_add_subset {E : Type*} [AddCommGroup E] {U : ℕ → Set E}
    (h0 : ∀ n, (0 : E) ∈ U n) (hadd : ∀ n, U (n + 1) + U (n + 1) ⊆ U n)
    {x : ℕ → E} (hx : ∀ n, x n ∈ U (n + 1)) :
    ∀ k r : ℕ, (∑ i ∈ Finset.Ico k (k + r), x i) ∈ U k := by
  intro k r
  induction r generalizing k with
  | zero =>
    simp [h0 k]
  | succ r ih =>
    have hsplit : Finset.Ico k (k + (r + 1)) = insert k (Finset.Ico (k + 1) ((k + 1) + r)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    exact hadd k (Set.add_mem_add (hx k) (ih (k + 1)))

lemma closure_image_mem_nhds_zero {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F] [CompleteSpace F]
    (f : E →ₗ[ℝ] F) (hf_surj : Function.Surjective f)
    {W : Set E} (hW : W ∈ 𝓝 (0 : E)) :
    closure (f '' W) ∈ 𝓝 (0 : F) := by
  have : (𝓤 F).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero F]
    infer_instance
  have : BaireSpace F := inferInstance
  obtain ⟨S, hS_nhds, hS_add⟩ := exists_nhds_zero_half hW
  let W1 : Set E := S ∩ -S
  have hW1_nhds : W1 ∈ 𝓝 (0 : E) := Filter.inter_mem hS_nhds (neg_mem_nhds_zero E hS_nhds)
  have hW1_sub : W1 - W1 ⊆ W := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [sub_eq_add_neg]
    exact hS_add a ha.1 (-b) hb.2
  have huniv : ⋃ n : ℕ, closure (f '' ((n : ℝ) • W1)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := hf_surj y
    have habs : Absorbent ℝ W1 := absorbent_nhds_zero hW1_nhds
    obtain ⟨r, hrx⟩ := absorbs_iff_norm.mp (habs x)
    obtain ⟨n, hn⟩ := exists_nat_gt (max r 0)
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right r 0) hn
    have hnr : r ≤ ‖(n : ℝ)‖ := by
      rw [Real.norm_of_nonneg hn_pos.le]
      exact le_of_lt (lt_of_le_of_lt (le_max_left r 0) hn)
    have hx_mem : x ∈ (n : ℝ) • W1 := hrx (n : ℝ) hnr rfl
    exact Set.mem_iUnion.mpr ⟨n, subset_closure ⟨x, hx_mem, rfl⟩⟩
  obtain ⟨n, y0, hy0⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) huniv
  rcases eq_or_ne n 0 with rfl | hn
  · have hne := mem_closure_iff.mp (interior_subset hy0) _ isOpen_interior hy0
    rcases hne with ⟨z, hz_int, ⟨x, ⟨w, -, rfl⟩, rfl⟩⟩
    simp only [Nat.cast_zero, zero_smul, map_zero] at hz_int
    have hsub0 : f '' ((0 : ℝ) • W1) ⊆ f '' W := by
      rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact ⟨0, mem_of_mem_nhds hW, by simp⟩
    exact mem_interior_iff_mem_nhds.mp (interior_mono (closure_mono hsub0) hz_int)
  · have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsmul_eq : f '' ((n : ℝ) • W1) = (n : ℝ) • (f '' W1) := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, (map_smul f (n : ℝ) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(n : ℝ) • x, ⟨x, hx, rfl⟩, map_smul f (n : ℝ) x⟩
    rw [hsmul_eq] at hy0
    let hhomeo : Homeomorph F F := Homeomorph.smulOfNeZero (n : ℝ) hn_real
    have himg : ∀ s : Set F, (n : ℝ) • s = hhomeo '' s := fun s => by
      ext z
      simp [hhomeo, Set.mem_smul_set]
    have hcl_eq : closure ((n : ℝ) • (f '' W1)) = (n : ℝ) • closure (f '' W1) := by
      rw [himg, himg]
      exact (hhomeo.image_closure (f '' W1)).symm
    rw [hcl_eq] at hy0
    have hint_eq : interior ((n : ℝ) • closure (f '' W1)) =
        (n : ℝ) • interior (closure (f '' W1)) := by
      rw [himg, himg]
      exact (hhomeo.image_interior (closure (f '' W1))).symm
    rw [hint_eq] at hy0
    rcases hy0 with ⟨y1, hy1, -⟩
    have hne : (interior (closure (f '' W1)) ∩ (f '' W1)).Nonempty :=
      mem_closure_iff.mp (interior_subset hy1) _ isOpen_interior hy1
    rcases hne with ⟨z0, hz0_int, ⟨x0, hx0, rfl⟩⟩
    have hnhds_z0 : closure (f '' W1) ∈ 𝓝 (f x0) := mem_interior_iff_mem_nhds.mp hz0_int
    have hcont : ContinuousAt (fun y : F => y + f x0) 0 :=
      (continuous_add_right (f x0)).continuousAt
    have hnhds_0 : (fun y : F => y + f x0) ⁻¹' closure (f '' W1) ∈ 𝓝 (0 : F) :=
      hcont.preimage_mem_nhds (by simpa using hnhds_z0)
    refine Filter.mem_of_superset hnhds_0 fun y hy => ?_
    have hy' : y + f x0 ∈ closure (f '' W1) := hy
    have htrans : (fun z : F => z - f x0) (y + f x0) ∈
        closure ((fun z : F => z - f x0) '' (f '' W1)) :=
      image_closure_subset_closure_image (continuous_sub_right (f x0)) ⟨y + f x0, hy', rfl⟩
    dsimp only at htrans
    rw [add_sub_cancel_right] at htrans
    refine closure_mono ?_ htrans
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x - x0, hW1_sub (Set.sub_mem_sub hx hx0), map_sub f x x0⟩

lemma frechet_open_mapping {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [FirstCountableTopology E] [CompleteSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
    (f : E →ₗ[ℝ] F) (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    f '' V ∈ 𝓝 (0 : F) := by
  obtain ⟨U, hU0_sub, hU0_closed, hU_nhds, hU_sym, hU_add, hU_basis⟩ :=
    exists_closed_nhds_basis_zero hV
  obtain ⟨W0, hW0_basis⟩ := Filter.exists_antitone_basis (𝓝 (0 : F))
  let W : ℕ → Set F := fun n => W0 n ∩ closure (f '' U (n + 1))
  have hW_nhds : ∀ n, W n ∈ 𝓝 (0 : F) := fun n =>
    Filter.inter_mem (hW0_basis.mem n) (closure_image_mem_nhds_zero f hf_surj (hU_nhds (n + 1)))
  have hcl1_nhds : closure (f '' U 1) ∈ 𝓝 (0 : F) :=
    closure_image_mem_nhds_zero f hf_surj (hU_nhds 1)
  refine Filter.mem_of_superset hcl1_nhds fun y hy => ?_
  have hstep : ∀ (n : ℕ) (r : F), r ∈ closure (f '' U (n + 1)) →
      ∃ x ∈ U (n + 1), r - f x ∈ W (n + 1) := by
    intro n r hr
    have hnhds_r : (fun z : F => r - z) ⁻¹' W (n + 1) ∈ 𝓝 r := by
      have hcont : ContinuousAt (fun z : F => r - z) r :=
        (continuous_const.sub continuous_id).continuousAt
      exact hcont.preimage_mem_nhds (by simpa using hW_nhds (n + 1))
    obtain ⟨z, hz_nhds, ⟨x, hx, rfl⟩⟩ := mem_closure_iff_nhds.mp hr _ hnhds_r
    exact ⟨x, hx, hz_nhds⟩
  let build : (n : ℕ) → {p : E × F // p.1 ∈ U (n + 1) ∧ p.2 ∈ W (n + 1)} := fun n =>
    Nat.rec (motive := fun n => {p : E × F // p.1 ∈ U (n + 1) ∧ p.2 ∈ W (n + 1)})
      (by
        have h := hstep 0 y hy
        exact ⟨(Classical.choose h, y - f (Classical.choose h)),
          (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩)
      (fun n prev => by
        have h := hstep (n + 1) prev.1.2 prev.2.2.2
        exact ⟨(Classical.choose h, prev.1.2 - f (Classical.choose h)),
          (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩)
      n
  let x : ℕ → E := fun n => (build n).1.1
  let r : ℕ → F := fun n => (build n).1.2
  have hx_mem : ∀ n, x n ∈ U (n + 1) := fun n => (build n).2.1
  have hr_mem : ∀ n, r n ∈ W (n + 1) := fun n => (build n).2.2
  have hr_eq : ∀ n, r n = y - ∑ i ∈ Finset.range (n + 1), f (x i) := by
    intro n
    induction n with
    | zero =>
      simp [r, x, build]
    | succ n ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ← ih]
  let s : ℕ → E := fun N => ∑ i ∈ Finset.range N, x i
  have hs_mem_U0 : ∀ N, s N ∈ U 0 := by
    intro N
    have h1 : s N = ∑ i ∈ Finset.Ico 0 (0 + N), x i := by
      simp [s]
    rw [h1]
    exact sum_mem_of_add_subset (fun k => mem_of_mem_nhds (hU_nhds k)) hU_add hx_mem 0 N
  have hs_cauchy : CauchySeq s := by
    rw [cauchySeq_iff]
    intro S hS
    rw [uniformity_eq_comap_nhds_zero E] at hS
    rcases Filter.mem_comap.mp hS with ⟨T, hT, hTS⟩
    obtain ⟨m, hm⟩ := hU_basis.mem_iff.mp hT
    refine ⟨m, fun a ha b hb => hTS ?_⟩
    change s b - s a ∈ T
    rcases le_total a b with hab | hba
    · have hsub : s b - s a = ∑ i ∈ Finset.Ico a b, x i := by
        simp only [s]
        have hsplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
        abel
      rw [hsub]
      have hb_eq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      rw [hb_eq]
      exact hm (hU_basis.antitone ha
        (sum_mem_of_add_subset (fun k => mem_of_mem_nhds (hU_nhds k)) hU_add hx_mem a (b - a)))
    · have hsub : s b - s a = -(∑ i ∈ Finset.Ico b a, x i) := by
        simp only [s]
        have hsplit : Finset.range a = Finset.range b ∪ Finset.Ico b a := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
        abel
      rw [hsub]
      have ha_eq : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
      have hmem : ∑ i ∈ Finset.Ico b a, x i ∈ U b := by
        rw [ha_eq]
        exact sum_mem_of_add_subset (fun k => mem_of_mem_nhds (hU_nhds k)) hU_add hx_mem b (a - b)
      have hmem_neg : -(∑ i ∈ Finset.Ico b a, x i) ∈ U b := by
        have hneg_eq : -(∑ i ∈ Finset.Ico b a, x i) ∈ -U b := Set.neg_mem_neg.mpr hmem
        rwa [hU_sym b] at hneg_eq
      exact hm (hU_basis.antitone hb hmem_neg)
  obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have hx_lim_U0 : x_lim ∈ U 0 := hU0_closed.mem_of_tendsto hx_lim (Filter.Eventually.of_forall hs_mem_U0)
  have hfs_lim : Filter.Tendsto (fun N => f (s N)) Filter.atTop (𝓝 (f x_lim)) :=
    (hf_cont.tendsto x_lim).comp hx_lim
  have hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 (0 : F)) := by
    rw [hW0_basis.tendsto_right_iff]
    intro k _
    refine Filter.eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
    exact hW0_basis.antitone (Nat.le_succ_of_le hn) (hr_mem n).1
  have hfs_lim2 : Filter.Tendsto (fun n => f (s (n + 1))) Filter.atTop (𝓝 y) := by
    have heq : (fun n => f (s (n + 1))) = fun n => y - r n := by
      ext n
      rw [hr_eq n, sub_sub_cancel]
      simp [s, map_sum]
    rw [heq]
    simpa using tendsto_const_nhds.sub hr_tendsto
  have hfs_lim1 : Filter.Tendsto (fun n => f (s (n + 1))) Filter.atTop (𝓝 (f x_lim)) :=
    hfs_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have hfx_eq : f x_lim = y := tendsto_nhds_unique hfs_lim1 hfs_lim2
  exact ⟨x_lim, hU0_sub hx_lim_U0, hfx_eq⟩

lemma frechet_continuous_inv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [FirstCountableTopology E] [CompleteSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
    (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) (hf_cont : Continuous f)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) :
    Continuous g := by
  refine continuous_of_continuousAt_zero g.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro V hV
  have himg : f '' V ∈ 𝓝 (0 : F) :=
    frechet_open_mapping f hf_cont (Function.RightInverse.surjective hfg) hV
  refine Filter.mem_of_superset himg ?_
  rintro y ⟨x, hx, rfl⟩
  change g (f x) ∈ V
  rwa [hgf x]

end FrechetOpenMapping

section MainProof

lemma dual_basis_continuous
    {A M : Type*}
    [Ring A] [Algebra ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [ContinuousSMul ℂ A]
    [LocallyConvexSpace ℝ A] [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] [IsScalarTower ℂ Aᵐᵒᵖ M]
    [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul ℂ M]
    [LocallyConvexSpace ℝ M] [FirstCountableTopology M] [CompleteSpace M] [T2Space M]
    [ContinuousSMul Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M] :
    ∃ (k : ℕ) (m : Fin k → M) (β : Fin k → M →ₗ[ℂ] A),
      (∀ i, Continuous (β i)) ∧
      (∀ i (a : A) (x : M), β i (MulOpposite.op a • x) = β i x * a) ∧
      (∀ x : M, x = ∑ i, MulOpposite.op (β i x) • m i) := by
  obtain ⟨k, π, hπ_surj⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ M
  obtain ⟨ι, hπι⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  let m : Fin k → M := fun i => π (Pi.single i (1 : Aᵐᵒᵖ))
  let α : Fin k → M →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := fun i => (LinearMap.proj i).comp ι
  let β : Fin k → M →ₗ[ℂ] A := fun i =>
    { toFun := fun x => MulOpposite.unop (α i x)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by
        have h1 : c • x = (c • (1 : Aᵐᵒᵖ)) • x := by rw [smul_assoc, one_smul]
        rw [h1, map_smul, RingHom.id_apply]
        change MulOpposite.unop ((c • (1 : Aᵐᵒᵖ)) * α i x) = c • MulOpposite.unop (α i x)
        rw [smul_mul_assoc, one_mul]
        rfl }
  have hβ_right : ∀ i (a : A) (x : M), β i (MulOpposite.op a • x) = β i x * a := by
    intro i a x
    change MulOpposite.unop (α i (MulOpposite.op a • x)) = MulOpposite.unop (α i x) * a
    rw [map_smul]
    rfl
  have hrecon : ∀ x : M, x = ∑ i, MulOpposite.op (β i x) • m i := by
    intro x
    have hι : ι x = ∑ i : Fin k, α i x • Pi.single i (1 : Aᵐᵒᵖ) := by
      ext j
      simp [α, Finset.sum_apply, Pi.single_apply]
    have h1 : π (ι x) = x := LinearMap.congr_fun hπι x
    calc x = π (ι x) := h1.symm
      _ = π (∑ i : Fin k, α i x • Pi.single i (1 : Aᵐᵒᵖ)) := by rw [hι]
      _ = ∑ i : Fin k, π (α i x • Pi.single i (1 : Aᵐᵒᵖ)) := map_sum π _ _
      _ = ∑ i : Fin k, MulOpposite.op (β i x) • m i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          rfl
  -- Now prove continuity of β using the Fréchet Open Mapping Theorem on E = {v | e v = v}
  let π' : (Fin k → A) →ₗ[ℂ] M :=
    { toFun := fun v => ∑ i, MulOpposite.op (v i) • m i
      map_add' := fun v w => by
        simp only [Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : MulOpposite.op (c • v i) = c • MulOpposite.op (v i) := rfl
        rw [h, smul_assoc] }
  let ι' : M →ₗ[ℂ] (Fin k → A) :=
    { toFun := fun x i => β i x
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun c x => by ext i; simp [map_smul] }
  have hπ'_cont : Continuous π' := by
    change Continuous (fun v : Fin k → A => ∑ i, MulOpposite.op (v i) • m i)
    refine continuous_finset_sum _ fun i _ => ?_
    exact (MulOpposite.continuous_op.comp (continuous_apply i)).smul continuous_const
  have hπ'ι' : ∀ x : M, π' (ι' x) = x := fun x => (hrecon x).symm
  let e : (Fin k → A) →ₗ[ℂ] (Fin k → A) := ι'.comp π'
  have he_apply : ∀ v : Fin k → A, ∀ j : Fin k, e v j = ∑ i, β j (m i) * v i := by
    intro v j
    change β j (∑ i, MulOpposite.op (v i) • m i) = ∑ i, β j (m i) * v i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => hβ_right j (v i) (m i)
  have he_cont : Continuous e := by
    refine continuous_pi fun j => ?_
    have hfun : (fun v : Fin k → A => e v j) = fun v => ∑ i, β j (m i) * v i :=
      funext fun v => he_apply v j
    rw [hfun]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  let E : Submodule ℂ (Fin k → A) := LinearMap.ker (LinearMap.id - e)
  have hE_closed : IsClosed (E : Set (Fin k → A)) := by
    have hset : (E : Set (Fin k → A)) = {v | v = e v} := by
      ext v
      simp [E, LinearMap.mem_ker, sub_eq_zero]
    rw [hset]
    exact isClosed_eq continuous_id he_cont
  haveI : ContinuousSMul ℝ A :=
    ⟨by
      have h : (fun p : ℝ × A => p.1 • p.2) = fun p => (p.1 : ℂ) • p.2 := rfl
      rw [h]
      exact continuous_smul.comp (Complex.continuous_ofReal.prodMap continuous_id)⟩
  haveI : ContinuousSMul ℝ M :=
    ⟨by
      have h : (fun p : ℝ × M => p.1 • p.2) = fun p => (p.1 : ℂ) • p.2 := rfl
      rw [h]
      exact continuous_smul.comp (Complex.continuous_ofReal.prodMap continuous_id)⟩
  haveI : CompleteSpace E := hE_closed.completeSpace_coe
  haveI : IsUniformAddGroup E := E.toAddSubgroup.isUniformAddGroup
  haveI : FirstCountableTopology E := Topology.IsInducing.subtypeVal.firstCountableTopology
  haveI : ContinuousSMul ℝ E :=
    ⟨continuous_induced_rng.mpr (continuous_smul.comp (continuous_id.prodMap continuous_subtype_val))⟩
  let f : E →ₗ[ℝ] M := (π'.comp E.subtype).restrictScalars ℝ
  let g : M →ₗ[ℝ] E :=
    { toFun := fun x => ⟨ι' x, by
        simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        change ι' x = ι' (π' (ι' x))
        rw [hπ'ι' x]⟩
      map_add' := fun x y => by ext i; simp [ι', map_add]
      map_smul' := fun c x => by
        ext i
        change β i ((c : ℂ) • x) = c • β i x
        rw [map_smul]
        rfl }
  have hf_cont : Continuous f := hπ'_cont.comp continuous_subtype_val
  have hfg : ∀ x : M, f (g x) = x := fun x => hπ'ι' x
  have hgf : ∀ v : E, g (f v) = v := by
    intro v
    ext j
    have hv : v.1 = e v.1 := by
      have hmem := v.2
      simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
      exact hmem
    change e v.1 j = v.1 j
    rw [← hv]
  have hg_cont : Continuous g := frechet_continuous_inv f g hf_cont hfg hgf
  have hβ_cont : ∀ i, Continuous (β i) := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp hg_cont)
  exact ⟨k, m, β, hβ_cont, hβ_right, hrecon⟩

end MainProof

end OMA.P_mo_348679

theorem OMA.solution : type_of% @OMA.S_mo_348679.main := by
  intro A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨k, m, β, hβ_cont, hβ_right, hrecon⟩ := OMA.P_mo_348679.dual_basis_continuous (A := A) (M := M)
  -- Construct B_tensor : M ⊗[ℂ] N →ₗ[ℂ] (Fin k → N)
  let B_bilin : M →ₗ[ℂ] N →ₗ[ℂ] (Fin k → N) :=
    { toFun := fun x =>
        { toFun := fun y i => β i x • y
          map_add' := fun y₁ y₂ => by ext i; simp [smul_add]
          map_smul' := fun c y => by
            ext i
            simp only [Pi.smul_apply, RingHom.id_apply]
            exact smul_comm (β i x) c y }
      map_add' := fun x₁ x₂ => by
        ext y i
        simp [map_add, add_smul]
      map_smul' := fun c x => by
        ext y i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          RingHom.id_apply, map_smul, smul_assoc] }
  let B_tensor : M ⊗[ℂ] N →ₗ[ℂ] (Fin k → N) := TensorProduct.lift B_bilin
  let B_pre : ProjTensorPre M N →ₗ[ℂ] (Fin k → N) := B_tensor.comp ProjTensorPre.preToTensor.toLinearMap
  have hB_pre_cont : Continuous B_pre := by
    refine continuous_pi fun i => ?_
    haveI : PolynormableSpace ℂ N := OMA.P_mo_348679.polynormableSpace_complex N
    have hw_pre : WithSeminorms (projTensorSeminormFamily M N) :=
      (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf _).mpr rfl
    have hw_N : WithSeminorms (fun q : {q : Seminorm ℂ N // Continuous q} => q.1) :=
      PolynormableSpace.withSeminorms ℂ N
    refine hw_pre.continuous_of_isBounded hw_N ((LinearMap.proj i).comp B_pre) ?_
    intro q
    obtain ⟨r, q', hr_cont, hq'_cont, hbound⟩ :=
      OMA.P_mo_348679.smul_seminorm_bound (A := A) q.1 q.2
    let p : Seminorm ℂ M := r.comp (β i)
    have hp_cont : Continuous p := hr_cont.comp (hβ_cont i)
    refine ⟨{(⟨p, hp_cont⟩, ⟨q', hq'_cont⟩)}, 1, ?_⟩
    intro z
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
    change q.1 (B_tensor z.toTensor i) ≤ projTensorSeminorm p q' z.toTensor
    change q.1 (B_tensor z.toTensor i) ≤ sInf (projTensorSeminormRep p q' z.toTensor)
    have hnonempty : (projTensorSeminormRep p q' z.toTensor).Nonempty := by
      induction z.toTensor using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, by simp⟩
      | tmul x y => exact ⟨p x * q' y, 1, fun _ => x, fun _ => y, by simp, by simp⟩
      | add z₁ z₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨c₁, r₁, x₁, y₁, hz₁, hc₁⟩
        rcases ih₂ with ⟨c₂, r₂, x₂, y₂, hz₂, hc₂⟩
        refine ⟨c₁ + c₂, r₁ + r₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_⟩
        · rw [hz₁, hz₂, Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp
        · rw [hc₁, hc₂, Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp
    refine le_csInf hnonempty ?_
    rintro c ⟨len, x, y, hz, rfl⟩
    rw [hz, map_sum, Finset.sum_apply]
    have hq_sum_le : ∀ (s : Finset (Fin len)) (g : Fin len → N),
        q.1 (∑ j ∈ s, g j) ≤ ∑ j ∈ s, q.1 (g j) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (map_add_le_add q.1 _ _).trans (add_le_add le_rfl ih)
    calc q.1 (∑ j, B_tensor (x j ⊗ₜ[ℂ] y j) i)
        ≤ ∑ j, q.1 (B_tensor (x j ⊗ₜ[ℂ] y j) i) := hq_sum_le Finset.univ _
      _ = ∑ j, q.1 (β i (x j) • y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [B_tensor, B_bilin]
      _ ≤ ∑ j, r (β i (x j)) * q' (y j) :=
          Finset.sum_le_sum fun j _ => hbound (β i (x j)) (y j)
      _ = ∑ j, p (x j) * q' (y j) := rfl
  let B_preCLM : ProjTensorPre M N →L[ℂ] (Fin k → N) := ⟨B_pre, hB_pre_cont⟩
  haveI : UniformContinuousConstSMul ℂ (Fin k → N) :=
    ⟨fun c => uniformContinuous_addMonoidHom_of_continuous
      (f := DistribSMul.toAddMonoidHom (Fin k → N) c) (continuous_const_smul c)⟩
  let B_hat : ProjTensorProd M N →L[ℂ] (Fin k → N) := B_preCLM.fromCompletion
  have hB_balanced : balancedSubmodule A M N ≤ LinearMap.ker B_tensor := by
    rw [balancedSubmodule, Submodule.span_le]
    rintro _ ⟨x, a, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    ext i
    simp only [Pi.sub_apply, Pi.zero_apply, B_tensor, TensorProduct.lift.tmul, B_bilin,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hβ_right i a x, mul_smul, sub_self]
  have hB_hat_balanced : closedBalancedSubmodule A M N ≤ LinearMap.ker B_hat.toLinearMap := by
    rw [closedBalancedSubmodule]
    have hker_closed : IsClosed (LinearMap.ker B_hat.toLinearMap : Set (ProjTensorProd M N)) :=
      isClosed_eq B_hat.continuous continuous_const
    refine Submodule.topologicalClosure_minimal _ ?_ hker_closed
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearMap.mem_ker]
    change B_hat (ProjTensorPre.ofTensor z : ProjTensorProd M N) = 0
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    exact hB_balanced hz
  let B_mod : ProjModTensor A M N →ₗ[ℂ] (Fin k → N) :=
    (closedBalancedSubmodule A M N).liftQ B_hat.toLinearMap hB_hat_balanced
  let S : (Fin k → N) →ₗ[ℂ] AlgModTensor A M N :=
    { toFun := fun v => ∑ i, (balancedSubmodule A M N).mkQ (m i ⊗ₜ[ℂ] v i)
      map_add' := fun v w => by
        simp only [Pi.add_apply, TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, TensorProduct.tmul_smul, map_smul, Finset.smul_sum,
          RingHom.id_apply] }
  let Φ : ProjModTensor A M N →ₗ[ℂ] AlgModTensor A M N := S.comp B_mod
  have hcanon_mk : ∀ z : M ⊗[ℂ] N,
      canonTensorMap A M N ((balancedSubmodule A M N).mkQ z) =
        (closedBalancedSubmodule A M N).mkQ (complCoeLM M N z) := fun _ => rfl
  have hB_mod_mk : ∀ z : ProjTensorProd M N,
      B_mod ((closedBalancedSubmodule A M N).mkQ z) = B_hat z := fun _ => rfl
  have hleft : Function.LeftInverse Φ (canonTensorMap A M N) := by
    intro w
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
      change Φ (canonTensorMap A M N ((balancedSubmodule A M N).mkQ z)) =
        (balancedSubmodule A M N).mkQ z
      induction z using TensorProduct.induction_on with
      | zero => simp [map_zero]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, ih₁, ih₂]
      | tmul x y =>
        rw [hcanon_mk]
        change S (B_mod ((closedBalancedSubmodule A M N).mkQ (complCoeLM M N (x ⊗ₜ[ℂ] y)))) =
          (balancedSubmodule A M N).mkQ (x ⊗ₜ[ℂ] y)
        rw [hB_mod_mk]
        change S (B_hat (ProjTensorPre.ofTensor (x ⊗ₜ[ℂ] y) : ProjTensorProd M N)) =
          (balancedSubmodule A M N).mkQ (x ⊗ₜ[ℂ] y)
        rw [ContinuousLinearMap.fromCompletion_apply_coe]
        have hBxy : B_preCLM (ProjTensorPre.ofTensor (x ⊗ₜ[ℂ] y)) = fun i => β i x • y := by
          ext i
          change B_tensor (x ⊗ₜ[ℂ] y) i = β i x • y
          simp [B_tensor, B_bilin]
        rw [hBxy]
        change ∑ i, (balancedSubmodule A M N).mkQ (m i ⊗ₜ[ℂ] (β i x • y)) =
          (balancedSubmodule A M N).mkQ (x ⊗ₜ[ℂ] y)
        have hstep : ∀ i, (balancedSubmodule A M N).mkQ (m i ⊗ₜ[ℂ] (β i x • y)) =
            (balancedSubmodule A M N).mkQ ((MulOpposite.op (β i x) • m i) ⊗ₜ[ℂ] y) := by
          intro i
          symm
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact Submodule.subset_span ⟨m i, β i x, y, rfl⟩
        simp_rw [hstep]
        rw [← map_sum, ← TensorProduct.sum_tmul, ← hrecon x]
  have hright : Function.RightInverse Φ (canonTensorMap A M N) := by
    -- Define T : (Fin k → N) →ₗ[ℂ] ProjTensorProd M N and prove it is continuous
    let T_pre : Fin k → N →ₗ[ℂ] ProjTensorPre M N := fun i =>
      { toFun := fun y => ProjTensorPre.ofTensor (m i ⊗ₜ[ℂ] y)
        map_add' := fun y₁ y₂ => by
          change ProjTensorPre.ofTensor (m i ⊗ₜ[ℂ] (y₁ + y₂)) =
            ProjTensorPre.ofTensor (m i ⊗ₜ[ℂ] y₁ + m i ⊗ₜ[ℂ] y₂)
          rw [TensorProduct.tmul_add]
        map_smul' := fun c y => by
          change ProjTensorPre.ofTensor (m i ⊗ₜ[ℂ] (c • y)) =
            ProjTensorPre.ofTensor (c • (m i ⊗ₜ[ℂ] y))
          rw [TensorProduct.tmul_smul] }
    have hT_pre_cont : ∀ i, Continuous (T_pre i) := by
      intro i
      haveI : PolynormableSpace ℂ N := OMA.P_mo_348679.polynormableSpace_complex N
      have hw_N : WithSeminorms (fun q : {q : Seminorm ℂ N // Continuous q} => q.1) :=
        PolynormableSpace.withSeminorms ℂ N
      have hw_pre : WithSeminorms (projTensorSeminormFamily M N) :=
        (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf _).mpr rfl
      refine hw_N.continuous_of_isBounded hw_pre (T_pre i) ?_
      intro pq
      refine ⟨{pq.2}, ⟨pq.1.1 (m i), apply_nonneg pq.1.1 (m i)⟩, ?_⟩
      intro y
      simp only [Finset.sup_singleton, Seminorm.comp_apply, Seminorm.smul_apply]
      change sInf (projTensorSeminormRep pq.1.1 pq.2.1 (m i ⊗ₜ[ℂ] y)) ≤ pq.1.1 (m i) * pq.2.1 y
      have hbdd : BddBelow (projTensorSeminormRep pq.1.1 pq.2.1 (m i ⊗ₜ[ℂ] y)) := by
        refine ⟨0, ?_⟩
        rintro c ⟨r, x, y', -, rfl⟩
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (apply_nonneg pq.1.1 (x j)) (apply_nonneg pq.2.1 (y' j))
      exact csInf_le hbdd ⟨1, fun _ => m i, fun _ => y, by simp, by simp⟩
    let T : (Fin k → N) →ₗ[ℂ] ProjTensorProd M N :=
      { toFun := fun v => ∑ i, ((T_pre i (v i) : ProjTensorPre M N) : ProjTensorProd M N)
        map_add' := fun v w => by
          simp only [Pi.add_apply, map_add, UniformSpace.Completion.coe_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, map_smul, UniformSpace.Completion.coe_smul, Finset.smul_sum,
            RingHom.id_apply] }
    have hT_cont : Continuous T := by
      change Continuous (fun v : Fin k → N =>
        ∑ i, ((T_pre i (v i) : ProjTensorPre M N) : ProjTensorProd M N))
      refine continuous_finset_sum _ fun i _ => ?_
      exact (UniformSpace.Completion.continuous_coe _).comp ((hT_pre_cont i).comp (continuous_apply i))
    have hF_mem : ∀ z : ProjTensorProd M N, z - T (B_hat z) ∈ closedBalancedSubmodule A M N := by
      have hclosed : IsClosed {z : ProjTensorProd M N | z - T (B_hat z) ∈ closedBalancedSubmodule A M N} :=
        (Submodule.isClosed_topologicalClosure _).preimage
          (continuous_id.sub (hT_cont.comp B_hat.continuous))
      have hdense : ∀ u : ProjTensorPre M N,
          (u : ProjTensorProd M N) - T (B_hat u) ∈ closedBalancedSubmodule A M N := by
        intro u
        rcases u with ⟨z⟩
        induction z using TensorProduct.induction_on with
        | zero =>
          have h0 : (ProjTensorPre.ofTensor (0 : M ⊗[ℂ] N) : ProjTensorProd M N) = 0 := rfl
          rw [h0, map_zero, map_zero, sub_zero]
          exact Submodule.zero_mem _
        | add z₁ z₂ ih₁ ih₂ =>
          have hadd : (ProjTensorPre.ofTensor (z₁ + z₂) : ProjTensorProd M N) =
              (ProjTensorPre.ofTensor z₁ : ProjTensorProd M N) +
              (ProjTensorPre.ofTensor z₂ : ProjTensorProd M N) :=
            UniformSpace.Completion.coe_add _ _
          rw [hadd, map_add, map_add, add_sub_add_comm]
          exact Submodule.add_mem _ ih₁ ih₂
        | tmul x y =>
          rw [ContinuousLinearMap.fromCompletion_apply_coe]
          have hBxy : B_preCLM (ProjTensorPre.ofTensor (x ⊗ₜ[ℂ] y)) = fun i => β i x • y := by
            ext i
            change B_tensor (x ⊗ₜ[ℂ] y) i = β i x • y
            simp [B_tensor, B_bilin]
          rw [hBxy]
          have hTxy : T (fun i => β i x • y) =
              complCoeLM M N (∑ i, m i ⊗ₜ[ℂ] (β i x • y)) := by
            rw [map_sum]
            rfl
          rw [hTxy]
          change complCoeLM M N (x ⊗ₜ[ℂ] y) - complCoeLM M N (∑ i, m i ⊗ₜ[ℂ] (β i x • y)) ∈
            closedBalancedSubmodule A M N
          rw [← map_sub]
          refine Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem ?_)
          have hrew : x ⊗ₜ[ℂ] y - ∑ i, m i ⊗ₜ[ℂ] (β i x • y) =
              ∑ i, ((MulOpposite.op (β i x) • m i) ⊗ₜ[ℂ] y - m i ⊗ₜ[ℂ] (β i x • y)) := by
            rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul, ← hrecon x]
          rw [hrew]
          exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨m i, β i x, y, rfl⟩
      intro z
      exact UniformSpace.Completion.induction_on z hclosed hdense
    intro w
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
      have hcanon_S : ∀ v : Fin k → N,
          canonTensorMap A M N (S v) = (closedBalancedSubmodule A M N).mkQ (T v) := by
        intro v
        change canonTensorMap A M N (∑ i, (balancedSubmodule A M N).mkQ (m i ⊗ₜ[ℂ] v i)) =
          (closedBalancedSubmodule A M N).mkQ (T v)
        rw [map_sum]
        simp_rw [hcanon_mk]
        rw [← map_sum]
        rfl
      change canonTensorMap A M N (S (B_mod ((closedBalancedSubmodule A M N).mkQ z))) =
        (closedBalancedSubmodule A M N).mkQ z
      rw [hB_mod_mk, hcanon_S (B_hat z), Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have hneg := Submodule.neg_mem (closedBalancedSubmodule A M N) (hF_mem z)
      simpa using hneg
  exact ⟨hleft.injective, hright.surjective⟩
