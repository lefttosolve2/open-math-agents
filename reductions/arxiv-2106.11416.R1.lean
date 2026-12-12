import OMAStatements.S_arxiv_2106_11416

-- Credit: @Ethant35

/-!
Transfer from generic force levels to all finite fibers.

For F the gradient of the potential the trace of DF is
2 + ∑ mᵢ / ‖x-zᵢ‖³. Thus at least one diagonal entry is positive.
Near any isolated zero a change of coordinates replaces the corresponding
input coordinate by that component of F. On the resulting coordinate
line the other component is a continuous function with an isolated zero.
Its image need not contain a neighborhood of zero. It does contain a
short interval on one side of zero, and the intermediate values persist
in the image under small changes of the transverse coordinate.

Separate the original zeros by disjoint open sets, group them by the
axis and sign of this interval, then use a common small displacement in
each group. Four points of any dense set of levels suffice. No assumption
on the multiplicity of the original zeros is required.

At each such level the index estimate H1 would leave only the positive
determinant equilibria to count. Two distinct equilibria have combined
inverse-cube weight at least two. Remove the possible single point of
weight below one, translate the force level to zero, and use H2.
The last step expands the determinant as a weighted sum of squared
triangle areas minus a scalar function of the inverse-cube weight.
-/

namespace OMA.R_arxiv_2106_11416_R1

open Set Filter Topology
open scoped RealInnerProductSpace

lemma source_derivative (z w : (EuclideanSpace ℝ (Fin 2))) (m : ℝ) (hw : w ≠ z) :
    ∃ L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
      HasStrictFDerivAt (fun x => (m / ‖x-z‖ ^ 3) • (x-z)) L w ∧
      ∀ v, L v = (m / ‖w-z‖^3) • v -
        (3*m*⟪w-z,v⟫ / ‖w-z‖^5) • (w-z) := by
  have h : ‖w-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have hs := (hasStrictFDerivAt_norm_sq (w-z)).sqrt (by exact pow_ne_zero _ h)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hi := (hasStrictDerivAt_inv (pow_ne_zero 3 h)).comp_hasStrictFDerivAt (w-z) (hs.pow 3)
  have hd := ((hi.const_mul m).smul (hasStrictFDerivAt_id (𝕜 := ℝ) (w-z))).comp w
    ((hasStrictFDerivAt_id w).sub_const z)
  simp only [div_eq_mul_inv] at hd ⊢
  refine ⟨_, hd, ?_⟩
  · intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, Function.comp_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat]
    rw [sub_eq_add_neg _ (_ • (w-z)), ← neg_smul, show (3 : ℕ) - 1 = 2 by decide]
    congr 2
    field_simp

lemma source_trace {z w : (EuclideanSpace ℝ (Fin 2))} {m : ℝ} (hw : w ≠ z)
    (L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)))
    (hl : ∀ v, L v = (m / ‖w-z‖^3) • v -
      (3*m*⟪w-z,v⟫ / ‖w-z‖^5) • (w-z)) :
    L (EuclideanSpace.single 0 1) 0 + L (EuclideanSpace.single 1 1) 1 =
      -(m / ‖w-z‖ ^ 3) := by
  have h : ‖w-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have he : ‖w-z‖^2 = (w-z) 0 ^ 2 + (w-z) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [hl, hl]
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true,
    one_mul, mul_one]
  simp only [PiLp.sub_apply] at he
  field_simp
  linear_combination 3 * m * he

lemma positive_diagonal {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (w : (EuclideanSpace ℝ (Fin 2))) (hw : ∀ i, w ≠ z i) :
    ∃ L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
      HasStrictFDerivAt (fun x => x - ∑ i, (m i / ‖x-z i‖ ^ 3) • (x-z i)) L w ∧
      (0 < L (EuclideanSpace.single 0 1) 0 ∨ 0 < L (EuclideanSpace.single 1 1) 1) := by
  choose A ha hb using fun i => source_derivative (z i) w (m i) (hw i)
  have hA := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => ha i)
  refine ⟨_, (hasStrictFDerivAt_id w).fun_sub hA, ?_⟩
  have hx : ∑ i, (A i (EuclideanSpace.single 0 1) 0 +
          A i (EuclideanSpace.single 1 1) 1) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [source_trace (hw i) (A i) (hb i)]
    exact neg_nonpos.mpr (div_nonneg (hm i).le (pow_nonneg (norm_nonneg _) _))
  rw [Finset.sum_add_distrib] at hx
  have hcoord (i : Fin 2) (v : (EuclideanSpace ℝ (Fin 2))) :
      (∑ k, A k v) i = ∑ k, A k v i := map_sum (EuclideanSpace.proj i) (fun k => A k v) _
  simp only [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
    sum_apply, hcoord, PiLp.single_apply, if_true]
  by_contra! hc
  linarith




lemma coord_cases (i j k : Fin 2) (h : i ≠ j) : k = i ∨ k = j := by
  omega

lemma chart_exists {F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {a : (EuclideanSpace ℝ (Fin 2))}
    {L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))} (hd : HasStrictFDerivAt F L a)
    {i j : Fin 2} (hij : i ≠ j) (hi : 0 < L (EuclideanSpace.single i 1) i) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ),
      a ∈ e.source ∧ ∀ x, e x = (F x i, x j) := by
  let T := ((EuclideanSpace.proj i).comp L).prod (EuclideanSpace.proj j)
  have ht : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvi : L v i = 0 := congrArg Prod.fst hv
    have hvj : v j = 0 := congrArg Prod.snd hv
    have he : v = v i • EuclideanSpace.single i 1 := by
      ext k
      rcases coord_cases i j k hij with rfl | rfl
      · simp
      · simp [hvj, Ne.symm hij]
    have h0 : v i = 0 := by
      rw [he, map_smul, PiLp.smul_apply, smul_eq_mul] at hvi
      exact (mul_eq_zero.mp hvi).resolve_right hi.ne'
    rw [he, h0, zero_smul]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Module.finrank_prod]
  let A := (LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap ht hdim).toContinuousLinearEquiv
  have hc : HasStrictFDerivAt (fun x => (F x i, x j)) (A : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × ℝ)) a :=
    (((EuclideanSpace.proj i).hasStrictFDerivAt).comp a hd).prodMk
      (EuclideanSpace.proj j).hasStrictFDerivAt
  exact ⟨hc.toOpenPartialHomeomorph _, hc.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

lemma signed_interval (u v : (EuclideanSpace ℝ (Fin 2)) → ℝ) (j : Fin 2)
    (hu : ∀ t, ContinuousAt u (EuclideanSpace.single j t))
    (hv : ∀ t, ContinuousAt v (EuclideanSpace.single j t))
    (hu0 : ∀ t, u (EuclideanSpace.single j t) = 0)
    (c : ℝ) (hc : c ≠ 0) (hvc : ∀ t, v (EuclideanSpace.single j t) = c) :
    ∃ pos : Bool, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᶠ b : (EuclideanSpace ℝ (Fin 2)) in 𝓝 (EuclideanSpace.single j (if pos then t else -t)),
        (u b < b j ∧ b j < v b) ∨ (v b < b j ∧ b j < u b) := by
  have hj : Continuous (fun b : (EuclideanSpace ℝ (Fin 2)) => b j) := (EuclideanSpace.proj j).continuous
  rcases hc.lt_or_gt with h | h
  · refine ⟨false, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (neg_pos.mpr h))] with t ht ht'
    have ht0 : 0 < t := ht
    have htc : t < -c := ht'
    have hs : (EuclideanSpace.single j (-t)) j = -t := by simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    filter_upwards [(hv (-t)).eventually_lt hj.continuousAt (by rw [hvc, hs]; linarith),
      hj.continuousAt.eventually_lt (hu (-t)) (by rw [hu0, hs]; linarith)] with b hb hb'
    exact Or.inr ⟨hb,hb'⟩
  · refine ⟨true, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds h)] with t ht ht'
    have ht0 : 0 < t := ht
    have htc : t < c := ht'
    have hs : (EuclideanSpace.single j t) j = t := by simp
    simp only [↓reduceIte]
    filter_upwards [(hu t).eventually_lt hj.continuousAt (by rw [hu0, hs]; exact ht0),
      hj.continuousAt.eventually_lt (hv t) (by rw [hvc, hs]; exact htc)] with b hb hb'
    exact Or.inl ⟨hb,hb'⟩


lemma local_capture (F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (a : (EuclideanSpace ℝ (Fin 2))) (ha : F a = 0)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : U ∈ 𝓝 a) (hF : ∀ x ∈ U, ContinuousAt F x)
    (hiso : ∀ x ∈ U, F x = 0 → x = a) (i j : Fin 2) (hij : i ≠ j)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ))
    (he : a ∈ e.source) (hfun : ∀ x, e x = (F x i, x j)) :
    ∃ pos : Bool, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᶠ b : (EuclideanSpace ℝ (Fin 2)) in 𝓝 (EuclideanSpace.single j (if pos then t else -t)),
        ∃ x ∈ U, F x = b := by
  have hea : e a = (0, a j) := by simp [hfun, ha]
  have he0 : (0, a j) ∈ e.target := hea ▸ e.map_source he
  have hs : e.symm (0, a j) = a := by rw [← hea, e.left_inv he]
  have hm : {p | p ∈ e.target ∧ e.symm p ∈ U} ∈ 𝓝 ((0:ℝ), a j) :=
    inter_mem (e.open_target.mem_nhds he0) (e.symm.continuousAt he0 (by rwa [hs]))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hm
  let r := a j + δ/2
  have hr : a j < r := lt_add_of_pos_right _ (by positivity)
  have hbox (s t : ℝ) (hs : |s| < δ) (ht : t ∈ Icc (a j) r) :
      (s,t) ∈ e.target ∧ e.symm (s,t) ∈ U := by
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, max_lt_iff]
    exact ⟨hs, by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; unfold r at ht; linarith [ht.2]⟩
  let q : ℝ × ℝ → ℝ := fun p => F (e.symm p) j
  have hq (s t : ℝ) (hs : |s| < δ) (ht : t ∈ Icc (a j) r) :
      ContinuousAt q (s,t) := by
    obtain ⟨hp, hu⟩ := hbox s t hs ht
    exact (EuclideanSpace.proj j).continuous.continuousAt.comp
      ((hF _ hu).comp (e.symm.continuousAt hp))
  have heq (s t : ℝ) (hs : |s| < δ) (ht : t ∈ Icc (a j) r) :
      F (e.symm (s,t)) i = s ∧ (e.symm (s,t)) j = t := by
    have := e.right_inv (hbox s t hs ht).1
    rwa [hfun, Prod.mk.injEq] at this
  have hz : |(0 : ℝ)| < δ := by simpa
  have hl : a j ∈ Icc (a j) r := left_mem_Icc.mpr hr.le
  have hu : r ∈ Icc (a j) r := right_mem_Icc.mpr hr.le
  have h0 : q (0,a j) = 0 := by simp [q,hs,ha]
  have h1 : q (0,r) ≠ 0 := by
    intro hz'
    have h' := heq 0 r hz hu
    have hf : F (e.symm (0,r)) = 0 := by
      ext k
      rcases coord_cases i j k hij with rfl | rfl
      · exact h'.1
      · exact hz'
    have hja := hiso _ (hbox 0 r hz hu).2 hf
    exact hr.ne (by rw [← h'.2, hja])
  let g := fun (t : ℝ) (b : (EuclideanSpace ℝ (Fin 2))) => q (b i,t)
  have hc (t : ℝ) (ht : t ∈ Icc (a j) r) (v : ℝ) :
      ContinuousAt (g t) (EuclideanSpace.single j v) := by
    have hi : (EuclideanSpace.single j v) i = 0 := by simp [hij]
    have hp : ContinuousAt q ((EuclideanSpace.single j v) i, t) := by
      rw [hi]
      exact hq 0 t hz ht
    exact hp.comp (f := fun b : (EuclideanSpace ℝ (Fin 2)) => (b i, t))
      ((EuclideanSpace.proj i).continuous.continuousAt.prodMk continuousAt_const)
  obtain ⟨pos, hpos⟩ := signed_interval (g (a j)) (g r) j (hc _ hl) (hc _ hu)
    (by intro t; simpa [g,hij]) (q (0,r)) h1 (by intro t; simp [g,hij])
  refine ⟨pos, ?_⟩
  filter_upwards [hpos] with t ht
  have hb0 : ∀ᶠ b : (EuclideanSpace ℝ (Fin 2)) in 𝓝 (EuclideanSpace.single j (if pos then t else -t)), |b i| < δ :=
    ((EuclideanSpace.proj i).continuous.abs.continuousAt).eventually_lt continuousAt_const
      (by change |(EuclideanSpace.single j _) i| < δ; simpa [hij])
  filter_upwards [ht,hb0] with b hbounds hbi
  have hg : ContinuousOn (fun t => g t b) (Icc (a j) r) := by
    intro y hy
    exact ((hq (b i) y hbi hy).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have him : b j ∈ (fun t => g t b) '' Icc (a j) r := by
    rcases hbounds with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact intermediate_value_Icc hr.le hg ⟨hx.le, hy.le⟩
    · exact intermediate_value_Icc' hr.le hg ⟨hx.le, hy.le⟩
  obtain ⟨y, hy, hby⟩ := him
  refine ⟨e.symm (b i, y), (hbox (b i) y hbi hy).2, ?_⟩
  ext k
  rcases coord_cases i j k hij with rfl | rfl
  · exact (heq _ _ hbi hy).1
  · exact hby


lemma four_levels (F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (D S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : S.Finite) (U : (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))) (hU : S.PairwiseDisjoint U)
    (hc : ∀ a ∈ S, ∃ l : Fin 2 × Bool, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᶠ b : (EuclideanSpace ℝ (Fin 2)) in 𝓝 (EuclideanSpace.single l.1 (if l.2 then t else -t)),
        ∃ x ∈ U a ∩ D, F x = b)
    (N : ℕ) (hgood : Dense {b | {x ∈ D | F x = b}.Finite ∧
      {x ∈ D | F x = b}.ncard ≤ N}) : S.ncard ≤ 4 * N := by
  classical
  choose! label hlabel using hc
  let axis : (Fin 2 × Bool) → ℝ → (EuclideanSpace ℝ (Fin 2)) :=
    fun l t => EuclideanSpace.single l.1 (if l.2 then t else -t)
  have hcommon : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
      ∀ᶠ b in 𝓝 (axis (label a) t), ∃ x ∈ U a ∩ D, F x = b :=
    hS.eventually_all.mpr hlabel
  obtain ⟨t,ht⟩ := hcommon.exists
  have hone (l : Fin 2 × Bool) :
      ∃ b, ({x ∈ D | F x = b}.Finite ∧ {x ∈ D | F x = b}.ncard ≤ N) ∧
        ∀ a ∈ S, label a = l → ∃ x ∈ U a ∩ D, F x = b := by
    have hp : ∀ᶠ b in 𝓝 (axis l t), ∀ a ∈ S,
        label a = l → ∃ x ∈ U a ∩ D, F x = b := by
      rw [hS.eventually_all]
      intro a ha
      by_cases he : label a = l
      · subst l
        exact (ht a ha).mono fun _ hb _ => hb
      · exact Eventually.of_forall fun _ h => (he h).elim
    obtain ⟨b,hb,hg⟩ := mem_closure_iff_nhds.mp (hgood (axis l t)) _ hp
    exact ⟨b, hg, hb⟩
  choose b hb hc' using hone
  let R := fun l => {x ∈ D | F x = b l}
  choose! w hw he using fun a ha => hc' (label a) a ha rfl
  have hint : S.InjOn w := by
    intro x hx y hy heq
    by_contra hn
    have hxy := hU hx hy hn
    exact Set.disjoint_left.mp hxy (hw x hx).1 (heq.symm ▸ (hw y hy).1)
  calc
    S.ncard ≤ (⋃ l, R l).ncard := Set.ncard_le_ncard_of_injOn w
      (fun a ha => mem_iUnion.mpr ⟨label a, (hw a ha).2, he a ha⟩)
      hint (finite_iUnion fun l => (hb l).1)
    _ ≤ ∑ l, (R l).ncard := Set.ncard_iUnion_le_of_fintype R
    _ ≤ ∑ _ : Fin 2 × Bool, N := Finset.sum_le_sum fun l _ => (hb l).2
    _ = 4 * N := by simp


/-- A dense bound at nearby force levels controls every finite zero fiber.
Each zero is counted using one of four signed coordinate directions. -/
lemma finite_from_dense (F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (hD : IsOpen D)
    (hd : ∀ x ∈ D, ∃ L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
      HasStrictFDerivAt F L x ∧
        (0 < L (EuclideanSpace.single 0 1) 0 ∨ 0 < L (EuclideanSpace.single 1 1) 1))
    (hfin : {x ∈ D | F x = 0}.Finite)
    (N : ℕ) (hgood : Dense {b | {x ∈ D | F x = b}.Finite ∧
      {x ∈ D | F x = b}.ncard ≤ N}) : {x ∈ D | F x = 0}.ncard ≤ 4 * N := by
  obtain ⟨U, hu, hsep⟩ := hfin.t2_separation
  refine four_levels F D _ hfin U hsep ?_ N hgood
  intro a ha
  have hU : U a ∩ D ∈ 𝓝 a :=
    inter_mem ((hu a).2.mem_nhds (hu a).1) (hD.mem_nhds ha.1)
  have hf : ∀ x ∈ U a ∩ D, ContinuousAt F x := by
    intro x hx
    obtain ⟨_, h, _⟩ := hd x hx.2
    exact h.continuousAt
  have hiso : ∀ x ∈ U a ∩ D, F x = 0 → x = a := by
    intro x hx he
    by_contra hne
    exact Set.disjoint_left.mp (hsep ⟨hx.2, he⟩ ha hne) (hu x).1 hx.1
  obtain ⟨L, hL, hpos⟩ := hd a ha.1
  obtain ⟨i,j,hij,hi⟩ : ∃ i j : Fin 2, i ≠ j ∧ 0 < L (EuclideanSpace.single i 1) i := by
    rcases hpos with h | h
    · exact ⟨0, 1, by decide, h⟩
    · exact ⟨1, 0, by decide, h⟩
  obtain ⟨e, he, heq⟩ := chart_exists hL hij hi
  obtain ⟨pos,hp⟩ := local_capture F a ha.2 _ hU hf hiso i j hij e he heq
  exact ⟨(j,pos), hp⟩

lemma kernel_order {r s m : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) :
    0 ≤ (m / s^3 - m / r^3) * (r^2 - s^2) := by
  rcases le_total r s with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (div_le_div_of_nonneg_left hm.le (by positivity)
        (pow_le_pow_left₀ hr.le h _)))
      (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h _))
  · exact mul_nonneg
      (sub_nonneg.mpr (div_le_div_of_nonneg_left hm.le (by positivity)
        (pow_le_pow_left₀ hs.le h _)))
      (sub_nonneg.mpr (pow_le_pow_left₀ hs.le h _))

lemma force_pair {x y z : (EuclideanSpace ℝ (Fin 2))} {m : ℝ} (hx : x ≠ z) (hy : y ≠ z) (hm : 0 < m) :
    2 * ⟪(m / ‖x-z‖ ^ 3) • (x-z) - (m / ‖y-z‖ ^ 3) • (y-z), x-y⟫ ≤
      (m / ‖x-z‖ ^ 3 + m / ‖y-z‖ ^ 3) * ‖x-y‖^2 := by
  have h := kernel_order (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) hm
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have he : x-y = (x-z) - (y-z) := by abel
  rw [he, inner_sub_right (x-z) (x-z) (y-z), inner_sub_right (y-z) (x-z) (y-z),
    real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_sub_sq_real (x-z) (y-z), real_inner_comm (y-z) (x-z)]
  linarith only [h]


lemma separation {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    {x y : (EuclideanSpace ℝ (Fin 2))} (hx : ∀ i, x ≠ z i) (hy : ∀ i, y ≠ z i) (hne : x ≠ y)
    (hf : x - ∑ i, (m i / ‖x-z i‖^3) • (x-z i) =
      y - ∑ i, (m i / ‖y-z i‖^3) • (y-z i)) :
    2 ≤ (∑ i, m i / ‖x-z i‖^3) + ∑ i, m i / ‖y-z i‖^3 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => force_pair (hx i) (hy i) (hm i))
  have he {u v : (EuclideanSpace ℝ (Fin 2))} (ha : x-u = y-v) : u-v = x-y := by
    calc
      u-v = x-y - (x-u) + (y-v) := by abel
      _ = x-y := by rw [ha]; abel
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← sum_inner, Finset.sum_sub_distrib, he hf, real_inner_self_eq_norm_sq] at h
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _)


lemma far_field {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (b : (EuclideanSpace ℝ (Fin 2))) :
    ∃ R : ℝ, ∀ x : (EuclideanSpace ℝ (Fin 2)), R < ‖x‖ →
      0 < ⟪x - (∑ i, (m i / ‖x-z i‖^3) • (x-z i)) - b, x⟫ := by
  let C := ∑ i, ‖z i‖
  let M := ∑ i, m i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (hm i).le
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max (1+C) (‖b‖+M), ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hx
  have hx0 : 0 < ‖x‖ := by linarith
  let T := ∑ i, (m i / ‖x-z i‖^3) • (x-z i)
  have ht : ‖T‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    have hzi : ‖z i‖ ≤ C :=
      Finset.single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) hi
    have hd : 1 < ‖x-z i‖ := by linarith [norm_sub_norm_le x (z i)]
    have hd0 : 0 < ‖x-z i‖ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hm i) (by positivity))]
    field_simp
    nlinarith [mul_nonneg (hm i).le (show 0 ≤ ‖x-z i‖^2 - 1 by nlinarith)]
  rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have hb := real_inner_le_norm b x
  have ha := (real_inner_le_norm T x).trans (mul_le_mul_of_nonneg_right ht hx0.le)
  change 0 < ‖x‖ ^ 2 - ⟪T,x⟫ - ⟪b,x⟫
  nlinarith [mul_pos (sub_pos.mpr h2) hx0]

/-- At a pole all the masses placed there contribute with the same sign.
The scalar multiplying the radial component removes the singularity. -/
lemma near_site {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (b : (EuclideanSpace ℝ (Fin 2))) (k : Fin n) :
    ∀ᶠ x in 𝓝[≠] (z k),
      ⟪x - (∑ i, (m i / ‖x-z i‖^3) • (x-z i)) - b, x-z k⟫ < 0 := by
  classical
  let a := z k
  let g (i : Fin n) (x : (EuclideanSpace ℝ (Fin 2))) :=
    if z i = a then m i else ‖x-a‖ * ⟪(m i / ‖x-z i‖^3) • (x-z i), x-a⟫
  have hg (i : Fin n) : ContinuousAt (g i) a := by
    unfold g
    by_cases hi : z i = a
    · simp only [hi, ↓reduceIte]
      exact continuousAt_const
    · simp only [hi, ↓reduceIte]
      have hn : ‖a-z i‖ ^ 3 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hi)))
      fun_prop
  let p := fun x : (EuclideanSpace ℝ (Fin 2)) => ‖x-a‖ * ⟪x-b, x-a⟫ - ∑ i, g i x
  have hp : ContinuousAt p a := by
    unfold p
    have hs : ContinuousAt (fun x => ∑ i, g i x) a :=
      tendsto_finsetSum _ fun i _ => hg i
    exact ContinuousAt.sub (by fun_prop) hs
  have hg' : 0 < ∑ i, g i a := by
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : z i = a
      · simpa [g,hi] using (hm i).le
      · simp [g,hi]
    · exact ⟨k, Finset.mem_univ _, by simpa [g,a] using hm k⟩
  have hp0 : p a < 0 := by simp [p, hg']
  have hsmall : ∀ᶠ x in 𝓝[≠] a, p x < 0 :=
    (hp.eventually_lt continuousAt_const hp0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with x hx hxa
  have hn : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  have he (i : Fin n) : g i x = ‖x-a‖ * ⟪(m i / ‖x-z i‖^3) • (x-z i), x-a⟫ := by
    unfold g
    split_ifs with h
    · rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    · rfl
  apply neg_of_mul_neg_right _ hn.le
  change ‖x-a‖ * ⟪x - _ - b, x-a⟫ < 0
  rw [sub_right_comm, inner_sub_left, sum_inner, mul_sub, Finset.mul_sum]
  simp_rw [← he]
  exact hx

open MeasureTheory in
lemma dense_regular (F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ x ∈ D, DifferentiableAt ℝ F x) :
    Dense {b | ∀ x ∈ D, F x = b → (fderiv ℝ F x).det ≠ 0} := by
  let S := {x ∈ D | (fderiv ℝ F x).det = 0}
  have hz : volume (F '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ F) (fun x hx => (hd x hx.1).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hx.2)
  apply volume.dense_of_ae
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro b hb
  simp only [mem_ofPred, not_forall, not_not] at hb
  obtain ⟨x,hx,he,hz'⟩ := hb
  exact ⟨x, ⟨hx,hz'⟩, he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R1.H3.R2.H2.R1.H2.lean#L153-L186 (via LTS Wiki)
-- Adapted to punctured domains and strict derivatives at each zero.
lemma regular_finite (A : Set (EuclideanSpace ℝ (Fin 2))) (F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ x ∉ A, HasStrictFDerivAt F (fderiv ℝ F x) x)
    (hp : ∀ a ∈ A, ∀ᶠ x in 𝓝[≠] a, ⟪F x,x-a⟫ < 0)
    (hf : ∃ R : ℝ, ∀ x : (EuclideanSpace ℝ (Fin 2)), R < ‖x‖ → 0 < ⟪F x,x⟫)
    (hr : ∀ x ∉ A, F x = 0 → (fderiv ℝ F x).det ≠ 0) :
    {x | x ∉ A ∧ F x = 0}.Finite := by
  let T := {x | x ∉ A ∧ F x = 0}
  have hcl : IsClosed T := by
    apply isClosed_of_closure_subset
    intro x hx
    have ho : x ∉ A := by
      intro ha
      have he : ∀ᶠ y in 𝓝 x, y ≠ x → ⟪F y,y-x⟫ < 0 :=
        eventually_nhdsWithin_iff.mp (hp x ha)
      obtain ⟨y, hy, hv⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually he).exists
      have hz := hv (show y ≠ x from fun h => hy.1 (h ▸ ha))
      rw [hy.2, inner_zero_left] at hz
      exact lt_irrefl _ hz
    exact ⟨ho, tendsto_nhds_unique_of_frequently_eq (hd x ho).continuousAt
      tendsto_const_nhds ((mem_closure_iff_frequently.mp hx).mono fun _ hy => hy.2)⟩
  obtain ⟨R,hR⟩ := hf
  have hbound : T ⊆ Metric.closedBall 0 R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hb
    have hz := hR x hb
    rw [hx.2, inner_zero_left] at hz
    exact lt_irrefl _ hz
  apply ((isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 2))) R).of_isClosed_subset hcl hbound).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  let L := (fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero (hr z hz.1 hz.2)
  have hl : HasStrictFDerivAt F (L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))) z := by
    simpa only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hd z hz.1
  let c := hl.toOpenPartialHomeomorph F
  have hc : z ∈ c.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨c.source, c.open_source, ?_⟩
  ext x
  constructor
  · rintro ⟨hxc, hxf⟩
    exact mem_singleton_iff.mpr (c.injOn hxc hc (hxf.2.trans hz.2.symm))
  · rintro rfl
    exact ⟨hc,hz⟩


lemma area_sum {n : ℕ} (d : Fin n → ℝ) (u : Fin n → (EuclideanSpace ℝ (Fin 2))) :
    (∑ i, ∑ j, d i * d j * (u i 0 * u j 1 - u i 1 * u j 0)^2) =
    2 * ((∑ i, d i * u i 0 * u i 0) * (∑ i, d i * u i 1 * u i 1) -
      (∑ i, d i * u i 0 * u i 1)^2) := by
  let A (i : Fin n) := d i * u i 0 * u i 0
  let B (i : Fin n) := d i * u i 1 * u i 1
  let C (i : Fin n) := d i * u i 0 * u i 1
  have he (i j : Fin n) :
      d i * d j * (u i 0 * u j 1 - u i 1 * u j 0)^2 =
      A i * B j + B i * A j - (2 * C i) * C j := by unfold A B C; ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  unfold A B C
  ring

lemma moment_sum {n : ℕ} (m : Fin n → ℝ) (u : Fin n → (EuclideanSpace ℝ (Fin 2)))
    (hu : ∀ i, u i ≠ 0) :
    (∑ i, (m i / ‖u i‖^5) * u i 0 * u i 0) +
    (∑ i, (m i / ‖u i‖^5) * u i 1 * u i 1) = ∑ i, m i / ‖u i‖ ^ 3 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn := norm_ne_zero_iff.mpr (hu i)
  have he : ‖u i‖ ^ 2 = u i 0 ^ 2 + u i 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  field_simp
  linear_combination -m i * he

lemma entry {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ)
    {x : (EuclideanSpace ℝ (Fin 2))} (hx : ∀ i, x ≠ z i) (i j : Fin 2) :
    fderiv ℝ (fun w => w - ∑ k, (m k / ‖w-z k‖^3) • (w-z k)) x
      (EuclideanSpace.single j 1) i =
      (1 - ∑ k, m k / ‖x-z k‖^3) * (if i = j then 1 else 0) +
      3 * ∑ k, (m k / ‖x-z k‖^5) * (x-z k) i * (x-z k) j := by
  choose A ha hb using fun k => source_derivative (z k) x (m k) (hx k)
  have hA := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun k _ => ha k)
  have hder := ((hasStrictFDerivAt_id x).fun_sub hA).hasFDerivAt.fderiv
  simp only [id_eq] at hder
  have hcoord (v : (EuclideanSpace ℝ (Fin 2))) : (∑ k, A k v) i = ∑ k, A k v i :=
    map_sum (EuclideanSpace.proj i) (fun k => A k v) _
  rw [hder, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, sum_apply,
    hcoord, PiLp.single_apply, sub_mul, one_mul, Finset.sum_mul, Finset.mul_sum,
    show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hb]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, PiLp.single_apply]
  ring

lemma area_det {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ)
    {x : (EuclideanSpace ℝ (Fin 2))} (hx : ∀ i, x ≠ z i) :
    let u := fun i => x-z i
    let d := fun i => m i / ‖u i‖ ^ 5
    let c := (∑ i, m i / ‖u i‖ ^ 3) - 1
    2 * (fderiv ℝ (fun w => w - ∑ k, (m k / ‖w-z k‖^3) • (w-z k)) x).det =
      9 * (∑ i, ∑ j, d i * d j * (u i 0 * u j 1 - u i 1 * u j 0)^2) -
      2 * c * (2*c+3) := by
  intro u d c
  have he := moment_sum m u (fun i => sub_ne_zero.mpr (hx i))
  have hs :
      ∑ i, d i * u i 1 * u i 0 = ∑ i, d i * u i 0 * u i 1 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [area_sum, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, entry z m hx]
  simp only [Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one]
  unfold c d u at *
  rw [hs]
  linear_combination 6 * (1 - ∑ i, m i / ‖x-z i‖ ^ 3) * he

lemma split_card {α : Type*} {s : Set α} (hs : s.Finite) (P : α → Prop)
    (h : ∀ x ∈ s, ∀ y ∈ s, ¬ P x → ¬ P y → x = y) :
    s.ncard ≤ 1 + {x ∈ s | P x}.ncard := by
  have h1 : {x ∈ s | ¬ P x}.ncard ≤ 1 :=
    (Set.ncard_le_one_iff (hs.sep _)).mpr fun hx hy => h _ hx.1 _ hy.1 hx.2 hy.2
  have h2 : s ⊆ {x ∈ s | ¬ P x} ∪ {x ∈ s | P x} := by
    intro x hx
    exact (em (P x)).elim (fun hp => Or.inr ⟨hx,hp⟩) fun hp => Or.inl ⟨hx,hp⟩
  exact (Set.ncard_le_ncard h2 ((hs.sep _).union (hs.sep _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right h1 _))



/-- A planar index formula. The field points inward near each puncture
and outward near infinity. All zeros are regular. This hypothesis no
longer involves masses, potentials or inverse powers. -/
def H1 : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin 2)), A.Finite → ∀ G : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)),
    (∀ x ∉ A, HasStrictFDerivAt G (fderiv ℝ G x) x) →
    (∀ a ∈ A, ∀ᶠ x in 𝓝[≠] a, inner ℝ (G x) (x-a) < 0) →
    (∃ R : ℝ, ∀ x : (EuclideanSpace ℝ (Fin 2)), R < ‖x‖ → 0 < inner ℝ (G x) x) →
    (∀ x ∉ A, G x = 0 → (fderiv ℝ G x).det ≠ 0) →
    let Z := {x | x ∉ A ∧ G x = 0}
    Z.Finite → Z.ncard + 1 = A.ncard + 2 * {x ∈ Z | 0 < (fderiv ℝ G x).det}.ncard

/-- The packing problem on the positive determinant side. The double
sum uses squared doubled areas of triangles with vertices x, zᵢ, zⱼ.
The remaining conditions are algebraic and concern a finite set only. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ),
    (∀ i, 0 < m i) → ∀ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite →
    (∀ x ∈ S, ∃ r : Fin n → ℝ,
      (∀ i, 0 < r i ∧ r i ^ 2 = ‖x-z i‖^2) ∧
      let u := fun i => x-z i
      let d := fun i => m i / (r i)^5
      let a := fun i => m i / (r i)^3
      let c := (∑ i, a i) - 1
      0 ≤ c ∧ c • x = ∑ i, a i • z i ∧
      2 * c * (2*c+3) <
        9 * (∑ i, ∑ j, d i * d j * (u i 0 * u j 1 - u i 1 * u j 0)^2)) →
    S.ncard ≤ K*n

lemma index_bound (h : H1) {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) :
    let F := fun x : (EuclideanSpace ℝ (Fin 2)) => x - ∑ i, (m i / ‖x-z i‖^3) • (x-z i)
    Dense {b | let R := {x | (∀ i, x ≠ z i) ∧ F x = b}
               R.Finite ∧ R.ncard ≤ n + 2 * {x ∈ R | 0 < (fderiv ℝ F x).det}.ncard} := by
  intro F
  let A := Set.range z
  have ha (x : (EuclideanSpace ℝ (Fin 2))) : x ∉ A ↔ ∀ i, x ≠ z i := by simp [A, ne_comm]
  have hd (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∉ A) : HasStrictFDerivAt F (fderiv ℝ F x) x := by
    obtain ⟨L,hL,_⟩ := positive_diagonal z m hm x ((ha x).mp hx)
    have h' : HasStrictFDerivAt F L x := hL
    rw [h'.hasFDerivAt.fderiv]
    exact h'
  apply (dense_regular F Aᶜ (fun x hx => (hd x hx).hasFDerivAt.differentiableAt)).mono
  intro b hb
  let G := fun x => F x - b
  have hg (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∉ A) : HasStrictFDerivAt G (fderiv ℝ F x) x :=
    (hd x hx).sub_const b
  have hder (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∉ A) : fderiv ℝ G x = fderiv ℝ F x :=
    (hg x hx).hasFDerivAt.fderiv
  have hd' : ∀ x ∉ A, HasStrictFDerivAt G (fderiv ℝ G x) x := by
    intro x hx
    rw [hder x hx]
    exact hg x hx
  have hp : ∀ a ∈ A, ∀ᶠ x in 𝓝[≠] a, ⟪G x,x-a⟫ < 0 := by
    rintro _ ⟨i, rfl⟩
    exact near_site z m hm b i
  have hf : ∃ R : ℝ, ∀ x : (EuclideanSpace ℝ (Fin 2)), R < ‖x‖ → 0 < ⟪G x,x⟫ := far_field z m hm b
  have hr : ∀ x ∉ A, G x = 0 → (fderiv ℝ G x).det ≠ 0 := by
    intro x hx he
    rw [hder x hx]
    exact hb x hx (sub_eq_zero.mp he)
  have hfin := regular_finite A G hd' hp hf hr
  have hi := h A (Set.finite_range z) G hd' hp hf hr hfin
  let R := {x | (∀ i, x ≠ z i) ∧ F x = b}
  have he : {x | x ∉ A ∧ G x = 0} = R := by ext; simp [R,ha,G,sub_eq_zero]
  change R.Finite ∧ R.ncard ≤ n + 2 * {x ∈ R | 0 < (fderiv ℝ F x).det}.ncard
  rw [he] at hfin hi
  have he' : {x ∈ R | 0 < (fderiv ℝ G x).det} = {x ∈ R | 0 < (fderiv ℝ F x).det} := by
    ext x
    by_cases hx : x ∈ R
    · simp only [mem_ofPred, hx, hder x ((ha x).mpr hx.1)]
    · simp [hx]
  rw [he'] at hi
  have hn : A.ncard ≤ n := by
    simpa [A] using Set.ncard_image_le (f := z) (Set.finite_univ (α := Fin n))
  exact ⟨hfin, by omega⟩

lemma balance {n : ℕ} (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (a : Fin n → ℝ) {x b : (EuclideanSpace ℝ (Fin 2))}
    (h : x - ∑ i, a i • (x-z i) = b) :
    ((∑ i, a i) - 1) • (x-b) = ∑ i, a i • (z i-b) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h
  rw [sub_smul, smul_sub, one_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  nth_rw 1 [← h]
  rw [← h]
  abel

lemma dense_count (h : H1) (g : H2) :
    ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (z : Fin n → (EuclideanSpace ℝ (Fin 2))) (m : Fin n → ℝ),
    (∀ i, 0 < m i) →
    let F := fun x : (EuclideanSpace ℝ (Fin 2)) => x - ∑ i, (m i / ‖x-z i‖^3) • (x-z i)
    Dense {b | let R := {x | (∀ i, x ≠ z i) ∧ F x = b}
               R.Finite ∧ R.ncard ≤ B*n} := by
  obtain ⟨K, hK⟩ := g
  refine ⟨3 + 2*K, ?_⟩
  intro n hn z m hm F
  apply (index_bound h z m hm).mono
  intro b hb
  let R := {x | (∀ i, x ≠ z i) ∧ F x = b}
  let M := {x ∈ R | 0 < (fderiv ℝ F x).det}
  change R.Finite ∧ R.ncard ≤ n + 2 * M.ncard at hb
  refine ⟨hb.1, hb.2.trans ?_⟩
  let P := fun x : (EuclideanSpace ℝ (Fin 2)) => 1 ≤ ∑ i, m i / ‖x-z i‖^3
  let T := {x ∈ M | P x}
  have hmfin : M.Finite := hb.1.sep _
  have htfin : T.Finite := hmfin.sep _
  have hsplit : M.ncard ≤ 1 + T.ncard := by
    apply split_card hmfin P
    intro x hx y hy hg hl
    by_contra hne
    have hs := separation z m hm hx.1.1 hy.1.1 hne (hx.1.2.trans hy.1.2.symm)
    unfold P at hg hl
    linarith
  let f := fun x : (EuclideanSpace ℝ (Fin 2)) => x-b
  have hf : Function.Injective f := by
    intro x y hxy
    simpa [f] using hxy
  have hc : T.ncard ≤ K*n := by
    rw [← Set.ncard_image_of_injective _ hf]
    refine hK n hn (fun i => z i - b) m hm (f '' T) (htfin.image _) ?_
    rintro _ ⟨x,hx,rfl⟩
    have hz := hx.1.1.1
    have he : ∀ i, f x - (z i - b) = x - z i := fun i => sub_sub_sub_cancel_right _ _ _
    refine ⟨fun i => ‖x-z i‖, fun i => ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)), by rw [he]⟩,
      sub_nonneg.mpr hx.2, balance z (fun i => m i / ‖x-z i‖^3) (x := x) (b := b) hx.1.1.2, ?_⟩
    have hp := hx.1.2
    unfold F at hp
    have hdet := area_det z m hz
    dsimp only at hdet ⊢
    simp only [he]
    exact sub_pos.mp (hdet ▸ (mul_pos (by norm_num : (0:ℝ) < 2) hp))
  nlinarith


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_11416.main := by
  intro h g
  obtain ⟨B,hB⟩ := dense_count h g
  refine ⟨↑(4*B), ?_⟩
  intro n hn z m hm hfin
  let D := {x : (EuclideanSpace ℝ (Fin 2)) | ∀ i, x ≠ z i}
  let F := fun x : (EuclideanSpace ℝ (Fin 2)) => x - ∑ i, (m i / ‖x-z i‖^3) • (x-z i)
  have hD : IsOpen D := by
    have h : D = (Set.range z)ᶜ := by
      ext x
      simp [D, ne_comm]
    rw [h]
    exact (Set.finite_range z).isClosed.isOpen_compl
  have he : OMA.S_arxiv_2106_11416.equilibria n z m = {x ∈ D | F x = 0} := by
    ext x
    simp only [OMA.S_arxiv_2106_11416.equilibria, F, D, mem_ofPred_eq, sub_eq_zero]
  rw [he] at hfin ⊢
  have hc := finite_from_dense F D hD (positive_diagonal z m hm) hfin (B*n) (hB n hn z m hm)
  rw [← mul_assoc] at hc
  exact_mod_cast hc

end OMA.R_arxiv_2106_11416_R1

