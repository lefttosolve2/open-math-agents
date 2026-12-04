import OMAStatements.S_mo_500625

open MeasureTheory TopologicalSpace Filter
open OMA.S_mo_500625 (SequenceLInf)

namespace OMA.MO500625

lemma firstPart (𝕜 : Type*) [RCLike 𝕜] (X Y : Type*) [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] [SeparableSpace Y] (T : X →ₗ.[𝕜] Y) (hc : T.IsClosed) :
    @MeasurableSet X (borel X) (T.domain : Set X) := by
  let G := T.graph
  have : IsClosed (G : Set (X × Y)) := hc
  let q : X × Y →L[𝕜] (X × Y) ⧸ G := G.mkQL
  let f : Y → (X × Y) ⧸ G := fun y => q (0, y)
  let g : X → (X × Y) ⧸ G := fun x => q (x, 0)
  let : MeasurableSpace ((X × Y) ⧸ G) := borel _
  have : BorelSpace ((X × Y) ⧸ G) := ⟨rfl⟩
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hf : Continuous f := q.continuous.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous g := q.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Function.Injective f := by
    intro a b hab
    have h : (0, a - b) ∈ G := by
      apply (Submodule.Quotient.mk_eq_zero G).mp
      change q (0, a - b) = 0
      simpa [f, ← map_sub] using sub_eq_zero.mpr hab
    exact sub_eq_zero.mp (T.graph_fst_eq_zero_snd h rfl)
  have hr := measurableSet_range_of_continuous_injective hf hi
  convert hg.measurable hr using 1
  ext x
  change x ∈ T.domain ↔ ∃ y, f y = g x
  constructor
  · intro hx
    refine ⟨-T ⟨x, hx⟩, ?_⟩
    apply sub_eq_zero.mp
    change q (0, -T ⟨x, hx⟩) - q (x, 0) = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero G).mpr
    have h : (x, T ⟨x, hx⟩) ∈ G := T.mem_graph ⟨x, hx⟩
    simpa using G.neg_mem h
  · rintro ⟨y, hy⟩
    have h : (x, -y) ∈ G := by
      apply (Submodule.Quotient.mk_eq_zero G).mp
      change q (x, -y) = 0
      rw [show (x, -y) = (x, 0) - (0, y) by ext <;> simp, map_sub]
      exact sub_eq_zero.mpr hy.symm
    exact T.mem_domain_of_mem_graph h

abbrev Seq := ℕ → Bool

lemma cardSeq : Cardinal.mk Seq = Cardinal.continuum := by simp [Seq]

lemma nonborel_exists : ∃ A : Set Seq, ¬ @MeasurableSet Seq (borel Seq) A := by
  classical
  by_contra! h
  let B := countableBasis Seq
  have hB : Cardinal.mk B ≤ Cardinal.continuum :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_countableBasis Seq)).trans Cardinal.aleph0_le_continuum
  have hM := MeasurableSpace.cardinal_measurableSet_le_continuum hB
  rw [← (isBasis_countableBasis Seq).borel_eq_generateFrom] at hM
  have hle : Cardinal.mk (Set Seq) ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_injective (f := fun A : Set Seq => (⟨A, h A⟩ : {s : Set Seq // @MeasurableSet Seq (borel Seq) s}))
      (fun _ _ H => congrArg Subtype.val H)).trans hM
  exact (not_le_of_gt (Cardinal.cantor (Cardinal.mk Seq))) (by simpa only [Cardinal.mk_set, cardSeq] using hle)

def tests (n : ℕ) : List (ℕ × Bool) := (Encodable.decode n : Option (List (ℕ × Bool))).getD []

def code (x : Seq) (m : ℕ) : ℕ := Encodable.encode (List.ofFn (fun i : Fin m => (i.val, x i)))

noncomputable def raw (𝕜 : Type*) [RCLike 𝕜] (x : Seq) (n : ℕ) : 𝕜 :=
  if ∀ p ∈ tests n, x p.1 = p.2 then 1 else 0

section
variable {𝕜 : Type*} [RCLike 𝕜]

lemma raw_bound (x : Seq) (n : ℕ) : ‖raw 𝕜 x n‖ ≤ 1 := by
  unfold raw
  split <;> simp

lemma raw_mem (x : Seq) : MemLp (raw 𝕜 x) ⊤ (Measure.count : Measure ℕ) := by
  have h : AEStronglyMeasurable (raw 𝕜 x) (Measure.count : Measure ℕ) :=
    (Measurable.of_discrete : Measurable (raw 𝕜 x)).aestronglyMeasurable
  refine ⟨h, ?_⟩
  rw [eLpNorm_exponent_top]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (Measure.ae_count_iff.mpr (raw_bound x)))
    ENNReal.ofReal_lt_top

noncomputable def atom (𝕜 : Type*) [RCLike 𝕜] (x : Seq) : SequenceLInf 𝕜 :=
  (raw_mem (𝕜 := 𝕜) x).toLp (raw 𝕜 x)

lemma atom_apply (x : Seq) (n : ℕ) : atom 𝕜 x n = raw 𝕜 x n :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) n

lemma raw_self (x : Seq) (m : ℕ) : raw 𝕜 x (code x m) = 1 := by
  simp [raw, code, tests, List.mem_ofFn]

lemma raw_other {x y : Seq} {j m : ℕ} (h : x j ≠ y j) (hm : j < m) :
    raw 𝕜 y (code x m) = 0 := by
  have hmem : (j, x j) ∈ tests (code x m) := by
    simpa [code, tests, List.mem_ofFn] using
      (show ∃ i : Fin m, (i.val, x i) = (j, x j) from ⟨⟨j, hm⟩, rfl⟩)
  rw [raw, if_neg]
  exact fun hh => h (hh _ hmem).symm

lemma coord_bound (u : SequenceLInf 𝕜) (n : ℕ) : ‖u n‖ ≤ ‖u‖ := by
  have htop : eLpNormEssSup u (Measure.count : Measure ℕ) ≠ ⊤ := by
    simpa [eLpNorm_exponent_top] using Lp.eLpNorm_ne_top u
  rw [Lp.norm_def, eLpNorm_exponent_top]
  have hh : ‖u n‖ₑ ≤ eLpNormEssSup u (Measure.count : Measure ℕ) :=
    Measure.ae_count_iff.mp (ENNReal.ae_le_essSup (fun j => ‖u j‖ₑ)) n
  simpa using ENNReal.toReal_mono htop hh

lemma raw_eventually_eq (x : Seq) (n : ℕ) :
    ∀ᶠ y in nhds x, raw 𝕜 y n = raw 𝕜 x n := by
  classical
  have hp (j : ℕ) : ∀ᶠ y in nhds x, y j = x j :=
    (continuous_apply j).continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds (Set.mem_singleton (x j)))
  have h : ∀ᶠ y in nhds x, ∀ p ∈ tests n, y p.1 = x p.1 := by
    generalize tests n = l
    induction l with
    | nil => simp
    | cons p l ih =>
      filter_upwards [hp p.1, ih] with y hy hyl
      simpa [List.forall_mem_cons, hy] using hyl
  filter_upwards [h] with y hy
  have hiff : (∀ p ∈ tests n, y p.1 = p.2) ↔ (∀ p ∈ tests n, x p.1 = p.2) := by
    constructor <;> intro h p hp <;> simpa [hy p hp] using h p hp
  unfold raw
  simp only [hiff]

variable [Fact (1 ≤ (⊤ : ENNReal))]

noncomputable def coord (n : ℕ) : SequenceLInf 𝕜 →L[𝕜] 𝕜 :=
  ({ toFun := fun u => u n
     map_add' := fun u v => Measure.ae_count_iff.mp (Lp.coeFn_add u v) n
     map_smul' := fun a u => Measure.ae_count_iff.mp (Lp.coeFn_smul a u) n } :
      SequenceLInf 𝕜 →ₗ[𝕜] 𝕜).mkContinuous 1 (by intro u; simpa using coord_bound u n)

lemma not_separable : ¬ SeparableSpace (SequenceLInf 𝕜) := by
  intro hs
  have hd : Pairwise (fun x y : Seq => (1 : ℝ) ≤ dist (atom 𝕜 x) (atom 𝕜 y)) := by
    intro x y hxy
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by simpa [funext_iff] using hxy
    let n := code x (j + 1)
    have hb := coord_bound (atom 𝕜 x - atom 𝕜 y) n
    rw [Measure.ae_count_iff.mp (Lp.coeFn_sub _ _) n] at hb
    change ‖atom 𝕜 x n - atom 𝕜 y n‖ ≤ _ at hb
    rw [atom_apply, atom_apply, raw_self, raw_other hj (Nat.lt_succ_self j), sub_zero, norm_one] at hb
    simpa [dist_eq_norm] using hb
  have hc : Countable Seq := Pairwise.countable_of_isOpen_disjoint
    (s := fun x => Metric.ball (atom 𝕜 x) (1/2))
    (by intro x y hxy; apply Metric.ball_disjoint_ball; linarith [hd hxy])
    (fun _ => Metric.isOpen_ball) (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  have hh := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [cardSeq] at hh
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hh

noncomputable def subspace (𝕜 : Type*) [RCLike 𝕜] (A : Set Seq) :
    Submodule 𝕜 (SequenceLInf 𝕜) := (Submodule.span 𝕜 (atom 𝕜 '' A)).topologicalClosure

lemma atom_mem {A : Set Seq} {x : Seq} : atom 𝕜 x ∈ subspace 𝕜 A ↔ x ∈ A := by
  constructor
  · intro hx
    by_contra h
    have hz : ∀ z ∈ Submodule.span 𝕜 (atom 𝕜 '' A),
        ∀ᶠ m in atTop, coord (code x m) z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
          simpa [funext_iff] using (show x ≠ y from fun H => h (H ▸ hy))
        filter_upwards [eventually_gt_atTop j] with m hm
        change atom 𝕜 y (code x m) = 0
        rw [atom_apply, raw_other hj hm]
      | zero => exact Eventually.of_forall (fun _ => map_zero _)
      | add u v hu hv iu iv =>
        filter_upwards [iu, iv] with m hm hn
        simp [hm, hn]
      | smul a u hu iu =>
        filter_upwards [iu] with m hm
        simp [hm]
    obtain ⟨z, hz', hd⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
    obtain ⟨m, hm⟩ := (hz z hz').exists
    have hb := coord_bound (atom 𝕜 x - z) (code x m)
    change z (code x m) = 0 at hm
    rw [Measure.ae_count_iff.mp (Lp.coeFn_sub _ _) (code x m)] at hb
    change ‖atom 𝕜 x (code x m) - z (code x m)‖ ≤ _ at hb
    rw [atom_apply, raw_self, hm, sub_zero, norm_one] at hb
    exact (not_lt_of_ge hb) (by simpa [dist_eq_norm] using hd)
  · intro h
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, h, rfl⟩)

end

abbrev CSeq (𝕜 : Type*) [RCLike 𝕜] := C(OnePoint ℕ, 𝕜)

noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ n

lemma weight_lim : Tendsto weight atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

lemma weight_le (n : ℕ) : weight n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

section
variable {𝕜 : Type*} [RCLike 𝕜]

noncomputable def compressF (u : SequenceLInf 𝕜) : CSeq 𝕜 :=
  OnePoint.continuousMapMkNat (fun n => (weight n : 𝕜) * u n) 0 (by
    apply squeeze_zero_norm (fun n => ?_) (by simpa using weight_lim.mul_const ‖u‖)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (weight_pos n)]
    exact mul_le_mul_of_nonneg_left (coord_bound u n) (weight_pos n).le)

lemma compressF_coe (u : SequenceLInf 𝕜) (n : ℕ) :
    compressF u (n : OnePoint ℕ) = (weight n : 𝕜) * u n := rfl

lemma compressF_infty (u : SequenceLInf 𝕜) : compressF u OnePoint.infty = 0 := rfl

lemma compressF_bound (u : SequenceLInf 𝕜) : ‖compressF u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro n
  cases n with
  | infty => simp [compressF_infty]
  | coe n =>
    rw [compressF_coe, norm_mul, RCLike.norm_ofReal, abs_of_pos (weight_pos n)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le n)).trans (coord_bound u n)

variable [Fact (1 ≤ (⊤ : ENNReal))]

noncomputable def compress : SequenceLInf 𝕜 →L[𝕜] CSeq 𝕜 :=
  ({ toFun := compressF
     map_add' := by
       intro u v
       ext (n | n)
       · change compressF (u + v) OnePoint.infty = compressF u OnePoint.infty + compressF v OnePoint.infty
         simp [compressF_infty]
       · change compressF (u + v) (n : OnePoint ℕ) = compressF u n + compressF v n
         simp only [compressF_coe, ← mul_add]
         congr 1
         exact (coord n : SequenceLInf 𝕜 →L[𝕜] 𝕜).map_add u v
     map_smul' := by
       intro a u
       ext (n | n)
       · change compressF (a • u) OnePoint.infty = a * compressF u OnePoint.infty
         simp [compressF_infty]
       · change compressF (a • u) (n : OnePoint ℕ) = a * compressF u n
         have hm : (a • u) n = a * u n := (coord n : SequenceLInf 𝕜 →L[𝕜] 𝕜).map_smul a u
         simp only [compressF_coe, hm]
         ring } :
      SequenceLInf 𝕜 →ₗ[𝕜] CSeq 𝕜).mkContinuous 1 (by
        intro u
        change ‖compressF u‖ ≤ 1 * ‖u‖
        simpa only [one_mul] using compressF_bound u)

lemma compress_injective : Function.Injective (compress (𝕜 := 𝕜)) := by
  intro u v h
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro n
  have hh := congrArg (fun f : CSeq 𝕜 => f (n : OnePoint ℕ)) h
  change compressF u (n : OnePoint ℕ) = compressF v (n : OnePoint ℕ) at hh
  rw [compressF_coe, compressF_coe] at hh
  exact mul_left_cancel₀ (by exact_mod_cast (weight_pos n).ne') hh

lemma continuous_compress_atom : Continuous (fun x => compress (atom 𝕜 x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hw := (Metric.tendsto_nhds.mp weight_lim) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  have he : ∀ᶠ y in nhds x, ∀ n ∈ Finset.range N, raw 𝕜 y n = raw 𝕜 x n := by
    exact (Filter.eventually_all_finset _).mpr (fun n _ => raw_eventually_eq x n)
  filter_upwards [he] with y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ ε/2 by positivity)).mpr ?_) (by linarith)
  intro n
  cases n with
  | infty =>
    change ‖compressF (atom 𝕜 y) _ - compressF (atom 𝕜 x) _‖ ≤ _
    simp only [compressF_infty, sub_zero, norm_zero]
    positivity
  | coe n =>
    change ‖compressF (atom 𝕜 y) (n : OnePoint ℕ) - compressF (atom 𝕜 x) (n : OnePoint ℕ)‖ ≤ _
    rw [compressF_coe, compressF_coe, atom_apply, atom_apply]
    by_cases hn : n < N
    · rw [hy n (Finset.mem_range.mpr hn), sub_self, norm_zero]; positivity
    · have hw' : weight n < ε / 4 := by
        simpa [Real.dist_eq, abs_of_pos (weight_pos n)] using hN n (by omega)
      have hr (z : Seq) : ‖(weight n : 𝕜) * raw 𝕜 z n‖ ≤ weight n := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (weight_pos n)]
        exact mul_le_of_le_one_right (weight_pos n).le (raw_bound z n)
      exact (norm_sub_le _ _).trans (by linarith [hr y, hr x])

lemma notBorelImage {X : Type*} [TopologicalSpace X] {A : Set Seq}
    (hA : ¬ @MeasurableSet Seq (borel Seq) A) (f : SequenceLInf 𝕜 → X)
    (hf : Function.Injective f) (hc : Continuous (fun x => f (atom 𝕜 x))) :
    ¬ @MeasurableSet X (borel X) (f '' (subspace 𝕜 A : Set (SequenceLInf 𝕜))) := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Seq := borel Seq
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace Seq := ⟨rfl⟩
  intro h
  apply hA
  have he : A = (fun x => f (atom 𝕜 x)) ⁻¹' (f '' (subspace 𝕜 A : Set (SequenceLInf 𝕜))) := by
    ext x
    change x ∈ A ↔ ∃ y ∈ subspace 𝕜 A, f y = f (atom 𝕜 x)
    constructor
    · intro hx
      exact ⟨_, atom_mem.mpr hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      obtain rfl := hf he
      exact atom_mem.mp hy
  rw [he]
  exact hc.measurable h

end

lemma inverseExample {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (S : Submodule 𝕜 Y) (hs : IsClosed (S : Set Y))
    (f : Y →L[𝕜] X) (hf : Function.Injective f)
    (hn : ¬ @MeasurableSet X (borel X) (f '' (S : Set Y))) :
    ∃ T : X →ₗ.[𝕜] Y, T.IsClosed ∧ ¬ Continuous (fun x : T.domain => T x) ∧
      ¬ @MeasurableSet X (borel X) (T.domain : Set X) := by
  let u : Y →ₗ.[𝕜] X := f.toLinearMap.toPMap S
  have hu : u.toFun.ker = ⊥ := LinearMap.ker_eq_bot.mpr (hf.comp Subtype.val_injective)
  have hc : u.IsClosed := by
    change IsClosed (u.graph : Set (Y × X))
    have he : (u.graph : Set (Y × X)) =
        (Prod.fst ⁻¹' (S : Set Y)) ∩ {p | f p.1 = p.2} := by
      ext ⟨y, x⟩
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      change (∃ z : S, (z : Y) = y ∧ f z = x) ↔ y ∈ S ∧ f y = x
      constructor
      · rintro ⟨⟨z, hz⟩, rfl, he⟩
        exact ⟨hz, he⟩
      · rintro ⟨hy, he⟩
        exact ⟨⟨y, hy⟩, rfl, he⟩
    rw [he]
    exact (hs.preimage continuous_fst).inter (isClosed_eq (f.continuous.comp continuous_fst) continuous_snd)
  let T := u.inverse
  let F : S →L[𝕜] X := f.comp S.subtypeL
  have hF : Set.range F = (T.domain : Set X) := by
    dsimp only [T]
    rw [LinearPMap.inverse_domain]
    rfl
  have hr : (T.domain : Set X) = f '' (S : Set Y) := by
    rw [← hF]
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩
  refine ⟨T, (LinearPMap.inverse_closed_iff hu).mpr hc, ?_, hr ▸ hn⟩
  intro ht
  have : CompleteSpace S := hs.completeSpace_coe
  let V : T.domain →L[𝕜] Y := ⟨T.toFun, ht⟩
  have ha : AntilipschitzWith ‖V‖₊ F := by
    apply F.antilipschitz_of_bound
    intro y
    let x : T.domain := ⟨F y, by
      change F y ∈ (T.domain : Set X)
      rw [← hF]
      exact Set.mem_range_self y⟩
    have he : V x = (y : Y) := u.inverse_apply_eq hu rfl
    change ‖(y : Y)‖ ≤ ‖V‖ * ‖(x : X)‖
    rw [← he]
    exact V.le_opNorm x
  have hclosed := ha.isClosed_range F.uniformContinuous
  rw [hF, hr] at hclosed
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact hn hclosed.measurableSet

lemma shrinkExample {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [Small.{0} X]
    [Fact (1 ≤ (⊤ : ENNReal))] (s : Bool) (hs : SeparableSpace X ↔ s = true)
    (S : Submodule 𝕜 (SequenceLInf 𝕜)) (hS : IsClosed (S : Set (SequenceLInf 𝕜)))
    (f : SequenceLInf 𝕜 →L[𝕜] X) (hf : Function.Injective f)
    (hn : ¬ @MeasurableSet X (borel X) (f '' (S : Set (SequenceLInf 𝕜)))) :
    ∃ (Z : Type) (normZ : NormedAddCommGroup Z),
      letI := normZ
      ∃ spaceZ : NormedSpace 𝕜 Z,
        letI := spaceZ
        CompleteSpace Z ∧ (SeparableSpace Z ↔ s = true) ∧
          ∃ T : Z →ₗ.[𝕜] SequenceLInf 𝕜,
            T.IsClosed ∧ ¬ Continuous (fun x : T.domain => T x) ∧
              ¬ @MeasurableSet Z (borel Z) (T.domain : Set Z) := by
  let Z := Shrink.{0} X
  let e : Z ≃ₗᵢ[𝕜] X := ⟨(equivShrink X).symm.linearEquiv 𝕜, fun _ => rfl⟩
  let e' := e.toContinuousLinearEquiv
  refine ⟨Z, inferInstance, inferInstance, e.toIsometryEquiv.completeSpace_iff.mpr inferInstance, ?_, ?_⟩
  · apply Iff.trans _ hs
    constructor <;> intro h
    · exact e.surjective.denseRange.separableSpace e.continuous
    · exact e.symm.surjective.denseRange.separableSpace e.symm.continuous
  · let f' := e'.symm.toContinuousLinearMap.comp f
    apply inverseExample S hS f' (e.symm.injective.comp hf)
    let : MeasurableSpace X := borel X
    let : MeasurableSpace Z := borel Z
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace Z := ⟨rfl⟩
    intro h
    apply hn
    have he : (f '' (S : Set (SequenceLInf 𝕜))) = e.symm ⁻¹' (f' '' (S : Set (SequenceLInf 𝕜))) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, e.symm.injective hxy⟩
    rw [he]
    exact e.symm.continuous.measurable h

lemma smallField (𝕜 : Type*) [RCLike 𝕜] : Small.{0} 𝕜 := by
  apply small_of_injective (f := fun x : 𝕜 => (RCLike.re x, RCLike.im x))
  intro x y h
  exact RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma smallC (𝕜 : Type*) [RCLike 𝕜] [Small.{0} 𝕜] : Small.{0} (CSeq 𝕜) :=
  small_of_injective (f := fun x : CSeq 𝕜 => (x : OnePoint ℕ → 𝕜)) DFunLike.coe_injective

lemma smallL (𝕜 : Type*) [RCLike 𝕜] [Small.{0} 𝕜] : Small.{0} (SequenceLInf 𝕜) := by
  apply small_of_injective (f := fun x : SequenceLInf 𝕜 => (x : ℕ → 𝕜))
  intro x y h
  exact Lp.ext (Measure.ae_count_iff.mpr (congrFun h))

end OMA.MO500625

open OMA.MO500625

theorem OMA.solution : type_of% @OMA.S_mo_500625.main := by
  intro 𝕜 h𝕜
  constructor
  · intro X Y _ _ _ _ _ _ hY T hc hu
    exact firstPart 𝕜 X Y T hc
  · have : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
    have hL : ¬ SeparableSpace (SequenceLInf 𝕜) := not_separable
    refine ⟨hL, ?_⟩
    obtain ⟨A, hA⟩ := nonborel_exists
    have : Small.{0} 𝕜 := smallField 𝕜
    have : Small.{0} (CSeq 𝕜) := smallC 𝕜
    have : Small.{0} (SequenceLInf 𝕜) := smallL 𝕜
    have hS : IsClosed (subspace 𝕜 A : Set (SequenceLInf 𝕜)) := isClosed_closure
    intro s
    cases s
    · let f : SequenceLInf 𝕜 →L[𝕜] (CSeq 𝕜 × SequenceLInf 𝕜) := compress.prod 0
      have hf : Function.Injective f := fun _ _ h => compress_injective (congrArg Prod.fst h)
      have hc : Continuous (fun x => f (atom 𝕜 x)) := continuous_compress_atom.prodMk continuous_const
      have hs : SeparableSpace (CSeq 𝕜 × SequenceLInf 𝕜) ↔ false = true := by
        simp only [Bool.false_eq_true, iff_false]
        intro h
        exact hL (show SeparableSpace (SequenceLInf 𝕜) from
          (show Function.Surjective (Prod.snd : CSeq 𝕜 × SequenceLInf 𝕜 → SequenceLInf 𝕜) from
            fun y => ⟨(0, y), rfl⟩).denseRange.separableSpace continuous_snd)
      exact shrinkExample false hs _ hS f hf (notBorelImage hA f hf hc)
    · have hs : SeparableSpace (CSeq 𝕜) ↔ true = true := ⟨fun _ => rfl, fun _ => inferInstance⟩
      exact shrinkExample true hs _ hS compress compress_injective
        (notBorelImage hA compress compress_injective continuous_compress_atom)
