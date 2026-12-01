import OMAStatements.S_mo_292379

/-!
Banakh's Baire category argument in MathOverflow 292379 rules out covering a
dense `Gδ` subset by countably many closed null sets when every nonempty
relatively open set of the ambient compact set has positive measure.
We construct such a subset with injective coordinate projections by removing
small neighborhoods of coordinate lines away from selected points.
-/

open Set MeasureTheory Metric TopologicalSpace
open OMA.S_mo_292379 (Covered)
open scoped ENNReal

private abbrev Plane := ℝ × ℝ

private def smallFibers (K : Set Plane) (ε : ℝ) : Set Plane :=
  ⋃₀ {U | IsOpen U ∧ ∀ z ∈ U, ∀ q ∈ K,
    q.1 = z.1 ∨ q.2 = z.2 → dist q z < ε}

private theorem isOpen_smallFibers (K : Set Plane) (ε : ℝ) :
    IsOpen (smallFibers K ε) :=
  isOpen_sUnion fun _ hU => hU.1

private theorem smallFibers_anti {K L : Set Plane} (h : K ⊆ L) (ε : ℝ) :
    smallFibers L ε ⊆ smallFibers K ε := by
  intro z hz
  obtain ⟨U, hU, hzU⟩ := mem_sUnion.mp hz
  exact mem_sUnion.mpr ⟨U, ⟨hU.1, fun p hp q hq => hU.2 p hp q (h hq)⟩, hzU⟩

private theorem compactStep {K U : Set Plane} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : 0 < volume (K ∩ U)) {b : ℝ≥0∞} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ⊆ K, IsCompact L ∧ volume (K \ L) ≤ b ∧
      0 < volume (L ∩ (U ∩ smallFibers L ε)) := by
  let μ : Measure Plane := volume.restrict K
  have hμU : 0 < μ U := by
    change 0 < (volume.restrict K) U
    rwa [Measure.restrict_apply hU.measurableSet, inter_comm]
  obtain ⟨p, hpU, hpμ⟩ := Measure.nonempty_inter_support_of_pos hμU
  let lines : Set Plane := ({p.1} ×ˢ univ) ∪ (univ ×ˢ {p.2})
  have hlines : volume lines = 0 := by
    change (volume.prod volume) (_ ∪ _) = 0
    exact measure_union_null (by simp [Measure.prod_prod]) (by simp [Measure.prod_prod])
  obtain ⟨O, hlinesO, hO, hOb⟩ :=
    lines.exists_isOpen_lt_of_lt (μ := volume) b (by simpa only [hlines] using hb)
  let L := K \ (O \ closedBall p (ε / 4))
  have hLK : L ⊆ K := sdiff_subset
  have hLc : IsCompact L := hK.diff (hO.inter isClosed_closedBall.isOpen_compl)
  refine ⟨L, hLK, hLc, (measure_mono ?_).trans hOb.le, ?_⟩
  · intro q hq
    by_contra hqO
    exact hq.2 ⟨hq.1, fun h => hqO h.1⟩
  -- The compact part outside the larger ball projects to closed sets that miss
  -- the corresponding coordinates of p.
  let D := L \ ball p (ε / 2)
  have hDc : IsCompact D := hLc.diff isOpen_ball
  let W := (U ∩ ball p (ε / 4)) ∩
    (Prod.fst ⁻¹' (Prod.fst '' D)ᶜ ∩ Prod.snd ⁻¹' (Prod.snd '' D)ᶜ)
  have hW : IsOpen W :=
    (hU.inter isOpen_ball).inter
      (((hDc.image continuous_fst).isClosed.isOpen_compl.preimage continuous_fst).inter
        ((hDc.image continuous_snd).isClosed.isOpen_compl.preimage continuous_snd))
  have hDline (q : Plane) (hq : q ∈ D)
      (hcoord : q.1 = p.1 ∨ q.2 = p.2) : False := by
    have hqO : q ∈ O := hlinesO (by simpa [lines] using hcoord)
    have hqClose : q ∈ closedBall p (ε / 4) := by
      by_contra hn
      exact hq.1.2 ⟨hqO, hn⟩
    exact hq.2 (closedBall_subset_ball (by linarith) hqClose)
  have hpW : p ∈ W := by
    refine ⟨⟨hpU, mem_ball_self (by positivity)⟩, ?_, ?_⟩
    · rintro ⟨q, hq, hqp⟩
      exact hDline q hq (Or.inl hqp)
    · rintro ⟨q, hq, hqp⟩
      exact hDline q hq (Or.inr hqp)
  have hWsmall : W ⊆ smallFibers L ε := by
    intro z hz
    refine mem_sUnion.mpr ⟨W, ⟨hW, ?_⟩, hz⟩
    intro r hr q hq hcoord
    have hqp : dist q p < ε / 2 := by
      by_contra! h
      have hqD : q ∈ D := ⟨hq, fun h' => h.not_gt (mem_ball.mp h')⟩
      rcases hcoord with hf | hs
      · exact hr.2.1 ⟨q, hqD, hf⟩
      · exact hr.2.2 ⟨q, hqD, hs⟩
    have hrp := mem_ball.mp hr.1.2
    have ht := dist_triangle q p r
    rw [dist_comm p r] at ht
    linarith
  have hμW := (Measure.mem_support_iff_forall p).mp hpμ W (hW.mem_nhds hpW)
  change 0 < (volume.restrict K) W at hμW
  rw [Measure.restrict_apply hW.measurableSet] at hμW
  refine hμW.trans_le (measure_mono ?_)
  intro q hq
  have hqL : q ∈ L := ⟨hq.2, fun h => h.2 (ball_subset_closedBall hq.1.1.2)⟩
  exact ⟨hqL, hq.1.1.1, hWsmall hq.1⟩

private theorem measure_diff_limit_le {K : ℕ → Set Plane} {b : ℕ → ℝ≥0∞}
    (hK : Antitone K) (hb : ∀ n, volume (K n \ K (n + 1)) + b (n + 1) ≤ b n)
    (n : ℕ) : volume (K n \ ⋂ m, K m) ≤ b n := by
  have hfinite (k : ℕ) :
      volume (K n \ K (n + k)) + b (n + k) ≤ b n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : K n \ K (n + (k + 1)) ⊆
          (K n \ K (n + k)) ∪ (K (n + k) \ K ((n + k) + 1)) := by
        intro x hx
        by_cases h : x ∈ K (n + k)
        · exact Or.inr ⟨h, hx.2⟩
        · exact Or.inl ⟨hx.1, h⟩
      calc
        _ ≤ (volume (K n \ K (n + k)) + volume (K (n + k) \ K ((n + k) + 1))) +
              b ((n + k) + 1) :=
          add_le_add_left ((measure_mono hsub).trans (measure_union_le _ _)) _
        _ ≤ b n := by
          rw [add_assoc]
          exact (add_le_add_right (hb (n + k)) _).trans ih
  have hMono : Monotone (fun m => K n \ K m) :=
    fun _ _ h _ hx => ⟨hx.1, fun h' => hx.2 (hK h h')⟩
  rw [sdiff_iInter, hMono.measure_iUnion]
  refine iSup_le fun m => ?_
  rcases le_total m n with hmn | hnm
  · rw [sdiff_eq_empty.mpr (hK hmn), measure_empty]
    exact zero_le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact le_self_add.trans (hfinite k)

private theorem positive_of_measure_diff_le {A K U : Set Plane} {b : ℝ≥0∞}
    (hdiff : volume (A \ K) ≤ b) (hU : b < volume (A ∩ U)) :
    0 < volume (K ∩ U) := by
  by_contra! h
  have hsub : (A ∩ U) ∩ K ⊆ K ∩ U := fun _ hx => ⟨hx.2, hx.1.2⟩
  have hz : volume ((A ∩ U) ∩ K) = 0 :=
    measure_mono_null hsub (nonpos_iff_eq_zero.mp h)
  apply hU.not_ge
  calc
    volume (A ∩ U) = volume ((A ∩ U) \ K) := (measure_sdiff_null' hz).symm
    _ ≤ volume (A \ K) := measure_mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
    _ ≤ b := hdiff

private noncomputable def precision (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private structure Stage where
  set : Set Plane
  compact : IsCompact set
  reserve : ℝ≥0∞
  reserve_pos : 0 < reserve

/-- In each basic open set of positive remaining measure, preserve a positive-measure
patch with small fibers. The reserve bounds all subsequent losses from a stage. -/
private theorem exists_compact_smallFibers :
    ∃ K : Set Plane, IsCompact K ∧ 0 < volume K ∧
      ∀ U ∈ countableBasis Plane, ∀ k : ℕ, 0 < volume (K ∩ U) →
        0 < volume (K ∩ (U ∩ smallFibers K (precision k))) := by
  classical
  obtain ⟨O, hO, _, _⟩ := (isBasis_countableBasis Plane).exists_subset_of_mem_open
    (mem_univ (0 : Plane)) isOpen_univ
  have : Nonempty (countableBasis Plane) := ⟨⟨O, hO⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (countableBasis Plane × ℕ)
  let U (n : ℕ) : Set Plane := (f n).1.1
  let ε (n : ℕ) : ℝ := precision (f n).2
  have hstep (n : ℕ) (s : Stage) : ∃ t : Stage,
      t.set ⊆ s.set ∧ volume (s.set \ t.set) + t.reserve ≤ s.reserve ∧
      (0 < volume (s.set ∩ U n) →
        t.reserve < volume (t.set ∩ (U n ∩ smallFibers t.set (ε n)))) := by
    by_cases h : 0 < volume (s.set ∩ U n)
    · have hhalf := ENNReal.half_pos s.reserve_pos.ne'
      have hε : 0 < ε n := by dsimp [ε, precision]; positivity
      obtain ⟨L, hLK, hLc, hloss, hlocal⟩ :=
        compactStep s.compact (isOpen_of_mem_countableBasis (f n).1.2) h hhalf hε
      obtain ⟨c, hc, hcs⟩ := exists_between (lt_min hhalf hlocal)
      refine ⟨⟨L, hLc, c, hc⟩, hLK, ?_, fun _ => hcs.trans_le (min_le_right _ _)⟩
      calc
        _ ≤ s.reserve / 2 + s.reserve / 2 :=
          add_le_add hloss (hcs.le.trans (min_le_left _ _))
        _ = s.reserve := ENNReal.add_halves _
    · refine ⟨s, Subset.rfl, ?_, fun h' => (h h').elim⟩
      simp
  let Q : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hQ : volume Q = 1 := by
    change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
    rw [Measure.prod_prod]
    norm_num [Real.volume_Icc]
  let S : ℕ → Stage := fun n =>
    Nat.rec ⟨Q, isCompact_Icc.prod isCompact_Icc, 1 / 2, by norm_num⟩
      (fun n s => (hstep n s).choose) n
  let A (n : ℕ) : Set Plane := (S n).set
  let b (n : ℕ) : ℝ≥0∞ := (S n).reserve
  have hS (n : ℕ) :
      A (n + 1) ⊆ A n ∧ volume (A n \ A (n + 1)) + b (n + 1) ≤ b n ∧
        (0 < volume (A n ∩ U n) →
          b (n + 1) < volume (A (n + 1) ∩ (U n ∩ smallFibers (A (n + 1)) (ε n)))) :=
    (hstep n (S n)).choose_spec
  let K := ⋂ n, A n
  have hKA (n : ℕ) : K ⊆ A n := iInter_subset A n
  have hbudget (n : ℕ) : volume (A n \ K) ≤ b n :=
    measure_diff_limit_le (antitone_nat_of_succ_le fun i => (hS i).1) (fun i => (hS i).2.1) n
  have hK : IsClosed K := isClosed_iInter fun n => (S n).compact.isClosed
  refine ⟨K, (S 0).compact.of_isClosed_subset hK (hKA 0), ?_, ?_⟩
  · have hinit : b 0 < volume (A 0 ∩ univ) := by
      change (1 / 2 : ℝ≥0∞) < volume (Q ∩ univ)
      rw [inter_univ, hQ, one_div]
      exact ENNReal.one_half_lt_one
    simpa using positive_of_measure_diff_le (hbudget 0) hinit
  · intro V hV k hKV
    obtain ⟨n, hn⟩ := hf (⟨V, hV⟩, k)
    have hUV : U n = V := congrArg (fun x : countableBasis Plane × ℕ => x.1.1) hn
    have hε : ε n = precision k := congrArg (fun x : countableBasis Plane × ℕ =>
      precision x.2) hn
    have hAn : 0 < volume (A n ∩ U n) := by
      rw [hUV]
      exact hKV.trans_le (measure_mono (inter_subset_inter_left _ (hKA n)))
    have hpatch := positive_of_measure_diff_le (hbudget (n + 1)) ((hS n).2.2 hAn)
    rw [hUV, hε] at hpatch
    exact hpatch.trans_le (measure_mono
      (inter_subset_inter_right _ (inter_subset_inter_right _
        (smallFibers_anti (hKA (n + 1)) (precision k)))))

private theorem eq_of_mem_smallFibers {K : Set Plane} {z q : Plane}
    (hz : z ∈ ⋂ k, smallFibers K (precision k)) (hqK : q ∈ K)
    (hcoord : q.1 = z.1 ∨ q.2 = z.2) : q = z := by
  by_contra hn
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
  obtain ⟨U, hU, hzU⟩ := mem_sUnion.mp (mem_iInter.mp hz k)
  exact (hU.2 z hzU q hqK hcoord).not_ge hk.le

private theorem covered_subsingleton {s : Set ℝ} (h : s.Subsingleton) : Covered s :=
  ⟨fun _ => s, fun _ => ⟨h.isClosed, h.countable.measure_zero _⟩,
    subset_iUnion (fun _ : ℕ => s) 0⟩

/-- A Borel partial bijection can escape every countable union of closed null sets. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292379.main) := by
  intro cover
  obtain ⟨K, hK, hpos, hgood⟩ := exists_compact_smallFibers
  let μ : Measure Plane := volume.restrict K
  let T := μ.support
  have hT : IsClosed T := μ.isClosed_support
  have hTK : T ⊆ K := by
    have h := Measure.support_restrict_subset (μ := (volume : Measure Plane)) (s := K)
    simpa only [hK.isClosed.closure_eq] using h.trans inter_subset_left
  have hμuniv : 0 < μ univ := by
    change 0 < (volume.restrict K) univ
    simpa using hpos
  have : Nonempty T := by
    obtain ⟨p, -, hp⟩ := Measure.nonempty_inter_support_of_pos hμuniv
    exact ⟨⟨p, hp⟩⟩
  have : IsClosed T := hT
  let B : Set Plane := T ∩ ⋂ k, smallFibers K (precision k)
  have hBm : MeasurableSet B :=
    hT.measurableSet.inter
      (MeasurableSet.iInter fun k => (isOpen_smallFibers K (precision k)).measurableSet)
  have hsep {q z : Plane} (hq : q ∈ B) (hz : z ∈ B)
      (hcoord : q.1 = z.1 ∨ q.2 = z.2) : q = z :=
    eq_of_mem_smallFibers hz.2 (hTK hq.1) hcoord
  have hsections (a b : ℝ) :
      Covered {x : ℝ | (x, b) ∈ B} ∧ Covered {y : ℝ | (a, y) ∈ B} := by
    constructor
    · apply covered_subsingleton
      intro x hx y hy
      exact congrArg Prod.fst (hsep hx hy (Or.inr rfl))
    · apply covered_subsingleton
      intro x hx y hy
      exact congrArg Prod.snd (hsep hx hy (Or.inl rfl))
  obtain ⟨F, hF, hcover⟩ := cover B hBm hsections
  let V (n : ℕ) : Set T := Subtype.val ⁻¹' (smallFibers K (precision n) \ F n)
  have hopen (n : ℕ) : IsOpen (V n) :=
    ((isOpen_smallFibers K _).inter (hF n).1.isOpen_compl).preimage continuous_subtype_val
  have hdense (n : ℕ) : Dense (V n) := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨x, hx⟩ := hWne
    obtain ⟨U, hU, hxU, hUW⟩ :=
      (isBasis_countableBasis Plane).exists_subset_of_mem_open (show (x : Plane) ∈ W' from hx) hW'
    have hUo := isOpen_of_mem_countableBasis hU
    have hμU := (Measure.mem_support_iff_forall (x : Plane)).mp x.property U (hUo.mem_nhds hxU)
    have hKU : 0 < volume (K ∩ U) := by
      change 0 < (volume.restrict K) U at hμU
      rwa [Measure.restrict_apply hUo.measurableSet, inter_comm] at hμU
    have hpatch : 0 < μ (U ∩ smallFibers K (precision n)) := by
      change 0 < (volume.restrict K) _
      rw [Measure.restrict_apply (hUo.inter (isOpen_smallFibers K _)).measurableSet, inter_comm]
      exact hgood U hU n hKU
    have hμF : μ (F n) = 0 := by
      change (volume.restrict K) (F n) = 0
      rw [Measure.restrict_apply (hF n).1.measurableSet]
      exact measure_mono_null inter_subset_left (hF n).2
    have hremain : 0 < μ ((U ∩ smallFibers K (precision n)) \ F n) := by
      rwa [measure_sdiff_null hμF]
    obtain ⟨p, hp, hpT⟩ := Measure.nonempty_inter_support_of_pos hremain
    exact ⟨⟨p, hpT⟩, hUW hp.1.1, ⟨hp.1.2, hp.2⟩⟩
  obtain ⟨z, hz⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  have hzV (n : ℕ) : (z : Plane) ∈ smallFibers K (precision n) \ F n := mem_iInter.mp hz n
  have hzB : (z : Plane) ∈ B := ⟨z.2, mem_iInter.mpr fun n => (hzV n).1⟩
  obtain ⟨n, hzn⟩ := mem_iUnion.mp (hcover hzB)
  exact (hzV n).2 hzn
