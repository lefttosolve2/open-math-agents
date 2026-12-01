import OMAStatements.S_mo_292379

open Set MeasureTheory TopologicalSpace Metric

namespace Mo292379

private abbrev Plane := ℝ × ℝ

private def unitInterval : Set ℝ := Icc 0 1

private def square : Set Plane := unitInterval ×ˢ unitInterval

private theorem volume_rectangle (A B : Set ℝ) :
    volume (A ×ˢ B) = volume A * volume B := by
  change (volume.prod volume) (A ×ˢ B) = _
  exact Measure.prod_prod A B

private theorem volume_unitInterval : volume unitInterval = 1 := by
  simp [unitInterval, Real.volume_Icc]

private theorem volume_square : volume square = 1 := by
  simp [square, volume_rectangle, volume_unitInterval]

private theorem square_closed : IsClosed square :=
  isClosed_Icc.prod isClosed_Icc

private def thin (K V : Set Plane) (ε : ℝ) : Prop :=
  ∀ ⦃p⦄, p ∈ V → ∀ ⦃q⦄, q ∈ K → (p.1 = q.1 ∨ p.2 = q.2) → dist p q < ε

private theorem positive_inter_of_mem_support {K : Set Plane} {p : Plane}
    (hp : p ∈ (volume.restrict K).support) {U : Set Plane} (hU : IsOpen U)
    (hpU : p ∈ U) : 0 < volume (K ∩ U) := by
  have h := (Measure.mem_support_iff_forall p).mp hp U (hU.mem_nhds hpU)
  simpa only [Measure.restrict_apply hU.measurableSet, inter_comm] using h

/-- Narrow strips around a support point constrain its nearby horizontal and vertical fibers. -/
private theorem cut (K U : Set Plane) (hK : IsClosed K) (hQ : K ⊆ square)
    (hU : IsOpen U) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ (L : Set Plane) (c : ℝ), IsClosed L ∧ L ⊆ K ∧ 0 < c ∧
      volume (K \ L) + ENNReal.ofReal c ≤ ENNReal.ofReal b ∧
      (0 < volume (K ∩ U) →
        ∃ V : Set Plane, IsOpen V ∧ V ⊆ U ∧ thin L V ε ∧
          ENNReal.ofReal c < volume (L ∩ V)) := by
  by_cases hpos : 0 < volume (K ∩ U)
  · have hμU : 0 < (volume.restrict K) U := by
      rwa [Measure.restrict_apply hU.measurableSet, inter_comm]
    obtain ⟨p, hpU, hp⟩ := Measure.nonempty_inter_support_of_pos hμU
    let R : ℝ := ε / 3
    let r : ℝ := min R (b / 8)
    have hr : 0 < r := lt_min (by dsimp [R]; positivity) (by positivity)
    have hrR : r ≤ R := min_le_left _ _
    have hrb : r ≤ b / 8 := min_le_right _ _
    let X : Set ℝ := ball p.1 r
    let Y : Set ℝ := ball p.2 r
    let W : Set Plane := Prod.fst ⁻¹' X ∪ Prod.snd ⁻¹' Y
    let L := K \ (W \ closedBall p R)
    let V := U ∩ ball p r
    have hW : IsOpen W :=
      (isOpen_ball.preimage continuous_fst).union (isOpen_ball.preimage continuous_snd)
    have hL : IsClosed L := hK.sdiff (hW.sdiff isClosed_closedBall)
    have hLK : L ⊆ K := sdiff_subset
    have hV : IsOpen V := hU.inter isOpen_ball
    have hpV : p ∈ V := ⟨hpU, mem_ball_self hr⟩
    have hLV : L ∩ V = K ∩ V := by
      ext q
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, fun hw => hw.2 (ball_subset_closedBall (ball_subset_ball hrR h.2.2))⟩, h.2⟩
    have hmarker : 0 < volume (L ∩ V) := by
      rw [hLV]
      exact positive_inter_of_mem_support hp hV hpV
    have hmarker_fin : volume (L ∩ V) ≠ ⊤ := ne_top_of_le_ne_top (by simp [volume_square])
      (measure_mono (inter_subset_left.trans (hLK.trans hQ)))
    let c := min (b / 2) ((volume (L ∩ V)).toReal / 2)
    have hc : 0 < c := lt_min (by positivity)
      (half_pos (ENNReal.toReal_pos hmarker.ne' hmarker_fin))
    have hcb : c ≤ b / 2 := min_le_left _ _
    have hcmarker : ENNReal.ofReal c < volume (L ∩ V) := by
      rw [← ENNReal.ofReal_toReal hmarker_fin]
      apply ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hmarker.ne' hmarker_fin) |>.2
      have : c ≤ (volume (L ∩ V)).toReal / 2 := min_le_right _ _
      linarith [ENNReal.toReal_pos hmarker.ne' hmarker_fin]
    have hloss : K \ L ⊆ (X ×ˢ unitInterval) ∪ (unitInterval ×ˢ Y) := by
      intro q hq
      have hw : q ∈ W := by
        by_contra hn
        exact hq.2 ⟨hq.1, fun h => hn h.1⟩
      rcases hw with hx | hy
      · exact Or.inl ⟨hx, (hQ hq.1).2⟩
      · exact Or.inr ⟨(hQ hq.1).1, hy⟩
    have hvLoss : volume (K \ L) ≤ ENNReal.ofReal (b / 2) := by
      calc
        _ ≤ volume (X ×ˢ unitInterval) + volume (unitInterval ×ˢ Y) :=
          (measure_mono hloss).trans (measure_union_le _ _)
        _ = ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r) := by
          simp [X, Y, volume_rectangle, volume_unitInterval, Real.volume_ball]
        _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    refine ⟨L, c, hL, hLK, hc, ?_, fun _ => ⟨V, hV, inter_subset_left, ?_, hcmarker⟩⟩
    · calc
        _ ≤ ENNReal.ofReal (b / 2) + ENNReal.ofReal (b / 2) :=
          add_le_add hvLoss (ENNReal.ofReal_le_ofReal hcb)
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    · intro z hz q hq hzq
      have hzp : dist z p < r := hz.2
      have hcoord : dist z.1 p.1 < r ∧ dist z.2 p.2 < r := by
        rwa [Prod.dist_eq, max_lt_iff] at hzp
      have hqW : q ∈ W := by
        rcases hzq with hx | hy
        · exact Or.inl (show dist q.1 p.1 < r by simpa only [← hx] using hcoord.1)
        · exact Or.inr (show dist q.2 p.2 < r by simpa only [← hy] using hcoord.2)
      have hqp : dist q p ≤ R := by
        by_contra! h
        exact hq.2 ⟨hqW, fun hball => (not_le_of_gt h) hball⟩
      calc
        dist z q ≤ dist z p + dist q p := dist_triangle_right _ _ _
        _ < ε := by dsimp [R] at hrR hqp; linarith
  · refine ⟨K, b, hK, Subset.rfl, hb, ?_, fun h => (hpos h).elim⟩
    simp


private structure Stage where
  carrier : Set Plane
  closed : IsClosed carrier
  subset_square : carrier ⊆ square
  budget : ℝ
  budget_pos : 0 < budget

private def validStep (U : Set Plane) (ε : ℝ) (A B : Stage) : Prop :=
  B.carrier ⊆ A.carrier ∧
  volume (A.carrier \ B.carrier) + ENNReal.ofReal B.budget ≤ ENNReal.ofReal A.budget ∧
  (0 < volume (A.carrier ∩ U) →
    ∃ V : Set Plane, IsOpen V ∧ V ⊆ U ∧ thin B.carrier V ε ∧
      ENNReal.ofReal B.budget < volume (B.carrier ∩ V))

private theorem exists_step {U : Set Plane} (hU : IsOpen U) {ε : ℝ}
    (hε : 0 < ε) (A : Stage) : ∃ B, validStep U ε A B := by
  obtain ⟨L, c, hL, hLK, hc, hbudget, hmarker⟩ :=
    cut A.carrier U A.closed A.subset_square hU A.budget_pos hε
  exact ⟨⟨L, hL, hLK.trans A.subset_square, c, hc⟩, hLK, hbudget, hmarker⟩

/-- A finite telescoping bound controls the loss all the way to the intersection. -/
private theorem measure_loss_le (A : ℕ → Stage)
    (hsub : ∀ n, (A (n + 1)).carrier ⊆ (A n).carrier)
    (hstep : ∀ n, volume ((A n).carrier \ (A (n + 1)).carrier) +
      ENNReal.ofReal (A (n + 1)).budget ≤ ENNReal.ofReal (A n).budget)
    (n : ℕ) :
    volume ((A n).carrier \ ⋂ m, (A m).carrier) ≤ ENNReal.ofReal (A n).budget := by
  classical
  have hanti : Antitone (fun m => (A m).carrier) := antitone_nat_of_succ_le hsub
  have hfinite (k : ℕ) : volume ((A n).carrier \ (A (n + k)).carrier) +
      ENNReal.ofReal (A (n + k)).budget ≤ ENNReal.ofReal (A n).budget := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (A n).carrier \ (A (n + k + 1)).carrier ⊆
          ((A n).carrier \ (A (n + k)).carrier) ∪
            ((A (n + k)).carrier \ (A (n + k + 1)).carrier) := by
        intro x hx
        by_cases hxk : x ∈ (A (n + k)).carrier
        · exact Or.inr ⟨hxk, hx.2⟩
        · exact Or.inl ⟨hx.1, hxk⟩
      calc
        _ ≤ (volume ((A n).carrier \ (A (n + k)).carrier) +
            volume ((A (n + k)).carrier \ (A (n + k + 1)).carrier)) +
              ENNReal.ofReal (A (n + k + 1)).budget :=
          add_le_add ((measure_mono hsplit).trans (measure_union_le _ _)) le_rfl
        _ ≤ _ := by
          rw [add_assoc]
          exact (add_le_add le_rfl (hstep (n + k))).trans ih
  have hmono : Monotone (fun m => (A n).carrier \ (A m).carrier) :=
    fun _ _ hij => sdiff_subset_sdiff_right (hanti hij)
  rw [sdiff_iInter, hmono.measure_iUnion]
  refine iSup_le fun m => ?_
  have hbound := hfinite m
  exact (measure_mono (hmono (Nat.le_add_left m n))).trans
    (le_self_add.trans hbound)

private theorem measure_inter_le_loss (A K V : Set Plane) :
    volume (A ∩ V) ≤ volume (A \ K) + volume (K ∩ V) := by
  classical
  refine (measure_mono (t := (A \ K) ∪ (K ∩ V)) ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inr ⟨hxK, hx.2⟩
  · exact Or.inl ⟨hx.1, hxK⟩

private def thinOpen (K : Set Plane) (ε : ℝ) : Set Plane :=
  ⋃ V : {V : Set Plane // IsOpen V ∧ thin K V ε}, (V : Set Plane)

private theorem thinOpen_open (K : Set Plane) (ε : ℝ) : IsOpen (thinOpen K ε) :=
  isOpen_iUnion fun V => V.2.1

private theorem thinOpen_thin (K : Set Plane) (ε : ℝ) : thin K (thinOpen K ε) ε := by
  intro p hp q hq heq
  obtain ⟨V, hpV⟩ := mem_iUnion.mp hp
  exact V.2.2 hpV hq heq

private theorem dense_subtype_of_hit {S U : Set Plane}
    (hhit : ∀ V : Set Plane, IsOpen V → (V ∩ S).Nonempty →
      ∃ x ∈ S, x ∈ V ∧ x ∈ U) :
    Dense (Subtype.val ⁻¹' U : Set S) := by
  rw [dense_iff_inter_open]
  intro W hW hne
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hxS, hxV, hxU⟩ := hhit V hV ⟨p, hp, p.property⟩
  exact ⟨⟨x, hxS⟩, hxV, hxU⟩


private noncomputable def scale (j : ℕ) : ℝ := 1 / (↑j + 1)

private theorem scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

/-- The budget guarantees positive measure both in the limit and in every chosen marker. -/
private theorem exists_thin_support :
    ∃ K : Set Plane, IsClosed K ∧ 0 < volume K ∧
      ∀ j, Dense (Subtype.val ⁻¹' thinOpen K (scale j) : Set (volume.restrict K).support) := by
  classical
  obtain ⟨basis, hcount, _, hbasis⟩ := exists_countable_basis Plane
  have : Countable ↑basis := hcount.to_subtype
  have : Nonempty ↑basis := by
    obtain ⟨V, hV, _, _⟩ := hbasis.exists_subset_of_mem_open
      (show ((0, 0) : Plane) ∈ univ from mem_univ _) isOpen_univ
    exact ⟨⟨V, hV⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (↑basis × ℕ)
  let U (n : ℕ) : Set Plane := (e n).1
  let j (n : ℕ) : ℕ := (e n).2
  have hU (n : ℕ) : IsOpen (U n) := hbasis.isOpen (e n).1.property
  let A : ℕ → Stage :=
    Nat.rec ⟨square, square_closed, Subset.rfl, 1 / 2, by norm_num⟩
      (fun n prev => (exists_step (hU n) (scale_pos (j n)) prev).choose)
  have hA (n : ℕ) : validStep (U n) (scale (j n)) (A n) (A (n + 1)) :=
    (exists_step (hU n) (scale_pos (j n)) (A n)).choose_spec
  let K := ⋂ n, (A n).carrier
  have hK (n : ℕ) : K ⊆ (A n).carrier := iInter_subset _ _
  have hKc : IsClosed K := isClosed_iInter fun n => (A n).closed
  have hbudget (n : ℕ) : volume ((A n).carrier \ K) ≤ ENNReal.ofReal (A n).budget :=
    measure_loss_le A (fun n => (hA n).1) (fun n => (hA n).2.1) n
  have hKpos : 0 < volume K := by
    by_contra! h
    have hzero : volume K = 0 := le_antisymm h bot_le
    have hbound := hbudget 0
    change volume (square \ K) ≤ ENNReal.ofReal (1 / 2) at hbound
    rw [measure_sdiff_null hzero, volume_square] at hbound
    have hlt : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    exact (not_lt_of_ge hbound) hlt
  refine ⟨K, hKc, hKpos, fun k => dense_subtype_of_hit ?_⟩
  intro W hW hhit
  obtain ⟨x, hxW, hxS⟩ := hhit
  obtain ⟨D, hD, hxD, hDW⟩ := hbasis.exists_subset_of_mem_open hxW hW
  obtain ⟨n, hn⟩ := he (⟨D, hD⟩, k)
  have hUn : U n = D := congrArg (fun a : ↑basis × ℕ => a.1.val) hn
  have hjn : j n = k := congrArg Prod.snd hn
  have hpos : 0 < volume ((A n).carrier ∩ U n) := by
    rw [hUn]
    exact (positive_inter_of_mem_support hxS (hbasis.isOpen hD) hxD).trans_le
      (measure_mono (inter_subset_inter_left _ (hK n)))
  obtain ⟨V, hV, hVU, hthin, hv⟩ := (hA n).2.2 hpos
  have hvK : 0 < volume (K ∩ V) := by
    by_contra! h
    have hz : volume (K ∩ V) = 0 := le_antisymm h bot_le
    apply (not_lt_of_ge ((measure_inter_le_loss (A (n + 1)).carrier K V).trans ?_)) hv
    simpa only [hz, add_zero] using hbudget (n + 1)
  have hvμ : 0 < (volume.restrict K) V := by
    rwa [Measure.restrict_apply hV.measurableSet, inter_comm]
  obtain ⟨y, hyV, hyS⟩ := Measure.nonempty_inter_support_of_pos hvμ
  have hthinK : thin K V (scale k) := by
    rw [← hjn]
    intro p hp q hq heq
    exact hthin hp (hK (n + 1) hq) heq
  exact ⟨y, hyS, hDW (hUn ▸ hVU hyV), mem_iUnion.mpr ⟨⟨V, hV, hthinK⟩, hyV⟩⟩

private theorem covered_of_subsingleton {s : Set ℝ} (hs : s.Subsingleton) :
    OMA.S_mo_292379.Covered s :=
  ⟨fun _ => s, fun _ => ⟨hs.isClosed, hs.measure_zero volume⟩, subset_iUnion (fun _ : ℕ => s) 0⟩

private theorem counterexample :
    ∃ B : Set Plane, MeasurableSet B ∧
      (∀ a b : ℝ, OMA.S_mo_292379.Covered {x : ℝ | (x, b) ∈ B} ∧
        OMA.S_mo_292379.Covered {y : ℝ | (a, y) ∈ B}) ∧
      ¬ OMA.S_mo_292379.Covered B := by
  classical
  obtain ⟨K, hK, hKpos, hdense⟩ := exists_thin_support
  let μ : Measure Plane := volume.restrict K
  let S := μ.support
  have hS : IsClosed S := Measure.isClosed_support
  have hSK : S ⊆ K := Measure.support_subset_of_isClosed hK
    (ae_restrict_mem hK.measurableSet)
  let B := S ∩ ⋂ j, thinOpen K (scale j)
  have hmeas : MeasurableSet B :=
    hS.measurableSet.inter (MeasurableSet.iInter fun j => (thinOpen_open K (scale j)).measurableSet)
  have huniq {p q : Plane} (hp : p ∈ B) (hq : q ∈ B)
      (heq : p.1 = q.1 ∨ p.2 = q.2) : p = q := by
    by_contra hn
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
    have hthin := thinOpen_thin K (scale j) (mem_iInter.mp hp.2 j) (hSK hq.1) heq
    exact (not_lt_of_ge hj.le) hthin
  refine ⟨B, hmeas, ?_, ?_⟩
  · intro a b
    constructor
    · apply covered_of_subsingleton
      intro x hx y hy
      exact congrArg Prod.fst (huniq hx hy (Or.inr rfl))
    · apply covered_of_subsingleton
      intro x hx y hy
      exact congrArg Prod.snd (huniq hx hy (Or.inl rfl))
  · rintro ⟨F, hF, hcover⟩
    have hF_dense (n : ℕ) : Dense (Subtype.val ⁻¹' (F n)ᶜ : Set S) := by
      apply dense_subtype_of_hit
      intro V hV hhit
      obtain ⟨x, hxV, hxS⟩ := hhit
      have hpos : 0 < μ V :=
        (Measure.mem_support_iff_forall x).mp hxS V (hV.mem_nhds hxV)
      have hnull : μ (F n) = 0 :=
        le_antisymm ((Measure.restrict_apply_le K (F n)).trans (hF n).2.le) bot_le
      have hdiff : 0 < μ (V \ F n) := by rwa [measure_sdiff_null hnull]
      obtain ⟨y, hy, hyS⟩ := Measure.nonempty_inter_support_of_pos hdiff
      exact ⟨y, hyS, hy.1, hy.2⟩
    let G (n : ℕ) : Set S := Subtype.val ⁻¹' (thinOpen K (scale n) ∩ (F n)ᶜ)
    have hGo (n : ℕ) : IsOpen (G n) :=
      ((thinOpen_open K (scale n)).inter (hF n).1.isOpen_compl).preimage continuous_subtype_val
    have hGd (n : ℕ) : Dense (G n) :=
      (hdense n).inter_of_isOpen_left (hF_dense n)
        ((thinOpen_open K (scale n)).preimage continuous_subtype_val)
    have : CompleteSpace S := hS.isComplete.completeSpace_coe
    have : Nonempty S := by
      have hpos : 0 < μ univ := by
        rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      obtain ⟨p, _, hp⟩ := Measure.nonempty_inter_support_of_pos hpos
      exact ⟨⟨p, hp⟩⟩
    obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen_nat hGo hGd).nonempty
    have hpB : p.val ∈ B := ⟨p.property, mem_iInter.mpr fun n => (mem_iInter.mp hp n).1⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hpB)
    exact (mem_iInter.mp hp n).2 hn

end Mo292379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292379.main) := by
  intro h
  obtain ⟨B, hB, hfibers, hnoCover⟩ := Mo292379.counterexample
  exact hnoCover (h B hB hfibers)
