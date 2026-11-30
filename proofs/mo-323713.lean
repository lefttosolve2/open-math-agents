import OMAStatements.S_mo_323713


open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace DiscontinuousConstruction

private def I := Set.Icc (0:ℝ) 1

private theorem small_dense_open :
    ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧ volume U < (1/2:ℝ≥0∞) := by
  let Q := Set.range ((↑) : ℚ → ℝ)
  have hQ : volume Q = 0 := (Set.countable_range _).measure_zero _
  obtain ⟨U, hsub, ho, hvol⟩ := Q.exists_isOpen_lt_of_lt (1/2:ℝ≥0∞) (by rw [hQ]; norm_num)
  exact ⟨U, ho, (Rat.denseRange_cast (𝕜 := ℝ)).mono hsub, hvol⟩

private noncomputable def rationalCut (x : ℝ) (n : ℕ) : Bool :=
  decide ((((Encodable.decode n : Option ℚ)).getD 0 : ℝ) < x)

private theorem rational_cut_injective : Injective rationalCut := by
  intro x y h
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · obtain ⟨q,hx,hy⟩ := exists_rat_btwn hlt
    obtain ⟨n,hn⟩ := Encodable.surjective_decode_getD ℚ 0 q
    have he := congrFun h n
    simp only [rationalCut, hn, decide_eq_decide] at he
    exact (not_lt_of_ge hx.le) (he.mpr hy)
  · obtain ⟨q,hy,hx⟩ := exists_rat_btwn hgt
    obtain ⟨n,hn⟩ := Encodable.surjective_decode_getD ℚ 0 q
    have he := congrFun h n
    simp only [rationalCut, hn, decide_eq_decide] at he
    exact (not_lt_of_ge hy.le) (he.mp hx)

private theorem cantor_disconnected : IsTotallyDisconnected cantorSet := by
  apply totallyDisconnectedSpace_subtype_iff.mp
  exact Homeomorph.totallyDisconnectedSpace cantorSetHomeomorphNatToBool.symm

private theorem dense_complement_of_disconnected {K : Set ℝ}
    (h : IsTotallyDisconnected K) : Dense Kᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hn
  obtain ⟨a,b,hab,hsub⟩ := isOpen_interior.exists_Ioo_subset hn
  obtain ⟨x,hx,hy⟩ := exists_between hab
  obtain ⟨y,hxy,hyb⟩ := exists_between hy
  exact hxy.ne (h (Ioo a b) (hsub.trans interior_subset) isPreconnected_Ioo
    ⟨hx,hy⟩ ⟨hx.trans hxy,hyb⟩)

private structure Slot (V : Set ℝ) where
  K : Set ℝ
  closed : IsClosed K
  codense : Dense Kᶜ
  lo : ℝ
  hi : ℝ
  contained : Ioo lo hi ⊆ V ∩ I
  carrier : K ⊆ Ioo lo hi
  encode : I ↪ I
  encoded : ∀ x : I, (encode x : ℝ) ∈ K

private theorem slot_in_open {V : Set ℝ} (ho : IsOpen V) (hn : V.Nonempty)
    (hI : V ⊆ I) : Nonempty (Slot V) := by
  obtain ⟨a,b,hab,hv⟩ := ho.exists_Ioo_subset hn
  let c := (b-a)/3
  have hc : 0 < c := by dsimp [c]; linarith
  let F := (Homeomorph.mulLeft₀ c hc.ne').trans (Homeomorph.addLeft (a+c))
  have hF (x : ℝ) : F x = a+c+c*x := rfl
  let K := F '' cantorSet
  have hK : K ⊆ Ioo a b := by
    rintro _ ⟨x,hx,rfl⟩
    have hh := cantorSet_subset_unitInterval hx
    have hmul : c*x ≤ c := by
      have := mul_le_mul_of_nonneg_left hh.2 hc.le
      simpa using this
    rw [hF]
    refine ⟨by linarith [mul_nonneg hc.le hh.1], ?_⟩
    dsimp [c] at hmul ⊢
    linarith
  let E (x : I) : ℝ := (cantorSetEquivNatToBool.symm (rationalCut x) : ℝ)
  have hE (x : I) : E x ∈ cantorSet := (cantorSetEquivNatToBool.symm _).property
  let e (x : I) : I := ⟨F (E x), hI (hv (hK ⟨E x, hE x, rfl⟩))⟩
  have hinj : Injective e := by
    intro x y h
    apply Subtype.ext
    apply rational_cut_injective
    apply cantorSetEquivNatToBool.symm.injective
    apply Subtype.ext
    apply F.injective
    exact congrArg Subtype.val h
  exact ⟨⟨K,(isCompact_cantorSet.image F.continuous).isClosed,
    dense_complement_of_disconnected
      ((F.isEmbedding.isTotallyDisconnected_image).2 cantor_disconnected),
    a,b,fun x hx => ⟨hv hx,hI (hv hx)⟩,hK,⟨e,hinj⟩,
    fun x => ⟨E x,hE x,rfl⟩⟩⟩

private def pair (n : ℕ) : ℚ × ℚ := ((Encodable.decode n : Option (ℚ×ℚ))).getD (0,1)

private def initialOpen (n : ℕ) : Set ℝ :=
  Ioo ((pair n).1:ℝ) ((pair n).2:ℝ) ∩ Ioo 0 1

private noncomputable def basicOpen (n : ℕ) : Set ℝ := by
  classical
  exact if (initialOpen n).Nonempty then initialOpen n else Ioo 0 1

private theorem basic_open (n : ℕ) : IsOpen (basicOpen n) := by
  unfold basicOpen
  split
  · exact isOpen_Ioo.inter isOpen_Ioo
  · exact isOpen_Ioo

private theorem basic_nonempty (n : ℕ) : (basicOpen n).Nonempty := by
  unfold basicOpen
  split
  · assumption
  · exact nonempty_Ioo.mpr zero_lt_one

private theorem basic_in_I (n : ℕ) : basicOpen n ⊆ I := by
  unfold basicOpen
  split
  · exact inter_subset_right.trans Ioo_subset_Icc_self
  · exact Ioo_subset_Icc_self

private theorem new_slot (U : Set ℝ) (ho : IsOpen U) (hd : Dense U)
    (n : ℕ) (old : ∀ j < n, Slot (U ∩ basicOpen j)) :
    ∃ s : Slot (U ∩ basicOpen n), ∀ j hj, Disjoint s.K (old j hj).K := by
  let K (j : Fin n) := (old j.val j.isLt).K
  let V := (U ∩ basicOpen n) ∩ (⋃ j : Fin n, K j)ᶜ
  have hk : IsClosed (⋃ j : Fin n, K j) :=
    isClosed_iUnion_of_finite fun j => (old j.val j.isLt).closed
  have hdK : Dense (⋃ j : Fin n, K j)ᶜ := by
    rw [compl_iUnion]
    exact dense_iInter_of_isOpen (fun j => (old j.val j.isLt).closed.isOpen_compl)
      (fun j => (old j.val j.isLt).codense)
  have hVo : IsOpen V := (ho.inter (basic_open n)).inter hk.isOpen_compl
  have hVn : V.Nonempty := by
    have h := (hd.inter_of_isOpen_left hdK ho).inter_open_nonempty
      (basicOpen n) (basic_open n) (basic_nonempty n)
    simpa [V, inter_comm, inter_left_comm, inter_assoc] using h
  obtain ⟨s⟩ := slot_in_open hVo hVn
    (show V ⊆ I from fun x hx => basic_in_I n hx.1.2)
  let s' : Slot (U ∩ basicOpen n) := {
    K := s.K
    closed := s.closed
    codense := s.codense
    lo := s.lo
    hi := s.hi
    contained := fun x hx => ⟨(s.contained hx).1.1,(s.contained hx).2⟩
    carrier := s.carrier
    encode := s.encode
    encoded := s.encoded
  }
  refine ⟨s',fun j hj => Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  exact (s.contained (s.carrier hx)).1.2 (mem_iUnion.mpr ⟨⟨j,hj⟩,hy⟩)

private noncomputable def slots (U : Set ℝ) (ho : IsOpen U) (hd : Dense U) (n : ℕ) :
    Slot (U ∩ basicOpen n) :=
  Nat.strongRecOn n fun k old => Classical.choose (new_slot U ho hd k old)

private theorem slots_disjoint (U : Set ℝ) (ho : IsOpen U) (hd : Dense U)
    {j n : ℕ} (h : j<n) : Disjoint (slots U ho hd n).K (slots U ho hd j).K := by
  conv_lhs => rw [slots, Nat.strongRecOn_eq]
  exact (Classical.choose_spec (new_slot U ho hd n (fun i hi => slots U ho hd i))) j h

end DiscontinuousConstruction

namespace DiscontinuousConstruction

private noncomputable def encodeAll (U : Set ℝ) (ho : IsOpen U) (hd : Dense U) : (ℕ×I) ↪ I where
  toFun p := (slots U ho hd p.1).encode p.2
  inj' := by
    rintro ⟨j,x⟩ ⟨k,y⟩ h
    have hx := (slots U ho hd j).encoded x
    have hy := (slots U ho hd k).encoded y
    have hsame := congrArg Subtype.val h
    have hjk : j=k := by
      by_contra! hn
      rcases lt_or_gt_of_ne hn with hj | hk
      · exact Set.disjoint_left.mp (slots_disjoint U ho hd hj) hy (hsame ▸ hx)
      · exact Set.disjoint_left.mp (slots_disjoint U ho hd hk) hx (hsame.symm ▸ hy)
    subst k
    exact congrArg (Prod.mk j) ((slots U ho hd j).encode.injective h)

private noncomputable def amp (n : ℕ) : ℝ := (1/2)^n

private theorem amp_pos (n : ℕ) : 0 < amp n := by unfold amp; positivity

private theorem summable_amp : Summable amp :=
  summable_geometric_of_abs_lt_one (by norm_num)

private noncomputable def coded (e : (ℕ×I) ↪ I) (x : ℝ) : I → ℝ := by
  classical
  exact Function.extend e (fun p => if x = p.2.val then amp p.1 else 0) 0

private noncomputable def uncoded (e : (ℕ×I) ↪ I) (x : ℝ) (r : I) : ℝ := by
  classical
  exact if r ∉ Set.range e ∧ x = r.val/4 then 1 else 0

private noncomputable def signals (e : (ℕ×I) ↪ I) (r : I) (x : ℝ) : ℝ :=
  coded e x r + uncoded e x r

private theorem signals_code (e : (ℕ×I) ↪ I) (n : ℕ) (x : I) :
    signals e (e (n,x)) x.val = amp n := by
  classical
  simp [signals,coded,uncoded,e.injective.extend_apply]

private theorem signals_single_point (e : (ℕ×I) ↪ I) (r : I) :
    ∃ x ∈ I, 0 < signals e r x ∧ ∀ y ∈ I, y ≠ x → signals e r y = 0 := by
  classical
  by_cases hr : r ∈ Set.range e
  · obtain ⟨⟨n,x⟩,rfl⟩ := hr
    refine ⟨x.val,x.property,by rw [signals_code]; exact amp_pos n,?_⟩
    intro y _ hy
    simp [signals,coded,uncoded,e.injective.extend_apply,hy]
  · have hx : r.val/4 ∈ I := by
      change (0:ℝ) ≤ r.val/4 ∧ r.val/4 ≤ 1
      have hp := r.property
      exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
    refine ⟨r.val/4,hx,?_,?_⟩
    · simp [signals,coded,uncoded,hr,Function.extend_apply' _ _ _ hr]
    · intro y _ hy
      simp [signals,coded,uncoded,hr,hy,Function.extend_apply' _ _ _ hr]

private def encodePoint (e : (ℕ×I) ↪ I) (x : I) (n : ℕ) : I := e (n,x)

private theorem encode_point_injective (e : (ℕ×I) ↪ I) (x : I) :
    Injective (encodePoint e x) := fun _ _ h => congrArg Prod.fst (e.injective h)

private noncomputable def cutWeights (e : (ℕ×I) ↪ I) (x : I) (r : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if (encodePoint e x n).val ≤ r then amp n else 0

private theorem cut_weights_summable (e : (ℕ×I) ↪ I) (x : I) (r : ℝ) :
    Summable (cutWeights e x r) := by
  apply summable_amp.of_nonneg_of_le
  · intro n
    unfold cutWeights
    split
    · exact (amp_pos n).le
    · exact le_rfl
  · intro n
    unfold cutWeights
    split
    · rfl
    · exact (amp_pos n).le

private theorem coded_truncated (e : (ℕ×I) ↪ I) (x : I) (r : ℝ) :
    (fun t : I => if t.val ≤ r then coded e x.val t else 0) =
      Function.extend (encodePoint e x) (cutWeights e x r) 0 := by
  classical
  funext t
  by_cases ht : t ∈ Set.range (encodePoint e x)
  · obtain ⟨n,rfl⟩ := ht
    rw [(encode_point_injective e x).extend_apply]
    unfold cutWeights coded encodePoint
    rw [e.injective.extend_apply]
    simp
  · rw [Function.extend_apply' _ _ _ ht]
    by_cases he : t ∈ Set.range e
    · obtain ⟨⟨n,y⟩,rfl⟩ := he
      have hxy : x.val ≠ y.val := by
        intro h
        have hy : x=y := Subtype.ext h
        subst y
        exact ht ⟨n,rfl⟩
      simp [coded,e.injective.extend_apply,hxy]
    · simp [coded,Function.extend_apply' _ _ _ he]

private theorem uncoded_summable (e : (ℕ×I) ↪ I) (x : ℝ) :
    Summable (uncoded e x) := by
  apply summable_of_hasFiniteSupport
  apply Set.Subsingleton.finite
  intro t ht r hr
  have h₁ : x=t.val/4 := by
    by_contra h
    exact ht (by simp [uncoded,h])
  have h₂ : x=r.val/4 := by
    by_contra h
    exact hr (by simp [uncoded,h])
  exact Subtype.ext (by linarith)

private theorem signals_summable (e : (ℕ×I) ↪ I) (x : I) :
    Summable (fun t => signals e t x.val) := by
  have he := coded_truncated e x 1
  have hh (t : I) : t.val ≤ 1 := t.property.2
  simp only [hh, if_true] at he
  have hc : Summable (coded e x.val) := by
    change Summable (fun t => coded e x.val t)
    rw [he,summable_extend_zero (encode_point_injective e x)]
    exact cut_weights_summable e x 1
  exact hc.add (uncoded_summable e x.val)

private theorem signals_truncated_upper (e : (ℕ×I) ↪ I) (x : I) (hx : 1/2 < x.val) (r : ℝ) :
    (∑' t : I, if t.val ≤ r then signals e t x.val else 0) = ∑' n, cutWeights e x r n := by
  classical
  have hh (t : I) : x.val ≠ t.val/4 := by
    have hp := t.property.2
    intro h
    linarith
  simp only [signals, uncoded, hh, and_false, if_false, add_zero]
  rw [coded_truncated e x r, tsum_extend_zero (encode_point_injective e x)]

end DiscontinuousConstruction

namespace DiscontinuousConstruction

private noncomputable def truncation (f : I → ℝ → ℝ) (r x : ℝ) : ℝ := by
  classical
  exact ∑' t : I, if t.val ≤ r then f t x else 0

private theorem signals_dense (U : Set ℝ) (ho : IsOpen U) (hd : Dense U) (x : I) :
    I ⊆ closure {r : ℝ | ∃ t : I, t.val = r ∧ 0 < signals (encodeAll U ho hd) t x.val} := by
  let D := {r : ℝ | ∃ t : I, t.val = r ∧ 0 < signals (encodeAll U ho hd) t x.val}
  have hc : Ioo (0:ℝ) 1 ⊆ closure D := by
    intro r hr
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨a,ha,har⟩ := exists_rat_btwn (show r-δ<r by linarith)
    obtain ⟨b,hrb,hb⟩ := exists_rat_btwn (show r<r+δ by linarith)
    obtain ⟨j,hj⟩ := Encodable.surjective_decode_getD (ℚ×ℚ) (0,1) (a,b)
    have hpair : pair j = (a,b) := hj
    have hinit : initialOpen j = Ioo (a:ℝ) (b:ℝ) ∩ Ioo 0 1 := by simp [initialOpen,hpair]
    have hinitN : (initialOpen j).Nonempty := by rw [hinit]; exact ⟨r,⟨har,hrb⟩,hr⟩
    let e := encodeAll U ho hd
    let t := e (j,x)
    have ht : t.val ∈ (slots U ho hd j).K := (slots U ho hd j).encoded x
    have hbasic : t.val ∈ basicOpen j := ((slots U ho hd j).contained ((slots U ho hd j).carrier ht)).1.2
    have hab : t.val ∈ Ioo (a:ℝ) (b:ℝ) := by
      rw [basicOpen, if_pos hinitN, hinit] at hbasic
      exact hbasic.1
    refine ⟨t.val, ⟨t,rfl,?_⟩,?_⟩
    · change 0 < signals e (e (j,x)) x.val
      rw [signals_code]
      exact amp_pos j
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hab.1,hab.2]
  have hI : closure (Ioo (0:ℝ) 1) = I := closure_Ioo (by norm_num)
  change I ⊆ closure D
  rw [← hI]
  exact closure_minimal hc isClosed_closure

private theorem same_code_cut (U : Set ℝ) (ho : IsOpen U) (hd : Dense U)
    {r : ℝ} (hr : r ∉ U) (x y : I) (j : ℕ) :
    (encodePoint (encodeAll U ho hd) x j).val ≤ r ↔
      (encodePoint (encodeAll U ho hd) y j).val ≤ r := by
  let S := slots U ho hd j
  have hx := S.carrier (S.encoded x)
  have hy := S.carrier (S.encoded y)
  have hc : r ≤ S.lo ∨ S.hi ≤ r := by
    by_contra! h
    exact hr (S.contained ⟨h.1,h.2⟩).1.1
  change (S.encode x).val ≤ r ↔ (S.encode y).val ≤ r
  rcases hc with h | h
  · exact ⟨fun a => (not_lt_of_ge (a.trans h) hx.1).elim,
           fun a => (not_lt_of_ge (a.trans h) hy.1).elim⟩
  · exact ⟨fun _ => hy.2.le.trans h,fun _ => hx.2.le.trans h⟩

private theorem truncation_locally_constant (U : Set ℝ) (ho : IsOpen U) (hd : Dense U)
    {r x : ℝ} (hr : r ∉ U) (hx : x ∈ I) (hx' : 1/2 < x) :
    ContinuousWithinAt (truncation (signals (encodeAll U ho hd)) r) I x := by
  let e := encodeAll U ho hd
  let x₀ : I := ⟨1,by simp [I]⟩
  let c := ∑' j, cutWeights e x₀ r j
  let T := truncation (signals e) r
  have hconst (y : ℝ) (hy : y ∈ I) (hy' : 1/2 < y) : T y = c := by
    let y' : I := ⟨y,hy⟩
    change (∑' t : I, if t.val ≤ r then signals e t y'.val else 0) = c
    rw [signals_truncated_upper e y' hy']
    apply tsum_congr
    intro j
    unfold cutWeights
    rw [if_congr (same_code_cut U ho hd hr y' x₀ j) rfl rfl]
  have hn : ∀ᶠ y in 𝓝[I] x, y ∈ I := eventually_mem_nhdsWithin
  have hlocal : ∀ᶠ y in 𝓝 x, 1/2 < y := Ioi_mem_nhds hx'
  have hn' : ∀ᶠ y in 𝓝[I] x, 1/2 < y := hlocal.filter_mono nhdsWithin_le_nhds
  change Tendsto T (𝓝[I] x) (𝓝 (T x))
  rw [hconst x hx hx']
  apply tendsto_const_nhds.congr'
  filter_upwards [hn,hn'] with y hy hy'
  exact (hconst y hy hy').symm

private theorem not_ae_discontinuous (U : Set ℝ) (ho : IsOpen U) (hd : Dense U)
    (hsmall : volume U < (1/2:ℝ≥0∞)) :
    ¬ ∀ᵐ r ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict I),
        ¬ ContinuousWithinAt (truncation (signals (encodeAll U ho hd)) r) I x := by
  intro h
  have hvolI : volume I = 1 := by simp [I,Real.volume_Icc]
  let C := I \ U
  have hC : volume C ≠ 0 := by
    intro hz
    have hsum := measure_inter_add_sdiff (μ := volume) I ho.measurableSet
    change volume (I ∩ U) + volume C = volume I at hsum
    rw [hz,add_zero,hvolI] at hsum
    have hm : volume (I ∩ U) ≤ volume U := measure_mono inter_subset_right
    rw [hsum] at hm
    have hh := hm.trans_lt hsmall
    norm_num at hh
  have hR : ∀ᵐ r ∂(volume.restrict C), ∀ᵐ x ∂(volume.restrict I),
      ¬ ContinuousWithinAt (truncation (signals (encodeAll U ho hd)) r) I x :=
    h.filter_mono (ae_mono (Measure.restrict_mono (show C ⊆ I from Set.sdiff_subset) le_rfl))
  obtain ⟨r,hr,hD⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC hR
  let J := Ioo (1/2 : ℝ) 1
  have hJ : volume J ≠ 0 := by norm_num [J,Real.volume_Ioo]
  have hJI : J ⊆ I := by intro x hx; exact ⟨by linarith [hx.1],hx.2.le⟩
  have hX : ∀ᵐ x ∂(volume.restrict J),
      ¬ ContinuousWithinAt (truncation (signals (encodeAll U ho hd)) r) I x :=
    hD.filter_mono (ae_mono (Measure.restrict_mono hJI le_rfl))
  obtain ⟨x,hx,hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hJ hX
  exact hn (truncation_locally_constant U ho hd hr.2 (hJI hx) hx.1)

/-- Positive-measure sets of both endpoints and continuity points refute the
claimed almost-everywhere discontinuity. -/
theorem counterexample :
    ∃ f : I → ℝ → ℝ,
      (∀ r, ∃ x ∈ I, 0 < f r x ∧ ∀ y ∈ I, y ≠ x → f r y = 0) ∧
      (∀ x ∈ I, Summable (fun r => f r x)) ∧
      (∀ x ∈ I, I ⊆ closure {r : ℝ | ∃ t : I, t.val = r ∧ 0 < f t x}) ∧
      ¬ ∀ᵐ r ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict I),
        ¬ ContinuousWithinAt (truncation f r) I x := by
  obtain ⟨U,ho,hd,hsmall⟩ := small_dense_open
  let e := encodeAll U ho hd
  exact ⟨signals e, signals_single_point e, fun x hx => signals_summable e ⟨x,hx⟩,
    fun x hx => signals_dense U ho hd ⟨x,hx⟩, not_ae_discontinuous U ho hd hsmall⟩

end DiscontinuousConstruction


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323713.main) := by
  intro h
  obtain ⟨f,hpoint,hsum,hdense,hfail⟩ := DiscontinuousConstruction.counterexample
  exact hfail (h f hpoint hsum hdense)
