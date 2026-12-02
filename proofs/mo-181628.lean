import OMAStatements.S_mo_181628

namespace OMA.GraphDrift

open OMA.S_mo_181628 Finset SimpleGraph Filter MeasureTheory ProbabilityTheory Real

variable {n : ℕ}

private noncomputable def inside (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact t.sym2.filter (fun e => e ∈ G.edgeSet)

private theorem insideMono (G : SimpleGraph (Fin n)) {s t : Finset (Fin n)} (h : s ⊆ t) :
    inside G s ⊆ inside G t := by
  classical
  exact filter_subset_filter _ (sym2_mono h)

private theorem extend {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {u v}
    (hu : u ∈ s) (h : G.Adj u v) (hs : s.card ≤ (inside G s).card+1) :
    (insert v s).card ≤ (inside G (insert v s)).card + 1 := by
  classical
  by_cases hv : v ∈ s
  · simpa [insert_eq_of_mem hv] using hs
  have old := insideMono G (subset_insert v s)
  have fresh : s(u,v) ∉ inside G s := by simp [inside,hv]
  have present : s(u,v) ∈ inside G (insert v s) := by simp [inside,hu,h]
  have sub : insert s(u,v) (inside G s) ⊆ inside G (insert v s) := insert_subset present old
  have hc := card_le_card sub
  rw [card_insert_of_notMem fresh] at hc
  rw [card_insert_of_notMem hv]
  omega

private theorem growWalk {G : SimpleGraph (Fin n)} {u v} (w : G.Walk u v)
    (s : Finset (Fin n)) (hu : u ∈ s) (hs : s.card ≤ (inside G s).card+1) :
    (s ∪ w.support.toFinset).card ≤ (inside G (s ∪ w.support.toFinset)).card+1 := by
  classical
  induction w generalizing s with
  | nil => simpa [Finset.union_singleton,insert_eq_of_mem hu] using hs
  | @cons u b v h p ih =>
    have step := ih (insert b s) (mem_insert_self ..) (extend hu h hs)
    have eq : s ∪ (SimpleGraph.Walk.cons h p).support.toFinset = insert b s ∪ p.support.toFinset := by
      ext x
      have hb := p.start_mem_support
      simp [SimpleGraph.Walk.support]
      aesop
    rwa [eq]

private theorem witness {G : SimpleGraph (Fin n)} {r : ℕ} (h : G ∈ bad r) :
    ∃ t : Finset (Fin n), t.card ≤ 6*r+2 ∧ t.card+4 ≤ (inside G t).card := by
  classical
  obtain ⟨u,v,reach,dist,large⟩ := h
  obtain ⟨F,hF,hcard⟩ := exists_subset_card_eq large
  have ne : v ≠ u := by
    rintro rfl
    simp [closer] at large
  have build (f : Finset (Fin n)) (hf : f ⊆ closer G u v) :
      ∃ s : Finset (Fin n), v ∈ s ∧ u ∉ s ∧ f ⊆ s ∧
        s.card ≤ 1+f.card*r ∧ s.card ≤ (inside G s).card+1 := by
    induction f using Finset.induction_on with
    | empty => exact ⟨{v},by simp,by simpa using ne.symm,by simp,by simp,by simp⟩
    | @insert b f hb ih =>
      obtain ⟨s,hv,hu,hs,hsize,he⟩ := ih (subset_insert b f |>.trans hf)
      have hb' := hf (mem_insert_self b f)
      obtain ⟨adj,dlt⟩ : G.Adj u b ∧ G.dist v b < G.dist v u := (mem_filter.mp hb').2
      obtain ⟨p,hp⟩ := (reach.trans adj.reachable).exists_walk_length_eq_dist
      have no : u ∉ p.support := by
        intro mem
        have := G.dist_le (p.takeUntil u mem)
        have := p.length_takeUntil_le_length mem
        omega
      refine ⟨s ∪ p.support.toFinset,mem_union_left _ hv,by simp [hu,no],
        insert_subset (mem_union_right _ (List.mem_toFinset.mpr p.end_mem_support))
          (hs.trans subset_union_left),?_,growWalk p s hv he⟩
      have h1 := card_union_le s p.support.toFinset
      have h2 := List.toFinset_card_le p.support
      rw [SimpleGraph.Walk.length_support] at h2
      rw [card_insert_of_notMem hb,Nat.succ_mul]
      omega
  obtain ⟨s,_,hu,sub,hsize,he⟩ := build F hF
  let star := F.image (fun w => s(u,w))
  have dis : Disjoint (inside G s) star := by
    rw [Finset.disjoint_left]
    intro e he hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    simp [inside,hu] at he
  have all : inside G s ∪ star ⊆ inside G (insert u s) := by
    apply union_subset (insideMono G (subset_insert _ _))
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    have a := (mem_filter.mp (hF hw)).2.1
    simp [inside,sub hw,a]
  have bij : Function.Injective (fun w : Fin n => s(u,w)) := by
    intro a b h
    rcases (Sym2.mk_eq_mk_iff (p := (u,a)) (q := (u,b))).mp h with h|h <;> simp_all [Prod.swap_prod_mk]
  have hc : star.card = 6 := (card_image_of_injective _ bij).trans hcard
  have hh := card_le_card all
  rw [card_union_of_disjoint dis,hc] at hh
  refine ⟨insert u s,?_,?_⟩ <;> rw [card_insert_of_notMem hu] <;> rw [hcard] at hsize <;> omega

open scoped ProbabilityTheory
open unitInterval MeasureTheory.Measure

private theorem prescribed (p : Set.Icc (0:ℝ) 1) (F : Finset (Sym2 (Fin n))) :
    (binomialRandom (Fin n) p).real {G | (F : Set _) ⊆ G.edgeSet} ≤ (p:ℝ)^F.card := by
  classical
  let event : Set (SimpleGraph (Fin n)) := {G | (F : Set _) ⊆ G.edgeSet}
  have hm : MeasurableSet event := by
    change MeasurableSet (edgeSet ⁻¹' {S : Set (Sym2 (Fin n)) | (F : Set _) ⊆ S})
    exact measurable_edgeSet (Set.toFinite _).measurableSet
  have sub : fromEdgeSet ⁻¹' event ⊆ {S | (F : Set _) ⊆ S} := by
    intro S h
    change (F : Set _) ⊆ (fromEdgeSet S).edgeSet at h
    rw [edgeSet_fromEdgeSet] at h
    exact h.trans Set.sdiff_subset
  have upper : binomialRandom (Fin n) p event ≤ (unitInterval.toNNReal p : ENNReal)^F.card := by
    rw [binomialRandom_eq_map,Measure.map_apply measurable_fromEdgeSet hm]
    refine (measure_mono sub).trans ?_
    rw [setBernoulli_apply']
    have eq : (fun f : Sym2 (Fin n) → Prop => {i | f i}) ⁻¹' {S | (F : Set _) ⊆ S} =
        cylinder (α := fun _ : Sym2 (Fin n) => Prop) F {fun _ : F => True} := by
      ext x
      simp [cylinder,Set.subset_def,funext_iff]
    rw [eq,infinitePi_cylinder _ (MeasurableSet.singleton _),Measure.pi_singleton]
    calc
      _ ≤ ∏ _i : F, (unitInterval.toNNReal p : ENNReal) := by
        apply Finset.prod_le_prod'
        intro i _
        by_cases h : (i:Sym2 (Fin n)).IsDiag <;> simp [h,Set.indicator]
      _ = _ := by simp
  simpa [measureReal_def,event] using ENNReal.toReal_mono (by simp) upper

private def dense (s : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | s.card+4 ≤ (inside G s).card}

private theorem densePr (p : Set.Icc (0:ℝ) 1) (s : Finset (Fin n)) :
    (binomialRandom (Fin n) p).real (dense s) ≤
      (s.sym2.card.choose (s.card+4):ℝ)*(p:ℝ)^(s.card+4) := by
  classical
  let μ := binomialRandom (Fin n) p
  have : IsProbabilityMeasure μ := (inferInstance : IsProbabilityMeasure (binomialRandom (Fin n) p))
  let k := s.card+4
  let E := s.sym2.powersetCard k
  let ev := fun F : Finset (Sym2 (Fin n)) => {G : SimpleGraph (Fin n) | (F : Set _) ⊆ G.edgeSet}
  have sub : dense s ⊆ ⋃ F ∈ E, ev F := by
    intro G h
    obtain ⟨t,ht,ct⟩ := exists_subset_card_eq h
    have a : t ⊆ s.sym2 := ht.trans (Finset.filter_subset ..)
    exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨mem_powersetCard.mpr ⟨a,ct⟩,
      fun e he => (mem_filter.mp (ht he)).2⟩⟩
  calc
    _ ≤ _ := measureReal_mono (μ := μ) sub (measure_ne_top _ _)
    _ ≤ ∑ F ∈ E, μ.real (ev F) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ _F ∈ E, (p:ℝ)^k := by
      apply sum_le_sum
      intro F h
      simpa [(mem_powersetCard.mp h).2] using prescribed p F
    _ = _ := by simp [E,k]

private theorem unionBound (p : Set.Icc (0:ℝ) 1) (r : ℕ) :
    (binomialRandom (Fin n) p).real (bad r) ≤
      ∑ s ∈ range (6*r+3), (n.choose s:ℝ) * (((s+1).choose 2).choose (s+4):ℝ) *
        (p:ℝ)^(s+4) := by
  classical
  let μ := binomialRandom (Fin n) p
  have : IsProbabilityMeasure μ := (inferInstance : IsProbabilityMeasure (binomialRandom (Fin n) p))
  let family := fun k => (univ : Finset (Fin n)).powersetCard k
  let ev := fun k => ⋃ s ∈ family k, dense s
  have sub : bad r ⊆ ⋃ k ∈ range (6*r+3), ev k := by
    intro G h
    obtain ⟨s,hs,he⟩ := witness h
    exact Set.mem_iUnion.mpr ⟨s.card,Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega),
      Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,he⟩⟩⟩⟩
  calc
    _ ≤ _ := measureReal_mono (μ := μ) sub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ range (6*r+3), μ.real (ev k) := measureReal_biUnion_finset_le ..
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ s ∈ family k, μ.real (dense s) := measureReal_biUnion_finset_le ..
        _ ≤ ∑ _s ∈ family k, (((k+1).choose 2).choose (k+4):ℝ)*(p:ℝ)^(k+4) := by
          apply sum_le_sum
          intro s hs
          simpa [card_sym2,(mem_powersetCard.mp hs).2] using densePr p s
        _ = _ := by simp [family,mul_assoc]

private theorem sumTerm (n s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (n.choose s:ℝ)*(((s+1).choose 2).choose (s+4):ℝ)*p^(s+4) ≤
      (exp 2*n*p)^s*(s:ℝ)^8*p^4 := by
  have pairs : (s+1).choose 2 ≤ s^2 := by
    rw [Nat.choose_two_right]
    cases s <;> simp_all [Nat.add_mul,pow_two]
    omega
  have fpos : 0 < (s.factorial:ℝ) := by positivity
  have fac : (s.factorial:ℝ) ≤ (s+4).factorial := by exact_mod_cast Nat.factorial_le (by omega : s ≤ s+4)
  have bound : ((((s+1).choose 2).choose (s+4)):ℝ) ≤ ((s:ℝ)^2)^(s+4)/s.factorial := by
    refine (Nat.choose_le_pow_div (s+4) ((s+1).choose 2)).trans ?_
    gcongr
    exact_mod_cast pairs
  have h := mul_le_mul_of_nonneg_right (mul_le_mul (Nat.choose_le_pow_div (α := ℝ) s n)
    bound (by positivity) (by positivity)) (pow_nonneg hp (s+4))
  calc
    _ ≤ _ := h
    _ = ((n:ℝ)*p)^s*((s:ℝ)^s/s.factorial)^2*(s:ℝ)^8*p^4 := by
      rw [pow_add,pow_add,pow_right_comm (s:ℝ) 2 s,mul_pow]
      ring
    _ ≤ ((n:ℝ)*p)^s*(exp (s:ℝ))^2*(s:ℝ)^8*p^4 := by
      gcongr
      exact Real.pow_div_factorial_le_exp (s:ℝ) (by positivity) s
    _ = _ := by
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [mul_comm (2:ℝ),Real.exp_nat_mul]
      simp only [mul_pow]
      ring

private theorem finiteBound (p : Set.Icc (0:ℝ) 1) {r : ℕ} (hbase : 1 ≤ exp 2*n*p) :
    (binomialRandom (Fin n) p).real (bad r) ≤
      (6*r+3:ℕ)^9*(p:ℝ)^4*(exp 2*n*p)^(6*r+3) := by
  let m := 6*r+3
  calc
    _ ≤ _ := unionBound p r
    _ ≤ ∑ _s ∈ range m, (exp 2*n*p)^m*(m:ℝ)^8*(p:ℝ)^4 := by
      apply sum_le_sum
      intro s hs
      have hsm := (mem_range.mp hs).le
      refine (sumTerm n s p.2.1).trans ?_
      gcongr
    _ = _ := by simp [m]; ring

private theorem scaleBound {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 1 < (n:ℝ))
    (hL : 1 ≤ log n) (hl : 1 ≤ log (log n)) (hsmall : 10*log (log n) ≤ log n)
    (hc : 20*(2+log a) ≤ log (log n)) (hprob : a*log n/(n:ℝ) ≤ 1) :
    (binomialRandom (Fin n) (chance a n)).real (bad (radius n)) ≤
      (6^9*a^4) * ((log (n:ℝ))^13 / (n:ℝ)^(1/2:ℝ)) := by
  let L := log (n:ℝ)
  let l := log L
  let m := 6*radius n+3
  have apos : 0 < a := by linarith
  have npos : 0 < (n:ℝ) := by linarith
  have Lpos : 0 < L := log_pos hn
  have lpos : 0 < l := by change 0 < log (log n); linarith
  have hp : ((chance a n : Set.Icc (0:ℝ) 1):ℝ) = a*L/n := by
    change max 0 (min 1 (a*L/n)) = _
    rw [min_eq_right hprob,max_eq_right (by positivity)]
  let B := exp 2*a*L
  have Bpos : 0 < B := by dsimp [B]; positivity
  have base : exp 2*(n:ℝ)*(chance a n) = B := by rw [hp]; dsimp [B]; field_simp
  have Bone : 1 ≤ B := by
    dsimp [B]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) ha.le) hL
  have hm : (m:ℝ) ≤ 3*L/l+3 := by
    have h := Nat.floor_le (by positivity : 0 ≤ L/(2*l))
    change (radius n : ℝ) ≤ L/(2*l) at h
    dsimp [m]
    push_cast
    rw [show L/(2*l) = (3*L/l)/6 by field_simp; ring] at h
    linarith
  have hcoarse : (m:ℝ) ≤ 6*L := by
    have aux : 3*L/l ≤ 3*L := div_le_self (by positivity) hl
    linarith
  have hlog : log B ≤ 21/20*l := by
    dsimp [B]
    rw [log_mul (by positivity) Lpos.ne',log_mul (exp_pos _).ne' apos.ne',log_exp]
    change 2+log a+l ≤ _
    linarith
  have power : B^m ≤ (n:ℝ)^(7/2 : ℝ) := by
    rw [← rpow_natCast B, rpow_def_of_pos Bpos, rpow_def_of_pos npos,exp_le_exp]
    calc
      log B*(m:ℝ) ≤ (21/20*l)*(3*L/l+3) :=
        mul_le_mul hlog hm (by positivity) (by positivity)
      _ = 63/20*L+63/20*l := by field_simp; ring
      _ ≤ log (n:ℝ)*(7/2) := by change _ ≤ L*_; change 10*l ≤ L at hsmall; linarith
  have prob := finiteBound (chance a n) (r := radius n) (base ▸ Bone)
  rw [base,hp] at prob
  change _ ≤ (m:ℝ)^9*(a*L/n)^4*B^m at prob
  calc
    _ ≤ _ := prob
    _ ≤ (6*L)^9*(a*L/n)^4*(n:ℝ)^(7/2:ℝ) := by gcongr
    _ = _ := by
      have split : (n:ℝ)^(7/2:ℝ) * (n:ℝ)^(1/2:ℝ) = (n:ℝ)^4 := by
        rw [← rpow_add npos]
        norm_num
      change _ = (6^9*a^4)*(L^13/_)
      field_simp
      exact split

end OMA.GraphDrift

open OMA.GraphDrift OMA.S_mo_181628 Filter SimpleGraph Real in
theorem OMA.solution : type_of% @OMA.S_mo_181628.main := by
  intro a ha
  have apos : 0 < a := by linarith
  have cn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp cn
  have ll := tendsto_log_atTop.comp lg
  have sm := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp lg
  have pn := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp cn
  have vanish := (isLittleO_log_rpow_rpow_atTop 13 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp cn
  have bound : ∀ᶠ n : ℕ in atTop, (binomialRandom (Fin n) (chance a n)).real (bad (radius n)) ≤
      (6^9*a^4)*((log (n:ℝ))^13/(n:ℝ)^(1/2:ℝ)) := by
    filter_upwards [cn.eventually_gt_atTop 1,lg.eventually_ge_atTop 1,
      ll.eventually_ge_atTop 1,ll.eventually_ge_atTop (20*(2+log a)),
      (tendsto_order.mp sm).2 (1/10) (by norm_num),
      (tendsto_order.mp pn).2 (1/a) (by positivity)] with n hn hL hl hc hs hp
    change log (log (n:ℝ))/log (n:ℝ) < 1/10 at hs
    change log (n:ℝ)/(n:ℝ) < 1/a at hp
    apply scaleBound ha hn hL hl _ hc
    · apply (div_le_one (by linarith : 0 < (n:ℝ))).mpr
      have h := (div_lt_div_iff₀ (by linarith : 0 < (n:ℝ)) apos).mp hp
      linarith
    · linarith [(div_lt_iff₀ (log_pos hn)).mp hs]
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => MeasureTheory.measureReal_nonneg) bound
  simpa using vanish.const_mul (6^9*a^4)

