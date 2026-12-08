import OMAStatements.S_mo_327888

noncomputable section
open Set Function Filter Topology
namespace Counter
variable (I : Type*)
abbrev V := lp (fun _ : I => ℂ) ⊤
def S : Submodule ℂ (V I) where
  carrier := {x | (support (x : I → ℂ)).Countable}
  zero_mem' := by change (support (0 : I → ℂ)).Countable; simp
  add_mem' := by intro x y hx hy; exact (Set.Countable.union hx hy).mono (support_add ..)
  smul_mem' := by intro a x hx; exact Set.Countable.mono (support_const_smul_subset ..) hx
def X := ↥(S I)
instance : NormedAddCommGroup (X I) := inferInstanceAs (NormedAddCommGroup ↥(S I))
instance : NormedSpace ℂ (X I) := inferInstanceAs (NormedSpace ℂ ↥(S I))
variable {I}
abbrev v (x : X I) (i : I) := (show ↥(S I) from x).val i
lemma vbound (x : X I) (i : I) : ‖v x i‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
lemma vcnt (x : X I) : (support (v x)).Countable := (show ↥(S I) from x).property
lemma vxext {x y : X I} (h : ∀ i, v x i = v y i) : x = y := Subtype.ext (lp.ext (funext h))
lemma closedS : IsClosed (S I : Set (V I)) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  apply (countable_iUnion fun n => (hx n : (support (x n : I → ℂ)).Countable)).mono
  intro i hi
  by_contra! hn
  have hz : ∀ n, x n i = 0 := by simpa [support] using hn
  have ht := ((lp.evalCLM ℂ (fun _ : I => ℂ) ⊤ i).continuous.tendsto y).comp hy
  change Tendsto (fun n => x n i) atTop (𝓝 (y i)) at ht
  simp only [hz] at ht
  exact hi (tendsto_nhds_unique ht tendsto_const_nhds)
instance : CompleteSpace (X I) := (closedS (I := I)).completeSpace_coe
abbrev B (I : Type*) := X I →L[ℂ] X I
abbrev P (I : Type*) := PointwiseConvergenceCLM (RingHom.id ℂ) (X I) (X I)

def ind (s : Set I) (hs : s.Countable) : X I := by
  classical
  let g : I → ℂ := fun i => if i ∈ s then 1 else 0
  refine ⟨⟨g, memℓp_infty ⟨1, ?_⟩⟩, hs.mono ?_⟩
  · rintro _ ⟨i,rfl⟩; by_cases h : i ∈ s <;> simp [g,h]
  · intro i hi; by_contra h; exact hi (by simp [g,h])
@[simp] lemma vind (s : Set I) (hs : s.Countable) (i) [Decidable (i ∈ s)] : v (ind s hs) i = if i ∈ s then 1 else 0 := by classical simp [ind,v]
abbrev e (i : I) := ind {i} (countable_singleton i)
lemma enorm (i : I) : ‖e i‖ ≤ 1 := by
  classical
  apply lp.norm_le_of_forall_le (by norm_num : (0:ℝ) ≤ 1)
  intro j; change ‖v (e i) j‖ ≤ 1; by_cases h : j = i <;> simp [e,h]

def diag (A : B I) (i : I) := v (A (e i)) i
lemma dBound (A : B I) (i : I) : ‖diag A i‖ ≤ ‖A‖ :=
  (vbound _ _).trans ((A.le_opNorm_of_le (enorm i)).trans_eq (mul_one _))
variable (U : Ultrafilter I)
lemma dl (A : B I) : Tendsto (diag A) U (𝓝 (limUnder U (diag A))) := by
  apply tendsto_nhds_limUnder
  obtain ⟨a,ha,hh⟩ := (isCompact_closedBall (0 : ℂ) ‖A‖).ultrafilter_le_nhds' (U.map (diag A)) (by
    change ∀ᶠ i in (U : Filter I), diag A i ∈ Metric.closedBall 0 ‖A‖
    exact Filter.Eventually.of_forall fun i => by simpa using dBound A i)
  exact ⟨a,hh⟩
def funal : B I →ₗ[ℂ] ℂ where
  toFun A := limUnder U (diag A)
  map_add' A B := tendsto_nhds_unique (dl U (A+B)) ((dl U A).add (dl U B))
  map_smul' c A := tendsto_nhds_unique (dl U (c • A)) ((dl U A).const_smul c)

def proj (s : Set I) : B I := by
  classical
  let p (x : X I) : X I := ⟨⟨s.indicator (v x), memℓp_infty ⟨‖x‖, by rintro _ ⟨i,rfl⟩; by_cases h : i ∈ s <;> simp [h,vbound]⟩⟩, (vcnt x).mono (by intro i hi; by_contra h; exact hi (by by_cases g : i ∈ s <;> simp_all))⟩
  let l : X I →ₗ[ℂ] X I := { toFun := p, map_add' := by intro x y; apply vxext; intro i; change s.indicator (v (x+y)) i = s.indicator (v x) i + s.indicator (v y) i; by_cases h : i ∈ s <;> simp [h] <;> rfl, map_smul' := by intro c x; apply vxext; intro i; change s.indicator (v (c • x)) i = c * s.indicator (v x) i; by_cases h : i ∈ s <;> simp [h] <;> rfl }
  exact l.mkContinuous 1 (by intro x; rw [one_mul]; apply lp.norm_le_of_forall_le (norm_nonneg x); intro i; change ‖s.indicator (v x) i‖ ≤ ‖x‖; by_cases h : i ∈ s <;> simp [h,vbound])

lemma away (hU : (U : Filter I) ≤ cocountable) {s : Set I} (hs : s.Countable) : ∀ᶠ i in (U : Filter I), i ∉ s := by
  apply hU; change sᶜ ∈ cocountable; rw [mem_cocountable,compl_compl]; exact hs
lemma notNuc (hU : (U : Filter I) ≤ cocountable) : ¬ OMA.S_mo_327888.IsNuclear (funal U) := by
  classical
  rintro ⟨c,x,f,_,_,_,hh⟩
  let s := ⋃ n, support (v (x n))
  have hs : s.Countable := countable_iUnion fun n => vcnt (x n)
  let A := proj sᶜ
  have hz (n) : A (x n) = 0 := by
    apply vxext; intro i; change sᶜ.indicator (v (x n)) i = 0
    apply indicator_apply_eq_zero.mpr
    intro hi; by_contra H; exact hi (mem_iUnion_of_mem n H)
  have hu := hh A
  simp only [hz, map_zero, mul_zero] at hu
  have ho : Tendsto (diag A) (U : Filter I) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [away U hU hs] with i hi
    change 1 = sᶜ.indicator (v (e i)) i
    simp [hi,e]
  exact zero_ne_one ((hasSum_zero.unique hu).trans (tendsto_nhds_unique (dl U A) ho))

lemma carrier_aux (f : X I →L[ℂ] ℂ) (C : ℝ) (hC : 0 ≤ C) : ∃ s : Set I, s.Countable ∧
    ∀ y : X I, (∀ i ∈ s, v y i = 0) → ‖y‖ ≤ C → f y ≠ 1 := by
  classical
  by_contra! H
  have hh : ∀ n : ℕ, ∃ x : X I, ‖x‖ ≤ C ∧ f x = n := by
    intro n
    induction n with
    | zero => exact ⟨0, by simpa, by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,he⟩ := ih
      obtain ⟨y,hy,hyC,hy1⟩ := H (support (v x)) (vcnt x)
      refine ⟨x+y, lp.norm_le_of_forall_le hC (fun i => ?_), by simp [he,hy1]⟩
      change ‖v x i + v y i‖ ≤ C
      by_cases h : v x i = 0
      · simpa [h] using (vbound y i).trans hyC
      · simpa [hy i h] using (vbound x i).trans hx
  obtain ⟨n,hn⟩ := exists_nat_gt (‖f‖ * C)
  obtain ⟨x,hx,he⟩ := hh n
  have h := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  simp [he, not_le.mpr hn] at h

lemma carrier' (f : X I →L[ℂ] ℂ) : ∃ s : Set I, s.Countable ∧ ∀ y : X I, (∀ i ∈ s, v y i = 0) → f y = 0 := by
  classical
  choose s hs hh using fun n : ℕ => carrier_aux f n (Nat.cast_nonneg n)
  refine ⟨⋃ n, s n, countable_iUnion hs, ?_⟩
  intro y hy
  by_contra h
  let z := (f y)⁻¹ • y
  obtain ⟨n,hn⟩ := exists_nat_ge ‖z‖
  apply hh n z (fun i hi => ?_) hn (by simp [z,h])
  change (f y)⁻¹ * v y i = 0
  rw [hy i (mem_iUnion_of_mem n hi), mul_zero]

lemma row (A : B I) (j : I) : ∃ s : Set I, s.Countable ∧ ∀ x y : X I, EqOn (v x) (v y) s → v (A x) j = v (A y) j := by
  let f : X I →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : I => ℂ) ⊤ j).comp ((S I).subtypeL.comp A)
  obtain ⟨s,hs,hh⟩ := carrier' f
  refine ⟨s,hs,fun x y he => ?_⟩
  have hz := hh (x-y) (fun i hi => sub_eq_zero.mpr (he hi))
  rw [map_sub,sub_eq_zero] at hz
  exact hz

structure Box (I : Type*) where
  dom : Set I
  cnt : dom.Countable
  onS : Set I
  sub : onS ⊆ dom

def pt (b : Box I) := ind b.onS (b.cnt.mono b.sub)
def Fits (x : X I) (b : Box I) := EqOn (v x) (v (pt b)) b.dom
def Ext (a b : Box I) := a.dom ⊆ b.dom ∧ Fits (pt b) a
lemma ext_trans {a b c : Box I} (h : Ext a b) (g : Ext b c) : Ext a c := ⟨h.1.trans g.1, (g.2.mono h.1).trans h.2⟩
lemma agree {a b : Box I} (h : Ext a b) {i : I} (hi : i ∈ a.dom) : i ∈ a.onS ↔ i ∈ b.onS := by
  classical
  have he := h.2 hi
  by_cases g : i ∈ a.onS <;> by_cases k : i ∈ b.onS <;> simp_all [pt]

lemma stepBox (T : Set (B I)) (d : ℝ) (bad : ∀ x : X I, ∃ A ∈ T, ‖A x‖ < d ∧
    ∀ s : Set I, s.Countable → ∃ i ∉ s, 2*d < ‖diag A i‖) (b : Box I) :
    ∃ c : Box I, Ext b c ∧ ∃ A ∈ T, ∃ i ∈ c.dom, ∀ x : X I, Fits x c →
    2*d < ‖v (A x) i‖ ∧ ∀ j ∈ b.dom, ‖v (A x) j‖ < d := by
  classical
  obtain ⟨A,hA,hsm,hbig⟩ := bad (pt b)
  choose s hsc hs using row A
  let R := ⋃ j ∈ b.dom, s j
  have hR : R.Countable := b.cnt.biUnion (fun j _ => hsc j)
  obtain ⟨i,hi,hg⟩ := hbig (b.dom ∪ R ∪ support (v (A (pt b)))) ((b.cnt.union hR).union (vcnt _))
  simp only [mem_union, not_or, Function.mem_support, not_not] at hi
  let c : Box I := ⟨insert i (b.dom ∪ R ∪ s i), ((b.cnt.union hR).union (hsc i)).insert i, insert i b.onS, insert_subset_insert (b.sub.trans (by intro j hj; exact Or.inl (Or.inl hj)))⟩
  have he : pt c = pt b + e i := by
    apply vxext; intro j
    change v (ind (insert i b.onS) _) j = v (pt b) j + v (e i) j
    by_cases h : j = i
    · subst j; simp [pt,e,show i ∉ b.onS from fun hh => hi.1.1 (b.sub hh)]
    · simp [h,pt,e]
  have eqold : Fits (pt c) b := by
    intro j hj
    rw [he]; change v (pt b) j + v (e i) j = _
    simp [e,show j ≠ i from fun hh => hi.1.1 (hh ▸ hj)]
  refine ⟨c,⟨fun j hj => Or.inr (Or.inl (Or.inl hj)),eqold⟩, A,hA,i,mem_insert ..,?_⟩
  intro x hx
  constructor
  · rw [hs i x (pt c) (hx.mono (fun j hj => Or.inr (Or.inr hj))), he, map_add]
    change 2*d < ‖v (A (pt b)) i + diag A i‖
    simpa [hi.2] using hg
  · intro j hj
    have hsub : s j ⊆ R := subset_iUnion_of_subset j (subset_iUnion_of_subset hj Subset.rfl)
    rw [hs j x (pt b) ?_]
    · exact (vbound _ _).trans_lt hsm
    · intro k hk
      rw [hx (show k ∈ c.dom from Or.inr (Or.inl (Or.inr (hsub hk)))), he]
      change v (pt b) k + v (e i) k = _
      simp [e,show k ≠ i from fun hh => hi.1.2 (hh ▸ hsub hk)]

lemma fusion (T : Set (B I)) (d : ℝ) (hd : 0 < d)
    (ht : ∀ x : X I, TotallyBounded ((fun A : B I => A x) '' T))
    (step : ∀ b : Box I, ∃ c : Box I, Ext b c ∧ ∃ A ∈ T, ∃ i ∈ c.dom, ∀ x : X I, Fits x c →
    2*d < ‖v (A x) i‖ ∧ ∀ j ∈ b.dom, ‖v (A x) j‖ < d) : False := by
  classical
  choose next he A hA i hi hh using step
  let b : ℕ → Box I := Nat.rec ⟨∅,countable_empty,∅,Subset.rfl⟩ fun _ q => next q
  have hm {m n : ℕ} (h : m ≤ n) : Ext (b m) (b n) := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨Subset.rfl,fun _ _ => rfl⟩
    | succ n hn ih => exact ext_trans ih (he (b n))
  let s := ⋃ n, (b n).onS
  let x := ind s (countable_iUnion fun n => (b n).cnt.mono (b n).sub)
  have hx (n) : Fits x (b n) := by
    intro j hj
    have eq : j ∈ s ↔ j ∈ (b n).onS := by
      constructor
      · rintro hj'; obtain ⟨m,hj'⟩ := mem_iUnion.mp hj'
        rcases le_total m n with h|h
        · exact (agree (hm h) ((b m).sub hj')).mp hj'
        · exact (agree (hm h) hj).mpr hj'
      · intro h; exact mem_iUnion_of_mem n h
    simp [x,pt,eq]
  let z (n : ℕ) := A (b n) x
  have hsep {m n : ℕ} (h : m < n) : d < dist (z m) (z n) := by
    let j := i (b m)
    have H := (hh (b m) x (hx (m+1))).1
    have G := (hh (b n) x (hx (n+1))).2 j ((hm h).1 (hi (b m)))
    have hb := vbound (z m - z n) j
    change ‖v (z m) j - v (z n) j‖ ≤ ‖z m - z n‖ at hb
    rw [dist_eq_norm]
    change 2*d < ‖v (z m) j‖ at H
    change ‖v (z n) j‖ < d at G
    linarith [norm_sub_norm_le (v (z m) j) (v (z n) j)]
  have hmem (n : ℕ) : z n ∈ closure ((fun A : B I => A x) '' T) := subset_closure ⟨_,hA (b n),rfl⟩
  have hc : IsCompact (closure ((fun A : B I => A x) '' T)) := isCompact_iff_totallyBounded_isComplete.mpr ⟨(ht x).closure,isClosed_closure.isComplete⟩
  obtain ⟨_,_,φ,hφ,hcon⟩ := hc.tendsto_subseq hmem
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hcon.cauchySeq d hd
  exact (hsep (hφ (Nat.lt_succ_self N))).not_ge (hN N le_rfl (N+1) (by omega)).le

lemma good (hU : (U : Filter I) ≤ cocountable) (T : Set (P I))
    (ht : ∀ x : X I, TotallyBounded ((fun A : P I => (show B I from A) x) '' T)) :
    ContinuousOn (fun A : P I => funal U (show B I from A)) T := by
  classical
  intro a ha
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  let T' : Set (B I) := (fun A : P I => (show B I from A) - (show B I from a)) '' T
  have ht' (x : X I) : TotallyBounded ((fun A : B I => A x) '' T') := by
    have he := (ht x).image (uniformContinuous_id.sub (uniformContinuous_const (b := (show B I from a) x)))
    dsimp only [T']; rw [image_image]; rw [image_image] at he
    convert he using 2 <;> rfl
  apply fusion T' (ε/3) (by positivity) ht'
  apply stepBox
  intro x
  have he := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (X I) x).continuous.continuousWithinAt (s := T) (x := a)
  have hev := Metric.tendsto_nhds.mp he (ε/3) (by positivity)
  have hmem : ∀ᶠ A in 𝓝[T] a, A ∈ T := self_mem_nhdsWithin
  obtain ⟨A,hbad,hAT,hx⟩ := ((not_eventually.mp hn).and_eventually (hmem.and hev)).exists
  let D := (show B I from A) - (show B I from a)
  refine ⟨D,⟨A,hAT,rfl⟩,?_,?_⟩
  · rw [dist_eq_norm] at hx; exact hx
  · intro s hs
    have hD : funal U D = funal U (show B I from A) - funal U (show B I from a) := (funal U).map_sub (show B I from A) (show B I from a)
    have hlt : 2*(ε/3) < ‖funal U D‖ := by rw [hD]; rw [dist_eq_norm] at hbad; linarith
    exact ((away U hU hs).and ((dl U D).norm.eventually (lt_mem_nhds hlt))).exists

lemma getU (I : Type*) [Uncountable I] : ∃ U : Ultrafilter I, (U : Filter I) ≤ cocountable := by
  have : NeBot (cocountable : Filter I) := by
    refine ⟨fun he => ?_⟩
    have hn : (∅ : Set I) ∈ cocountable := by rw [he]; trivial
    have hc := mem_cocountable.mp hn
    rw [compl_empty, countable_univ_iff] at hc
    exact not_countable hc
  exact ⟨Ultrafilter.of cocountable, Ultrafilter.of_le _⟩
end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327888.main) := by
  intro h
  have key (I : Type _) [Uncountable I] : False := by
    obtain ⟨U,hU⟩ := Counter.getU I
    exact Counter.notNuc U hU ((h (Counter.X I) (Counter.funal U)).mpr (Counter.good U hU))
  exact key (ULift ℝ)
