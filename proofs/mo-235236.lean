import OMAStatements.S_mo_235236

open Set Filter Topology
open scoped BigOperators

namespace OMA235236

abbrev Point (ι : Type) := ι → OnePoint ℕ
abbrev q4 (ι : Type) := Finset ι × (ι → ℕ)

def qd {ι : Type} (p : q4 ι) : Set (Point ι) :=
  (p.1 : Set ι).pi fun i => {↑(p.2 i)}

def qg {ι : Type} (p q : q4 ι) : Prop :=
  p.1 ⊆ q.1 ∧ ∀ i ∈ p.1, q.2 i = p.2 i

lemma qi {ι : Type} (p : q4 ι) : qg p p :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

lemma qk {ι : Type} {p q r : q4 ι}
    (hpq : qg p q) (hqr : qg q r) : qg p r :=
  ⟨fun _ hi => hqr.1 (hpq.1 hi), fun i hi => (hqr.2 i (hpq.1 hi)).trans (hpq.2 i hi)⟩

lemma q5 (n : ℕ) : IsOpen ({↑n} : Set (OnePoint ℕ)) := by
  rw [← Set.image_singleton]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _)

lemma ql {ι : Type} (p : q4 ι) : IsOpen (qd p) :=
  isOpen_set_pi p.1.finite_toSet fun i _ => q5 (p.2 i)

lemma qm {ι : Type} (p : q4 ι) {U : Set (Point ι)} (hU : IsOpen U) :
    ∃ q, qg p q ∧ (qd q ⊆ U ∨ Disjoint (qd q) U) := by
  classical
  by_cases hd : Disjoint (qd p) U
  · exact ⟨p, qi p, Or.inr hd⟩
  have hdense : DenseRange (fun f : ι → ℕ => fun i => (↑(f i) : OnePoint ℕ)) :=
    show DenseRange (Pi.map (fun _ : ι => (OnePoint.some : ℕ → OnePoint ℕ))) from
      DenseRange.piMap (fun _ => OnePoint.denseRange_coe)
  obtain ⟨f, hf⟩ := hdense.exists_mem_open ((ql p).inter hU)
    (Set.not_disjoint_iff_nonempty_inter.mp hd)
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU _ hf.2
  refine ⟨(p.1 ∪ I, f), ⟨Finset.subset_union_left, ?_⟩, Or.inl ?_⟩
  · intro i hi
    exact OnePoint.coe_injective (hf.1 i hi)
  · intro x hx
    apply hsub
    intro i hi
    have heq : x i = (↑(f i) : OnePoint ℕ) := hx i (Finset.mem_union_right _ hi)
    rw [heq]
    exact (hu i hi).2

lemma qo {α : Type} [TopologicalSpace α] {s : Set α}
    (hs : @MeasurableSet α (borel α) s) :
    ∃ U : ℕ → Set α, (∀ n, IsOpen (U n)) ∧
      ∀ x y, (∀ n, x ∈ U n ↔ y ∈ U n) → (x ∈ s ↔ y ∈ s) := by
  classical
  change MeasurableSpace.GenerateMeasurable {s | IsOpen s} s at hs
  induction hs with
  | basic s hs => exact ⟨fun _ => s, fun _ => hs, fun _ _ h => h 0⟩
  | empty => exact ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ _ _ => Iff.rfl⟩
  | compl s _ ih =>
    obtain ⟨U, hU, h⟩ := ih
    exact ⟨U, hU, fun x y hxy => not_congr (h x y hxy)⟩
  | iUnion s _ ih =>
    choose U hU h using ih
    refine ⟨fun n => U n.unpair.1 n.unpair.2, fun n => hU _ _, ?_⟩
    intro x y hxy
    simp only [mem_iUnion]
    exact exists_congr fun k => h k x y fun n => by simpa using hxy (Nat.pair k n)

lemma qj {ι : Type} {J : Set ι} (hJ : ¬ J.Countable)
    (U : ℕ → Set (Point ι)) (hU : ∀ n, IsOpen (U n)) :
    ∃ x y : Point ι, (∀ i, x i ≠ OnePoint.infty) ∧
      (∃ j ∈ J, y j = OnePoint.infty) ∧ (∀ n, x ∈ U n ↔ y ∈ U n) := by
  classical
  
  choose next hext hdecision using fun n p => qm p (hU n)
  let p : ℕ → q4 ι := Nat.rec (∅, fun _ => 0) next
  have hp : ∀ {n m}, n ≤ m → qg (p n) (p m) := by
    intro n m h
    induction h with
    | refl => exact qi _
    | step _ ih => exact qk ih (hext _ _)
  let s : Set ι := ⋃ n, (p n).1
  have hs : s.Countable := countable_iUnion fun n => (p n).1.finite_toSet.countable
  obtain ⟨j, hj, hjs⟩ : ∃ j ∈ J, j ∉ s := by
    by_contra! h
    exact hJ (hs.mono h)
  have hex (i : ι) (hi : i ∈ s) : ∃ n, i ∈ (p n).1 := by simpa [s] using hi
  let x : Point ι := fun i =>
    if hi : i ∈ s then ↑((p (Classical.choose (hex i hi))).2 i) else ↑(0 : ℕ)
  
  let y := Function.update x j OnePoint.infty
  have hx (n : ℕ) : x ∈ qd (p n) := by
    intro i hi
    have his : i ∈ s := mem_iUnion.mpr ⟨n, hi⟩
    let m := Classical.choose (hex i his)
    have him : i ∈ (p m).1 := Classical.choose_spec (hex i his)
    have hm := (hp (le_max_left m n)).2 i him
    have hn := (hp (le_max_right m n)).2 i hi
    apply mem_singleton_iff.mpr
    simp only [x, dif_pos his]
    exact congrArg (fun n : ℕ => (n : OnePoint ℕ)) (hm.symm.trans hn)
  have hy (n : ℕ) : y ∈ qd (p n) := by
    intro i hi
    have hij : i ≠ j := fun h => hjs (mem_iUnion.mpr ⟨n, h ▸ hi⟩)
    simpa only [y, Function.update_of_ne hij] using hx n i hi
  refine ⟨x, y, ?_, ⟨j, hj, Function.update_self ..⟩, ?_⟩
  · intro i
    dsimp [x]
    split <;> exact OnePoint.coe_ne_infty _
  · intro n
    rcases hdecision n (p n) with h | h
    · exact iff_of_true (h (hx (n+1))) (h (hy (n+1)))
    · exact iff_of_false (fun hxn => Set.disjoint_left.mp h (hx (n+1)) hxn)
        (fun hyn => Set.disjoint_left.mp h (hy (n+1)) hyn)

lemma qf {ι : Type} {J : Set ι} (hJ : ¬ J.Countable) :
    ¬ @MeasurableSet (Point ι) (borel (Point ι))
      {x | ∃ j ∈ J, x j = OnePoint.infty} := by
  intro h
  obtain ⟨U, hU, h⟩ := qo h
  obtain ⟨x, y, hx, hy, hxy⟩ := qj hJ U hU
  obtain ⟨j, hj, hjeq⟩ := (h x y hxy).mpr hy
  exact hx j hjeq

noncomputable abbrev L2 (ι : Type) := lp (fun _ : ι => ℂ) 2

lemma qn (ι : Type) [Infinite ι] : Nonempty (ι ≃ ι × ℕ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
  exact (Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ι) (Cardinal.aleph0_le_mk ι)
    Cardinal.aleph0_ne_zero).symm

noncomputable def q1 {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι) :
    ι → ℂ := by
  classical
  exact fun k => if s (d k).1 = ↑(d k).2 then x (d k).1 else 0

lemma q6 {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι)
    (F : Finset ι) : ∑ k ∈ F, ‖q1 d s x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let active (k : ι) : Prop := s (d k).1 = ↑(d k).2
  let I := F.filter active
  let src (k : ι) := (d k).1
  have hinj : Set.InjOn src (I : Set ι) := by
    intro a ha b hb hab
    have ha' : s (d a).1 = ↑(d a).2 := (Finset.mem_filter.mp ha).2
    have hb' : s (d b).1 = ↑(d b).2 := (Finset.mem_filter.mp hb).2
    change (d a).1 = (d b).1 at hab
    apply d.injective
    exact Prod.ext hab (OnePoint.coe_injective (ha'.symm.trans (hab ▸ hb')))
  have hsum : HasSum (fun i : ι => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  calc
    _ = ∑ k ∈ I, ‖x (src k)‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : s (d k).1 = ↑(d k).2 <;> simp [q1, src, h]
    _ = ∑ i ∈ I.image src, ‖x i‖ ^ 2 := (Finset.sum_image (f := fun i => ‖x i‖ ^ 2) hinj).symm
    _ ≤ ‖x‖ ^ 2 := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

noncomputable def q9 {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι) : L2 ι :=
  ⟨q1 d s x, memℓp_gen (by
    simpa using summable_of_sum_le
      (f := fun k => ‖q1 d s x k‖ ^ 2) (fun k => sq_nonneg _)
      (q6 d s x))⟩

lemma qc {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι) :
    ‖q9 d s x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal) (norm_nonneg x)
  intro F
  simpa [q9] using q6 d s x F

noncomputable def q2 {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) :
    L2 ι →L[ℂ] L2 ι :=
  LinearMap.mkContinuous
    { toFun := q9 d s
      map_add' := fun x y => by
        apply lp.ext
        funext k
        change q1 d s (x + y) k = ((q9 d s x + q9 d s y : L2 ι) : ι → ℂ) k
        rw [lp.coeFn_add]
        change q1 d s (x + y) k = q1 d s x k + q1 d s y k
        by_cases h : s (d k).1 = ↑(d k).2 <;> simp [q1, h]
      map_smul' := fun a x => by
        apply lp.ext
        funext k
        change q1 d s (a • x) k = ((a • q9 d s x : L2 ι) : ι → ℂ) k
        rw [lp.coeFn_smul]
        change q1 d s (a • x) k = a • q1 d s x k
        by_cases h : s (d k).1 = ↑(d k).2 <;> simp [q1, h, lp.coeFn_smul] }
    1 (fun x => by
      change ‖q9 d s x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using qc d s x)

lemma q8 {ι : Type} [DecidableEq ι] (d : ι ≃ ι × ℕ) (s : Point ι) (j : ι)
    (hj : s j = OnePoint.infty) : q2 d s (lp.single 2 j 1) = 0 := by
  classical
  apply lp.ext
  funext k
  change q1 d s (lp.single 2 j 1) k = 0
  by_cases hk : (d k).1 = j
  · simp [q1, hk, hj, Ne.symm (OnePoint.coe_ne_infty (d k).2)]
  · simp [q1, lp.single_apply, hk]

lemma qb {ι : Type} [DecidableEq ι] (d : ι ≃ ι × ℕ) (s : Point ι) (j : ι) (n : ℕ)
    (hj : s j = ↑n) : q2 d s (lp.single 2 j 1) = lp.single 2 (d.symm (j, n)) 1 := by
  classical
  apply lp.ext
  funext k
  change q1 d s (lp.single 2 j 1) k = _
  have hkey : k = d.symm (j, n) ↔ (d k).1 = j ∧ (d k).2 = n := by
    rw [← d.apply_eq_iff_eq, d.apply_symm_apply, Prod.ext_iff]
  by_cases hk : (d k).1 = j
  · simp [q1, lp.single_apply, Pi.single_apply, hk, hj, hkey,
      eq_comm (a := (d k).2) (b := n)]
  · simp [q1, lp.single_apply, hk, hkey]

open OMA.S_mo_235236

section

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : HilbertBasis ι ℂ H) (d : ι ≃ ι × ℕ)

noncomputable def q0 (s : Point ι) : Operators H :=
  e.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((q2 d s).comp e.repr.toLinearIsometry.toContinuousLinearMap)

lemma q3 (s : Point ι) (x : H) :
    e.repr (q0 e d s x) = q2 d s (e.repr x) := by
  change e.repr (e.repr.symm _) = _
  exact e.repr.apply_symm_apply _

lemma qh (s : Point ι) (x : H) : ‖q0 e d s x‖ ≤ ‖x‖ := by
  rw [← e.repr.norm_map (q0 e d s x), q3, ← e.repr.norm_map x]
  exact qc d s (e.repr x)

lemma qa (s : Point ι) (j : ι) :
    ‖q0 e d s (e j)‖ < 1 ↔ s j = OnePoint.infty := by
  classical
  rw [← e.repr.norm_map (q0 e d s (e j)), q3, e.repr_self]
  induction h : s j using OnePoint.rec with
  | infty =>
    rw [q8 d s j h, norm_zero]
    simp
  | coe n =>
    rw [qb d s j n h, lp.norm_single (by norm_num)]
    simp [OnePoint.coe_ne_infty]

lemma qe (x : H) (k : ι) :
    Continuous (fun s : Point ι => inner ℂ (q0 e d s x) (e k)) := by
  have hclopen : IsClopen ({↑(d k).2} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton, q5 _⟩
  have hcont : Continuous (fun s : Point ι => q1 d s (e.repr x) k) := by
    have hf : Continuous (fun (s : Point ι) => s (d k).1) := continuous_apply (d k).1
    convert (hclopen.preimage hf).continuous_indicator
      (f := fun _ => e.repr x (d k).1) continuous_const using 1
    funext s
    classical
    rw [Set.indicator_apply]
    rfl
  convert Complex.continuous_conj.comp hcont using 1
  funext s
  rw [Function.comp_apply, ← inner_conj_symm, ← e.repr_apply_apply, q3]
  rfl

lemma q7 :
    @Continuous (Point ι) (Operators H) _ (weakOperatorTopology H) (q0 e d) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro xy
  have hspan (y : H) (hy : y ∈ Submodule.span ℂ (range e)) :
      Continuous (fun s : Point ι => inner ℂ (q0 e d s xy.1) y) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact qe e d xy.1 j
    | zero => simpa only [inner_zero_right] using
        (continuous_const : Continuous (fun _ : Point ι => (0 : ℂ)))
    | add y z _ _ hy hz =>
      simpa only [inner_add_right] using! hy.add hz
    | smul a y _ hy =>
      simpa only [inner_smul_right] using! continuous_const.mul hy
  
  have hclosure : xy.2 ∈ closure (Submodule.span ℂ (range e) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, e.dense_span]
    exact Submodule.mem_top
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := ‖xy.1‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hclosure (ε / 3 / R) (by positivity)
  have happrox (t : Point ι) :
      dist (inner ℂ (q0 e d t xy.1) xy.2) (inner ℂ (q0 e d t xy.1) z)
        < ε / 3 := by
    rw [dist_eq_norm, ← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans_lt
    rw [← dist_eq_norm]
    calc
      _ ≤ R * dist xy.2 z := by
        gcongr
        exact (qh e d t xy.1).trans (by dsimp [R]; linarith)
      _ < ε / 3 := by
        rwa [mul_comm, ← lt_div_iff₀ hR]
  have hnear : ∀ᶠ t in 𝓝 s,
      dist (inner ℂ (q0 e d t xy.1) z) (inner ℂ (q0 e d s xy.1) z) < ε / 3 :=
    Metric.tendsto_nhds.mp (hspan z hz).continuousAt (ε / 3) (by positivity)
  filter_upwards [hnear] with t ht
  change dist (inner ℂ (q0 e d t xy.1) xy.2) (inner ℂ (q0 e d s xy.1) xy.2) < ε
  have h₁ := dist_triangle
    (inner ℂ (q0 e d t xy.1) xy.2)
    (inner ℂ (q0 e d t xy.1) z)
    (inner ℂ (q0 e d s xy.1) xy.2)
  have h₂ := dist_triangle
    (inner ℂ (q0 e d t xy.1) z)
    (inner ℂ (q0 e d s xy.1) z)
    (inner ℂ (q0 e d s xy.1) xy.2)
  have h₃ := happrox s
  rw [dist_comm] at h₃
  linarith [happrox t]

end

end OMA235236

open OMA.S_mo_235236 OMA235236

theorem OMA.solution : type_of% @OMA.S_mo_235236.main := by
  intro ι H _ _ _ e J hJ _
  constructor
  · let : TopologicalSpace (Operators H) := strongOperatorTopology H
    have heq : basisTest e J = ⋃ j : J, {T | ‖T (e j)‖ < 1} := by
      ext T
      simp only [basisTest, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [heq]
    apply isOpen_iUnion
    intro j
    have hEval : Continuous (fun T : Operators H => T (e j)) :=
      (continuous_apply (e j)).comp continuous_induced_dom
    exact isOpen_lt hEval.norm continuous_const
  · intro hB
    have : Infinite ι := not_finite_iff_infinite.mp fun h => by
      let : Finite ι := h
      exact hJ (Set.to_countable J)
    obtain ⟨d⟩ := qn ι
    let : TopologicalSpace (Operators H) := weakOperatorTopology H
    let : MeasurableSpace (Operators H) := borel _
    let : BorelSpace (Operators H) := ⟨rfl⟩
    let : MeasurableSpace (Point ι) := borel _
    let : BorelSpace (Point ι) := ⟨rfl⟩
    have hcont : Continuous (q0 e d) := q7 e d
    have heq : q0 e d ⁻¹' basisTest e J = {s | ∃ j ∈ J, s j = OnePoint.infty} := by
      ext s
      change (∃ j ∈ J, ‖q0 e d s (e j)‖ < 1) ↔ ∃ j ∈ J, s j = OnePoint.infty
      simp only [qa]
    exact qf hJ (heq ▸ hB.preimage hcont.measurable)
