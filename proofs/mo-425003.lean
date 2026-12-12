import OMAStatements.S_mo_425003
namespace OMA.S_mo_425003

open Set Function Topology TopologicalSpace MeasureTheory

private lemma q0 (n : ℕ) :
    Continuous (fun x : Baire => PiNat.res x n) := by
  rw [continuous_discrete_rng]
  intro l
  by_cases h : ∃ a : Baire, PiNat.res a n = l
  · obtain ⟨a, rfl⟩ := h
    rw [show (fun x : Baire => PiNat.res x n) ⁻¹' {PiNat.res a n} = PiNat.cylinder a n by
      rw [PiNat.cylinder_eq_res]
      rfl]
    exact PiNat.isOpen_cylinder (fun _ => ℕ) a n
  · rw [show (fun x : Baire => PiNat.res x n) ⁻¹' {l} = ∅ by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun ha => h ⟨a, ha⟩]
    exact isOpen_empty

private lemma q1 (u : List ℕ) : Continuous (fun c => leafCode c u) :=
  continuous_pi fun _ => continuous_apply _

private lemma q2 (u : List ℕ) : Continuous (fun c => tag c u) :=
  continuous_apply _

private lemma q3 : Continuous (fun z : Baire × ℕ => z.1 z.2) :=
  continuous_prod_of_discrete_right.mpr fun i => continuous_apply i

private lemma q4 :
    IsClosed {z : Baire × (Baire × Baire) |
      ∀ n : ℕ, z.1 (Encodable.encode (PiNat.res z.2.1 n, PiNat.res z.2.2 n)) = 0} := by
  rw [ofPred_forall]
  apply isClosed_iInter
  intro n
  have hprefix :
      Continuous (fun z : Baire × (Baire × Baire) =>
        (PiNat.res z.2.1 n, PiNat.res z.2.2 n)) :=
    ((q0 n).comp continuous_fst.snd').prodMk
      ((q0 n).comp continuous_snd.snd')
  have hindex : Continuous (fun z : Baire × (Baire × Baire) =>
      Encodable.encode (PiNat.res z.2.1 n, PiNat.res z.2.2 n)) :=
    continuous_of_discreteTopology.comp hprefix
  exact isClosed_eq (q3.comp (continuous_fst.prodMk hindex))
    continuous_const

private lemma q5 :
    AnalyticSet {z : Baire × Baire | analyticLeaf z.1 z.2} := by
  have h := q4.analyticSet.image_of_continuous
    (continuous_fst.prodMk continuous_fst.snd' :
      Continuous (fun z : Baire × (Baire × Baire) => (z.1, z.2.1)))
  convert h using 1
  ext ⟨p, x⟩
  simp [analyticLeaf]

private lemma q6 {s : Set (Baire × Baire)} (hs : IsClosed s) :
    ∃ p : Baire, ∀ x y : Baire, (x, y) ∈ s ↔
      ∀ n : ℕ, p (Encodable.encode (PiNat.res x n, PiNat.res y n)) = 0 := by
  classical
  let p : Baire := fun k =>
    if ∃ (a b : Baire) (m : ℕ), (a, b) ∈ s ∧
        Encodable.encode (PiNat.res a m, PiNat.res b m) = k then 0 else 1
  refine ⟨p, fun x y => ⟨fun h n => if_pos ⟨x, y, n, h, rfl⟩, ?_⟩⟩
  intro h
  rw [← hs.closure_eq, mem_closure_iff_nhds]
  intro t ht
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨_, ⟨a, m, rfl⟩, hxm, hmu⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hu
  obtain ⟨_, ⟨b, k, rfl⟩, hyk, hkv⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hv
  have hmark := h (max m k)
  dsimp only [p] at hmark
  split at hmark
  · rename_i hex
    obtain ⟨a', b', m', hab, heq⟩ := hex
    have hxy := Encodable.encode_injective heq
    have hm' : m' = max m k := by
      have := congrArg (fun w : List ℕ × List ℕ => w.1.length) hxy
      simpa using this
    subst m'
    have hax : a' ∈ PiNat.cylinder x (max m k) := by
      simpa only [PiNat.cylinder_eq_res, mem_ofPred_eq] using congrArg Prod.fst hxy
    have hby : b' ∈ PiNat.cylinder y (max m k) := by
      simpa only [PiNat.cylinder_eq_res, mem_ofPred_eq] using congrArg Prod.snd hxy
    refine ⟨(a', b'), huv ⟨hmu ?_, hkv ?_⟩, hab⟩
    · rw [← PiNat.mem_cylinder_iff_eq.mp hxm]
      exact PiNat.cylinder_anti x (le_max_left _ _) hax
    · rw [← PiNat.mem_cylinder_iff_eq.mp hyk]
      exact PiNat.cylinder_anti y (le_max_right _ _) hby
  · contradiction

private lemma q7 {s : Set Baire} (hs : AnalyticSet s) :
    ∃ p : Baire, s = {x | analyticLeaf p x} := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · refine ⟨fun _ => 1, ?_⟩
    ext x
    exact ⟨False.elim, fun ⟨_, h⟩ => Nat.one_ne_zero (h 0)⟩
  · obtain ⟨p, hp⟩ := q6 (isClosed_eq continuous_fst hf.snd')
    refine ⟨p, ?_⟩
    ext x
    simp only [mem_range, mem_ofPred_eq, analyticLeaf, ← hp]
    exact exists_congr fun y => eq_comm

private lemma q8 {c : Baire} {u v : List ℕ} (h : tag c u = 1) :
    Child c v u ↔ v = u ++ [0] := by
  simp [Child, h]

private lemma q9 {c : Baire} {u v : List ℕ} (h : 2 ≤ tag c u) :
    Child c v u ↔ ∃ i : ℕ, v = u ++ [i] := by
  simp [Child, h]

private lemma qa (c x : Baire) (hw : WellFounded (Child c)) :
    ∃ a, Evaluates c x a := by
  classical
  let F (u : List ℕ) (prev : ∀ v, Child c v u → ℕ) : ℕ :=
    if (tag c u = 0 ∧ analyticLeaf (leafCode c u) x) ∨
      (tag c u = 1 ∧ ∃ v, ∃ hv : Child c v u, prev v hv = 0) ∨
      (2 ≤ tag c u ∧ ∃ v, ∃ hv : Child c v u, prev v hv ≠ 0) then 1 else 0
  let a : List ℕ → ℕ := hw.fix F
  refine ⟨a, fun u => ?_⟩
  have ha : a u ≠ 0 ↔ (tag c u = 0 ∧ analyticLeaf (leafCode c u) x) ∨
      (tag c u = 1 ∧ ∃ v, Child c v u ∧ a v = 0) ∨
      (2 ≤ tag c u ∧ ∃ v, Child c v u ∧ a v ≠ 0) := by
    conv_lhs => rw [show a u = hw.fix F u from rfl, WellFounded.fix_eq]
    simp only [F, ne_eq, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_not]
    simp only [exists_prop]
    rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [h] using ha
  · simpa [h, q8 h] using ha
  · have h0 : tag c u ≠ 0 := by omega
    have h1 : tag c u ≠ 1 := by omega
    rw [ha]
    simp only [h0, h1, false_and, h, true_and, false_or]
    simp only [q9 h]
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, hv⟩
      exact ⟨i, hv⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, hi⟩

private lemma qb {c x : Baire} (hw : WellFounded (Child c))
    {a b : List ℕ → ℕ} (ha : Evaluates c x a) (hb : Evaluates c x b) (u : List ℕ) :
    a u ≠ 0 ↔ b u ≠ 0 := by
  classical
  induction u using hw.induction with
  | h u ih =>
    by_cases h0 : tag c u = 0
    · rw [(ha u).1 h0, (hb u).1 h0]
    by_cases h1 : tag c u = 1
    · rw [(ha u).2.1 h1, (hb u).2.1 h1]
      simpa only [ne_eq, not_not] using
        not_congr (ih _ ((q8 h1).2 rfl))
    · have h2 : 2 ≤ tag c u := by omega
      rw [(ha u).2.2 h2, (hb u).2.2 h2]
      exact exists_congr fun i => ih _ ((q9 h2).2 ⟨i, rfl⟩)

private def qc (c : Baire) : Set Baire :=
  {x | ∃ a, Evaluates c x a ∧ a [] ≠ 0}

private lemma qd {c x : Baire} (hw : WellFounded (Child c))
    {a : List ℕ → ℕ} (ha : Evaluates c x a) :
    x ∈ qc c ↔ a [] ≠ 0 := by
  constructor
  · rintro ⟨b, hb, hb0⟩
    exact (qb hw hb ha []).1 hb0
  · exact fun h => ⟨a, ha, h⟩

private def graft (r : ℕ) (p : Baire) (f : ℕ → Baire) : Baire :=
  fun k =>
    match Encodable.decode (α := List ℕ × ℕ) k with
    | none => 0
    | some ([], 0) => r
    | some ([], n + 1) => p n
    | some (i :: u, n) => f i (Encodable.encode (u, n))

@[simp] private lemma qe (r : ℕ) (p : Baire) (f : ℕ → Baire) :
    tag (graft r p f) [] = r := by
  simp [graft, tag]

@[simp] private lemma qf (r : ℕ) (p : Baire) (f : ℕ → Baire) :
    leafCode (graft r p f) [] = p := by
  funext n
  simp [graft, leafCode]

@[simp] private lemma qg (r : ℕ) (p : Baire) (f : ℕ → Baire)
    (i : ℕ) (u : List ℕ) : tag (graft r p f) (i :: u) = tag (f i) u := by
  simp [graft, tag]

@[simp] private lemma qh (r : ℕ) (p : Baire) (f : ℕ → Baire)
    (i : ℕ) (u : List ℕ) : leafCode (graft r p f) (i :: u) = leafCode (f i) u := by
  funext n
  simp [graft, leafCode]

private lemma qi (r : ℕ) (p : Baire) (f : ℕ → Baire)
    (hf : ∀ i, WellFounded (Child (f i))) : WellFounded (Child (graft r p f)) := by
  have lift (i : ℕ) (u : List ℕ) (hu : Acc (Child (f i)) u) :
      Acc (Child (graft r p f)) (i :: u) := by
    induction hu with
    | intro u _ ih =>
      constructor
      rintro v ⟨j, rfl, hj⟩
      exact ih (u ++ [j]) ⟨j, rfl, by simpa using hj⟩
  constructor
  intro u
  cases u with
  | nil =>
    constructor
    rintro v ⟨i, rfl, _⟩
    exact lift i [] ((hf i).apply [])
  | cons i u =>
    exact lift i u ((hf i).apply u)

private lemma qj {r : ℕ} {p : Baire} {f : ℕ → Baire} {x : Baire}
    {a : List ℕ → ℕ} (ha : Evaluates (graft r p f) x a) (i : ℕ) :
    Evaluates (f i) x (fun u => a (i :: u)) := by
  intro u
  simpa only [qg, qh, List.cons_append] using ha (i :: u)

private lemma qk : WellFounded (Child (fun _ => 0)) := by
  constructor
  intro u
  constructor
  simp [Child, tag]

private lemma ql {s : Set Baire} (hs : AnalyticSet s) :
    ∃ c, WellFounded (Child c) ∧ qc c = s := by
  obtain ⟨p, rfl⟩ := q7 hs
  let c := graft 0 p (fun _ _ => 0)
  have hw : WellFounded (Child c) := qi _ _ _ fun _ => qk
  refine ⟨c, hw, ?_⟩
  ext x
  obtain ⟨a, ha⟩ := qa c x hw
  rw [qd hw ha]
  simpa [c] using (ha []).1 (qe 0 p (fun _ _ => 0))

private lemma qm {c : Baire} (hc : WellFounded (Child c)) :
    ∃ d, WellFounded (Child d) ∧ qc d = (qc c)ᶜ := by
  classical
  let d := graft 1 (fun _ => 0) (fun _ => c)
  have hw : WellFounded (Child d) := qi _ _ _ fun _ => hc
  refine ⟨d, hw, ?_⟩
  ext x
  obtain ⟨a, ha⟩ := qa d x hw
  have hb := qd hc (qj ha 0)
  rw [qd hw ha, mem_compl_iff, hb]
  simpa [d] using (ha []).2.1 (qe 1 (fun _ => 0) (fun _ => c))

private lemma qn {f : ℕ → Baire} (hf : ∀ i, WellFounded (Child (f i))) :
    ∃ d, WellFounded (Child d) ∧ qc d = ⋃ i, qc (f i) := by
  let d := graft 2 (fun _ => 0) f
  have hw : WellFounded (Child d) := qi _ _ _ hf
  refine ⟨d, hw, ?_⟩
  ext x
  obtain ⟨a, ha⟩ := qa d x hw
  have hb (i : ℕ) := qd (hf i) (qj ha i)
  rw [qd hw ha, mem_iUnion]
  simp only [hb]
  exact (ha []).2.2 (by simp [d])

private lemma qo {s : Set Baire}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {s | AnalyticSet s}] s) :
    ∃ c, WellFounded (Child c) ∧ qc c = s := by
  classical
  change MeasurableSpace.GenerateMeasurable {s | AnalyticSet s} s at hs
  induction hs with
  | basic s hs => exact ql hs
  | empty => exact ql analyticSet_empty
  | compl s _ ih =>
    obtain ⟨c, hw, rfl⟩ := ih
    exact qm hw
  | iUnion s _ ih =>
    choose c hc hs using ih
    simpa only [hs] using qn hc

private lemma qp :
    ¬ MeasurableSet[MeasurableSpace.generateFrom {s | AnalyticSet s}] diagonal := by
  intro h
  obtain ⟨c, hw, hc⟩ := qo h
  obtain ⟨a, ha⟩ := qa c c hw
  have hd : c ∈ diagonal ↔ a [] = 0 := by
    constructor
    · rintro ⟨_, b, hb, hb0⟩
      by_contra hn
      exact (qb hw ha hb []).1 hn hb0
    · exact fun h0 => ⟨hw, a, ha, h0⟩
  have hc' : c ∈ diagonal ↔ a [] ≠ 0 := hc ▸ qd hw ha
  by_cases h0 : a [] = 0
  · exact (hc'.1 (hd.2 h0)) h0
  · exact h0 (hd.1 (hc'.2 h0))

private lemma qq {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : AnalyticSet {x | p x}) (hq : AnalyticSet {x | q x}) :
    AnalyticSet {x | p x ∨ q x} := by
  have h := AnalyticSet.iUnion (s := fun b : Bool => if b then {x | p x} else {x | q x})
    (by intro b; cases b <;> assumption)
  convert h using 1
  ext x
  simp [Bool.exists_bool, or_comm]

private lemma qr {X : Type*} [TopologicalSpace X] [T2Space X] {p q : X → Prop}
    (hp : AnalyticSet {x | p x}) (hq : AnalyticSet {x | q x}) :
    AnalyticSet {x | p x ∧ q x} := by
  have h := AnalyticSet.iInter (s := fun b : Bool => if b then {x | p x} else {x | q x})
    (by intro b; cases b <;> assumption)
  convert h using 1
  ext x
  simp [Bool.forall_bool, and_comm]

private lemma qs {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : AnalyticSet s) :
    ∃ t : Set (X × Baire), IsClosed t ∧ ∀ x, x ∈ s ↔ ∃ b : Baire, (x, b) ∈ t := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, by simp⟩
  · refine ⟨{z | z.1 = f z.2}, isClosed_eq continuous_fst hf.snd', ?_⟩
    intro x
    exact exists_congr fun y => eq_comm

private lemma qt {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y]
    {p q : Baire × Y → Prop}
    (hp : AnalyticSet {z | p z}) (hq : AnalyticSet {z | ¬ q z}) :
    SigmaTwo {x | ∃ y, p (x, y) ∧ q (x, y)} := by
  obtain ⟨t, ht, hp'⟩ := qs hp
  obtain ⟨e, he, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective (Y × Baire)
  let f : Baire × Baire → Baire × Y := fun z => (z.1, (e z.2).1)
  let g : Baire × Baire → (Baire × Y) × Baire := fun z => (f z, (e z.2).2)
  have hf : Continuous f := continuous_fst.prodMk (he.snd'.fst)
  have hg : Continuous g := hf.prodMk (he.snd'.snd)
  refine ⟨{z | g z ∈ t ∧ q (f z)}, ?_, ?_⟩
  · change AnalyticSet {z | ¬ (g z ∈ t ∧ q (f z))}
    simp only [not_and_or]
    have h₁ : AnalyticSet {z | g z ∉ t} := (ht.preimage hg).isOpen_compl.measurableSet.analyticSet
    exact qq h₁ (hq.preimage hf)
  · ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hb, hq'⟩, rfl⟩
      exact ⟨(e b).1, (hp' _).2 ⟨(e b).2, hb⟩, hq'⟩
    · rintro ⟨y, hy, hq'⟩
      obtain ⟨b, hb⟩ := (hp' _).1 hy
      obtain ⟨w, hw⟩ := hsurj (y, b)
      refine ⟨(x, w), ?_, rfl⟩
      simpa [f, g, hw] using And.intro hb hq'

private lemma qu {s : Set Baire} (hs : AnalyticSet s) : SigmaTwo s := by
  obtain ⟨t, ht, hst⟩ := qs hs
  refine ⟨t, ht.isOpen_compl.measurableSet.analyticSet, ?_⟩
  ext x
  simpa using (hst x).symm

private lemma qv {s t : Set Baire} (hs : SigmaTwo s) (ht : SigmaTwo t) :
    SigmaTwo (s ∪ t) := by
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨v, hv, rfl⟩ := ht
  let p : Baire × (Baire × Baire) → Prop := fun _ => True
  let q : Baire × (Baire × Baire) → Prop := fun z => (z.1, z.2.1) ∈ u ∨ (z.1, z.2.2) ∈ v
  have hp : AnalyticSet {z | p z} := by simpa [p] using (isClosed_univ (X := Baire × (Baire × Baire))).analyticSet
  have hq : AnalyticSet {z | ¬ q z} := by
    simp only [q, not_or]
    exact qr
      (hu.preimage (continuous_fst.prodMk continuous_fst.snd'))
      (hv.preimage (continuous_fst.prodMk continuous_snd.snd'))
  convert qt hp hq using 1
  ext x
  simp only [p, q, mem_union, mem_image, mem_ofPred_eq, true_and]
  constructor
  · rintro (⟨⟨_, a⟩, ha, rfl⟩ | ⟨⟨_, b⟩, hb, rfl⟩)
    · exact ⟨(a, fun _ => 0), Or.inl ha⟩
    · exact ⟨(fun _ => 0, b), Or.inr hb⟩
  · rintro ⟨⟨a, b⟩, ha | hb⟩
    · exact Or.inl ⟨(x, a), ha, rfl⟩
    · exact Or.inr ⟨(x, b), hb, rfl⟩

private def qw (n : ℕ) : List ℕ :=
  (Encodable.decode n).getD []

private lemma qx : AnalyticSet {c : Baire | ¬ WellFounded (Child c)} := by
  let s : Set (Baire × Baire) :=
    {z | ∀ n : ℕ, Child z.1 (qw (z.2 (n + 1))) (qw (z.2 n))}
  have hs : MeasurableSet s := by
    rw [measurableSet_setOfPred]
    apply Measurable.forall
    intro n
    let u : Baire × Baire → List ℕ := fun z => qw (z.2 n)
    let v : Baire × Baire → List ℕ := fun z => qw (z.2 (n + 1))
    have hu : Continuous u := continuous_of_discreteTopology (f := qw) |>.comp (continuous_apply n).snd'
    have hv : Continuous v := continuous_of_discreteTopology (f := qw) |>.comp (continuous_apply (n + 1)).snd'
    have ht : Continuous (fun z => tag z.1 (u z)) := q3.comp
      (continuous_fst.prodMk ((continuous_of_discreteTopology (f := fun w : List ℕ =>
        Encodable.encode (w, (0 : ℕ)))).comp hu))
    change Measurable (fun z => Child z.1 (v z) (u z))
    unfold Child
    apply Measurable.exists
    intro i
    have happ : Continuous (fun z => u z ++ [i]) := (continuous_of_discreteTopology (f := (· ++ [i]))).comp hu
    exact (measurableSet_setOfPred.mp (isClosed_eq hv happ).measurableSet).and
      ((((measurableSet_setOfPred.mp (isClosed_eq ht continuous_const).measurableSet)).and
        measurable_const).or
        (measurableSet_setOfPred.mp (measurableSet_le measurable_const ht.measurable)))
  have H := hs.analyticSet.image_of_continuous
    (continuous_fst : Continuous (Prod.fst : Baire × Baire → Baire))
  convert H using 1
  ext c
  rw [mem_ofPred_eq, wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
  constructor
  · rintro ⟨⟨f, hf⟩⟩
    refine ⟨(c, fun n => Encodable.encode (f n)), ?_, rfl⟩
    simpa [s, qw] using hf
  · rintro ⟨⟨_, a⟩, ha, rfl⟩
    exact ⟨⟨fun n => qw (a n), ha⟩⟩

private abbrev qy := Baire × (List ℕ → ℕ)

private lemma qz {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℕ} (hf : Continuous f) (p : ℕ → Prop) :
    Measurable (fun x => p (f x)) := by
  rw [← measurableSet_setOfPred]
  exact hf.measurable (MeasurableSet.of_discrete : MeasurableSet {n | p n})

private lemma qA (u : List ℕ) (p : ℕ → Prop) :
    Measurable (fun z : qy => p (tag z.1 u)) :=
  qz (q2 u).fst' p

private lemma qB (u : List ℕ) (p : ℕ → Prop) :
    Measurable (fun z : qy => p (z.2 u)) :=
  qz (continuous_apply u).snd' p

private lemma qC {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X → Prop} (hp : Measurable p) :
    AnalyticSet {x | p x} :=
  (measurableSet_setOfPred.mpr hp).analyticSet

private def qD (z : qy) : Prop :=
  ∀ u : List ℕ,
    (tag z.1 u = 0 ∧ z.2 u ≠ 0 → analyticLeaf (leafCode z.1 u) z.1) ∧
    (tag z.1 u = 1 → (z.2 u ≠ 0 ↔ z.2 (u ++ [0]) = 0)) ∧
    (2 ≤ tag z.1 u → (z.2 u ≠ 0 ↔ ∃ i : ℕ, z.2 (u ++ [i]) ≠ 0))

private def qE (z : qy) : Prop :=
  ∃ u : List ℕ, (tag z.1 u = 0 ∧ z.2 u = 0) ∧ analyticLeaf (leafCode z.1 u) z.1

private lemma qF (u : List ℕ) :
    AnalyticSet {z : qy | analyticLeaf (leafCode z.1 u) z.1} :=
  q5.preimage ((q1 u).fst'.prodMk continuous_fst)

private lemma qG : AnalyticSet {z : qy | qD z} := by
  classical
  simp only [qD, ofPred_forall]
  apply AnalyticSet.iInter
  intro u
  apply qr
  · simp only [imp_iff_not_or]
    exact qq
      (qC ((qA u (· = 0)).and
        (qB u (· ≠ 0))).not)
      (qF u)
  · apply qC
    exact ((qA u (· = 1)).imp
      ((qB u (· ≠ 0)).iff (qB (u ++ [0]) (· = 0)))).and
      ((qA u (2 ≤ ·)).imp
        ((qB u (· ≠ 0)).iff
          (Measurable.exists fun i => qB (u ++ [i]) (· ≠ 0))))

private lemma qH : AnalyticSet {z : qy | qE z} := by
  simp only [qE, ofPred_exists]
  apply AnalyticSet.iUnion
  intro u
  exact qr (qC
    ((qA u (· = 0)).and (qB u (· = 0))))
    (qF u)

private lemma qI (z : qy) :
    Evaluates z.1 z.1 z.2 ↔ qD z ∧ ¬ qE z := by
  constructor
  · intro h
    refine ⟨fun u => ⟨?_, (h u).2⟩, ?_⟩
    · exact fun ⟨ht, hv⟩ => ((h u).1 ht).1 hv
    · rintro ⟨u, ⟨ht, hv⟩, hl⟩
      exact ((h u).1 ht).2 hl hv
  · rintro ⟨h, hn⟩ u
    refine ⟨fun ht => ⟨fun hv => (h u).1 ⟨ht, hv⟩, ?_⟩, (h u).2⟩
    exact fun hl hv => hn ⟨u, ⟨ht, hv⟩, hl⟩

private lemma qJ (r : ℕ → Prop) :
    SigmaTwo {c : Baire | WellFounded (Child c) ∧ ∃ a, Evaluates c c a ∧ r (a [])} := by
  let p : qy → Prop := fun z => qD z ∧ r (z.2 [])
  let q : qy → Prop := fun z => WellFounded (Child z.1) ∧ ¬ qE z
  have hp : AnalyticSet {z | p z} := qr qG
    (qC (qB [] r))
  have hq : AnalyticSet {z | ¬ q z} := by
    classical
    simp only [q, not_and_or, not_not]
    exact qq (qx.preimage continuous_fst) qH
  convert qt hp hq using 1
  ext c
  simp only [mem_ofPred_eq, p, q]
  constructor
  · rintro ⟨hw, a, ha, hr⟩
    obtain ⟨hc, hf⟩ := (qI (c, a)).1 ha
    exact ⟨a, ⟨hc, hr⟩, hw, hf⟩
  · rintro ⟨a, ⟨hc, hr⟩, hw, hf⟩
    exact ⟨hw, a, (qI (c, a)).2 ⟨hc, hf⟩, hr⟩

private lemma qK :
    diagonalᶜ = {c : Baire | ¬ WellFounded (Child c)} ∪
      {c : Baire | WellFounded (Child c) ∧ ∃ a, Evaluates c c a ∧ a [] ≠ 0} := by
  classical
  ext c
  simp only [mem_compl_iff, diagonal, mem_union, mem_ofPred_eq]
  by_cases hw : WellFounded (Child c)
  · obtain ⟨a, ha⟩ := qa c c hw
    simp only [hw, true_and, not_true_eq_false, false_or]
    constructor
    · intro hn
      exact ⟨a, ha, fun h0 => hn ⟨a, ha, h0⟩⟩
    · rintro ⟨b, hb, hb0⟩ ⟨d, hd, hd0⟩
      exact (qb hw hb hd []).1 hb0 hd0
  · simp [hw]

end OMA.S_mo_425003

open OMA.S_mo_425003 in
theorem OMA.solution : type_of% @OMA.S_mo_425003.main := by
  refine ⟨qJ (· = 0), ?_, qp⟩
  rw [qK]
  exact qv (qu qx) (qJ (· ≠ 0))
