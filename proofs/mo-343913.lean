import OMAStatements.S_mo_343913
/- References:
Julian Newman, Is the inverse of a measurably parametrised family of bijections between standard Borel spaces measurably parametrised?, 2019, https://mathoverflow.net/questions/343913
Alexander S. Kechris, Classical Descriptive Set Theory, Theorem 15.6, 1995, https://doi.org/10.1007/978-1-4612-4190-4
Left to Solve contributors, mo-136792 proof, 2026, https://lefttosolve.com/p/mo-136792 (tree coding idea, local file .oma/swarm/related/files/mo-136792.lean)
-/

open Set
namespace MO343913

structure Code where
  label : List ℕ → ℕ

abbrev Valuation := List ℕ → Bool

def cylinder (s : List ℕ) (k : ℕ) : Set Code := {c | c.label s = k}

def cylinders : Set (Set Code) := {u | ∃ s k, u = cylinder s k}

instance : MeasurableSpace Code := MeasurableSpace.generateFrom cylinders

lemma measurable_cylinder (s : List ℕ) (k : ℕ) : MeasurableSet (cylinder s k) :=
  MeasurableSpace.measurableSet_generateFrom ⟨s, k, rfl⟩

-- Label zero stands for a node that negates the union of its children.
-- Label one stands for false, and larger labels encode cylinder tests.
def test (k : ℕ) (x : Code) : Prop :=
  k ≠ 1 ∧ x.label ((Encodable.decode (α := List ℕ) (Nat.unpair (k - 2)).1).getD []) =
    (Nat.unpair (k - 2)).2

def Valid (c x : Code) (v : Valuation) : Prop :=
  ∀ s, v s = true ↔ if c.label s = 0 then ∀ i, v (s ++ [i]) ≠ true else test (c.label s) x

-- The parameter set only needs unique evaluation, which is preserved by the
-- two code constructors below.
def Good (c : Code) : Prop := ∀ x, ∃! v, Valid c x v

def leaf (k : ℕ) : Code := ⟨fun _ => k⟩

def node (c : ℕ → Code) : Code :=
  ⟨fun s => match s with
    | [] => 0
    | i :: t => (c i).label t⟩

lemma valid_leaf {k : ℕ} (hk : k ≠ 0) (x : Code) (v : Valuation) :
    Valid (leaf k) x v ↔ ∀ s, v s = true ↔ test k x := by
  simp [Valid, leaf, hk]

lemma good_leaf {k : ℕ} (hk : k ≠ 0) : Good (leaf k) := by
  classical
  intro x
  refine ⟨fun _ => if test k x then true else false, ?_, ?_⟩
  · change Valid (leaf k) x _
    rw [valid_leaf hk]
    intro s
    simp
  · intro v hv
    funext s
    rw [Bool.eq_iff_iff, (valid_leaf hk x v).mp hv s]
    simp

lemma valid_node (c : ℕ → Code) (x : Code) (v : Valuation) :
    Valid (node c) x v ↔
      (v [] = true ↔ ∀ i, v [i] ≠ true) ∧ ∀ i, Valid (c i) x (fun s => v (i :: s)) := by
  constructor
  · intro hv
    exact ⟨hv [], fun i s => hv (i :: s)⟩
  · rintro ⟨hroot, hchild⟩ (_ | ⟨i, s⟩)
    · exact hroot
    · exact hchild i s

lemma good_node {c : ℕ → Code} (h : ∀ i, Good (c i)) : Good (node c) := by
  classical
  intro x
  choose v hv hu using fun i => h i x
  let w : Valuation := fun s =>
    match s with
    | [] => if ∀ i, v i [] ≠ true then true else false
    | i :: t => v i t
  have hw : Valid (node c) x w := by
    apply (valid_node c x w).mpr
    exact ⟨by simp [w], hv⟩
  refine ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨hz₀, hz₁⟩ := (valid_node c x z).mp hz
  have hchild : ∀ i, (fun s => z (i :: s)) = v i := fun i => hu i _ (hz₁ i)
  funext s
  cases s with
  | nil =>
    rw [Bool.eq_iff_iff, hz₀, ((valid_node c x w).mp hw).1]
    exact forall_congr' (fun i => by rw [show z [i] = w [i] from congrFun (hchild i) []])
  | cons i s => exact congrFun (hchild i) s

def Represents (u : Set Code) : Prop :=
  ∃ c, Good c ∧ ∀ x v, Valid c x v → (v [] = true ↔ x ∈ u)

lemma represents_empty : Represents ∅ := by
  refine ⟨leaf 1, good_leaf (by decide), fun x v h => ?_⟩
  simpa [test] using (valid_leaf (by decide : (1 : ℕ) ≠ 0) x v).mp h []

lemma represents_cylinder (s : List ℕ) (k : ℕ) : Represents (cylinder s k) := by
  let n := Nat.pair (Encodable.encode s) k + 2
  have hn : n ≠ 0 := by dsimp [n]; omega
  refine ⟨leaf n, good_leaf hn, fun x v h => ((valid_leaf hn x v).mp h []).trans ?_⟩
  have h₁ : n ≠ 1 := by dsimp [n]; omega
  simp [test, h₁, n, Nat.unpair_pair, cylinder]

lemma represents_nor {u : ℕ → Set Code} (h : ∀ i, Represents (u i)) :
    Represents (⋃ i, u i)ᶜ := by
  choose c hc hrep using h
  refine ⟨node c, good_node hc, fun x v hv => ?_⟩
  obtain ⟨hroot, hchild⟩ := (valid_node c x v).mp hv
  rw [hroot]
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  exact forall_congr' fun i => not_congr (hrep i x _ (hchild i))

lemma represents_compl {u : Set Code} (h : Represents u) : Represents uᶜ := by
  have he : (⋃ _ : ℕ, u) = u := by ext x; simp
  simpa only [he] using represents_nor (u := fun _ => u) (fun _ => h)

lemma represents_measurable (u : Set Code) (hu : MeasurableSet u) : Represents u := by
  refine MeasurableSpace.generateFrom_induction cylinders (fun s _ => Represents s)
    ?_ represents_empty (fun _ _ => represents_compl) ?_ u hu
  · rintro _ ⟨s, k, rfl⟩ _
    exact represents_cylinder s k
  · intro s _ h
    simpa using represents_compl (represents_nor h)

abbrev Param := {c : Code // Good c}

noncomputable def chosen (c : Param) : Valuation := Classical.choose (c.2 c.1)

lemma chosen_valid (c : Param) : Valid c.1 c.1 (chosen c) :=
  (Classical.choose_spec (c.2 c.1)).1

lemma valid_eq_chosen (c : Param) {v : Valuation} (hv : Valid c.1 c.1 v) :
    v = chosen c :=
  (Classical.choose_spec (c.2 c.1)).2 v hv

-- Any measurable diagonal event would be the restriction of a measurable
-- set of codes. A code for its complement then contradicts its own evaluation.
lemma diagonal_not_measurable : ¬ MeasurableSet {c : Param | chosen c [] = true} := by
  intro h
  obtain ⟨u, hu, hpre⟩ := h
  obtain ⟨c, hc, hrep⟩ := represents_measurable uᶜ hu.compl
  let w : Param := ⟨c, hc⟩
  have hj : chosen w [] = true ↔ c ∈ u :=
    Iff.of_eq (congrArg (fun t : Set Param => w ∈ t) hpre.symm)
  have hn : chosen w [] = true ↔ c ∉ u :=
    hrep c (chosen w) (chosen_valid w)
  by_cases hm : c ∈ u
  · exact hn.mp (hj.mpr hm) hm
  · exact hm (hj.mp (hn.mpr hm))


section Graph

abbrev WitnessInput := Param × Valuation

lemma measurable_param_label (s : List ℕ) (k : ℕ) :
    MeasurableSet {q : WitnessInput | q.1.1.label s = k} :=
  (measurable_cylinder s k).preimage (measurable_subtype_coe.comp measurable_fst)

lemma measurable_test (k : ℕ) : MeasurableSet {q : WitnessInput | test k q.1.1} := by
  by_cases hk : k = 1
  · simp [test, hk]
  · convert measurable_param_label ((Encodable.decode (α := List ℕ) (Nat.unpair (k - 2)).1).getD [])
      (Nat.unpair (k - 2)).2 using 1
    ext q
    simp [test, hk]

lemma measurable_variable_test (s : List ℕ) :
    MeasurableSet {q : WitnessInput | test (q.1.1.label s) q.1.1} := by
  have he : {q : WitnessInput | test (q.1.1.label s) q.1.1} =
      ⋃ k : ℕ, {q : WitnessInput | q.1.1.label s = k} ∩ {q : WitnessInput | test k q.1.1} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨_, rfl, h⟩
      exact h
  rw [he]
  exact MeasurableSet.iUnion (fun k => (measurable_param_label s k).inter (measurable_test k))

lemma measurable_value_true (s : List ℕ) :
    MeasurableSet {q : WitnessInput | q.2 s = true} :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply s).comp measurable_snd)

lemma measurable_node_rule (s : List ℕ) :
    MeasurableSet {q : WitnessInput |
      if q.1.1.label s = 0 then ∀ i, q.2 (s ++ [i]) ≠ true else test (q.1.1.label s) q.1.1} := by
  let z : Set WitnessInput := {q | q.1.1.label s = 0}
  let a : Set WitnessInput := ⋂ i : ℕ, {q | q.2 (s ++ [i]) = true}ᶜ
  let t : Set WitnessInput := {q | test (q.1.1.label s) q.1.1}
  have hz : MeasurableSet z := measurable_param_label s 0
  have ha : MeasurableSet a :=
    MeasurableSet.iInter (fun i => (measurable_value_true (s ++ [i])).compl)
  have ht : MeasurableSet t := measurable_variable_test s
  convert (hz.inter ha).union (hz.compl.inter ht) using 1
  ext q
  by_cases hq : q.1.1.label s = 0 <;> simp [z, a, t, hq]

lemma measurable_graph :
    MeasurableSet {q : WitnessInput | Valid q.1.1 q.1.1 q.2} := by
  have hnode (s : List ℕ) : MeasurableSet {q : WitnessInput | q.2 s = true ↔
      if q.1.1.label s = 0 then ∀ i, q.2 (s ++ [i]) ≠ true else test (q.1.1.label s) q.1.1} := by
    let b : Set WitnessInput := {q | q.2 s = true}
    let r : Set WitnessInput := {q |
      if q.1.1.label s = 0 then ∀ i, q.2 (s ++ [i]) ≠ true else test (q.1.1.label s) q.1.1}
    have hb : MeasurableSet b := measurable_value_true s
    have hr : MeasurableSet r := measurable_node_rule s
    convert (hb.inter hr).union (hb.compl.inter hr.compl) using 1
    ext q
    simp only [b, r, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  convert MeasurableSet.iInter hnode using 1
  ext q
  simp only [Valid, mem_ofPred_eq, mem_iInter]

end Graph

section Splice

abbrev Columns := ℕ × Valuation
abbrev WithPoint := Unit ⊕ Columns
abbrev Interval := Set.Icc (0 : ℝ) 1

-- Insert a new point at the start of the unique column selected by R.
open Classical in
noncomputable def collapse (R : Valuation → Prop) (z : Columns) : WithPoint :=
  if R z.2 then
    if z.1 = 0 then Sum.inl () else Sum.inr (z.1 - 1, z.2)
  else Sum.inr z

open Classical in
noncomputable def expand (w : Valuation) (z : WithPoint) : Columns :=
  Sum.elim (fun _ => (0, w)) (fun x => if x.2 = w then (x.1 + 1, x.2) else x) z

noncomputable def splice (R : Valuation → Prop) (w : Valuation) (hw : ∀ v, R v ↔ v = w) :
    Columns ≃ WithPoint where
  toFun := collapse R
  invFun := expand w
  left_inv := by
    rintro ⟨n, v⟩
    by_cases he : v = w
    · subst v
      have hr := (hw w).mpr rfl
      cases n <;> simp [collapse, expand, hr]
    · have hr : ¬ R v := fun h => he ((hw v).mp h)
      simp [collapse, expand, hr, he]
  right_inv := by
    rintro (⟨⟩ | ⟨n, v⟩)
    · simp [collapse, expand, (hw w).mpr rfl]
    · by_cases he : v = w
      · subst v
        have hr := (hw w).mpr rfl
        simp [collapse, expand, hr]
      · have hr : ¬ R v := fun h => he ((hw v).mp h)
        simp [collapse, expand, hr, he]

lemma measurable_expand (w : Valuation) : Measurable (expand w) := by
  classical
  refine measurable_fun_sum measurable_const ?_
  have h : MeasurableSet {x : Columns | x.2 = w} :=
    (measurableSet_singleton w).preimage measurable_snd
  change Measurable (fun x : Columns => if x.2 = w then (x.1 + 1, x.2) else x)
  exact Measurable.ite h
    (((measurable_of_countable (fun n : ℕ => n + 1)).comp measurable_fst).prodMk measurable_snd)
    measurable_id

lemma measurable_collapse :
    Measurable (fun q : Param × Columns => collapse (Valid q.1.1 q.1.1) q.2) := by
  have hg : MeasurableSet {q : Param × Columns | Valid q.1.1 q.1.1 q.2.2} :=
    measurable_graph.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hz : MeasurableSet {q : Param × Columns | q.2.1 = 0} :=
    (measurableSet_singleton (0 : ℕ)).preimage (measurable_fst.comp measurable_snd)
  exact Measurable.ite hg (Measurable.ite hz measurable_const
    (measurable_inr.comp
      (((measurable_of_countable (fun n : ℕ => n - 1)).comp
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))))
    (measurable_inr.comp measurable_snd)

lemma uncountable_valuation : ¬ Countable Valuation := by
  intro h
  obtain ⟨a, ha⟩ := exists_surjective_nat Valuation
  let v : Valuation := fun s => !(a (s.headD 0) s)
  obtain ⟨n, hn⟩ := ha v
  have hd := congrFun hn [n]
  change a n [n] = !a n [n] at hd
  cases a n [n] <;> simp at hd

lemma uncountable_columns : ¬ Countable Columns := by
  intro h
  exact uncountable_valuation (Function.Injective.countable
    (f := fun v : Valuation => (0, v)) (fun _ _ hv => congrArg Prod.snd hv))

open MeasureTheory in
lemma uncountable_interval : ¬ Countable Interval := by
  intro h
  have hz := (Set.countable_coe_iff.mp h).measure_zero volume
  norm_num [Real.volume_Icc] at hz

noncomputable def coordinates : Interval ≃ᵐ Columns :=
  PolishSpace.measurableEquivOfNotCountable uncountable_interval uncountable_columns

def fixed : Valuation := fun _ => false

lemma valid_iff_chosen (p : Param) (v : Valuation) :
    Valid p.1 p.1 v ↔ v = chosen p := by
  exact ⟨valid_eq_chosen p, fun h => h ▸ chosen_valid p⟩

-- Use a fixed column to identify the enlarged space with the original space.
noncomputable def family (p : Param) : Interval ≃ Interval :=
  coordinates.toEquiv.trans ((splice _ (chosen p) (valid_iff_chosen p)).trans
    ((splice (fun v => v = fixed) fixed (fun _ => Iff.rfl)).symm.trans coordinates.symm.toEquiv))

lemma measurable_family : Measurable (fun q : Param × Interval => family q.1 q.2) :=
  coordinates.symm.measurable.comp ((measurable_expand fixed).comp
    (measurable_collapse.comp (measurable_fst.prodMk (coordinates.measurable.comp measurable_snd))))

lemma inverse_at_point (p : Param) :
    (family p).symm (coordinates.symm (0, fixed)) = coordinates.symm (0, chosen p) := by
  apply (family p).injective
  rw [Equiv.apply_symm_apply]
  symm
  have he : coordinates (coordinates.symm (0, chosen p)) = (0, chosen p) :=
    coordinates.apply_symm_apply _
  change coordinates.symm (expand fixed
    (collapse (Valid p.1 p.1) (coordinates (coordinates.symm (0, chosen p))))) =
    coordinates.symm (0, fixed)
  rw [he]
  simp [collapse, chosen_valid, expand]

lemma not_measurable_inverse :
    ¬ Measurable (fun q : Param × Interval => (family q.1).symm q.2) := by
  intro hm
  let y := coordinates.symm (0, fixed)
  have hp : Measurable (fun p : Param => (p, y)) := measurable_id.prodMk measurable_const
  have hs := hm.comp hp
  have hcoords := coordinates.measurable.comp hs
  have hv := (measurable_snd : Measurable (Prod.snd : Columns → Valuation)).comp hcoords
  have ht := (measurable_pi_apply (X := fun _ : List ℕ => Bool) []).comp hv
  change Measurable (fun p : Param => (coordinates ((family p).symm y)).2 []) at ht
  have he : (fun p : Param => (coordinates ((family p).symm y)).2 []) =
      (fun p : Param => chosen p []) := by
    funext p
    dsimp only [y]
    rw [inverse_at_point, coordinates.apply_symm_apply]
  rw [he] at ht
  exact diagonal_not_measurable ((measurableSet_singleton true).preimage ht)

end Splice

end MO343913

theorem OMA.solution : type_of% @OMA.S_mo_343913.main := by
  intro h
  exact MO343913.not_measurable_inverse
    (h MO343913.Param MO343913.family MO343913.measurable_family)
