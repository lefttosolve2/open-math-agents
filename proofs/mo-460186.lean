import OMAStatements.S_mo_460186
import Mathlib

/-!
The zero-one law for the fixed stochastic block model in MathOverflow 460186.
Supported compatible extensions determine the finite-depth first-order theory.
Independent choices over disjoint stars bound failure by a geometric term.
-/


namespace StochasticBlockProbability

open scoped BigOperators Classical

/-- Each unordered pair of distinct vertices has exactly one increasing representative. -/
abbrev UpperPairs (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

private def graphFromBits {n : ℕ} (bits : UpperPairs n → Bool) : SimpleGraph (Fin n) where
  Adj i j := (∃ h : i < j, bits ⟨(i, j), h⟩ = true) ∨
    (∃ h : j < i, bits ⟨(j, i), h⟩ = true)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun i h =>
    h.elim (fun h => (lt_irrefl i) h.choose) (fun h => (lt_irrefl i) h.choose)⟩

private theorem graphFromBits_adj_lt {n : ℕ} (bits : UpperPairs n → Bool)
    {i j : Fin n} (h : i < j) :
    (graphFromBits bits).Adj i j ↔ bits ⟨(i, j), h⟩ = true := by
  change ((∃ h : i < j, bits ⟨(i, j), h⟩ = true) ∨
    (∃ h : j < i, bits ⟨(j, i), h⟩ = true)) ↔ _
  constructor
  · rintro (⟨_, hb⟩ | ⟨hr, _⟩)
    · exact hb
    · exact (not_lt_of_ge h.le hr).elim
  · exact fun hb => Or.inl ⟨h, hb⟩

/-- A labelled simple graph is a choice of one Boolean for each increasing pair. -/
noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (UpperPairs n → Bool) where
  toFun G e := decide (G.Adj e.val.1 e.val.2)
  invFun := graphFromBits
  left_inv G := by
    apply SimpleGraph.ext
    funext i j
    apply propext
    rcases lt_trichotomy i j with h | rfl | h
    · exact (graphFromBits_adj_lt _ h).trans (by simp)
    · simp
    · exact ((graphFromBits _).adj_comm i j).trans
        ((graphFromBits_adj_lt _ h).trans (by simp [G.adj_comm j i]))
  right_inv bits := by
    funext e
    change decide ((graphFromBits bits).Adj e.val.1 e.val.2) = bits e
    have he := graphFromBits_adj_lt bits e.property
    cases h : bits e <;> simp [he, h]

private def edgeMass (r : ℝ) (choice : Bool) : ℝ :=
  if choice then r else 1 - r

private theorem sum_edgeMass (r : ℝ) : (∑ b : Bool, edgeMass r b) = 1 := by
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton]
  change r + (1 - r) = 1
  rw [add_comm, sub_add_cancel]

/-- At fixed labels, summing the product of edge weights over all graphs gives one. -/
theorem sum_graphMass {n : ℕ} (r : Fin n → Fin n → ℝ) :
    (∑ G : SimpleGraph (Fin n),
      ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
        if G.Adj e.1 e.2 then r e.1 e.2 else 1 - r e.1 e.2) = 1 := by
  let f : UpperPairs n → Bool → ℝ := fun e => edgeMass (r e.val.1 e.val.2)
  calc
    _ = ∑ bits : UpperPairs n → Bool, ∏ e : UpperPairs n, f e (bits e) := by
      refine Fintype.sum_equiv (graphEquiv n) _ _ (fun G => ?_)
      calc
        _ = ∏ e : UpperPairs n,
            if G.Adj e.val.1 e.val.2 then r e.val.1 e.val.2 else 1 - r e.val.1 e.val.2 :=
          Finset.prod_subtype _ (fun e => by simp) _
        _ = _ := by
          apply Finset.prod_congr rfl
          intro e _
          change (if G.Adj e.val.1 e.val.2 then r e.val.1 e.val.2 else 1 - r e.val.1 e.val.2) =
            edgeMass (r e.val.1 e.val.2) (decide (G.Adj e.val.1 e.val.2))
          by_cases h : G.Adj e.val.1 e.val.2 <;> simp [edgeMass, h]
    _ = ∏ e : UpperPairs n, ∑ b : Bool, f e b := (Fintype.prod_sum f).symm
    _ = 1 := by simp only [f, sum_edgeMass, Finset.prod_const_one]

/-- Joint mass of a label assignment and a graph, in the form used by the statement. -/
noncomputable def sampleMass {k n : ℕ} (p : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ) (label : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) : ℝ :=
  (∏ v : Fin n, p (label v)) *
    ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
      if G.Adj e.1 e.2 then W (label e.1) (label e.2)
      else 1 - W (label e.1) (label e.2)

/-- The joint mass of all label assignments and graphs is one. -/
theorem sum_sampleMass {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : (∑ i, p i) = 1) :
    (∑ label : Fin n → Fin k, ∑ G : SimpleGraph (Fin n), sampleMass p W label G) = 1 := by
  calc
    _ = ∑ label : Fin n → Fin k, ∏ v : Fin n, p (label v) := by
      apply Finset.sum_congr rfl
      intro label _
      simp only [sampleMass]
      rw [← Finset.mul_sum, sum_graphMass (fun i j => W (label i) (label j)), mul_one]
    _ = (∑ i, p i) ^ n := (Fintype.sum_pow p n).symm
    _ = 1 := by simp [hp]

end StochasticBlockProbability


namespace StochasticBlockLogic

open FirstOrder

variable {V U C : Type*}

/-- Two tuples agree on equality, their labels, and all adjacency predicates. -/
structure Matches (G : SimpleGraph V) (H : SimpleGraph U) (labelG : V → C)
    (labelH : U → C) {n : ℕ} (xs : Fin n → V) (ys : Fin n → U) : Prop where
  equality : ∀ i j, xs i = xs j ↔ ys i = ys j
  labels : ∀ i, labelG (xs i) = labelH (ys i)
  adjacency : ∀ i j, G.Adj (xs i) (xs j) ↔ H.Adj (ys i) (ys j)

/-- Tuple matches of size below the budget can be extended from either graph. -/
def BackAndForth (G : SimpleGraph V) (H : SimpleGraph U) (labelG : V → C)
    (labelH : U → C) (budget : ℕ) : Prop :=
  ∀ {n : ℕ}, n < budget → ∀ {xs : Fin n → V} {ys : Fin n → U},
    Matches G H labelG labelH xs ys →
    (∀ x, ∃ y, Matches G H labelG labelH (Fin.snoc xs x) (Fin.snoc ys y)) ∧
    (∀ y, ∃ x, Matches G H labelG labelH (Fin.snoc xs x) (Fin.snoc ys y))

private theorem Matches.reverse {G : SimpleGraph V} {H : SimpleGraph U}
    {labelG : V → C} {labelH : U → C} {n : ℕ} {xs : Fin n → V} {ys : Fin n → U}
    (h : Matches G H labelG labelH xs ys) : Matches H G labelH labelG ys xs :=
  ⟨fun i j => (h.equality i j).symm, fun i => (h.labels i).symm,
    fun i j => (h.adjacency i j).symm⟩

private theorem Matches.append {G : SimpleGraph V} {H : SimpleGraph U}
    {labelG : V → C} {labelH : U → C} {n : ℕ} {xs : Fin n → V} {ys : Fin n → U}
    (h : Matches G H labelG labelH xs ys) {x : V} {y : U}
    (sameLabel : labelG x = labelH y) (sameEquality : ∀ i, x = xs i ↔ y = ys i)
    (sameAdjacency : ∀ i, G.Adj x (xs i) ↔ H.Adj y (ys i)) :
    Matches G H labelG labelH (Fin.snoc xs x) (Fin.snoc ys y) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (by simp) (fun j => ?_) j
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using sameEquality j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun t => ((sameEquality i).mp t.symm).symm,
          fun t => ((sameEquality i).mpr t.symm).symm⟩
      · simpa only [Fin.snoc_castSucc] using h.equality i j
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last] using sameLabel
    · simpa only [Fin.snoc_castSucc] using h.labels i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (by simp) (fun j => ?_) j
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using sameAdjacency j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (G.adj_comm _ _).trans ((sameAdjacency i).trans (H.adj_comm _ _))
      · simpa only [Fin.snoc_castSucc] using h.adjacency i j

/-- Only positive-probability labels and adjacency outcomes can occur on the support. -/
def OnSupport (G : SimpleGraph V) (label : V → C)
    (labelAllowed : C → Prop) (outcomeAllowed : C → C → Bool → Prop) : Prop := by
  classical
  exact (∀ x, labelAllowed (label x)) ∧
    ∀ x y, x ≠ y → outcomeAllowed (label x) (label y) (decide (G.Adj x y))

/-- Every compatible extension pattern has a new witness, even when the tuple repeats vertices. -/
def ExtendsPatterns (G : SimpleGraph V) (label : V → C)
    (labelAllowed : C → Prop) (outcomeAllowed : C → C → Bool → Prop) (budget : ℕ) : Prop :=
  ∀ {n : ℕ}, n < budget → ∀ (xs : Fin n → V) (kind : C) (profile : Fin n → Bool),
    labelAllowed kind → (∀ i, outcomeAllowed kind (label (xs i)) (profile i)) →
    (∀ i j, xs i = xs j → profile i = profile j) →
    ∃ x, (∀ i, x ≠ xs i) ∧ label x = kind ∧ (∀ i, G.Adj x (xs i) ↔ profile i = true)

private theorem answer_from {G : SimpleGraph V} {H : SimpleGraph U} {labelG : V → C}
    {labelH : U → C} {labelAllowed : C → Prop} {outcomeAllowed : C → C → Bool → Prop}
    {budget n : ℕ} (existing : OnSupport G labelG labelAllowed outcomeAllowed)
    (respond : ExtendsPatterns H labelH labelAllowed outcomeAllowed budget)
    (hBudget : n < budget) {xs : Fin n → V} {ys : Fin n → U}
    (matched : Matches G H labelG labelH xs ys) (x : V) :
    ∃ y, Matches G H labelG labelH (Fin.snoc xs x) (Fin.snoc ys y) := by
  classical
  by_cases repetition : ∃ j, x = xs j
  · obtain ⟨j, rfl⟩ := repetition
    exact ⟨ys j, matched.append (matched.labels j) (matched.equality j) (matched.adjacency j)⟩
  · have distinct i : x ≠ xs i := fun equal => repetition ⟨i, equal⟩
    let profile (i : Fin n) : Bool := decide (G.Adj x (xs i))
    have allowed i : outcomeAllowed (labelG x) (labelH (ys i)) (profile i) := by
      rw [← matched.labels i]
      exact existing.2 x (xs i) (distinct i)
    have consistent i j (equal : ys i = ys j) : profile i = profile j := by
      have equal' := (matched.equality i j).mpr equal
      simp only [profile, equal']
    obtain ⟨y, fresh, label_eq, adjacency⟩ :=
      respond hBudget ys (labelG x) profile (existing.1 x) allowed consistent
    refine ⟨y, matched.append label_eq.symm ?_ ?_⟩
    · exact fun i => iff_of_false (distinct i) (fresh i)
    · intro i
      simpa only [profile, decide_eq_true_eq] using (adjacency i).symm

theorem backAndForth_of_extensions {G : SimpleGraph V} {H : SimpleGraph U}
    {labelG : V → C} {labelH : U → C} {labelAllowed : C → Prop}
    {outcomeAllowed : C → C → Bool → Prop} {budget : ℕ}
    (supportG : OnSupport G labelG labelAllowed outcomeAllowed)
    (supportH : OnSupport H labelH labelAllowed outcomeAllowed)
    (extendG : ExtendsPatterns G labelG labelAllowed outcomeAllowed budget)
    (extendH : ExtendsPatterns H labelH labelAllowed outcomeAllowed budget) :
    BackAndForth G H labelG labelH budget := by
  intro n hBudget xs ys matched
  refine ⟨answer_from supportG extendH hBudget matched, ?_⟩
  intro y
  obtain ⟨x, h⟩ := answer_from supportH extendG hBudget matched.reverse y
  exact ⟨x, h.reverse⟩

def quantifierDepth : {n : ℕ} → Language.graph.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp left right => max (quantifierDepth left) (quantifierDepth right)
  | _, .all body => quantifierDepth body + 1

private def termIndex {n : ℕ} :
    Language.graph.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl h) => nomatch h
  | .func f _ => nomatch f

private theorem term_value (G : SimpleGraph V) {n : ℕ} (xs : Fin n → V)
    (t : Language.graph.Term (Empty ⊕ Fin n)) :
    letI := G.structure
    t.realize (Sum.elim default xs) = xs (termIndex t) := by
  cases t with
  | var k =>
    cases k with
    | inl h => exact isEmptyElim h
    | inr i => rfl
  | func f _ => exact isEmptyElim f

private def satisfiesBounded (G : SimpleGraph V) {n : ℕ}
    (φ : Language.graph.BoundedFormula Empty n) (xs : Fin n → V) : Prop :=
  letI := G.structure
  φ.Realize default xs

theorem realize_iff_of_backAndForth {G : SimpleGraph V} {H : SimpleGraph U}
    {labelG : V → C} {labelH : U → C} {budget : ℕ}
    (extend : BackAndForth G H labelG labelH budget) {n : ℕ}
    (φ : Language.graph.BoundedFormula Empty n) {xs : Fin n → V} {ys : Fin n → U}
    (within : n + quantifierDepth φ ≤ budget) (matched : Matches G H labelG labelH xs ys) :
    satisfiesBounded G φ xs ↔ satisfiesBounded H φ ys := by
  induction φ with
  | falsum => rfl
  | equal s t =>
    change
      (letI := G.structure; s.realize (Sum.elim default xs) = t.realize (Sum.elim default xs)) ↔
      (letI := H.structure; s.realize (Sum.elim default ys) = t.realize (Sum.elim default ys))
    simpa only [term_value G, term_value H] using matched.equality (termIndex s) (termIndex t)
  | rel r ts =>
    cases r
    change
      (letI := G.structure
       G.Adj ((ts 0).realize (Sum.elim default xs)) ((ts 1).realize (Sum.elim default xs))) ↔
      (letI := H.structure
       H.Adj ((ts 0).realize (Sum.elim default ys)) ((ts 1).realize (Sum.elim default ys)))
    simpa only [term_value G, term_value H] using
      matched.adjacency (termIndex (ts 0)) (termIndex (ts 1))
  | @imp n left right leftIH rightIH =>
    change n + max (quantifierDepth left) (quantifierDepth right) ≤ budget at within
    have hLeft := leftIH (le_trans (Nat.add_le_add_left (le_max_left _ _) n) within) matched
    have hRight := rightIH (le_trans (Nat.add_le_add_left (le_max_right _ _) n) within) matched
    change
      (satisfiesBounded G left xs → satisfiesBounded G right xs) ↔
      (satisfiesBounded H left ys → satisfiesBounded H right ys)
    exact ⟨fun h a => hRight.mp (h (hLeft.mpr a)), fun h a => hRight.mpr (h (hLeft.mp a))⟩
  | @all n body bodyIH =>
    change n + (quantifierDepth body + 1) ≤ budget at within
    have hBody : (n + 1) + quantifierDepth body ≤ budget := by omega
    obtain ⟨forth, back⟩ := extend (show n < budget by omega) matched
    change
      (∀ x, satisfiesBounded G body (Fin.snoc xs x)) ↔
      (∀ y, satisfiesBounded H body (Fin.snoc ys y))
    constructor
    · intro h y
      obtain ⟨x, matched'⟩ := back y
      exact (bodyIH hBody matched').mp (h x)
    · intro h x
      obtain ⟨y, matched'⟩ := forth x
      exact (bodyIH hBody matched').mpr (h y)

/-- A budget at least the quantifier depth determines the sentence's truth value. -/
theorem sentence_agrees {G : SimpleGraph V} {H : SimpleGraph U} {labelG : V → C}
    {labelH : U → C} {budget : ℕ}
    (extend : BackAndForth G H labelG labelH budget)
    (sentence : Language.graph.Sentence) (within : quantifierDepth sentence ≤ budget) :
    (letI := G.structure; Language.Sentence.Realize V sentence) ↔
    (letI := H.structure; Language.Sentence.Realize U sentence) := by
  let xs : Fin 0 → V := default
  let ys : Fin 0 → U := default
  have matched : Matches G H labelG labelH xs ys :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact realize_iff_of_backAndForth extend sentence (by simpa using within) matched

end StochasticBlockLogic


namespace StochasticBlockProbability

open scoped BigOperators Topology
open Filter

variable {I : Type*} {State : I → Type*} [Fintype I] [∀ i, Fintype (State i)]

/-- Probability of no success for a finite independent family. -/
theorem no_success_factorizes (weight : (i : I) → State i → ℝ)
    (success : (i : I) → State i → Prop) :
    letI := Classical.propDecidable
    (∑ config : (i : I) → State i,
      if ∀ i, ¬ success i (config i) then (∏ i, weight i (config i)) else 0) =
      ∏ i, ∑ value : State i, if success i value then 0 else weight i value := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro config _
  by_cases usesNone : ∀ i, ¬ success i (config i)
  · rw [if_pos usesNone]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_neg (usesNone i)]
  · rw [if_neg usesNone]
    have someSuccess : ∃ i, success i (config i) := by
      by_contra h
      exact usesNone (fun i hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := someSuccess
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)

theorem no_success_le_pow (weight : (i : I) → State i → ℝ)
    (success : (i : I) → State i → Prop) (q : ℝ)
    (nonnegative : ∀ i v, 0 ≤ weight i v)
    (normalized : ∀ i, ∑ value : State i, weight i value = 1)
    (lower : letI := Classical.propDecidable
      ∀ i, q ≤ (∑ value : State i, if success i value then weight i value else 0)) :
    letI := Classical.propDecidable
    (∑ config : (i : I) → State i,
      if ∀ i, ¬ success i (config i) then (∏ i, weight i (config i)) else 0) ≤
      (1 - q) ^ Fintype.card I := by
  classical
  rw [no_success_factorizes weight success]
  have split i :
      (∑ value : State i, if success i value then 0 else weight i value) +
        (∑ value : State i, if success i value then weight i value else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← normalized i]
    apply Finset.sum_congr rfl
    intro value _
    by_cases h : success i value <;> simp [h]
  calc
    _ ≤ ∏ _i : I, (1 - q) := by
      apply Finset.prod_le_prod
      · intro i _
        apply Finset.sum_nonneg
        intro value _
        split
        · exact le_rfl
        · exact nonnegative i value
      · intro i _
        linarith [split i, lower i]
    _ = _ := by simp

/-- An exponential with strictly subunit positive base dominates any fixed polynomial. -/
theorem polynomial_mul_shifted_geometric (degree shift : ℕ) {r : ℝ}
    (positive : 0 < r) (subunit : r < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ degree * r ^ (n - shift)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one degree positive.le subunit).mul_const
    (r ^ shift)⁻¹
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop shift] with n hn
  rw [pow_sub₀ r (ne_of_gt positive) hn, mul_assoc]

section FiniteEventMass

variable {Ω : Type*} [Fintype Ω]

/-- The weight of an event in a finite sample space. -/
noncomputable def eventMass (weight : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then weight x else 0

theorem eventMass_nonneg (weight : Ω → ℝ) (h : ∀ x, 0 ≤ weight x) (event : Ω → Prop) :
    0 ≤ eventMass weight event := by
  classical
  unfold eventMass
  exact Finset.sum_nonneg (fun x _ => by split <;> simp [h x])

theorem eventMass_mono (weight : Ω → ℝ) (h : ∀ x, 0 ≤ weight x)
    {event larger : Ω → Prop} (includes : ∀ x, event x → larger x) :
    eventMass weight event ≤ eventMass weight larger := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases he : event x
  · simp [he, includes x he]
  · simp [he, apply_ite, h x]

theorem eventMass_complement (weight : Ω → ℝ) (event : Ω → Prop) :
    eventMass weight event + eventMass weight (fun x => ¬ event x) = ∑ x, weight x := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : event x <;> simp [he]

theorem eventMass_union_bound (weight : Ω → ℝ) (h : ∀ x, 0 ≤ weight x)
    (event : I → Ω → Prop) :
    eventMass weight (fun x => ∃ i, event i x) ≤ ∑ i, eventMass weight (event i) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases any : ∃ i, event i x
  · rw [if_pos any]
    obtain ⟨i, hi⟩ := any
    have bound := Finset.single_le_sum
      (f := fun j => if event j x then weight x else 0)
      (fun j _ => by split <;> simp [h x]) (Finset.mem_univ i)
    simpa only [if_pos hi] using bound
  · rw [if_neg any]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [h x])

theorem exists_event_of_complement_mass_lt_one (weight : Ω → ℝ) (event : Ω → Prop)
    (normalized : (∑ x, weight x) = 1)
    (bound : eventMass weight (fun x => ¬ event x) < 1) :
    ∃ x, event x := by
  classical
  by_contra h
  have massEquals : eventMass weight (fun x => ¬ event x) = 1 := by
    rw [← normalized]
    unfold eventMass
    apply Finset.sum_congr rfl
    intro x _
    simp [show ¬ event x from fun hx => h ⟨x, hx⟩]
  rw [massEquals] at bound
  exact (lt_irrefl (1 : ℝ)) bound

end FiniteEventMass

/-- If the sentence has a common truth value apart from events of vanishing mass, its
probability tends to zero or one. -/
theorem tendsto_eventMass_of_agreement {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (weight : (n : ℕ) → Ω n → ℝ) (event bad : (n : ℕ) → Ω n → Prop) (truth : Prop)
    (nonnegative : ∀ n x, 0 ≤ weight n x) (normalized : ∀ n, (∑ x, weight n x) = 1)
    (agrees : ∀ n x, ¬ bad n x → (event n x ↔ truth))
    (rare : Tendsto (fun n => eventMass (weight n) (bad n)) atTop (𝓝 0)) :
    Tendsto (fun n => eventMass (weight n) (event n)) atTop (𝓝 0) ∨
      Tendsto (fun n => eventMass (weight n) (event n)) atTop (𝓝 1) := by
  classical
  by_cases isTrue : truth
  · right
    have falseRare : Tendsto (fun n => eventMass (weight n) (fun x => ¬ event n x)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => eventMass_nonneg (weight n) (nonnegative n) _) _ rare
      intro n
      apply eventMass_mono (weight n) (nonnegative n)
      intro x hx
      by_contra avoidsBad
      exact hx ((agrees n x avoidsBad).mpr isTrue)
    have towardOne := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub falseRare
    rw [sub_zero] at towardOne
    refine towardOne.congr (fun n => ?_)
    linarith [eventMass_complement (weight n) (event n), normalized n]
  · left
    apply squeeze_zero (fun n => eventMass_nonneg (weight n) (nonnegative n) _) _ rare
    intro n
    apply eventMass_mono (weight n) (nonnegative n)
    intro x hx
    by_contra avoidsBad
    exact isTrue ((agrees n x avoidsBad).mp hx)

end StochasticBlockProbability


namespace StochasticBlockProbability

open scoped BigOperators

/-- An extension pattern chooses a tuple, the new block, and one adjacency flag per coordinate. -/
abbrev Pattern (n k budget : ℕ) :=
  Σ length : Fin budget, (Fin length.val → Fin n) × Fin k × (Fin length.val → Bool)

theorem patternCount_le {n k budget : ℕ} (nonempty : 0 < n) :
    Fintype.card (Pattern n k budget) ≤ budget * k * (2 * n) ^ budget := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ ∑ _length : Fin budget, k * (2 * n) ^ budget := by
      apply Finset.sum_le_sum
      intro length _
      calc
        _ = k * (2 * n) ^ (length : ℕ) := by rw [mul_pow]; ac_rfl
        _ ≤ k * (2 * n) ^ budget := by
          exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by omega) length.isLt.le)
    _ = _ := by simp [mul_assoc]

/-- A finite list of probabilities has a positive lower bound on its positive entries. -/
theorem positive_values_have_lower_bound {T : Type*} [Fintype T] (values : T → ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∀ t, 0 < values t → a ≤ values t := by
  classical
  have aux (s : Finset T) :
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∀ t ∈ s, 0 < values t → a ≤ values t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1 / 2, by norm_num, le_rfl, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨a, positive, bounded, covers⟩ := ih
      by_cases hp : 0 < values t
      · refine ⟨min a (values t), lt_min positive hp, (min_le_left _ _).trans bounded, ?_⟩
        intro i hi hiPos
        rcases Finset.mem_insert.mp hi with rfl | inRest
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (covers i inRest hiPos)
      · refine ⟨a, positive, bounded, ?_⟩
        intro i hi hiPos
        rcases Finset.mem_insert.mp hi with rfl | inRest
        · exact (hp hiPos).elim
        · exact covers i inRest hiPos
  obtain ⟨a, ha, hu, givesBound⟩ := aux Finset.univ
  exact ⟨a, ha, hu, fun t => givesBound t (Finset.mem_univ t)⟩

end StochasticBlockProbability


namespace StochasticBlockProbability

open scoped BigOperators Classical
open Set

/-- Coordinates outside the image of the given selection. -/
abbrev OmittedCoordinates {J E : Type*} (j : J ↪ E) := {e : E // e ∉ range j}

private noncomputable def coordinateEquiv {J E : Type*} (j : J ↪ E) :
    J ⊕ OmittedCoordinates j ≃ E :=
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun e => e ∈ range j))

private noncomputable def splitConfigurations {J E A : Type*} (j : J ↪ E) :
    (E → A) ≃ (J → A) × (OmittedCoordinates j → A) :=
  (Equiv.arrowCongr (coordinateEquiv j).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow J (OmittedCoordinates j) A)

/-- In a finite product mass, coordinates outside the selection can be summed out
when their individual mass is one. The payoff can depend arbitrarily on the selection. -/
theorem sum_selected_coordinates {J E A : Type*} [Fintype J] [Fintype E] [Fintype A]
    (j : J ↪ E) (w : E → A → ℝ)
    (normalized : ∀ e : OmittedCoordinates j, (∑ a : A, w e.val a) = 1)
    (payoff : (J → A) → ℝ) :
    (∑ f : E → A, (∏ e : E, w e (f e)) * payoff (f ∘ j)) =
      ∑ g : J → A, (∏ i : J, w (j i) (g i)) * payoff g := by
  have omitted :
      (∑ g : OmittedCoordinates j → A, ∏ e : OmittedCoordinates j, w e.val (g e)) = 1 := by
    calc
      _ = ∏ e : OmittedCoordinates j, ∑ a : A, w e.val a :=
        (Fintype.prod_sum (fun (e : OmittedCoordinates j) (a : A) => w e.val a)).symm
      _ = 1 := by simp only [normalized, Finset.prod_const_one]
  calc
    _ = ∑ x : (J → A) × (OmittedCoordinates j → A),
        ((∏ i : J, w (j i) (x.1 i)) * payoff x.1) *
          ∏ e : OmittedCoordinates j, w e.val (x.2 e) := by
      refine Fintype.sum_equiv (splitConfigurations j) _ _ (fun f => ?_)
      rw [← Equiv.prod_comp (coordinateEquiv j) (fun e => w e (f e)), Fintype.prod_sum_type]
      exact mul_right_comm _ _ _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro g _
      change (∑ y : OmittedCoordinates j → A,
        ((∏ i : J, w (j i) (g i)) * payoff g) * (∏ e : OmittedCoordinates j, w e.val (y e))) = _
      rw [← Finset.mul_sum, omitted, mul_one]

/-- The inside is the set of distinct vertices that occur in the tuple. -/
abbrev TupleInside {I V : Type*} (xs : I → V) := range xs

/-- The outside consists of possible witnesses for an extension of the tuple. -/
abbrev TupleOutside {I V : Type*} (xs : I → V) := {v : V // v ∉ range xs}

private theorem outside_ne_inside {I V : Type*} {xs : I → V}
    (v : TupleOutside xs) (t : TupleInside xs) : v.val ≠ t.val :=
  fun h => v.property (h.symm ▸ t.property)

private def sortedStarPair {I V : Type*} [LinearOrder V] (xs : I → V)
    (x : TupleOutside xs × TupleInside xs) : {e : V × V // e.1 < e.2} :=
  if h : x.1.val < x.2.val then ⟨(x.1.val, x.2.val), h⟩
  else ⟨(x.2.val, x.1.val), lt_of_le_of_ne (le_of_not_gt h) (outside_ne_inside x.1 x.2).symm⟩

/-- Each outside vertex indexes a disjoint star of edges to the tuple's distinct vertices. -/
noncomputable def starEdgeEmbedding {I V : Type*} [LinearOrder V] (xs : I → V) :
    TupleOutside xs × TupleInside xs ↪ {e : V × V // e.1 < e.2} where
  toFun := sortedStarPair xs
  inj' := by
    intro x y h
    have hpair := congrArg (fun e : {e : V × V // e.1 < e.2} => e.val) h
    by_cases hx : x.1.val < x.2.val <;> by_cases hy : y.1.val < y.2.val
    · simp only [sortedStarPair, dif_pos hx, dif_pos hy] at hpair
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
    · simp only [sortedStarPair, dif_pos hx, dif_neg hy] at hpair
      exact (outside_ne_inside x.1 y.2 (congrArg Prod.fst hpair)).elim
    · simp only [sortedStarPair, dif_neg hx, dif_pos hy] at hpair
      exact (outside_ne_inside x.1 y.2 (congrArg Prod.snd hpair)).elim
    · simp only [sortedStarPair, dif_neg hx, dif_neg hy] at hpair
      exact Prod.ext (Subtype.ext (congrArg Prod.snd hpair)) (Subtype.ext (congrArg Prod.fst hpair))

/-- Integrating independently sampled outside labels turns the product of their
conditional failure factors into a power. Here `profileMass` only depends on the
already-fixed inside labels and the requested kind. -/
theorem sum_star_label_failures {O C : Type*} [Fintype O] [Fintype C]
    (p : C → ℝ) (hp : (∑ c, p c) = 1) (kind : C) (profileMass : ℝ) :
    (∑ labels : O → C, ∏ v : O, p (labels v) *
      (1 - if labels v = kind then profileMass else 0)) =
        (1 - p kind * profileMass) ^ Fintype.card O := by
  have oneVertex :
      (∑ c : C, p c * (1 - if c = kind then profileMass else 0)) =
        1 - p kind * profileMass := by
    have term (c : C) : p c * (1 - if c = kind then profileMass else 0) =
        p c - (if c = kind then p kind * profileMass else 0) := by
      by_cases hc : c = kind
      · subst c
        simp [mul_sub]
      · simp [hc]
    simp_rw [term]
    rw [Finset.sum_sub_distrib, hp, Fintype.sum_ite_eq']
  calc
    _ = ∏ _v : O, ∑ c : C, p c * (1 - if c = kind then profileMass else 0) :=
      (Fintype.prod_sum (fun (_ : O) (c : C) =>
        p c * (1 - if c = kind then profileMass else 0))).symm
    _ = _ := by simp only [oneVertex, Finset.prod_const, Finset.card_univ]

end StochasticBlockProbability

/-!
To apply these lemmas to `sampleWeight`, fix the tuple labels first and do the
following at each full label assignment.

* Reindex graphs by `graphEquiv` and use `starEdgeEmbedding xs` in
  `sum_selected_coordinates`. Its omitted coordinates include the inside-inside
  and outside-outside edges. For each edge, its two Boolean outcome weights sum
  to one. The payoff is the zero-one indicator that no outside vertex witnesses
  the profile. For an outside/inside pair, `graphEquiv` reads the desired adjacency
  by splitting on the endpoint order and using graph symmetry in the reversed case.
  The edge weight can also be oriented with the outside vertex first by symmetry of W.

* Curry the remaining bit configurations using `Equiv.curry`, then use
  `Fintype.prod_prod_type` to group the remaining edge factors by outside vertex.
  Apply `no_success_factorizes` to the individual stars. A compatible tuple profile
  descends to `TupleInside xs` by choosing a preimage of each inside vertex and
  using the hypothesis that equal tuple vertices have equal prescribed outcomes.
  At outside vertex v, a star succeeds precisely when its label is the requested
  kind and its bits are the chosen profile. The latter event singles out one
  configuration of the star, so its mass is the product of the prescribed edge
  outcome weights for that profile.

* Use `Equiv.sumCompl (fun v => v ∈ Set.range xs)` and
  `Equiv.sumArrowEquivProdArrow` to reindex full label assignments by inside labels
  and outside labels. The label product splits by `Fintype.prod_sum_type`. For each
  choice of inside labels, `sum_star_label_failures` sums the outside labels and
  gives the desired power with success probability
  `p kind * profileMass`, multiplied by the fixed inside-label mass.
-/


namespace StochasticBlockProbability

open scoped BigOperators Topology
open Filter
open StochasticBlockLogic

abbrev SBMSample (n k : ℕ) := (Fin n → Fin k) × SimpleGraph (Fin n)

noncomputable def sampleEventWeight {k n : ℕ} (p : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ) (x : SBMSample n k) : ℝ :=
  OMA.S_mo_460186.sampleWeight p W x.1 x.2

def outcomeAllowed {k : ℕ} (W : Fin k → Fin k → ℝ) (c d : Fin k) (b : Bool) : Prop :=
  if b then 0 < W c d else W c d < 1

def sampleGood {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (budget : ℕ) (x : SBMSample n k) : Prop :=
  OnSupport x.2 x.1 (fun c => 0 < p c) (outcomeAllowed W) ∧
    ExtendsPatterns x.2 x.1 (fun c => 0 < p c) (outcomeAllowed W) budget

theorem sampleEventWeight_nonnegative {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hW : ∀ c d, W c d ∈ Set.Icc (0 : ℝ) 1) (x : SBMSample n k) :
    0 ≤ sampleEventWeight p W x := by
  classical
  unfold sampleEventWeight OMA.S_mo_460186.sampleWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun v _ => hp (x.1 v))
  · apply Finset.prod_nonneg
    intro e _
    split
    · exact (hW (x.1 e.1) (x.1 e.2)).1
    · exact sub_nonneg.mpr (hW (x.1 e.1) (x.1 e.2)).2

theorem sum_sampleEventWeight {k n : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (normalized : (∑ i, p i) = 1) : (∑ x : SBMSample n k, sampleEventWeight p W x) = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  exact sum_sampleMass p W normalized

theorem eventMass_sentence {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (sentence : FirstOrder.Language.graph.Sentence) (n : ℕ) :
    eventMass (sampleEventWeight p W : SBMSample n k → ℝ)
      (fun x => OMA.S_mo_460186.satisfies x.2 sentence) =
      OMA.S_mo_460186.sentenceProbability p W sentence n := by
  classical
  unfold eventMass OMA.S_mo_460186.sentenceProbability
  rw [Fintype.sum_prod_type]
  rfl

/-- A uniform exponentially small pattern-failure bound implies the stated zero-one law. -/
theorem zero_one_of_good_sample_bound {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ c, 0 ≤ p c) (normalized : (∑ i, p i) = 1)
    (hW : ∀ c d, W c d ∈ Set.Icc (0 : ℝ) 1)
    (sentence : FirstOrder.Language.graph.Sentence) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (bound : let d := quantifierDepth sentence
      ∀ n : ℕ, 0 < n →
        eventMass (sampleEventWeight p W : SBMSample n k → ℝ) (fun x => ¬ sampleGood p W d x) ≤
          ((d : ℝ) * (k : ℝ) * (2 : ℝ) ^ d) * ((n : ℝ) ^ d * r ^ (n - d))) :
    Tendsto (fun n : ℕ => OMA.S_mo_460186.sentenceProbability p W sentence (n + 1))
      atTop (𝓝 0) ∨
    Tendsto (fun n : ℕ => OMA.S_mo_460186.sentenceProbability p W sentence (n + 1))
      atTop (𝓝 1) := by
  classical
  let d := quantifierDepth sentence
  let Ω (n : ℕ) := SBMSample (n + 1) k
  let weight (n : ℕ) : Ω n → ℝ := sampleEventWeight p W
  let bad (n : ℕ) (x : Ω n) : Prop := ¬ sampleGood p W d x
  let event (n : ℕ) (x : Ω n) : Prop := OMA.S_mo_460186.satisfies x.2 sentence
  have positive n x : 0 ≤ weight n x := sampleEventWeight_nonnegative p W hp hW x
  have total n : (∑ x, weight n x) = 1 := sum_sampleEventWeight p W normalized
  let constant := (d : ℝ) * (k : ℝ) * (2 : ℝ) ^ d
  have limit : Tendsto (fun n : ℕ => constant * ((n : ℝ) ^ d * r ^ (n - d))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (polynomial_mul_shifted_geometric d d hr0 hr1).const_mul constant
  have rare : Tendsto (fun n => eventMass (weight n) (bad n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => eventMass_nonneg (weight n) (positive n) (bad n)) _ 
      (limit.comp (tendsto_add_atTop_nat 1))
    intro n
    exact bound (n + 1) (Nat.succ_pos n)
  have eventuallySmall : ∀ᶠ n in atTop, eventMass (weight n) (bad n) < 1 :=
    rare.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨referenceSize, small⟩ := eventuallySmall.exists
  obtain ⟨reference, referenceGood⟩ :=
    exists_event_of_complement_mass_lt_one (weight referenceSize) (sampleGood p W d)
      (total referenceSize) small
  have agrees n (x : Ω n) (h : ¬ bad n x) : event n x ↔ event referenceSize reference := by
    have good : sampleGood p W d x := not_not.mp h
    exact sentence_agrees
      (backAndForth_of_extensions good.1 referenceGood.1 good.2 referenceGood.2) sentence le_rfl
  have decisive :=
    tendsto_eventMass_of_agreement weight event bad (event referenceSize reference)
      positive total agrees rare
  have identify : (fun n => eventMass (weight n) (event n)) =
      (fun n : ℕ => OMA.S_mo_460186.sentenceProbability p W sentence (n + 1)) := by
    funext n
    exact eventMass_sentence p W sentence (n + 1)
  rw [identify] at decisive
  exact decisive

end StochasticBlockProbability


namespace StochasticBlockProbability

open scoped BigOperators Classical

/-- Weight of one Bernoulli outcome. -/
def outcomeMass (r : ℝ) (choice : Bool) : ℝ := if choice then r else 1 - r

private theorem sum_outcomeMass (r : ℝ) : (∑ b : Bool, outcomeMass r b) = 1 := by
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton]
  change r + (1 - r) = 1
  rw [add_comm, sub_add_cancel]

/-- A tuple profile determines one bit for each distinct inside vertex. -/
noncomputable def descendProfile {m n : ℕ} (xs : Fin m → Fin n)
    (profile : Fin m → Bool) (t : TupleInside xs) : Bool :=
  profile (Classical.choose t.property)

theorem descendProfile_apply {m n : ℕ} (xs : Fin m → Fin n) (profile : Fin m → Bool)
    (consistent : ∀ i j, xs i = xs j → profile i = profile j) (i : Fin m) :
    descendProfile xs profile (⟨xs i, ⟨i, rfl⟩⟩ : TupleInside xs) = profile i := by
  unfold descendProfile
  have occurrence : ∃ j, xs j = xs i := ⟨i, rfl⟩
  exact consistent _ i (Classical.choose_spec occurrence)

/-- The extension event with the tuple written as in `ExtendsPatterns`. -/
def HasWitness {k m n : ℕ} (xs : Fin m → Fin n) (profile : Fin m → Bool)
    (kind : Fin k) (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, (∀ i, v ≠ xs i) ∧ label v = kind ∧
    ∀ i, G.Adj v (xs i) ↔ profile i = true

private theorem star_endpoints {m n : ℕ} (xs : Fin m → Fin n)
    (v : TupleOutside xs) (t : TupleInside xs) :
    (starEdgeEmbedding xs (v, t)).val =
      if v.val < t.val then (v.val, t.val) else (t.val, v.val) := by
  have unequal : t.val ≠ v.val := fun h => v.property (h ▸ t.property)
  change (if h : v.val < t.val then (⟨(v.val, t.val), h⟩ : UpperPairs n)
    else ⟨(t.val, v.val), lt_of_le_of_ne (le_of_not_gt h) unequal⟩).val = _
  by_cases h : v.val < t.val <;> simp [h]

private theorem read_star {m n : ℕ} (xs : Fin m → Fin n) (G : SimpleGraph (Fin n))
    (v : TupleOutside xs) (t : TupleInside xs) :
    graphEquiv n G (starEdgeEmbedding xs (v, t)) = decide (G.Adj v.val t.val) := by
  change decide (G.Adj (starEdgeEmbedding xs (v, t)).val.1
    (starEdgeEmbedding xs (v, t)).val.2) = _
  rw [star_endpoints]
  by_cases h : v.val < t.val
  · simp [h]
  · simp [h, G.adj_comm t.val v.val]

private theorem hasWitness_iff_star {k m n : ℕ} (xs : Fin m → Fin n)
    (profile : Fin m → Bool) (consistent : ∀ i j, xs i = xs j → profile i = profile j)
    (kind : Fin k) (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) :
    HasWitness xs profile kind label G ↔
      ∃ v : TupleOutside xs, label v.val = kind ∧
        (fun t : TupleInside xs => graphEquiv n G (starEdgeEmbedding xs (v, t))) =
          descendProfile xs profile := by
  constructor
  · rintro ⟨v, outside, rightKind, realized⟩
    let v' : TupleOutside xs := ⟨v, fun ⟨i, hi⟩ => outside i hi.symm⟩
    refine ⟨v', rightKind, ?_⟩
    funext t
    rw [read_star]
    change decide (G.Adj v t.val) = profile (Classical.choose t.property)
    have h := realized (Classical.choose t.property)
    rw [Classical.choose_spec t.property] at h
    cases hb : profile (Classical.choose t.property) <;> simp_all
  · rintro ⟨v, rightKind, realized⟩
    refine ⟨v.val, fun i h => v.property ⟨i, h.symm⟩, rightKind, ?_⟩
    intro i
    have hi := congrFun realized (⟨xs i, ⟨i, rfl⟩⟩ : TupleInside xs)
    change graphEquiv n G (starEdgeEmbedding xs (v, ⟨xs i, ⟨i, rfl⟩⟩)) =
      descendProfile xs profile ⟨xs i, ⟨i, rfl⟩⟩ at hi
    rw [read_star, descendProfile_apply xs profile consistent i] at hi
    rw [← hi]
    simp

private noncomputable def graphPart {k n : ℕ} (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) : ℝ :=
  ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
    if G.Adj e.1 e.2 then W (label e.1) (label e.2) else 1 - W (label e.1) (label e.2)

private def edgeWeights {k n : ℕ} (W : Fin k → Fin k → ℝ) (label : Fin n → Fin k)
    (e : UpperPairs n) (b : Bool) : ℝ :=
  outcomeMass (W (label e.val.1) (label e.val.2)) b

private theorem graphPart_bits {k n : ℕ} (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) (G : SimpleGraph (Fin n)) :
    graphPart W label G = ∏ e : UpperPairs n, edgeWeights W label e (graphEquiv n G e) := by
  calc
    _ = ∏ e : UpperPairs n,
        if G.Adj e.val.1 e.val.2 then W (label e.val.1) (label e.val.2)
        else 1 - W (label e.val.1) (label e.val.2) :=
      Finset.prod_subtype _ (fun e => by simp) _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      change _ = outcomeMass (W (label e.val.1) (label e.val.2))
        (decide (G.Adj e.val.1 e.val.2))
      by_cases h : G.Adj e.val.1 e.val.2 <;> simp [h, outcomeMass]

private theorem edgeWeights_star {k m n : ℕ} (xs : Fin m → Fin n)
    (W : Fin k → Fin k → ℝ) (symmetric : ∀ i j, W i j = W j i)
    (label : Fin n → Fin k) (v : TupleOutside xs) (t : TupleInside xs) (b : Bool) :
    edgeWeights W label (starEdgeEmbedding xs (v, t)) b =
      outcomeMass (W (label v.val) (label t.val)) b := by
  unfold edgeWeights
  rw [star_endpoints]
  by_cases h : v.val < t.val
  · simp [h]
  · simp [h, symmetric (label t.val) (label v.val)]

private theorem sum_star_failure {T : Type*} [Fintype T] {k : ℕ}
    (W : Fin k → Fin k → ℝ) (kind c : Fin k) (inner : T → Fin k) (β : T → Bool) :
    (∑ b : T → Bool, if c = kind ∧ b = β then 0
      else (∏ t : T, outcomeMass (W c (inner t)) (b t))) =
        1 - if c = kind then (∏ t : T, outcomeMass (W kind (inner t)) (β t)) else 0 := by
  let w : (T → Bool) → ℝ := fun b => ∏ t : T, outcomeMass (W c (inner t)) (b t)
  have total : (∑ b : T → Bool, w b) = 1 := by
    calc
      _ = ∏ t : T, ∑ b : Bool, outcomeMass (W c (inner t)) b :=
        (Fintype.prod_sum (fun (t : T) (b : Bool) => outcomeMass (W c (inner t)) b)).symm
      _ = 1 := by simp only [sum_outcomeMass, Finset.prod_const_one]
  change (∑ b : T → Bool, if c = kind ∧ b = β then 0 else w b) = _
  by_cases h : c = kind
  · subst c
    simp only [eq_self, true_and, if_true]
    have partition :
        (∑ b : T → Bool, if b = β then 0 else w b) +
        (∑ b : T → Bool, if b = β then w b else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← total]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b = β <;> simp [hb]
    rw [Fintype.sum_ite_eq'] at partition
    exact eq_sub_of_add_eq partition
  · simp only [h, false_and, if_false, total, sub_zero]

set_option maxHeartbeats 1500000 in
/-- At fixed full labels, each outside vertex contributes its own failure factor. -/
private theorem graphPart_no_witness {k m n : ℕ} (xs : Fin m → Fin n)
    (profile : Fin m → Bool) (consistent : ∀ i j, xs i = xs j → profile i = profile j)
    (W : Fin k → Fin k → ℝ) (symmetric : ∀ i j, W i j = W j i)
    (kind : Fin k) (label : Fin n → Fin k) :
    (∑ G : SimpleGraph (Fin n),
      if ¬ HasWitness xs profile kind label G then graphPart W label G else 0) =
      ∏ v : TupleOutside xs, (1 - if label v.val = kind then
        (∏ t : TupleInside xs, outcomeMass (W kind (label t.val)) (descendProfile xs profile t))
        else 0) := by
  let T := TupleInside xs
  let O := TupleOutside xs
  -- Match the choices used by the generic finite-product lemmas.
  letI : DecidableEq (UpperPairs n) := Classical.decEq _
  letI : DecidableEq O := Classical.decEq _
  letI : DecidableEq T := Classical.decEq _
  letI : DecidableEq (O × T) := Classical.decEq _
  let j : O × T ↪ UpperPairs n := starEdgeEmbedding xs
  let β : T → Bool := descendProfile xs profile
  let s : O → (T → Bool) → Prop := fun v b => label v.val = kind ∧ b = β
  let indicator : (O × T → Bool) → ℝ := fun b =>
    if ∀ v : O, ¬ s v (fun t => b (v, t)) then 1 else 0
  let w : O → (T → Bool) → ℝ := fun v b =>
    ∏ t : T, outcomeMass (W (label v.val) (label t.val)) (b t)
  calc
    _ = ∑ bits : UpperPairs n → Bool,
        (∏ e : UpperPairs n, edgeWeights W label e (bits e)) * indicator (bits ∘ j) := by
      refine Fintype.sum_equiv (graphEquiv n) _ _ (fun G => ?_)
      rw [graphPart_bits]
      have h :
          ¬ HasWitness xs profile kind label G ↔
            ∀ v : O, ¬ s v (fun t => ((graphEquiv n G) ∘ j) (v, t)) := by
        rw [hasWitness_iff_star xs profile consistent kind label G]
        exact not_exists
      by_cases hfail : ¬ HasWitness xs profile kind label G
      · simp only [indicator, if_pos hfail, if_pos (h.mp hfail), mul_one]
      · simp only [indicator, if_neg hfail, if_neg (fun h' => hfail (h.mpr h')), mul_zero]
    _ = ∑ b : O × T → Bool, (∏ a : O × T, edgeWeights W label (j a) (b a)) * indicator b :=
      sum_selected_coordinates j (edgeWeights W label) (fun e => sum_outcomeMass _) indicator
    _ = ∑ config : O → (T → Bool),
        @ite ℝ (∀ v : O, ¬ s v (config v)) (Classical.propDecidable _)
          (∏ v : O, w v (config v)) 0 := by
      refine Fintype.sum_equiv (Equiv.curry O T Bool) _ _ (fun b => ?_)
      rw [Fintype.prod_prod_type]
      have starProducts :
          (∏ v : O, ∏ t : T, edgeWeights W label (j (v, t)) (b (v, t))) =
            ∏ v : O, w v (fun t => b (v, t)) := by
        apply Finset.prod_congr rfl
        intro v _
        apply Finset.prod_congr rfl
        intro t _
        exact edgeWeights_star xs W symmetric label v t (b (v, t))
      rw [starProducts]
      change _ = @ite ℝ (∀ v : O, ¬ s v (fun t => b (v, t))) (Classical.propDecidable _)
        (∏ v : O, w v (fun t => b (v, t))) 0
      by_cases h : ∀ v : O, ¬ s v (fun t => b (v, t))
      · simp only [indicator, if_pos h, mul_one]
      · simp only [indicator, if_neg h, mul_zero]
    _ = ∏ v : O, ∑ b : T → Bool,
        @ite ℝ (s v b) (Classical.propDecidable _) 0 (w v b) :=
      no_success_factorizes w s
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      calc
        _ = ∑ b : T → Bool, if s v b then 0 else w v b := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases h : s v b
          · simp only [if_pos h]
          · simp only [if_neg h]
        _ = _ := sum_star_failure W kind (label v.val) (fun t : T => label t.val) β

set_option maxHeartbeats 1000000 in
/-- Joint mass of a fixed inside labeling and failure to realize the extension profile. -/
theorem sum_no_witness_fixed_inside {k m n : ℕ} (xs : Fin m → Fin n)
    (profile : Fin m → Bool) (consistent : ∀ i j, xs i = xs j → profile i = profile j)
    (p : Fin k → ℝ) (hp : (∑ i, p i) = 1)
    (W : Fin k → Fin k → ℝ) (symmetric : ∀ i j, W i j = W j i)
    (kind : Fin k) (inside : TupleInside xs → Fin k) :
    (∑ label : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
      if (fun t : TupleInside xs => label t.val) = inside ∧ ¬ HasWitness xs profile kind label G
      then sampleMass p W label G else 0) =
      (∏ t : TupleInside xs, p (inside t)) *
        (1 - p kind * ∏ t : TupleInside xs,
          outcomeMass (W kind (inside t)) (descendProfile xs profile t)) ^
            Fintype.card (TupleOutside xs) := by
  let T := TupleInside xs
  let O := TupleOutside xs
  letI : DecidableEq O := Classical.decEq _
  let e : T ⊕ O ≃ Fin n := Equiv.sumCompl (fun v => v ∈ Set.range xs)
  let splitLabels : (Fin n → Fin k) ≃ (T → Fin k) × (O → Fin k) :=
    (Equiv.arrowCongr e.symm (Equiv.refl (Fin k))).trans
      (Equiv.sumArrowEquivProdArrow T O (Fin k))
  let labelMass : (Fin n → Fin k) → ℝ := fun label => ∏ v : Fin n, p (label v)
  let profileMass : (T → Fin k) → ℝ := fun color =>
    ∏ t : T, outcomeMass (W kind (color t)) (descendProfile xs profile t)
  calc
    _ = ∑ label : Fin n → Fin k,
        if (fun t : T => label t.val) = inside then labelMass label *
          ∏ v : O, (1 - if label v.val = kind then profileMass (fun t : T => label t.val) else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro label _
      by_cases h : (fun t : T => label t.val) = inside
      · rw [if_pos h]
        calc
          _ = ∑ G : SimpleGraph (Fin n), labelMass label *
              (if ¬ HasWitness xs profile kind label G then graphPart W label G else 0) := by
            apply Finset.sum_congr rfl
            intro G _
            by_cases hG : ¬ HasWitness xs profile kind label G
            · rw [if_pos (And.intro h hG), if_pos hG] <;> rfl
            · have impossible : ¬ ((fun t : T => label t.val) = inside ∧
                  ¬ HasWitness xs profile kind label G) := fun both => hG both.2
              rw [if_neg impossible, if_neg hG, mul_zero]
          _ = _ := by
            rw [← Finset.mul_sum, graphPart_no_witness xs profile consistent W symmetric kind label]
      · rw [if_neg h]
        calc
          _ = ∑ _G : SimpleGraph (Fin n), (0 : ℝ) := by
            apply Finset.sum_congr rfl
            intro G _
            have impossible : ¬ ((fun t : T => label t.val) = inside ∧
                ¬ HasWitness xs profile kind label G) := fun both => h both.1
            exact if_neg impossible
          _ = 0 := Finset.sum_const_zero
    _ = ∑ labels : (T → Fin k) × (O → Fin k), if labels.1 = inside then
        (∏ t : T, p (labels.1 t)) * ((∏ v : O, p (labels.2 v)) *
          ∏ v : O, (1 - if labels.2 v = kind then profileMass labels.1 else 0))
        else 0 := by
      refine Fintype.sum_equiv splitLabels _ _ (fun label => ?_)
      have factor : labelMass label =
          (∏ t : T, p (label t.val)) * (∏ v : O, p (label v.val)) := by
        unfold labelMass
        rw [← Equiv.prod_comp e (fun v : Fin n => p (label v)), Fintype.prod_sum_type] <;> rfl
      have insideLabels : (splitLabels label).1 = (fun t : T => label t.val) := rfl
      have outsideLabels : (splitLabels label).2 = (fun v : O => label v.val) := rfl
      rw [insideLabels, outsideLabels, factor, mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      calc
        _ = ∑ labels : O → Fin k, (∏ t : T, p (inside t)) * ((∏ v : O, p (labels v)) *
            ∏ v : O, (1 - if labels v = kind then profileMass inside else 0)) := by
          apply Finset.sum_congr rfl
          intro labels _
          refine (Finset.sum_eq_single inside ?_ ?_).trans ?_
          · intro color _ different
            exact if_neg different
          · intro notMem
            exact (notMem (Finset.mem_univ inside)).elim
          · exact if_pos rfl
        _ = _ := by
          rw [← Finset.mul_sum]
          simp only [← Finset.prod_mul_distrib]
          calc
            _ = (∏ t : T, p (inside t)) * ∑ labels : O → Fin k,
                ∏ v : O, p (labels v) * (1 - @ite ℝ (labels v = kind)
                  (Classical.propDecidable _) (profileMass inside) 0) := by
              apply congrArg (fun x : ℝ => (∏ t : T, p (inside t)) * x)
              apply Finset.sum_congr rfl
              intro labels _
              apply Finset.prod_congr rfl
              intro v _
              by_cases h : labels v = kind
              · simp only [if_pos h]
              · simp only [if_neg h]
            _ = _ := congrArg (fun x : ℝ => (∏ t : T, p (inside t)) * x)
              (sum_star_label_failures (O := O) p hp kind (profileMass inside))

end StochasticBlockProbability


namespace StochasticBlockProbability

open OMA.S_mo_460186 StochasticBlockLogic
open scoped BigOperators Classical

def supportedSample {n k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (sample : SBMSample n k) : Prop :=
  OnSupport sample.2 sample.1 (fun i => 0 < p i) (outcomeAllowed W)

private theorem sampleEventWeight_zero_of_zero_label {n k : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (sample : SBMSample n k)
    (v : Fin n) (hz : p (sample.1 v) = 0) : sampleEventWeight p W sample = 0 := by
  unfold sampleEventWeight sampleWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ v) hz, zero_mul]

private theorem sampleEventWeight_zero_of_zero_edge {n k : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (sample : SBMSample n k)
    {x y : Fin n} (hxy : x < y)
    (hz : (if sample.2.Adj x y then W (sample.1 x) (sample.1 y)
      else 1 - W (sample.1 x) (sample.1 y)) = 0) :
    sampleEventWeight p W sample = 0 := by
  classical
  unfold sampleEventWeight sampleWeight
  have he : (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  have productZero :
      (∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
        if sample.2.Adj e.1 e.2 then W (sample.1 e.1) (sample.1 e.2)
        else 1 - W (sample.1 e.1) (sample.1 e.2)) = 0 :=
    Finset.prod_eq_zero he hz
  rw [productZero, mul_zero]

/-- Every forbidden label or edge outcome sets one factor of the joint mass to zero. -/
theorem sampleEventWeight_eq_zero_of_not_supported {n k : ℕ} (p : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (symmetric : ∀ i j, W i j = W j i)
    (sample : SBMSample n k) (unsupported : ¬ supportedSample p W sample) :
    sampleEventWeight p W sample = 0 := by
  classical
  by_contra hnonzero
  apply unsupported
  refine ⟨?_, ?_⟩
  · intro v
    by_contra hbad
    exact hnonzero (sampleEventWeight_zero_of_zero_label p W sample v
      (le_antisymm (le_of_not_gt hbad) (hp (sample.1 v))))
  · intro x y distinct
    by_contra hbad
    have hz :
        (if sample.2.Adj x y then W (sample.1 x) (sample.1 y)
          else 1 - W (sample.1 x) (sample.1 y)) = 0 := by
      by_cases h : sample.2.Adj x y
      · have notPositive : ¬ 0 < W (sample.1 x) (sample.1 y) := by
          simpa [outcomeAllowed, h] using hbad
        simp only [if_pos h]
        exact le_antisymm (le_of_not_gt notPositive) (hW (sample.1 x) (sample.1 y)).1
      · have notBelowOne : ¬ W (sample.1 x) (sample.1 y) < 1 := by
          simpa [outcomeAllowed, h] using hbad
        have eqOne := le_antisymm (hW (sample.1 x) (sample.1 y)).2 (le_of_not_gt notBelowOne)
        simp [h, eqOne]
    rcases lt_or_gt_of_ne distinct with hxy | hyx
    · exact hnonzero (sampleEventWeight_zero_of_zero_edge p W sample hxy hz)
    · have hz' :
          (if sample.2.Adj y x then W (sample.1 y) (sample.1 x)
            else 1 - W (sample.1 y) (sample.1 x)) = 0 := by
        rw [sample.2.adj_comm y x, symmetric (sample.1 y) (sample.1 x)]
        exact hz
      exact hnonzero (sampleEventWeight_zero_of_zero_edge p W sample hyx hz')

/-- An allowed block and adjacency profile, consistent on repeated tuple entries. -/
def patternCompatible {n k budget : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (label : Fin n → Fin k) (pattern : Pattern n k budget) : Prop :=
  let ⟨_, xs, kind, profile⟩ := pattern
  (0 < p kind) ∧ (∀ i, outcomeAllowed W kind (label (xs i)) (profile i)) ∧
    ∀ i j, xs i = xs j → profile i = profile j

/-- A fresh vertex realizes the block and adjacency profile. -/
def patternWitness {n k budget : ℕ} (label : Fin n → Fin k) (G : SimpleGraph (Fin n))
    (pattern : Pattern n k budget) : Prop :=
  let ⟨_, xs, kind, profile⟩ := pattern
  ∃ v : Fin n, (∀ i, v ≠ xs i) ∧ label v = kind ∧
    ∀ i, G.Adj v (xs i) ↔ profile i = true

def patternFailure {n k budget : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (pattern : Pattern n k budget) (sample : SBMSample n k) : Prop :=
  patternCompatible p W sample.1 pattern ∧ ¬ patternWitness sample.1 sample.2 pattern

theorem extendsPatterns_iff_all_patterns {n k budget : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) (sample : SBMSample n k) :
    ExtendsPatterns sample.2 sample.1 (fun i => 0 < p i) (outcomeAllowed W) budget ↔
      ∀ pattern : Pattern n k budget,
        patternCompatible p W sample.1 pattern → patternWitness sample.1 sample.2 pattern := by
  constructor
  · intro h pattern allowed
    obtain ⟨len, xs, kind, profile⟩ := pattern
    exact h len.isLt xs kind profile allowed.1 allowed.2.1 allowed.2.2
  · intro h len hlen xs kind profile allowedKind allowedEdges consistent
    exact h ⟨⟨len, hlen⟩, xs, kind, profile⟩ ⟨allowedKind, allowedEdges, consistent⟩

/-- The complement of the good event is the union of unsupported samples and
failures of individual patterns. -/
theorem not_sampleGood_iff {n k budget : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (sample : SBMSample n k) :
    ¬ sampleGood p W budget sample ↔
      ¬ supportedSample p W sample ∨ ∃ pattern : Pattern n k budget, patternFailure p W pattern sample := by
  change ¬ (supportedSample p W sample ∧
    ExtendsPatterns sample.2 sample.1 (fun i => 0 < p i) (outcomeAllowed W) budget) ↔ _
  rw [not_and_or, extendsPatterns_iff_all_patterns]
  refine or_congr Iff.rfl ?_
  constructor
  · intro failure
    obtain ⟨pattern, h⟩ := not_forall.mp failure
    exact ⟨pattern, Classical.not_imp.mp h⟩
  · rintro ⟨pattern, allowed, noWitness⟩ good
    exact noWitness (good pattern allowed)

/-- Unsupported samples contribute zero, so only the finite pattern failures
contribute to the union bound for the bad event. -/
theorem eventMass_not_sampleGood_le {n k : ℕ} (p : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hW : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (symmetric : ∀ i j, W i j = W j i)
    (budget : ℕ) :
    eventMass (sampleEventWeight (n := n) p W) (fun sample => ¬ sampleGood p W budget sample) ≤
      ∑ pattern : Pattern n k budget, eventMass (sampleEventWeight p W) (patternFailure p W pattern) := by
  classical
  have hmass :
      eventMass (sampleEventWeight (n := n) p W) (fun sample => ¬ sampleGood p W budget sample) =
        eventMass (sampleEventWeight p W) (fun sample =>
          ∃ pattern : Pattern n k budget, patternFailure p W pattern sample) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro sample _
    by_cases support : supportedSample p W sample
    · simp [not_sampleGood_iff, support]
    · have zero := sampleEventWeight_eq_zero_of_not_supported p W hp hW symmetric sample support
      simp [zero]
  rw [hmass]
  exact eventMass_union_bound (sampleEventWeight p W)
    (sampleEventWeight_nonnegative p W hp hW) (patternFailure p W)

end StochasticBlockProbability


namespace StochasticBlockProbability

open scoped BigOperators Classical

private theorem outcomeMass_pos {k : ℕ} (W : Fin k → Fin k → ℝ)
    {c d : Fin k} {b : Bool} (h : outcomeAllowed W c d b) :
    0 < outcomeMass (W c d) b := by
  cases b with
  | false =>
    simpa [outcomeMass] using (sub_pos.mpr (by simpa [outcomeAllowed] using h) : 0 < 1 - W c d)
  | true => simpa [outcomeMass, outcomeAllowed] using h

theorem uniform_positive_factor_bound {k : ℕ} (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧
      (∀ c, 0 < p c → a ≤ p c) ∧
      (∀ c d b, outcomeAllowed W c d b → a ≤ outcomeMass (W c d) b) := by
  let values : Fin k ⊕ (Fin k × Fin k × Bool) → ℝ :=
    Sum.elim p (fun x => outcomeMass (W x.1 x.2.1) x.2.2)
  obtain ⟨a, ha, ha', covers⟩ := positive_values_have_lower_bound values
  exact ⟨a, ha, ha', fun c => covers (Sum.inl c),
    fun c d b h => covers (Sum.inr (c, d, b)) (outcomeMass_pos W h)⟩

theorem pow_le_pow_of_exponent_le {a : ℝ} (nonnegative : 0 ≤ a) (atMostOne : a ≤ 1)
    {small big : ℕ} (ordered : small ≤ big) : a ^ big ≤ a ^ small := by
  calc
    a ^ big = a ^ small * a ^ (big - small) := by
      rw [← pow_add, show small + (big - small) = big by omega]
    _ ≤ a ^ small * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ nonnegative atMostOne) (pow_nonneg nonnegative _)
    _ = a ^ small := mul_one _

theorem profile_mass_lower {T : Type*} [Fintype T] {k budget : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (kind : Fin k) (inner : T → Fin k) (profile : T → Bool) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (labelLower : a ≤ p kind) (edgeLower : ∀ t, a ≤ outcomeMass (W kind (inner t)) (profile t))
    (size : Fintype.card T ≤ budget) :
    a ^ (budget + 1) ≤ p kind * ∏ t, outcomeMass (W kind (inner t)) (profile t) := by
  have products :
      (∏ _t : T, a) ≤ ∏ t, outcomeMass (W kind (inner t)) (profile t) :=
    Finset.prod_le_prod (fun _ _ => ha.le) (fun t _ => edgeLower t)
  calc
    _ ≤ a ^ (Fintype.card T + 1) :=
      pow_le_pow_of_exponent_le ha.le (by linarith) (by omega)
    _ = a * ∏ _t : T, a := by rw [pow_succ']; simp
    _ ≤ _ := mul_le_mul labelLower products
      (Finset.prod_nonneg (fun _ _ => ha.le)) (ha.le.trans labelLower)

theorem profile_mass_mem_Icc {T : Type*} [Fintype T] {k : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (nonnegative : ∀ c, 0 ≤ p c) (normalized : (∑ c, p c) = 1)
    (bounds : ∀ c d, W c d ∈ Set.Icc (0 : ℝ) 1)
    (kind : Fin k) (inner : T → Fin k) (profile : T → Bool) :
    (p kind * ∏ t, outcomeMass (W kind (inner t)) (profile t)) ∈ Set.Icc (0 : ℝ) 1 := by
  have pUpper : p kind ≤ 1 := by
    rw [← normalized]
    exact Finset.single_le_sum (fun c _ => nonnegative c) (Finset.mem_univ kind)
  have edge t : outcomeMass (W kind (inner t)) (profile t) ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨lower, upper⟩ := bounds kind (inner t)
    cases profile t <;> simp only [outcomeMass, Bool.false_eq_true, if_false, if_true]
    · constructor <;> linarith
    · exact ⟨lower, upper⟩
  have nonnegProduct : 0 ≤ ∏ t, outcomeMass (W kind (inner t)) (profile t) :=
    Finset.prod_nonneg (fun t _ => (edge t).1)
  exact ⟨mul_nonneg (nonnegative kind) nonnegProduct, by
    simpa using mul_le_mul pUpper (Finset.prod_le_one (fun t _ => (edge t).1)
      (fun t _ => (edge t).2)) nonnegProduct (by norm_num : (0 : ℝ) ≤ 1)⟩

theorem inside_card_le_length {m n : ℕ} (xs : Fin m → Fin n) :
    Fintype.card (TupleInside xs) ≤ m := by
  simpa using Fintype.card_range_le xs

theorem outside_card_ge_sub_length {m n : ℕ} (xs : Fin m → Fin n) :
    n - m ≤ Fintype.card (TupleOutside xs) := by
  rw [Fintype.card_subtype_compl (fun v : Fin n => v ∈ Set.range xs), Fintype.card_fin]
  exact Nat.sub_le_sub_left (inside_card_le_length xs) n

end StochasticBlockProbability


namespace StochasticBlockProbability

open scoped BigOperators Classical

/-- A compatible pattern fails with probability at most the same geometric bound
for every tuple and profile of length below the budget. -/
theorem eventMass_patternFailure_le {n k budget : ℕ}
    (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ)
    (hp : ∀ c, 0 ≤ p c) (normalized : (∑ c, p c) = 1)
    (hW : ∀ c d, W c d ∈ Set.Icc (0 : ℝ) 1)
    (symmetric : ∀ c d, W c d = W d c) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (labelsLower : ∀ c, 0 < p c → a ≤ p c)
    (outcomesLower : ∀ c d b, outcomeAllowed W c d b → a ≤ outcomeMass (W c d) b)
    (pattern : Pattern n k budget) :
    eventMass (sampleEventWeight p W) (patternFailure p W pattern) ≤
      (1 - a ^ (budget + 1)) ^ (n - budget) := by
  classical
  obtain ⟨len, xs, kind, profile⟩ := pattern
  let pat : Pattern n k budget := ⟨len, xs, kind, profile⟩
  let weight : SBMSample n k → ℝ := sampleEventWeight p W
  let r : ℝ := 1 - a ^ (budget + 1)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ ha.le (by linarith))
  have hr1 : r ≤ 1 := sub_le_self _ (pow_nonneg ha.le _)
  change eventMass weight (patternFailure p W pat) ≤ r ^ (n - budget)
  by_cases consistent : ∀ i j, xs i = xs j → profile i = profile j
  · let T : Type := TupleInside xs
    let readInside (label : Fin n → Fin k) : T → Fin k := fun t => label t.val
    let occurrence (i : Fin len.val) : TupleInside xs := ⟨xs i, ⟨i, rfl⟩⟩
    let compatible (inside : T → Fin k) : Prop :=
      (0 < p kind) ∧ ∀ i, outcomeAllowed W kind (inside (occurrence i)) (profile i)
    let failureSlice (inside : T → Fin k) (sample : SBMSample n k) : Prop :=
      readInside sample.1 = inside ∧ ¬ HasWitness xs profile kind sample.1 sample.2
    have decompose :
        eventMass weight (patternFailure p W pat) =
          ∑ inside : T → Fin k,
            if compatible inside then eventMass weight (failureSlice inside) else 0 := by
      unfold eventMass
      have distribute (inside : T → Fin k) :
          (if compatible inside then
            (∑ sample : SBMSample n k, if failureSlice inside sample then weight sample else 0)
           else 0) =
            ∑ sample : SBMSample n k,
              if compatible inside ∧ failureSlice inside sample then weight sample else 0 := by
        by_cases h : compatible inside <;> simp [h]
      calc
        _ = ∑ sample : SBMSample n k, ∑ inside : T → Fin k,
            if compatible inside ∧ failureSlice inside sample then weight sample else 0 := by
          apply Finset.sum_congr rfl
          intro sample _
          have terms (inside : T → Fin k) :
              (if compatible inside ∧ failureSlice inside sample then weight sample else 0) =
                if inside = readInside sample.1 then
                  (if patternFailure p W pat sample then weight sample else 0)
                else 0 := by
            by_cases h : inside = readInside sample.1
            · subst inside
              have same :
                  (compatible (readInside sample.1) ∧ failureSlice (readInside sample.1) sample) ↔
                    patternFailure p W pat sample := by
                constructor
                · rintro ⟨⟨kindPos, edges⟩, _, missing⟩
                  exact ⟨⟨kindPos, edges, consistent⟩, missing⟩
                · rintro ⟨⟨kindPos, edges, _⟩, missing⟩
                  exact ⟨⟨kindPos, edges⟩, rfl, missing⟩
              by_cases fails : patternFailure p W pat sample
              · simp only [if_pos (same.mpr fails), if_pos fails, if_true]
              · have avoids : ¬ (compatible (readInside sample.1) ∧
                    failureSlice (readInside sample.1) sample) := fun h => fails (same.mp h)
                simp only [if_neg avoids, if_neg fails, if_true]
            · simp [failureSlice, h, Ne.symm h]
          calc
            _ = ∑ inside : T → Fin k, if inside = readInside sample.1 then
                (if patternFailure p W pat sample then weight sample else 0)
                else 0 := by rw [Fintype.sum_ite_eq']
            _ = _ := Finset.sum_congr rfl (fun inside _ => (terms inside).symm)
        _ = ∑ inside : T → Fin k, ∑ sample : SBMSample n k,
            if compatible inside ∧ failureSlice inside sample then weight sample else 0 := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro inside _
          refine (distribute inside).symm.trans ?_
          by_cases h : compatible inside
          · simp only [if_pos h] <;>
              exact Finset.sum_congr rfl (fun sample _ => by
                by_cases present : failureSlice inside sample
                · simp only [if_pos present]
                · simp only [if_neg present])
          · simp only [if_neg h]
    have insideMass (inside : T → Fin k) :
        eventMass weight (failureSlice inside) =
          (∏ t : T, p (inside t)) *
            (1 - p kind * ∏ t : T,
              outcomeMass (W kind (inside t)) (descendProfile xs profile t)) ^
                Fintype.card (TupleOutside xs) := by
      unfold eventMass
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ label : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
            if (fun t : TupleInside xs => label t.val) = inside ∧
                ¬ HasWitness xs profile kind label G
            then sampleMass p W label G else 0 := by
          apply Finset.sum_congr rfl
          intro label _
          apply Finset.sum_congr rfl
          intro G _
          by_cases h : failureSlice inside (label, G)
          · have h' : (fun t : TupleInside xs => label t.val) = inside ∧
                ¬ HasWitness xs profile kind label G := h
            simp only [if_pos h, if_pos h'] <;> rfl
          · have h' : ¬ ((fun t : TupleInside xs => label t.val) = inside ∧
                ¬ HasWitness xs profile kind label G) := h
            simp only [if_neg h, if_neg h']
        _ = _ := sum_no_witness_fixed_inside xs profile consistent p normalized W symmetric kind inside
    rw [decompose]
    calc
      _ ≤ ∑ inside : T → Fin k, (∏ t : T, p (inside t)) * r ^ (n - budget) := by
        apply Finset.sum_le_sum
        intro inside _
        have massNonnegative : 0 ≤ ∏ t : T, p (inside t) :=
          Finset.prod_nonneg (fun t _ => hp (inside t))
        by_cases h : compatible inside
        · rw [if_pos h, insideMass]
          have labelLower := labelsLower kind h.1
          have edgeLower (t : T) :
              a ≤ outcomeMass (W kind (inside t)) (descendProfile xs profile t) := by
            let i := Classical.choose t.property
            have hi : xs i = t.val := Classical.choose_spec t.property
            have same : occurrence i = t := Subtype.ext hi
            have edge := outcomesLower kind (inside (occurrence i)) (profile i) (h.2 i)
            rw [same] at edge
            exact edge
          have lower := profile_mass_lower (budget := budget) p W kind inside
            (descendProfile xs profile) ha ha' labelLower edgeLower
            ((inside_card_le_length xs).trans len.isLt.le)
          have bounded := profile_mass_mem_Icc p W hp normalized hW kind inside
            (descendProfile xs profile)
          have baseNonnegative := sub_nonneg.mpr bounded.2
          have baseLe := sub_le_sub_left lower (1 : ℝ)
          have shift : n - budget ≤ Fintype.card (TupleOutside xs) :=
            (Nat.sub_le_sub_left len.isLt.le n).trans (outside_card_ge_sub_length xs)
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ baseNonnegative baseLe _).trans
              (pow_le_pow_of_exponent_le hr0 hr1 shift)) massNonnegative
        · rw [if_neg h]
          exact mul_nonneg massNonnegative (pow_nonneg hr0 _)
      _ = r ^ (n - budget) := by
        rw [← Finset.sum_mul]
        have total : (∑ inside : T → Fin k, ∏ t : T, p (inside t)) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : T) (c : Fin k) => p c)]
          simp only [normalized, Finset.prod_const_one]
        rw [total, one_mul]
  · have failsFalse (x : SBMSample n k) : ¬ patternFailure p W pat x :=
      fun h => consistent h.1.2.2
    unfold eventMass
    simp only [failsFalse, if_false, Finset.sum_const_zero]
    exact pow_nonneg hr0 _

end StochasticBlockProbability


open scoped BigOperators Topology
open StochasticBlockProbability StochasticBlockLogic

theorem OMA.solution : type_of% @OMA.S_mo_460186.main := by
  intro k _hk p W hp normalized hW symmetric sentence
  classical
  have finish :
      Filter.Tendsto (fun n : ℕ => OMA.S_mo_460186.sentenceProbability p W sentence (n + 1))
        Filter.atTop (𝓝 0) ∨
      Filter.Tendsto (fun n : ℕ => OMA.S_mo_460186.sentenceProbability p W sentence (n + 1))
        Filter.atTop (𝓝 1) := by
    let d := quantifierDepth sentence
    obtain ⟨a, ha, ha', labelsLower, outcomesLower⟩ := uniform_positive_factor_bound p W
    let r : ℝ := 1 - a ^ (d + 1)
    have hr0 : 0 < r :=
      sub_pos.mpr (pow_lt_one₀ ha.le (by linarith) (Nat.succ_ne_zero d))
    have hr1 : r < 1 := sub_lt_self _ (pow_pos ha _)
    apply zero_one_of_good_sample_bound p W hp normalized hW sentence hr0 hr1
    change ∀ n : ℕ, 0 < n →
      eventMass (sampleEventWeight (n := n) p W) (fun x => ¬ sampleGood p W d x) ≤
        ((d : ℝ) * (k : ℝ) * (2 : ℝ) ^ d) * ((n : ℝ) ^ d * r ^ (n - d))
    intro n nonempty
    refine (eventMass_not_sampleGood_le (n := n) p W hp hW symmetric d).trans ?_
    have each (pattern : Pattern n k d) :
        eventMass (sampleEventWeight p W) (patternFailure p W pattern) ≤ r ^ (n - d) :=
      eventMass_patternFailure_le p W hp normalized hW symmetric ha ha' labelsLower
        outcomesLower pattern
    have count : (Fintype.card (Pattern n k d) : ℝ) ≤ (↑(d * k * (2 * n) ^ d) : ℝ) := by
      exact_mod_cast patternCount_le (n := n) (k := k) (budget := d) nonempty
    calc
      _ ≤ ∑ _pattern : Pattern n k d, r ^ (n - d) :=
        Finset.sum_le_sum (fun pattern _ => each pattern)
      _ = (Fintype.card (Pattern n k d) : ℝ) * r ^ (n - d) := by simp
      _ ≤ (↑(d * k * (2 * n) ^ d) : ℝ) * r ^ (n - d) :=
        mul_le_mul_of_nonneg_right count (pow_nonneg hr0.le _)
      _ = ((d : ℝ) * (k : ℝ) * (2 : ℝ) ^ d) * ((n : ℝ) ^ d * r ^ (n - d)) := by
        push_cast
        rw [mul_pow]
        ring
  exact finish

