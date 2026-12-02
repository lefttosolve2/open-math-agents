import OMAStatements.S_mo_98899

-- Counterexample of Chudnovsky and Seymour, as recorded on the question: the digraph on five
-- vertices with arcs 1→2, 1→4, 3→2, 3→4, 2→5, 4→5, 5→1, 5→3 (here 0-indexed).
-- Every admissible split leaves a vertex with no outgoing or no incoming arc after reversal;
-- the 256 possible splits are checked through the cut and degree conditions they must satisfy.

namespace OMA.P98899

open OMA.S_mo_98899

section Closure

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One step of breadth-first search. -/
def step (r : V → V → Prop) [DecidableRel r] (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun b => ∃ a ∈ S, r a b)

theorem reach_of_mem (r : V → V → Prop) [DecidableRel r] (u : V) :
    ∀ k : ℕ, ∀ b ∈ (step r)^[k] {u}, Relation.ReflTransGen r u b := by
  intro k
  induction k with
  | zero =>
    intro b hb
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hb
    subst hb
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro b hb
    rw [Function.iterate_succ_apply'] at hb
    simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with hb | ⟨a, ha, hab⟩
    · exact ih b hb
    · exact (ih a ha).tail hab

theorem mem_of_closed (r : V → V → Prop) [DecidableRel r] (X : Finset V)
    (hX : step r X = X) {u v : V} (hu : u ∈ X) (h : Relation.ReflTransGen r u v) : v ∈ X := by
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    have : c ∈ step r X := by
      simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨b, ih, hbc⟩
    rwa [hX] at this

/-- From every vertex, `card V` search steps reach every vertex. -/
abbrev ReachAll (r : V → V → Prop) [DecidableRel r] : Prop :=
  ∀ u : V, (step r)^[Fintype.card V] {u} = Finset.univ

/-- The search from `u` stops at a set that misses some vertex. -/
abbrev Stuck (r : V → V → Prop) [DecidableRel r] (u : V) : Prop :=
  step r ((step r)^[Fintype.card V] {u}) = (step r)^[Fintype.card V] {u} ∧
    ∃ v, v ∉ (step r)^[Fintype.card V] {u}

theorem all_of_reachAll (r : V → V → Prop) [DecidableRel r] (h : ReachAll r) :
    ∀ u v, Relation.ReflTransGen r u v := by
  intro u v
  apply reach_of_mem r u (Fintype.card V)
  rw [h u]
  exact Finset.mem_univ v

theorem not_all_of_stuck (r : V → V → Prop) [DecidableRel r] (u : V) (h : Stuck r u) :
    ¬ ∀ u v, Relation.ReflTransGen r u v := by
  intro hall
  obtain ⟨hX, v, hv⟩ := h
  have hu : u ∈ (step r)^[Fintype.card V] {u} :=
    reach_mem_self r u (Fintype.card V)
  exact hv (mem_of_closed r _ hX hu (hall u v))
where
  reach_mem_self (r : V → V → Prop) [DecidableRel r] (u : V) :
      ∀ k : ℕ, u ∈ (step r)^[k] {u} := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [step, Finset.mem_union]
      exact Or.inl ih

end Closure

/-- Along any chain from inside `X` to outside `X`, some step leaves `X`. -/
theorem exists_cross {V : Type} (r : V → V → Prop) (X : V → Prop) {u v : V}
    (h : Relation.ReflTransGen r u v) (hu : X u) (hv : ¬ X v) :
    ∃ a b, X a ∧ ¬ X b ∧ r a b := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : X b
    · exact ⟨b, c, hb, hv, hbc⟩
    · exact ih hb

abbrev V5 := Fin 5

def E : Finset (V5 × V5) := {(0,1),(0,3),(2,1),(2,3),(1,4),(3,4),(4,0),(4,2)}
def T₁ : Finset (V5 × V5) := {(0,1),(0,3),(2,1),(3,4)}
def T₂ : Finset (V5 × V5) := {(2,3),(1,4),(4,0),(4,2)}

def es : Fin 8 → V5 × V5 := ![(0,1),(0,3),(2,1),(2,3),(1,4),(3,4),(4,0),(4,2)]

theorem E_es : ∀ e ∈ E, ∃ k, es k = e := by decide

/-- Vertex `i` lies in the set coded by the bit mask `m`. -/
def inM (m : ℕ) (i : V5) : Bool := m.testBit i.val

def crossB (m : ℕ) (e : V5 × V5) : Bool := inM m e.1 != inM m e.2

def cutOK (b : Fin 8 → Bool) (m : ℕ) : Bool :=
  (List.finRange 8).any (fun k => b k && crossB m (es k)) &&
    (List.finRange 8).any (fun k => !b k && crossB m (es k))

def degOK (b : Fin 8 → Bool) (v : V5) : Bool :=
  (List.finRange 8).any (fun k => ((es k).1 == v && !b k) || ((es k).2 == v && b k)) &&
    (List.finRange 8).any (fun k => ((es k).2 == v && !b k) || ((es k).1 == v && b k))

def allOK (b : Fin 8 → Bool) : Bool :=
  (List.range 31).all (fun m => m == 0 || cutOK b m) && (List.finRange 5).all (degOK b)

theorem unsat : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    allOK ![b0, b1, b2, b3, b4, b5, b6, b7] = false := by
  decide +kernel

theorem masks : ∀ m < 31, m ≠ 0 → ∃ u v : V5, inM m u = true ∧ inM m v = false := by
  decide +kernel

theorem cross_of {m : ℕ} {a c : V5} (ha : inM m a = true) (hc : ¬ inM m c = true) :
    crossB m (a, c) = true ∧ crossB m (c, a) = true := by
  simp only [Bool.not_eq_true] at hc
  simp [crossB, ha, hc]

theorem cutT (T : Finset (V5 × V5)) (hTE : T ⊆ E) (h : UndirConnected T)
    (m : ℕ) (hm : m < 31) (hm0 : m ≠ 0) :
    (List.finRange 8).any (fun k => decide (es k ∈ T) && crossB m (es k)) = true := by
  obtain ⟨u, v, hu, hv⟩ := masks m hm hm0
  obtain ⟨a, c, ha, hc, hac⟩ := exists_cross _ (fun i => inM m i = true) (h u v) hu
    (by simp [hv])
  have hx := cross_of ha hc
  rw [List.any_eq_true]
  rcases hac with he | he
  · obtain ⟨k, hk⟩ := E_es _ (hTE he)
    exact ⟨k, List.mem_finRange k, by rw [hk, hx.1]; simp [he]⟩
  · obtain ⟨k, hk⟩ := E_es _ (hTE he)
    exact ⟨k, List.mem_finRange k, by rw [hk, hx.2]; simp [he]⟩

theorem cutR (T : Finset (V5 × V5)) (h : UndirConnected (E \ T))
    (m : ℕ) (hm : m < 31) (hm0 : m ≠ 0) :
    (List.finRange 8).any (fun k => !decide (es k ∈ T) && crossB m (es k)) = true := by
  obtain ⟨u, v, hu, hv⟩ := masks m hm hm0
  obtain ⟨a, c, ha, hc, hac⟩ := exists_cross _ (fun i => inM m i = true) (h u v) hu
    (by simp [hv])
  have hx := cross_of ha hc
  rw [List.any_eq_true]
  rcases hac with he | he
  · rw [Finset.mem_sdiff] at he
    obtain ⟨k, hk⟩ := E_es _ he.1
    exact ⟨k, List.mem_finRange k, by rw [hk, hx.1]; simp [he.2]⟩
  · rw [Finset.mem_sdiff] at he
    obtain ⟨k, hk⟩ := E_es _ he.1
    exact ⟨k, List.mem_finRange k, by rw [hk, hx.2]; simp [he.2]⟩

theorem deg (T : Finset (V5 × V5)) (hTE : T ⊆ E) (h : StrongAfterReversing E T) (v : V5) :
    degOK (fun k => decide (es k ∈ T)) v = true := by
  have hw : v + 1 ≠ v := by revert v; decide
  simp only [degOK, Bool.and_eq_true, List.any_eq_true]
  constructor
  · rcases (h v (v + 1)).cases_head with heq | ⟨c, hvc, -⟩
    · exact absurd heq.symm hw
    · rcases hvc with ⟨he, hnt⟩ | he
      · obtain ⟨k, hk⟩ := E_es _ he
        refine ⟨k, List.mem_finRange k, ?_⟩
        rw [hk]; simp [hnt]
      · obtain ⟨k, hk⟩ := E_es _ (hTE he)
        refine ⟨k, List.mem_finRange k, ?_⟩
        rw [hk]; simp [he]
  · rcases (h (v + 1) v).cases_tail with heq | ⟨c, -, hcv⟩
    · exact absurd heq.symm hw
    · rcases hcv with ⟨he, hnt⟩ | he
      · obtain ⟨k, hk⟩ := E_es _ he
        refine ⟨k, List.mem_finRange k, ?_⟩
        rw [hk]; simp [hnt]
      · obtain ⟨k, hk⟩ := E_es _ (hTE he)
        refine ⟨k, List.mem_finRange k, ?_⟩
        rw [hk]; simp [he]

abbrev und (T : Finset (V5 × V5)) : V5 → V5 → Prop := fun a b => (a, b) ∈ T ∨ (b, a) ∈ T

theorem tree_of (T : Finset (V5 × V5)) (hr : ReachAll (und T)) (hc : T.card = 4) :
    IsSpanningTree T :=
  ⟨all_of_reachAll _ hr, by simp [hc]⟩

theorem hT₁ : IsSpanningTree T₁ := tree_of _ (by decide +kernel) (by decide +kernel)
theorem hT₂ : IsSpanningTree T₂ := tree_of _ (by decide +kernel) (by decide +kernel)

theorem hcut : ¬ ∃ X : Finset V5,
    (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ X)).card = 1 ∧
    (E.filter (fun e => e.1 ∉ X ∧ e.2 ∈ X)).card = 1 := by
  decide +kernel

theorem false_main : ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
    (∃ T₁ T₂ : Finset (V × V), Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = E ∧
      IsSpanningTree T₁ ∧ IsSpanningTree T₂) →
    (¬ ∃ X : Finset V,
      (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ X)).card = 1 ∧
      (E.filter (fun e => e.1 ∉ X ∧ e.2 ∈ X)).card = 1) →
    ∃ T ⊆ E, IsSpanningTree T ∧ IsSpanningTree (E \ T) ∧ StrongAfterReversing E T) := by
  intro h
  obtain ⟨T, hTE, h1, h2, h3⟩ :=
    h V5 E ⟨T₁, T₂, by decide, by decide, hT₁, hT₂⟩ hcut
  set b : Fin 8 → Bool := fun k => decide (es k ∈ T) with hb
  have hall : allOK b = true := by
    simp only [allOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq]
    refine ⟨fun m hm => ?_, fun v _ => deg T hTE h3 v⟩
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      simp only [cutOK, Bool.and_eq_true]
      exact ⟨cutT T hTE h1.1 m hm hm0, cutR T h2.1 m hm hm0⟩
  have hvec : (![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] : Fin 8 → Bool) = b := by
    funext k; fin_cases k <;> rfl
  have := unsat (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  rw [hvec, hall] at this
  exact Bool.noConfusion this

end OMA.P98899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98899.main) := OMA.P98899.false_main
