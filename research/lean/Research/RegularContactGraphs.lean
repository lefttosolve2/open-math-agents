import Research.TwoHubComparison
import Research.CompleteBipartitePassage

/-!
# Regular graphs with two hubs and private attachments

At degree d = 2n + 2, each of d leaves joins both hubs and 2n matched
vertices in a private attachment. The latter is K_{d+1} with n disjoint
edges removed. The three unmatched vertices retain all their internal edges.
-/

namespace RegularContactGraphs

open OMA.S_mo_264127 ChronologicalContacts

abbrev Leaf (n : ℕ) := Fin (2*n+2)
abbrev Inside (n : ℕ) := (Fin n × Bool) ⊕ Fin 3
abbrev Label (n : ℕ) := Leaf n × Option (Inside n)
abbrev Vertex (n : ℕ) := Bool ⊕ Label n

private def partner {n} : Inside n → Option (Inside n)
  | .inl (i,b) => some (.inl (i,!b))
  | .inr _ => none

private def localEdge {n} : Option (Inside n) → Option (Inside n) → Prop
  | none, none => False
  | none, some p | some p, none => (partner p).isSome
  | some p, some q => p ≠ q ∧ partner p ≠ some q

def adjacent {n} : Vertex n → Vertex n → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr (_,p) | .inr (_,p), .inl _ => p = none
  | .inr (i,p), .inr (j,q) => i = j ∧ localEdge p q

private theorem partner_symm {n} (p q : Inside n) : partner p = some q ↔ partner q = some p := by
  rcases p with ⟨i,b⟩|i <;> rcases q with ⟨j,c⟩|j <;> simp [partner]
  cases b <;> cases c <;> simp [eq_comm]

private theorem partner_ne {n} (p : Inside n) : partner p ≠ some p := by
  rcases p with ⟨i,b⟩|i
  · cases b <;> simp [partner]
  · simp [partner]

def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj := adjacent
  symm := ⟨by
    rintro (a|⟨i,p⟩) (b|⟨j,q⟩) h <;> simp only [adjacent] at *
    · exact h
    · exact h
    · refine ⟨h.1.symm,?_⟩
      have hr := h.2
      cases p with
      | none => cases q <;> exact hr
      | some a =>
        cases q with
        | none => exact hr
        | some b => exact ⟨hr.1.symm, fun he => hr.2 ((partner_symm _ _).mpr he)⟩⟩
  loopless := ⟨by
    rintro (a|⟨i,p⟩) h
    · exact h
    · obtain ⟨_,hl⟩ := h
      cases p with
      | none => exact hl
      | some p => exact hl.1 rfl⟩

instance {n} : DecidableRel (graph n).Adj := by
  rintro (a|⟨i,p⟩) (b|⟨j,q⟩) <;> simp only [graph,adjacent]
  all_goals try infer_instance
  cases p <;> cases q <;> simp only [localEdge] <;> infer_instance

private def hubEmb {n} : Bool ↪ Vertex n := Function.Embedding.inl
private def leafEmb {n} : Leaf n ↪ Vertex n :=
  ⟨fun i => .inr (i,none),by intro i j h; simpa using h⟩
private def copyEmb {n} (i : Leaf n) : Option (Inside n) ↪ Vertex n :=
  ⟨fun p => .inr (i,p),by intro p q h; simpa using h⟩
private def matchedEmb {n} (i : Leaf n) : (Fin n × Bool) ↪ Vertex n :=
  ⟨fun p => .inr (i,some (.inl p)),by intro p q h; simpa using h⟩

private theorem leafEmb_apply {n} (i : Leaf n) : leafEmb i = Sum.inr (i,none) := rfl
private theorem hubEmb_apply {n} (b : Bool) : (hubEmb (n := n)) b = Sum.inl b := rfl
private theorem copyEmb_apply {n} (i : Leaf n) (p : Option (Inside n)) :
    copyEmb i p = Sum.inr (i,p) := rfl
private theorem matchedEmb_apply {n} (i : Leaf n) (p : Fin n × Bool) :
    matchedEmb i p = Sum.inr (i,some (Sum.inl p)) := rfl

private theorem hub_neighbors {n} (b : Bool) : (graph n).neighborFinset (.inl b) =
    Finset.univ.map leafEmb := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with a|⟨i,q⟩
  · simp [graph,adjacent,leafEmb_apply]
  · cases q <;> simp [graph,adjacent,leafEmb_apply]

private theorem anchor_neighbors {n} (i : Leaf n) : (graph n).neighborFinset (.inr (i,none)) =
    Finset.univ.map hubEmb ∪ Finset.univ.map (matchedEmb i) := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with a|⟨j,q⟩
  · simp [graph,adjacent,hubEmb_apply,matchedEmb_apply]
  · cases q with
    | none => simp [graph,adjacent,localEdge,hubEmb_apply,matchedEmb_apply]
    | some q => rcases q with v|v <;>
        simp [graph,adjacent,localEdge,partner,hubEmb_apply,matchedEmb_apply]

private theorem inside_neighbors {n} (i : Leaf n) (p : Inside n) :
    (graph n).neighborFinset (.inr (i,some p)) =
      ((Finset.univ.erase (some p)).erase (partner p)).map (copyEmb i) := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with a|⟨j,q⟩
  · simp [graph,adjacent,copyEmb_apply]
  · by_cases h : i = j
    · subst j
      cases q with
      | none =>
        rcases p with v|v <;>
          simp [graph,adjacent,localEdge,partner,copyEmb_apply]
      | some q =>
        simp [graph,adjacent,localEdge,copyEmb_apply, ne_comm]; grind
    · simp [graph,adjacent,copyEmb_apply,h]

theorem regular (n : ℕ) : (graph n).IsRegularOfDegree (2*n+2) := by
  rintro (b|⟨i,p⟩)
  · rw [← SimpleGraph.card_neighborFinset_eq_degree,hub_neighbors]
    simp [Leaf]
  · cases p with
    | none =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree,anchor_neighbors,
        Finset.card_union_of_disjoint]
      · simp; omega
      · apply Finset.disjoint_left.mpr
        rintro _ h1 h2
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨u,_,h⟩ := Finset.mem_map.mp h2
        cases h
    | some p =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree,inside_neighbors,Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨partner_ne p,Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [Inside]; omega

private def active (n : ℕ) : Finset (Label n) := Finset.univ.filter (fun z => z.2 = none)
def anchor {n} (i : Leaf n) : Label n := (i,none)
private def project {n} : Vertex n → Vertex n
  | .inl b => .inl b
  | .inr (i,_) => .inr (anchor i)

private theorem active_card (n : ℕ) : (active n).card = 2*n+2 := by
  let f : Leaf n ↪ Label n := ⟨anchor,fun _ _ h => congrArg Prod.fst h⟩
  have h : active n = Finset.univ.map f := by
    ext z
    rcases z with ⟨i,p⟩
    have hf (x : Leaf n) : f x = (x,none) := rfl
    cases p <;> simp [active,hf]
  simp [h,Leaf]

private theorem folds (n : ℕ) : Folds (graph n).Adj (TwoHubComparison.core (active n : Set (Label n)))
    project (Equiv.refl _) := by
  rintro (a|⟨i,p⟩) (b|⟨j,q⟩) h
  · exact False.elim h
  · change q=none at h
    subst q
    exact Or.inr ⟨rfl,by simp [TwoHubComparison.core,active,anchor,project]⟩
  · change p=none at h
    subst p
    exact Or.inr ⟨rfl,by simp [TwoHubComparison.core,active,anchor,project]⟩
  · exact Or.inl (by change Sum.inr (anchor i) = Sum.inr (anchor j); rw [h.1])

private theorem root_strict {n} (hn : 0 < n) (i : Leaf n) {t : ℝ} (ht : 0 < t) :
    prob (graph n).Adj (Sum.inl false) (Sum.inr (anchor i)) t <
      prob (clique (graph n).Adj (Sum.inl false)) (Sum.inl false) (Sum.inr (anchor i)) t := by
  apply TwoHubComparison.attached_strict (active n) (by simp [active,anchor])
    (by rw [active_card]; omega) _ project rfl rfl (folds n) _ ht
  rintro (b|⟨j,q⟩) h
  · exact False.elim h
  · simpa [TwoHubComparison.core,TwoHubComparison.root,active,graph,adjacent] using h

private def switch {n} : Vertex n ≃ Vertex n := Equiv.sumCongr (Equiv.boolNot) (Equiv.refl _)

theorem strict {n} (hn : 0 < n) (b : Bool) (i : Leaf n) {t : ℝ} (ht : 0 < t) :
    prob (graph n).Adj (Sum.inl b) (Sum.inr (anchor i)) t <
      prob (clique (graph n).Adj (Sum.inl b)) (Sum.inl b) (Sum.inr (anchor i)) t := by
  cases b with
  | false => exact root_strict hn i ht
  | true =>
    let f := (switch : Vertex n ≃ Vertex n)
    have he (x y) : (graph n).Adj x y ↔ (graph n).Adj (f x) (f y) := by
      cases x <;> cases y <;> rfl
    have hc (x y) : clique (graph n).Adj (Sum.inl true) x y ↔
        clique (graph n).Adj (f (Sum.inl true)) (f x) (f y) := by
      simp only [clique,ne_eq,f.injective.eq_iff,←he]
    rw [ContactStateCounts.probability_transport f he,ContactStateCounts.probability_transport f hc]
    exact root_strict hn i ht

def sample {n} (x : Vertex n) : (Finset.univ : Finset (Vertex n)) := ⟨x,Finset.mem_univ _⟩

/-- The upstream comparison on the sample containing the entire regular graph. -/
theorem comparison_all {n} (hn : 0 < n) (b : Bool) (i : Leaf n) {t : ℝ} (ht : 0 ≤ t) :
    comparison (graph n) Finset.univ (sample (.inl b)) (sample (.inr (anchor i))) t := by
  let f : (Finset.univ : Finset (Vertex n)) ≃ Vertex n :=
    ⟨Subtype.val, sample, fun _ => rfl, fun _ => rfl⟩
  let R (x y : (Finset.univ : Finset (Vertex n))) := (graph n).Adj x.val y.val
  have he (x y) : R x y ↔ (graph n).Adj (f x) (f y) := Iff.rfl
  have hc (x y) : clique R (sample (.inl b)) x y ↔
      clique (graph n).Adj (f (sample (.inl b))) (f x) (f y) := by
    simp only [clique,ne_eq,f.injective.eq_iff,←he]
  change prob R _ _ t ≤ prob (clique R _) _ _ t
  rw [ContactStateCounts.probability_transport f he,ContactStateCounts.probability_transport f hc]
  rcases ht.eq_or_lt with rfl|ht
  · have hz (S : Vertex n → Vertex n → Prop) (x y : Vertex n) :
        prob S x y 0 = (successes S x y 0 : ℝ) := by
      unfold prob
      simp only [mul_zero, Real.exp_zero, one_mul]
      rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
      simp
    rw [hz,hz]
    rfl
  · exact (strict hn b i ht).le

/-- Any clique through either hub contains at most one of its neighbors. -/
theorem hub_clique_card {n} (b : Bool) (C : Finset (Vertex n)) (hb : Sum.inl b ∈ C)
    (hC : ∀ a ∈ C, ∀ z ∈ C, a ≠ z → (graph n).Adj a z) : C.card ≤ 2 := by
  have leaf_of {v} (hv : v ∈ C.erase (.inl b)) : ∃ i : Leaf n, v = .inr (anchor i) := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
    have ha := hC _ hb _ hm hne.symm
    rcases v with b'|⟨i,p⟩
    · exact False.elim ha
    · exact ⟨i,by change p = none at ha; subst p; rfl⟩
  have hcard : (C.erase (.inl b)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    by_contra hne
    have hed := hC _ (Finset.mem_of_mem_erase hv) _ (Finset.mem_of_mem_erase hw) hne
    obtain ⟨i,rfl⟩ := leaf_of hv
    obtain ⟨j,rfl⟩ := leaf_of hw
    exact hed.2
  rw [Finset.card_erase_of_mem hb] at hcard
  omega

abbrev fullGraph (n : ℕ) :=
  (graph n).induce (↑(Finset.univ : Finset (Vertex n)) : Set (Vertex n))

/-- The simple path through the other hub leaves the closed neighborhood of the source. -/
theorem outside_path {n} (b : Bool) (i : Leaf n) :
    ∃ p : (fullGraph n).Walk (sample (.inl b)) (sample (.inr (anchor i))), p.IsPath ∧
      ∃ z ∈ p.support, z ≠ sample (.inl b) ∧ ¬(graph n).Adj (.inl b) z.val := by
  obtain ⟨j,hj⟩ := exists_ne i
  let p : (fullGraph n).Walk (sample (.inl b)) (sample (.inr (anchor i))) :=
    .cons (v := sample (.inr (anchor j))) (by rfl)
      (.cons (v := sample (.inl (!b))) (by rfl)
        (.cons (v := sample (.inr (anchor i))) (by rfl) .nil))
  refine ⟨p, ?_, sample (.inl (!b)), ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    cases b <;> simp [p,SimpleGraph.Walk.support,sample,anchor,hj]
  · simp [p,SimpleGraph.Walk.support]
  · cases b <;> simp [sample]
  · exact fun h => h

end RegularContactGraphs

#print axioms RegularContactGraphs.regular
#print axioms RegularContactGraphs.strict

#print axioms RegularContactGraphs.comparison_all
#print axioms RegularContactGraphs.hub_clique_card
#print axioms RegularContactGraphs.outside_path
