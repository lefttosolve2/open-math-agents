import Research.ChronologicalContacts

/-!
# Complete bipartite contact probabilities in degree three

The K₃,₃ model has a part of three vertices on either side. Its comparator
is a four-clique on the same six labels, with the remaining two labels isolated.
A contact is one ordered pair of labels. Grouping the 36 contacts by their
successor state gives a finite table. The row certificate below proves a strict
difference in the number of successful words at every length at least two.

The word iteration lemma is from Left to Solve reduction mo-264127.R2.H2.R1
at commit d3b1933a9c2d34036bcfd130ce02211b57c31ed1 (Apache-2.0).
-/

namespace ContactStateCounts
open OMA.S_mo_264127
variable {V : Type} [Fintype V] [DecidableEq V]

theorem wordIteration (R : V → V → Prop) [DecidableRel R] (j : V)
    (u : ℕ → Finset V → ℕ)
    (base : ∀ A, u 0 A = if j ∈ A then 1 else 0)
    (step : ∀ k A, u (k+1) A = ∑ e : V × V,
      u k (if e.1 ∈ A ∧ R e.1 e.2 then insert e.2 A else A))
    (i : V) (k : ℕ) : u k {i} = successes R i j k := by
  classical
  have iter : ∀ k A, u k A = ∑ w : Fin k → V × V, if ∃ v ∈ A, hit R v j k w then 1 else 0 := by
    intro n; induction n with
    | zero => intro A; simpa [hit] using base A
    | succ k ih =>
      intro A
      rw [step]
      let E := Fin.consEquiv (fun _ : Fin (k+1) => V × V)
      rw [← E.sum_comp (fun w : Fin (k+1) → V × V => if ∃ v ∈ A, hit R v j (k+1) w then (1:ℕ) else 0)]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      rw [ih]
      apply Finset.sum_congr rfl
      intro w _
      change (if ∃ v ∈ _, hit R v j k w then (1:ℕ) else 0) =
        (if ∃ v ∈ A, hit R v j (k+1) (Fin.cons e w) then 1 else 0)
      simp only [hit,Fin.cons_zero,Fin.tail_cons]
      have hiff : (∃ v ∈ (if e.1 ∈ A ∧ R e.1 e.2 then insert e.2 A else A), hit R v j k w) ↔
          (∃ v ∈ A, hit R v j k w ∨ v = e.1 ∧ R e.1 e.2 ∧ hit R e.2 j k w) := by
        by_cases good : e.1 ∈ A ∧ R e.1 e.2
        · rw [if_pos good]
          constructor
          · rintro ⟨v,hv,hh⟩
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ⟨e.1,good.1,Or.inr ⟨rfl,good.2,hh⟩⟩
            · exact ⟨v,hv,Or.inl hh⟩
          · rintro ⟨v,hv,hh | ⟨_,_,hh⟩⟩
            · exact ⟨v,Finset.mem_insert_of_mem hv,hh⟩
            · exact ⟨e.2,Finset.mem_insert_self _ _,hh⟩
        · rw [if_neg good]
          constructor
          · rintro ⟨v,hv,hh⟩; exact ⟨v,hv,Or.inl hh⟩
          · rintro ⟨v,hv,hh | ⟨rfl,he,hh⟩⟩
            · exact ⟨v,hv,hh⟩
            · exact False.elim (good ⟨hv,he⟩)
      simp only [hiff]
  rw [iter,successes,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Finset.mem_singleton,exists_eq_left]

def advance (R : V → V → Prop) [DecidableRel R] (A : Finset V) (e : V × V) : Finset V :=
  if e.1 ∈ A ∧ R e.1 e.2 then insert e.2 A else A

def counts {Q : Type} [Fintype Q] (M : Q → Q → ℕ) (base : Q → ℕ) : ℕ → Q → ℕ
  | 0, s => base s
  | k+1, s => ∑ u, M s u * counts M base k u

/-- A finite transition table computes the exact count of successful contact
words when it lumps together infected sets with the same successor counts. -/
theorem count_via_states {Q : Type} [Fintype Q] [DecidableEq Q]
    (R : V → V → Prop) [DecidableRel R] (i j : V) (tag : Finset V → Q)
    (M : Q → Q → ℕ) (out : Q → ℕ)
    (base : ∀ A, out (tag A) = if j ∈ A then 1 else 0)
    (trans : ∀ A u, M (tag A) u = (Finset.univ.filter
      (fun e : V × V => tag (advance R A e) = u)).card) (k : ℕ) :
    successes R i j k = counts M out k (tag {i}) := by
  symm
  apply wordIteration R j (fun k A => counts M out k (tag A)) base _ i k
  intro n A
  change ∑ u, M (tag A) u * counts M out n u =
    ∑ e : V × V, counts M out n (tag (advance R A e))
  let f (e : V × V) := tag (advance R A e)
  have hg := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset Q)) (g := f) (fun _ _ => Finset.mem_univ _)
    (fun e => counts M out n (f e))
  rw [← hg]
  apply Finset.sum_congr rfl
  intro u _
  rw [trans, ← Finset.sum_const_nat (m := counts M out n u) (fun e (he : e ∈ Finset.univ.filter (fun e => f e = u)) => congrArg (counts M out n) ((Finset.mem_filter.mp he).2))]


end ContactStateCounts

namespace BipartitePassage
open OMA.S_mo_264127 ContactStateCounts ChronologicalContacts

abbrev V := Fin 6
abbrev Q := Fin 17

def edge (x y : V) : Prop := (x < 3) ≠ (y < 3)

instance : DecidableRel edge := fun x y => inferInstanceAs (Decidable ((x < 3) ≠ (y < 3)))

def relation (b : Bool) (x y : V) : Prop :=
  if b then clique edge 0 x y else edge x y

instance (b : Bool) : DecidableRel (relation b) := fun x y => by
  unfold relation clique
  infer_instance

/-- States 0–11 encode the two occupied part sizes as 3a+b. States 12–15
encode the occupied clique size plus 12. State 16 means the target was reached. -/
def tag (b : Bool) (A : Finset V) : Q :=
  if 3 ∈ A then 16
  else if b then Fin.ofNat 17 (12 + (A.filter fun x => x = 0 ∨ 3 < x).card)
  else Fin.ofNat 17 (3*(A.filter fun x => x < 3).card + (A.filter fun x => 3 < x).card)

def output (i : Q) : ℕ := if i = 16 then 1 else 0

def trans : Q → Q → ℕ :=
  ![![36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 33, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 30, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 33, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 32, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 31, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 30, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 31, 2, 0, 1, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 2, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 6, 0, 0, 0, 0, 0, 3],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 3, 0, 0, 0, 0, 3],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 3],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 2, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 2, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 3],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36]]

/-- Each next row is the preceding row multiplied by M minus a nonnegative
multiple of that row. The first row subtracts the two initial states, and the
last vanishes. Nonnegative initial values therefore propagate to every length. -/
private def row : Fin 9 → Q → ℤ :=
  ![![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, -3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0],
  ![0, 0, 0, -6, -8, -2, 0, -4, 0, 0, 0, 0, 0, 6, 8, 4, 2],
  ![0, 0, 0, -12, -20, -8, 0, -16, -16, 0, -4, 0, 0, 12, 20, 24, 20],
  ![0, 0, 0, -12, -24, -12, 0, -24, -64, 0, -8, -44, 0, 12, 24, 64, 88],
  ![0, 0, 0, -12, -24, -12, 0, -24, -96, 0, -8, -196, 0, 12, 24, 112, 224],
  ![0, 0, 0, -12, -24, -12, 0, -24, -96, 0, -8, -412, 0, 12, 24, 160, 392],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -216, 0, 0, 0, 48, 168],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def rate : Fin 8 → ℕ := ![30, 31, 31, 32, 32, 32, 33, 33]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem table_correct : ∀ (b : Bool) (A : Finset V) (u : Q),
    trans (tag b A) u = (Finset.univ.filter
      (fun e : V × V => tag b (advance (relation b) A e) = u)).card := by
  decide +kernel

private theorem from_table (b : Bool) (k : ℕ) :
    successes (relation b) 0 3 k = counts trans output k (tag b {0}) := by
  apply count_via_states _ _ _ _ _ _ _ (table_correct b)
  revert b
  decide +kernel

private def value (k : ℕ) (r : Fin 9) : ℤ :=
  ∑ i, row r i * counts trans output k i

private theorem row_step : ∀ (r : Fin 8) (j : Q),
    ∑ i, row r.castSucc i * trans i j =
      (rate r : ℤ) * row r.castSucc j + row r.succ j := by decide +kernel

private theorem value_step (k : ℕ) (r : Fin 8) :
    value (k+1) r.castSucc = (rate r : ℤ) * value k r.castSucc + value k r.succ := by
  simp only [value, counts, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  conv_lhs =>
    simp only [← mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, row_step, add_mul, Finset.sum_add_distrib, mul_assoc]

private theorem value_last (k : ℕ) : value k 8 = 0 := by
  have h : ∀ j, row 8 j = 0 := by decide +kernel
  simp [value,h]

private theorem value_nonneg (k : ℕ) : ∀ r, 0 ≤ value k r := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    intro r
    refine Fin.lastCases ?_ (fun s => ?_) r
    · exact le_of_eq (value_last _).symm
    · rw [value_step]
      exact add_nonneg (mul_nonneg (by positivity) (ih _)) (ih _)

private theorem value_zero (k : ℕ) :
    value k 0 = (counts trans output k 13 : ℤ) - counts trans output k 3 := by
  have h : ∀ i, row 0 i = (if i = 13 then 1 else 0) - (if i = 3 then 1 else 0) := by decide +kernel
  simp [value, h, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem value_strict (k : ℕ) : 0 < value (k+2) 0 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h := value_step (k+2) 0
    change value (k+1+2) 0 = 30 * value (k+2) 0 + value (k+2) 1 at h
    linarith [value_nonneg (k+2) 1]

theorem successes_le (k : ℕ) : successes edge 0 3 k ≤ successes (clique edge 0) 0 3 k := by
  change successes (relation false) 0 3 k ≤ successes (relation true) 0 3 k
  rw [from_table, from_table]
  have h := value_nonneg k 0
  rw [value_zero] at h
  change counts trans output k 3 ≤ counts trans output k 13
  omega

theorem successes_lt (k : ℕ) : successes edge 0 3 (k+2) < successes (clique edge 0) 0 3 (k+2) := by
  change successes (relation false) 0 3 (k+2) < successes (relation true) 0 3 (k+2)
  rw [from_table, from_table]
  have h := value_strict k
  rw [value_zero] at h
  change counts trans output (k+2) 3 < counts trans output (k+2) 13
  omega


private def normalize (i j : V) : V ≃ V :=
  let flip := ((Equiv.swap (0:V) 3).trans (Equiv.swap 1 4)).trans (Equiv.swap 2 5)
  let orient := if i < 3 then Equiv.refl V else flip
  (orient.trans (Equiv.swap (orient i) 0)).trans (Equiv.swap (orient j) 3)

private theorem normalize_spec : ∀ i j, edge i j →
    normalize i j i = 0 ∧ normalize i j j = 3 ∧
    ∀ x y, edge x y ↔ edge (normalize i j x) (normalize i j y) := by decide +kernel

private theorem iso_counts {R T : V → V → Prop} (f : V ≃ V)
    (h : ∀ a b, R a b ↔ T (f a) (f b)) (i j : V) (k : ℕ) :
    successes R i j k = successes T (f i) (f j) k := by
  apply le_antisymm
  · apply count_le (q := f) (e := f.prodCongr f)
    exact fun x y hxy => Or.inr ⟨rfl,(h x y).mp hxy⟩
  · have back : Folds T R f.symm (f.symm.prodCongr f.symm) := by
      intro x y hxy
      exact Or.inr ⟨rfl,(h _ _).mpr (by simpa using hxy)⟩
    simpa using count_le back (f i) (f j) k

theorem all_edges_counts (i j : V) (hij : edge i j) (k : ℕ) :
    successes edge i j k ≤ successes (clique edge i) i j k ∧
    successes edge i j (k+2) < successes (clique edge i) i j (k+2) := by
  let f := normalize i j
  obtain ⟨hi,hj,he⟩ := normalize_spec i j hij
  change f i = 0 at hi
  change f j = 3 at hj
  change ∀ x y, edge x y ↔ edge (f x) (f y) at he
  have hc (x y : V) : clique edge i x y ↔ clique edge 0 (f x) (f y) := by
    rw [←hi]
    simp only [clique, ne_eq, f.injective.eq_iff, ← he i x, ← he i y]
  have ed n : successes edge i j n = successes edge 0 3 n := by
    simpa only [hi,hj] using iso_counts f he i j n
  have cl n : successes (clique edge i) i j n = successes (clique edge 0) 0 3 n := by
    simpa only [hi,hj] using iso_counts f hc i j n
  rw [ed,cl,ed,cl]
  exact ⟨successes_le k, successes_lt k⟩

theorem all_edges_strict (i j : V) (hij : edge i j) {t : ℝ} (ht : 0 < t) :
    prob edge i j t < prob (clique edge i) i j t :=
  prob_lt (fun k => (all_edges_counts i j hij k).1) (all_edges_counts i j hij 0).2 ht

end BipartitePassage


namespace ContactStateCounts
open OMA.S_mo_264127

private theorem transport_hit {U W : Type} {R : U → U → Prop} {T : W → W → Prop}
    (f : U ≃ W) (h : ∀ a b, R a b ↔ T (f a) (f b))
    (x y : U) (k : ℕ) (w : Fin k → U × U) :
    hit R x y k w ↔ hit T (f x) (f y) k (fun j => (f (w j).1, f (w j).2)) := by
  induction k generalizing x with
  | zero => exact f.injective.eq_iff.symm
  | succ k ih =>
    change (hit R x y k (Fin.tail w) ∨
      x = (w 0).1 ∧ R (w 0).1 (w 0).2 ∧ hit R (w 0).2 y k (Fin.tail w)) ↔ _
    rw [hit, ih, ih]
    simp only [Fin.tail, f.injective.eq_iff, h]
    rfl

theorem probability_transport {U W : Type} [Fintype U] [Fintype W]
    {R : U → U → Prop} {T : W → W → Prop} (f : U ≃ W)
    (h : ∀ a b, R a b ↔ T (f a) (f b)) (x y : U) (t : ℝ) :
    prob R x y t = prob T (f x) (f y) t := by
  classical
  have counts (k : ℕ) : successes R x y k = successes T (f x) (f y) k := by
    unfold successes
    rw [Finset.card_filter, Finset.card_filter]
    apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => f.prodCongr f)
    intro w
    change (if hit R x y k w then 1 else 0) = if hit T (f x) (f y) k
      (fun j => (f (w j).1,f (w j).2)) then 1 else 0
    rw [transport_hit f h]
  simp only [prob, Fintype.card_congr f, counts]

end ContactStateCounts

namespace BipartitePassage
open OMA.S_mo_264127 ContactStateCounts

def graph : SimpleGraph V where
  Adj := edge
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

theorem cubic : graph.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  change (Finset.univ.filter (edge v)).card = 3
  revert v
  decide +kernel

theorem no_source_triangle : ∀ i : V, ¬∃ C : Finset V, C.card = 3 ∧ i ∈ C ∧
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → graph.Adj a b := by decide +kernel

theorem comparison_all (i j : (Finset.univ : Finset V)) (hij : graph.Adj i.val j.val)
    {t : ℝ} (ht : 0 ≤ t) : comparison graph Finset.univ i j t := by
  let f : (Finset.univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun x => ⟨x,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  let R (x y : (Finset.univ : Finset V)) := graph.Adj x.val y.val
  have he (x y) : R x y ↔ edge (f x) (f y) := Iff.rfl
  have hc (x y) : clique R i x y ↔ clique edge (f i) (f x) (f y) := by
    simp only [clique, ne_eq, f.injective.eq_iff, ←he]
  change prob R i j t ≤ prob (clique R i) i j t
  rw [probability_transport f he, probability_transport f hc]
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (ChronologicalContacts.summable_terms _ _ _ ht).tsum_le_tsum _
    (ChronologicalContacts.summable_terms _ _ _ ht)
  intro k
  have h : (successes edge (f i) (f j) k : ℝ) ≤
      successes (clique edge (f i)) (f i) (f j) k := by
    exact_mod_cast (all_edges_counts (f i) (f j) hij k).1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

private def vertex (i : V) : (Finset.univ : Finset V) := ⟨i,Finset.mem_univ _⟩

private abbrev induced := graph.induce (↑(Finset.univ : Finset V) : Set V)

private def outsideWalk : induced.Walk (vertex 0) (vertex 3) :=
  .cons (v := vertex 4) (show edge 0 4 by decide)
    (.cons (v := vertex 1) (show edge 4 1 by decide)
      (.cons (v := vertex 3) (show edge 1 3 by decide) .nil))

/-- The sample includes the simple path 0–4–1–3. Its third vertex is neither
the source nor one of its neighbors, as required in the unresolved branch. -/
theorem outside_path : ∃ p : induced.Walk (vertex 0) (vertex 3), p.IsPath ∧
    ∃ z ∈ p.support, z ≠ vertex 0 ∧ ¬graph.Adj (vertex 0).val z.val := by
  refine ⟨outsideWalk, ?_, vertex 1, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    decide +kernel
  · decide +kernel
  · decide
  · decide

end BipartitePassage

#print axioms BipartitePassage.comparison_all
#print axioms BipartitePassage.outside_path

#print axioms BipartitePassage.all_edges_strict
