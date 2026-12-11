import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_coloring_the_union_of_degenerate_graphs

/-- An even cycle can be colored from arbitrary lists of at least two colors. -/
private theorem cycle_list_coloring {α : Type} [DecidableEq α] (n : ℕ)
    (heven : Even (n + 3)) (L : Fin (n + 3) → Finset α)
    (hL : ∀ i, 2 ≤ (L i).card) :
    ∃ f : (cycleGraph (n + 3)).Coloring α, ∀ i, f i ∈ L i := by
  classical
  choose T hsub hcard using fun i => exists_subset_card_eq (hL i)
  by_cases hdiff : ∃ i, T (i + 1) ≠ T i
  · obtain ⟨i, hi⟩ := hdiff
    have hns : ¬ T (i + 1) ⊆ T i := fun hs =>
      hi (eq_of_subset_of_card_le hs (by rw [hcard, hcard]))
    obtain ⟨a, ha, hlast⟩ := not_subset.mp hns
    let start := i + 1
    let A (j : Fin (n + 3)) := T (j + start)
    have ha₀ : a ∈ A 0 := by simpa [A, start] using ha
    have hpick (k : ℕ) (prev : α) : ∃ b : α, b ≠ prev ∧
        ∀ hk : k < n + 3, b ∈ A ⟨k, hk⟩ := by
      by_cases hk : k < n + 3
      · have : ({prev} : Finset α).card < (A ⟨k, hk⟩).card := by simp [A, hcard]
        obtain ⟨b, hb, hbp⟩ := exists_mem_notMem_of_card_lt_card this
        exact ⟨b, by simpa using hbp, fun _ => hb⟩
      · obtain ⟨b, hb, hbp⟩ := exists_mem_notMem_of_card_lt_card
          (show ({prev} : Finset α).card < (A 0).card by simp [A, hcard])
        exact ⟨b, by simpa using hbp, fun h => (hk h).elim⟩
    choose next hnext_ne hnext_mem using hpick
    let r : ℕ → α := Nat.rec a (fun k prev => next (k + 1) prev)
    have hr_mem (j : Fin (n + 3)) : r j.val ∈ A j := by
      obtain ⟨k, hk⟩ := j
      cases k with
      | zero => exact ha₀
      | succ k => exact hnext_mem _ (r k) hk
    have hlast_index : Fin.last (n + 2) + start = i := by
      have hzero : Fin.last (n + 2) + 1 = (0 : Fin (n + 3)) := by
        apply Fin.ext
        change ((n + 2 + 1) % (n + 3)) = 0
        exact Nat.mod_self _
      calc
        Fin.last (n + 2) + start = i + (Fin.last (n + 2) + 1) := by simp [start, add_left_comm, add_comm]
        _ = i := by simp [hzero]
    have hadj (j : Fin (n + 3)) : r j.val ≠ r (j + 1).val := by
      by_cases hj : j.val + 1 < n + 3
      · have hj' : (j + 1).val = j.val + 1 := by
          change (j.val + 1) % (n + 3) = j.val + 1
          exact Nat.mod_eq_of_lt hj
        rw [hj']
        exact (hnext_ne _ (r j.val)).symm
      · have hj' : j = Fin.last (n + 2) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst j
        have hzero : Fin.last (n + 2) + 1 = (0 : Fin (n + 3)) := by
          apply Fin.ext
          change ((n + 2 + 1) % (n + 3)) = 0
          exact Nat.mod_self _
        rw [hzero]
        intro heq
        have hm := hr_mem (Fin.last (n + 2))
        change r (Fin.last (n + 2)).val ∈ T (Fin.last (n + 2) + start) at hm
        rw [hlast_index, heq] at hm
        exact hlast hm
    let f (j : Fin (n + 3)) := r (j - start).val
    refine ⟨Coloring.mk f ?_, ?_⟩
    · intro x y hxy
      rcases cycleGraph_adj.mp hxy with hx | hy
      · have h : (y - start) + 1 = x - start := by
          rw [show x = y + 1 from sub_eq_iff_eq_add'.mp hx]
          abel
        exact fun heq => hadj (y - start) (by simpa only [h] using heq.symm)
      · have h : (x - start) + 1 = y - start := by
          rw [show y = x + 1 from sub_eq_iff_eq_add'.mp hy]
          abel
        exact fun heq => hadj (x - start) (by simpa only [h] using heq)
    · intro j
      apply hsub j
      change r (j - start).val ∈ T j
      simpa [A] using hr_mem (j - start)
  · push Not at hdiff
    have hconst (j : Fin (n + 3)) : T j = T 0 := by
      obtain ⟨k, hk⟩ := j
      induction k with
      | zero => rfl
      | succ k ih =>
        have hprev : k < n + 3 := by omega
        have heq : (⟨k, hprev⟩ : Fin (n + 3)) + 1 = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hk
        rw [← heq, hdiff]
        exact ih hprev
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (T 0).card by rw [hcard]; decide)
    obtain ⟨b, hb, hba⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset α).card < (T 0).card by simp [hcard])
    have hne : b ≠ a := by simpa using hba
    let binary := cycleGraph.bicoloring_of_even (n + 3) heven
    let palette : Bool → α := fun t => if t then a else b
    have hp : Function.Injective palette := by
      intro x y
      cases x <;> cases y <;> simp [palette, hne, Ne.symm hne]
    refine ⟨Coloring.mk (palette ∘ binary) (fun h hEq => binary.valid h (hp hEq)), ?_⟩
    intro j
    apply hsub j
    rw [hconst]
    change palette (binary j) ∈ T 0
    cases binary j <;> simpa [palette]

/-- Deleting an induced even cycle leaves at most three forbidden colors at each of its vertices. -/
private theorem colorable_of_even_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (heven : Even (n + 3))
    (e : cycleGraph (n + 3) ↪g G) (hdeg : ∀ i, G.degree (e i) = 5)
    (hdelete : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) : G.Colorable 5 := by
  classical
  let S := Set.range e
  have hzero : e 0 ∈ S := ⟨0, rfl⟩
  obtain ⟨outside⟩ := hdelete (e 0)
  let exterior (v : {v : V // v ∉ S}) : Fin 5 := outside ⟨v.val, fun he => v.property (he ▸ hzero)⟩
  let N (i : Fin (n + 3)) := (G.neighborFinset (e i)).filter (fun v => v ∉ S)
  let used (i : Fin (n + 3)) := (N i).attach.image
    (fun v => exterior ⟨v.val, (mem_filter.mp (show
      v.val ∈ (G.neighborFinset (e i)).filter (fun x => x ∉ S) from v.property)).2⟩)
  let available (i : Fin (n + 3)) := (univ : Finset (Fin 5)) \ used i
  have havail (i : Fin (n + 3)) : 2 ≤ (available i).card := by
    have hadj (j : Fin (n + 3)) (hj : j = i - 1 ∨ j = i + 1) :
        j ∈ (cycleGraph (n + 3)).neighborFinset i := by rw [cycleGraph_neighborFinset]; simpa
    have hm₁ : e (i - 1) ∈ G.neighborFinset (e i) := (mem_neighborFinset G _ _).mpr <|
      e.map_rel_iff.mpr ((mem_neighborFinset (cycleGraph (n + 3)) _ _).mp (hadj _ (Or.inl rfl)))
    have hm₂ : e (i + 1) ∈ G.neighborFinset (e i) := (mem_neighborFinset G _ _).mpr <|
      e.map_rel_iff.mpr ((mem_neighborFinset (cycleGraph (n + 3)) _ _).mp (hadj _ (Or.inr rfl)))
    have hne : e (i + 1) ≠ e (i - 1) := by
      intro heq
      have h := cycleGraph_degree_three_le (n := n) (v := i)
      rw [cycleGraph_degree_two_le] at h
      simp [e.injective heq] at h
    have htwo : e (i + 1) ∈ (G.neighborFinset (e i)).erase (e (i - 1)) :=
      mem_erase.mpr ⟨hne, hm₂⟩
    have hn : (N i).card ≤ 3 := by
      calc
        (N i).card ≤ (((G.neighborFinset (e i)).erase (e (i - 1))).erase (e (i + 1))).card := by
          apply card_le_card
          intro v hv
          have hh := mem_filter.mp (show v ∈ (G.neighborFinset (e i)).filter (fun x => x ∉ S) from hv)
          exact mem_erase.mpr ⟨fun eq => hh.2 ⟨_, eq.symm⟩,
            mem_erase.mpr ⟨fun eq => hh.2 ⟨_, eq.symm⟩, hh.1⟩⟩
        _ = 3 := by rw [card_erase_of_mem htwo, card_erase_of_mem hm₁,
                        card_neighborFinset_eq_degree, hdeg]
    have hu : (used i).card ≤ 3 := by
      exact card_image_le.trans (by simpa using hn)
    dsimp [available]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨inside, hinside⟩ := cycle_list_coloring n heven available havail
  let f (v : V) : Fin 5 := if hv : v ∈ S then inside (Classical.choose hv) else exterior ⟨v, hv⟩
  have hi (i : Fin (n + 3)) : f (e i) = inside i := by
    have hv : e i ∈ S := ⟨i, rfl⟩
    unfold f
    rw [dif_pos hv, e.injective (Classical.choose_spec hv)]
  have ho (v : V) (hv : v ∉ S) : f v = exterior ⟨v, hv⟩ := dif_neg hv
  have hcross (i : Fin (n + 3)) (v : V) (hv : v ∉ S) (ha : G.Adj (e i) v) :
      inside i ≠ exterior ⟨v, hv⟩ := by
    intro heq
    have hm : v ∈ N i := mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr ha, hv⟩
    have hused : exterior ⟨v, hv⟩ ∈ used i := mem_image.mpr ⟨⟨v, hm⟩, mem_attach _ _, rfl⟩
    exact (mem_sdiff.mp (hinside i)).2 (heq ▸ hused)
  refine ⟨Coloring.mk f ?_⟩
  intro v w hadj
  by_cases hv : v ∈ S
  · obtain ⟨i, rfl⟩ := hv
    rw [hi]
    by_cases hw : w ∈ S
    · obtain ⟨j, rfl⟩ := hw
      rw [hi]
      exact inside.valid (e.map_rel_iff.mp hadj)
    · rw [ho w hw]
      exact hcross i w hw hadj
  · rw [ho v hv]
    by_cases hw : w ∈ S
    · obtain ⟨j, rfl⟩ := hw
      rw [hi]
      exact (hcross j v hv hadj.symm).symm
    · rw [ho w hw]
      exact outside.valid hadj

/-
The density threshold is the k = 6 case of Kostochka and Yancey's
Theorem 4 in A Brooks-type result for sparse critical graphs (arXiv:1408.0846).
The present reduction formally proves the even-cycle extension and leaves
the critical-graph bound as a separate obligation.
-/

/-- The lower-density range below the Kostochka–Yancey bound for six-critical graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    12 ≤ Fintype.card V →
    5 * (∑ v : V, G.degree v) + 18 < 28 * Fintype.card V →
    (∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) → G.Colorable 5

/-- Above that threshold it suffices to consider unions with no induced even cycle of degree-five vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (F ⊔ D).edgeFinset.card →
    28 * Fintype.card V ≤ 5 * (∑ v : V, (F ⊔ D).degree v) + 18 →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (∀ n : ℕ, Even (n + 3) → ∀ e : cycleGraph (n + 3) ↪g (F ⊔ D),
      ∃ i, 5 < (F ⊔ D).degree (e i)) →
    (F ⊔ D).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1.H1 := by
  intro hlow hhigh V _ _ F D _ _ hn hF hD hdis hconn hsingle hpair hmin hmaxF hmaxD hedge hdel
  classical
  by_cases h : 5 * (∑ v : V, (F ⊔ D).degree v) + 18 < 28 * Fintype.card V
  · exact hlow V (F ⊔ D) hn h hdel
  by_cases hcycle : ∃ n : ℕ, Even (n + 3) ∧ ∃ e : cycleGraph (n + 3) ↪g (F ⊔ D),
      ∀ i, (F ⊔ D).degree (e i) = 5
  · obtain ⟨n, heven, e, hdeg⟩ := hcycle
    exact colorable_of_even_cycle (F ⊔ D) heven e hdeg hdel
  · refine hhigh V F D hn hF hD hdis hconn hsingle hpair hmin hmaxF hmaxD hedge
      (Nat.le_of_not_gt h) hdel ?_
    intro n heven e
    by_contra! hall
    exact hcycle ⟨n, heven, e, fun i => le_antisymm (hall i) (hmin (e i))⟩

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R1
