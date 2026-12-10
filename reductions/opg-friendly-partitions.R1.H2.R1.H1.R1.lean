import OMAReductions.R_opg_friendly_partitions_R1_H2_R1
import Mathlib

/-!
Adding a vertex with a strict majority inside a cohesive set preserves
cohesion and decreases the cut by at least one. Thus the cut plus the set size
never increases. The expansion bound at the midpoint stops this process
from filling the graph if a cohesive seed starts below the midpoint budget.
-/

namespace OMA.R_opg_friendly_partitions_R1_H2_R1_H1_R1

open OMA.S_opg_friendly_partitions SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/104abdef4167c8a272bcd3a108909e3465e81782/reductions/opg-friendly-partitions.R1.H2.R1.lean#L12-L121 (via LTS Wiki)
private def inside (v : V) (A : Finset V) : ℕ :=
  ((G.neighborFinset v).filter fun w => w ∈ A).card

private def cohesive (h : ℕ) (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ v ∈ A, h + 1 ≤ inside G v A

private def crossing (A : Finset V) : ℕ := ∑ v ∈ A, inside G v Aᶜ

private def mass (A : Finset V) : ℕ := ∑ v ∈ A, inside G v A

private def budget (A : Finset V) : ℕ := A.card + crossing G A

private lemma inside_mono (v : V) {A B : Finset V} (h : A ⊆ B) :
    inside G v A ≤ inside G v B := by
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨(mem_filter.mp hw).1, h (mem_filter.mp hw).2⟩

private lemma inside_halves (v : V) (A : Finset V) :
    inside G v A + inside G v Aᶜ = G.degree v := by
  simpa only [inside, mem_compl, card_neighborFinset_eq_degree] using
    card_filter_add_card_filter_not (p := fun w => w ∈ A) (s := G.neighborFinset v)

private lemma inside_eq (v : V) (A : Finset V) : inside G v A = (A.filter (G.Adj v)).card := by
  unfold inside
  congr 1
  ext w
  simp [mem_filter, mem_neighborFinset, and_comm]

private lemma inside_insert (u v : V) (A : Finset V) (hv : v ∉ A) :
    inside G u (insert v A) = inside G u A + if G.Adj u v then 1 else 0 := by
  simp only [inside_eq, filter_insert]
  by_cases ha : G.Adj u v
  · simp [ha, card_insert_of_notMem, hv]
  · simp [ha]

private lemma mass_insert (v : V) (A : Finset V) (hv : v ∉ A) :
    mass G (insert v A) = mass G A + 2 * inside G v A := by
  unfold mass
  rw [sum_insert hv]
  simp_rw [inside_insert G _ v A hv, sum_add_distrib]
  have hs : (∑ w ∈ A, if G.Adj w v then (1 : ℕ) else 0) = inside G v A := by
    rw [inside_eq, show (A.filter (G.Adj v)).card = ∑ w ∈ A.filter (G.Adj v), (1 : ℕ) by simp,
      sum_filter]
    apply sum_congr rfl
    intro w _
    exact if_congr (adj_comm G w v) rfl rfl
  rw [hs]
  simp
  omega

private lemma mass_crossing (A : Finset V) {r : ℕ} (hr : G.IsRegularOfDegree r) :
    mass G A + crossing G A = r * A.card := by
  unfold mass crossing
  rw [← sum_add_distrib]
  simp_rw [inside_halves G _ A, show ∀ v, G.degree v = r from hr]
  simp [Nat.mul_comm]

private lemma budget_insert {h : ℕ} (hr : G.IsRegularOfDegree (2*h+1))
    {A : Finset V} {v : V} (hv : v ∉ A) (hi : h+1 ≤ inside G v A) :
    budget G (insert v A) ≤ budget G A := by
  have hOld := mass_crossing G A hr
  have hNew := mass_crossing G (insert v A) hr
  rw [mass_insert G v A hv, card_insert_of_notMem hv, Nat.mul_succ] at hNew
  unfold budget
  rw [card_insert_of_notMem hv]
  omega

private lemma friendly_of_family {h : ℕ} (hr : G.IsRegularOfDegree (2*h+1))
    (Admitted : Finset V → Prop) {seed : Finset V} (hs : cohesive G h seed)
    (ha : Admitted seed) (hproper : ∀ A, Admitted A → Aᶜ.Nonempty)
    (hadd : ∀ A v, Admitted A → v ∉ A → h+1 ≤ inside G v A → Admitted (insert v A)) :
    ∃ A : Finset V, IsFriendlyPartition G A := by
  classical
  let choices : Finset (Finset V) := univ.filter fun A => Admitted A ∧ cohesive G h A
  have hseed : seed ∈ choices := mem_filter.mpr ⟨mem_univ _, ha, hs⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image choices card ⟨seed, hseed⟩
  obtain ⟨had, hcoh⟩ := (mem_filter.mp hA).2
  refine ⟨A, hcoh.1, hproper A had, ?_⟩
  intro v
  have hparts := inside_halves G v A
  rw [hr v] at hparts
  by_cases hv : v ∈ A
  · have hi := hcoh.2 v hv
    simp only [hv, iff_true, ← mem_compl]
    change inside G v Aᶜ ≤ inside G v A
    omega
  · have hout : h+1 ≤ inside G v Aᶜ := by
      by_contra! hn
      have hi : h+1 ≤ inside G v A := by omega
      have hsub : A ⊆ insert v A := subset_insert v A
      have hnew : cohesive G h (insert v A) := by
        refine ⟨insert_nonempty _ _, fun w hw => ?_⟩
        apply (le_trans ?_ (inside_mono G w hsub))
        rcases mem_insert.mp hw with rfl | hw
        · exact hi
        · exact hcoh.2 w hw
      have hc : insert v A ∈ choices := mem_filter.mpr ⟨mem_univ _, hadd A v had hv hi, hnew⟩
      have hh := hmax _ hc
      rw [card_insert_of_notMem hv] at hh
      omega
    simp only [hv, iff_false, not_not]
    simp only [← mem_compl]
    change inside G v A ≤ inside G v Aᶜ
    omega

private lemma friendly_of_two_cohesive {h : ℕ} (hr : G.IsRegularOfDegree (2*h+1))
    {A B : Finset V} (ha : cohesive G h A) (hb : cohesive G h B) (hd : Disjoint A B) :
    ∃ P : Finset V, IsFriendlyPartition G P := by
  apply friendly_of_family G hr (fun P => Disjoint P B) ha hd
  · intro P hp
    exact hb.1.mono (fun _ hw => mem_compl.mpr (fun hv => disjoint_left.mp hp hv hw))
  · intro P v hp _ hi
    have hnot : v ∉ B := by
      intro hv
      have hsub : B ⊆ Pᶜ := fun _ hw => mem_compl.mpr (fun hw' => disjoint_left.mp hp hw' hw)
      have hin := (hb.2 v hv).trans (inside_mono G v hsub)
      have hh := inside_halves G v P
      rw [hr v] at hh
      omega
    exact disjoint_insert_left.mpr ⟨hnot, hp⟩

private def Expands (h : ℕ) : Prop :=
  ∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card → A.card + h*(h+1) ≤ crossing G A

private def SmallSeed (h : ℕ) : Prop :=
  ∃ A : Finset V, cohesive G h A ∧ A.card ≤ Fintype.card V / 2 ∧
    budget G A < 2 * (Fintype.card V / 2) + h * (h + 1)

private lemma friendly_of_small_seed {h : ℕ} (hr : G.IsRegularOfDegree (2*h+1))
    (hsize : h ≤ Fintype.card V / 2) (hpos : 0 < Fintype.card V) (hexpand : Expands G h)
    (hs : SmallSeed G h) : ∃ P : Finset V, IsFriendlyPartition G P := by
  obtain ⟨A, ha, hcard, hbudget⟩ := hs
  let b := Fintype.card V / 2
  have hmid (P : Finset V) (hp : P.card = b) : 2*b + h*(h+1) ≤ budget G P := by
    have hc := card_compl P
    have hbalanced : P.card ≤ Pᶜ.card := by dsimp [b] at hp; omega
    have he := hexpand P (hp ▸ hsize) hbalanced
    unfold budget
    omega
  apply friendly_of_family G hr (fun P => P.card ≤ b ∧ budget G P ≤ budget G A) ha ⟨hcard, le_rfl⟩
  · intro P hp
    have hc := card_compl P
    apply card_pos.mp
    dsimp [b] at hp
    omega
  · intro P v hp hv hi
    have hp' : P.card < b := by
      obtain ⟨hl, hb⟩ := hp
      by_contra! hle
      have hmid' := hmid P (le_antisymm hl hle)
      change budget G A < 2*b + h*(h+1) at hbudget
      omega
    exact ⟨by rw [card_insert_of_notMem hv]; omega, (budget_insert G hr hv hi).trans hp.2⟩

/-- Seed-free expanding 5-regular graphs have disjoint 3-cohesive sets. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N ≤ Fintype.card V → G.IsRegularOfDegree 5 → Expands G 2 → ¬ SmallSeed G 2 →
    ∃ A B : Finset V, cohesive G 2 A ∧ cohesive G 2 B ∧ Disjoint A B

/-- Seed-free expanding odd-regular graphs of degree at least seven have two cohesive sets. -/
def H2 : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
    G.IsRegularOfDegree (2*h+1) → Expands G h → ¬ SmallSeed G h →
    ∃ A B : Finset V, cohesive G h A ∧ cohesive G h B ∧ Disjoint A B

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R1_H2_R1.H1 := by
  intro h5 hlarge r hr hodd
  obtain ⟨h, rfl⟩ := hodd
  have hh : 2 ≤ h := by omega
  have hrem : ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
      G.IsRegularOfDegree (2*h+1) → Expands G h → ¬ SmallSeed G h →
      ∃ A B : Finset V, cohesive G h A ∧ cohesive G h B ∧ Disjoint A B := by
    rcases eq_or_lt_of_le hh with rfl | hl
    · exact h5
    · exact hlarge h (by omega)
  obtain ⟨N,hN⟩ := hrem
  refine ⟨max N (2*h), ?_⟩
  intro V _ _ G _ hV hreg hexp
  have hdiv : (2*h+1-1)/2 = h := by omega
  have hexpand : Expands G h := by
    change ∀ A : Finset V, (2*h+1-1)/2 ≤ A.card → A.card ≤ Aᶜ.card →
      1*A.card + ((2*h+1-1)/2)*((2*h+1-1)/2+1) ≤ crossing G A at hexp
    simpa only [Expands, hdiv, one_mul] using hexp
  by_cases hs : SmallSeed G h
  · have hcard := (le_max_right N (2*h)).trans hV
    exact friendly_of_small_seed G hreg (by omega) (by omega) hexpand hs
  · obtain ⟨A,B,ha,hb,hd⟩ := hN V G ((le_max_left N (2*h)).trans hV) hreg hexpand hs
    exact friendly_of_two_cohesive G hreg ha hb hd

end OMA.R_opg_friendly_partitions_R1_H2_R1_H1_R1
