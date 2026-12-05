import OMAStatements.S_mo_266591

/-!
# Proof of MathOverflow 266591

For any finite graph `G` on `V` with all degrees at most `3` and any vertex `v : V` reaching every
vertex by a walk of length at most `D`, we partition vertices by shortest-walk distance `k ≤ D` into
spheres `S k` of vertices reachable in length `≤ k` and not `≤ k - 1`. Then `S 0 ⊆ {v}` has size at
most `3^0 = 1`, and `S (k + 1) ⊆ (S k).biUnion (fun u => G.neighborFinset u)` gives
`|S (k + 1)| ≤ 3 * |S k|`, yielding `|V| ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i`.
-/

open SimpleGraph

namespace OMA.P_mo_266591

private lemma walk_split_last {V : Type} {G : SimpleGraph V} {v w : V}
    (p : G.Walk v w) (hp : 0 < p.length) :
    ∃ (u : V) (q : G.Walk v u), G.Adj u w ∧ p.length = q.length + 1 := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | @cons a b c hab p' ih =>
    cases p' with
    | nil => exact ⟨a, .nil, hab, rfl⟩
    | cons hbd q' =>
      rcases ih (Nat.succ_pos _) with ⟨u, q, hu, hlen⟩
      exact ⟨u, .cons hab q, hu, by simp [hlen]⟩

private lemma walk_append_adj {V : Type} {G : SimpleGraph V} {v u w : V}
    (r : G.Walk v u) (hadj : G.Adj u w) :
    ∃ s : G.Walk v w, s.length = r.length + 1 := by
  induction r with
  | nil => exact ⟨.cons hadj .nil, rfl⟩
  | cons hab q ih =>
    rcases ih hadj with ⟨s, hs⟩
    exact ⟨.cons hab s, by simp [hs]⟩

private lemma sum_le_sum_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end OMA.P_mo_266591

open OMA.P_mo_266591

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  classical
  intro V _ _ G _ D v hdeg hreach
  let hasWalk : V → ℕ → Prop := fun w k => ∃ p : G.Walk v w, p.length ≤ k
  let S : ℕ → Finset V := fun k =>
    Finset.univ.filter fun w => hasWalk w k ∧ (k = 0 ∨ ¬ hasWalk w (k - 1))
  have hS0 : (S 0).card ≤ 3 ^ 0 := by
    have hsub : S 0 ⊆ {v} := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw.1 with ⟨p, hp⟩
      have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      cases p with
      | nil => exact Finset.mem_singleton_self v
      | cons _ _ => simp at hp0
    exact (Finset.card_le_card hsub).trans (by simp)
  have hS_step : ∀ k : ℕ, S (k + 1) ⊆ (S k).biUnion (fun u => G.neighborFinset u) := by
    intro k w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel] at hw
    rcases hw with ⟨⟨p, hp⟩, hnot⟩
    have hnot' : ¬ hasWalk w k := hnot.resolve_left (Nat.succ_ne_zero k)
    have hp_pos : 0 < p.length := by
      cases p with
      | nil => exact absurd ⟨.nil, Nat.zero_le k⟩ hnot'
      | cons _ _ => exact Nat.succ_pos _
    rcases walk_split_last p hp_pos with ⟨u, q, hadj, hplen⟩
    have hu_walk : hasWalk u k := ⟨q, by omega⟩
    have hu_not : k = 0 ∨ ¬ hasWalk u (k - 1) := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · refine Or.inr fun ⟨r, hr⟩ => hnot' ?_
        rcases walk_append_adj r hadj with ⟨s, hs⟩
        exact ⟨s, by omega⟩
    have hu_mem : u ∈ S k := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu_walk, hu_not⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu_mem, (G.mem_neighborFinset u w).mpr hadj⟩
  have hS_card : ∀ k : ℕ, (S k).card ≤ 3 ^ k := by
    intro k
    induction k with
    | zero => exact hS0
    | succ k ih =>
      calc (S (k + 1)).card ≤ ((S k).biUnion (fun u => G.neighborFinset u)).card :=
            Finset.card_le_card (hS_step k)
        _ ≤ ∑ u ∈ S k, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ = ∑ u ∈ S k, G.degree u := by
            refine Finset.sum_congr rfl fun u _ => G.card_neighborFinset_eq_degree u
        _ ≤ ∑ _u ∈ S k, 3 := sum_le_sum_nat (S k) (fun u => G.degree u) (fun _ => 3) fun u _ => hdeg u
        _ = (S k).card * 3 := by simp
        _ ≤ 3 ^ k * 3 := Nat.mul_le_mul_right 3 ih
        _ = 3 ^ (k + 1) := (pow_succ 3 k).symm
  have huniv_sub : Finset.univ ⊆ (Finset.range (D + 1)).biUnion S := by
    intro w _
    have hex : ∃ m, hasWalk w m := ⟨D, hreach w⟩
    let m := Nat.find hex
    have hm_le : m ≤ D := Nat.find_min' hex (hreach w)
    have hm_spec : hasWalk w m := Nat.find_spec hex
    have hm_not : m = 0 ∨ ¬ hasWalk w (m - 1) := by
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · refine Or.inr (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one))
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hm_spec, hm_not⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ ≤ ((Finset.range (D + 1)).biUnion S).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ i ∈ Finset.range (D + 1), (S i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i :=
        sum_le_sum_nat (Finset.range (D + 1)) (fun i => (S i).card) (fun i => 3 ^ i) fun i _ => hS_card i
