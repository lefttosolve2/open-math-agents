import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1

/-!
# Proof of BabaiSeressConjectures.babai_seress_conjecture_alternating.R1.H1

Proves:
1. For any finite group `G` and generating set `S` with `Subgroup.closure S = ⊤`,
   `cayleyGraph S` is connected (by left-translation invariance and `Subgroup.closure_induction`).
2. Every simple path (`Walk.bypass`) in a finite graph has length at most `Fintype.card G - 1`,
   yielding `(cayleyGraph S).diam ≤ Fintype.card G - 1` and hence `groupDiam G ≤ Fintype.card G - 1`.
3. Applying `Fintype.card (alternatingGroup (Fin n))` for `n ≤ 5` (`1, 1, 1, 3, 12, 60`)
   gives `(groupDiam (alternatingGroup (Fin n)) : ℝ) ≤ (n : ℝ) ^ 3` for all `n ≤ 5`.

Credit: @IvanWest33
-/

namespace OMA

open BabaiSeressConjectures

private lemma cayleyGraph_adj_mul_left {G : Type*} [Group G] (S : Set G) (x u v : G)
    (h : (cayleyGraph S).Adj u v) : (cayleyGraph S).Adj (x * u) (x * v) := by
  simp only [cayleyGraph, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨fun heq => h.1 (mul_left_cancel heq), ?_⟩
  have h1 : (x * u)⁻¹ * (x * v) = u⁻¹ * v := by group
  have h2 : (x * v)⁻¹ * (x * u) = v⁻¹ * u := by group
  rw [h1, h2]
  exact h.2

private lemma cayleyGraph_reachable_mul_left {G : Type*} [Group G] (S : Set G) (x u v : G)
    (h : (cayleyGraph S).Reachable u v) : (cayleyGraph S).Reachable (x * u) (x * v) := by
  obtain ⟨p⟩ := h
  refine ⟨p.map ⟨fun g => x * g, fun {a b} hab => cayleyGraph_adj_mul_left S x a b hab⟩⟩

private lemma cayleyGraph_connected {G : Type*} [Group G] (S : Set G)
    (hS : Subgroup.closure S = ⊤) : (cayleyGraph S).Connected := by
  have hreach_one : ∀ g : G, (cayleyGraph S).Reachable 1 g := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
    refine Subgroup.closure_induction (p := fun y _ => (cayleyGraph S).Reachable 1 y)
      ?_ ?_ ?_ ?_ hg
    · intro s hs
      by_cases hs1 : s = 1
      · subst hs1; exact SimpleGraph.Reachable.refl 1
      · refine SimpleGraph.Adj.reachable ?_
        simp only [cayleyGraph, SimpleGraph.fromRel_adj]
        exact ⟨Ne.symm hs1, Or.inl (by simpa using hs)⟩
    · exact SimpleGraph.Reachable.refl 1
    · intro x y _ _ hx hy
      have hxy : (cayleyGraph S).Reachable (x * 1) (x * y) :=
        cayleyGraph_reachable_mul_left S x 1 y hy
      rw [mul_one] at hxy
      exact hx.trans hxy
    · intro x _ hx
      have hx' : (cayleyGraph S).Reachable (x⁻¹ * 1) (x⁻¹ * x) :=
        cayleyGraph_reachable_mul_left S x⁻¹ 1 x hx
      rw [mul_one, inv_mul_cancel] at hx'
      exact hx'.symm
  refine ⟨fun u v => (hreach_one u).symm.trans (hreach_one v)⟩

private lemma cayleyGraph_diam_le_card_sub_one {G : Type*} [Group G] [Fintype G]
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    (cayleyGraph S).diam ≤ Fintype.card G - 1 := by
  classical
  have hconn := cayleyGraph_connected S hS
  have hedist_le : ∀ u v : G, (cayleyGraph S).edist u v ≤ (Fintype.card G - 1 : ℕ) := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    let q := p.bypass
    have hnodup : q.support.Nodup := p.bypass_isPath.support_nodup
    have hcard_le : q.support.length ≤ Fintype.card G := hnodup.length_le_card
    have hlen_le : q.length ≤ Fintype.card G - 1 := by
      have hsup : q.support.length = q.length + 1 := q.length_support
      omega
    calc (cayleyGraph S).edist u v
        ≤ q.length := SimpleGraph.edist_le q
      _ ≤ (Fintype.card G - 1 : ℕ) := by exact_mod_cast hlen_le
  have hediam_le : (cayleyGraph S).ediam ≤ (Fintype.card G - 1 : ℕ) := by
    rw [SimpleGraph.ediam]
    exact iSup_le fun u => iSup_le fun v => hedist_le u v
  rw [SimpleGraph.diam]
  exact ENat.toNat_le_of_le_natCast hediam_le

private lemma groupDiam_le_card_sub_one (G : Type*) [Group G] [Fintype G] :
    groupDiam G ≤ Fintype.card G - 1 := by
  unfold groupDiam
  apply csSup_le
  · exact ⟨(cayleyGraph (Set.univ : Set G)).diam, Set.univ, Subgroup.closure_univ, rfl⟩
  · rintro d ⟨S, hS, rfl⟩
    exact cayleyGraph_diam_le_card_sub_one S hS

private lemma card_alternatingGroup_le (n : ℕ) (hn : n ≤ 5) :
    Fintype.card (alternatingGroup (Fin n)) ≤ n ^ 3 + 1 := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    simp [Fintype.card_perm]
  by_cases h2 : 2 ≤ n
  · have hmul : Fintype.card (alternatingGroup (Fin n)) * 2 = n.factorial := by
      have hidx : (alternatingGroup (Fin n)).index = 2 := by
        have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
        exact alternatingGroup.index_eq_two
      have h := Subgroup.card_mul_index (alternatingGroup (Fin n))
      rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_perm] at h
      exact h
    interval_cases n
    · have : (2 : ℕ).factorial = 2 := by decide
      omega
    · have : (3 : ℕ).factorial = 6 := by decide
      omega
    · have : (4 : ℕ).factorial = 24 := by decide
      omega
    · have : (5 : ℕ).factorial = 120 := by decide
      omega
  · have hle : Fintype.card (alternatingGroup (Fin n)) ≤ n.factorial := by
      calc Fintype.card (alternatingGroup (Fin n))
          ≤ Fintype.card (Equiv.Perm (Fin n)) :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = n.factorial := hcard_perm
    interval_cases n
    · have : (0 : ℕ).factorial = 1 := by decide
      omega
    · have : (1 : ℕ).factorial = 1 := by decide
      omega

end OMA

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1.H1 := by
  intro n hn
  have hdiam := OMA.groupDiam_le_card_sub_one (alternatingGroup (Fin n))
  have hcard := OMA.card_alternatingGroup_le n hn
  have hnat : BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) ≤ n ^ 3 := by omega
  exact_mod_cast hnat
