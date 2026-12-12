import OMAStatements.S_wp_woodall_s_conjecture
import Mathlib

/-!
Reduction of Woodall's conjecture (`wp-woodall-s-conjecture`) by unconditionally discharging
`k ≤ 1`, digraphs without dicuts (including `|V| ≤ 1`), and self-loops, then splitting the
open frontier into `k = 2` (`H1`) and `k ≥ 3` (`H2`).

We prove unconditionally:
1. For `k = 0`, the empty family vacuously gives `0` disjoint dijoins; for `k = 1`, `J 0 = E`
   meets every dicut since every dicut has size `≥ 1`.
2. If no dicut exists (`∀ S, ¬ IsDicutSet E S`), setting `J _ = ∅` gives `k` pairwise disjoint
   dijoins for every `k`; hence we may assume `∃ S, IsDicutSet E S`, which forces `2 ≤ |V|`
   and `k ≤ E.card`.
3. Deleting self-loops (`a.1 = a.2`) leaves `IsDicutSet` and `dicutEdges` identical, so any
   family of `k` disjoint dijoins on the loopless arc set lifts directly to `E`.
-/

namespace OMA.R_wp_woodall_s_conjecture_R2

open OMA.S_wp_woodall_s_conjecture

private lemma isDicutSet_loopless_iff {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) :
    IsDicutSet (E.filter (fun a => a.1 ≠ a.2)) S ↔ IsDicutSet E S := by
  constructor
  · rintro ⟨hne, hnu, hno⟩
    refine ⟨hne, hnu, fun a ha h1 h2 => ?_⟩
    have hneq : a.1 ≠ a.2 := fun hEq => h1 (hEq ▸ h2)
    exact hno a (Finset.mem_filter.mpr ⟨ha, hneq⟩) h1 h2
  · rintro ⟨hne, hnu, hno⟩
    exact ⟨hne, hnu, fun a ha h1 => hno a (Finset.mem_filter.mp ha).1 h1⟩

private lemma dicutEdges_loopless_eq {V : Type} [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) :
    dicutEdges (E.filter (fun a => a.1 ≠ a.2)) S = dicutEdges E S := by
  ext a
  simp only [dicutEdges, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha, _⟩, h1, h2⟩
    exact ⟨ha, h1, h2⟩
  · rintro ⟨ha, h1, h2⟩
    exact ⟨⟨ha, fun hEq => h2 (hEq ▸ h1)⟩, h1, h2⟩

/-- The `k = 2` case of Woodall's conjecture on loopless digraphs on at least `2` vertices
having at least one dicut and at least `2` arcs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
    2 ≤ Fintype.card V → (∀ a ∈ E, a.1 ≠ a.2) →
    (∃ S : Finset V, IsDicutSet E S) → 2 ≤ E.card →
    (∀ S : Finset V, IsDicutSet E S → 2 ≤ (dicutEdges E S).card) →
      ∃ J : Fin 2 → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
        ∀ i j, i ≠ j → Disjoint (J i) (J j)

/-- The `k ≥ 3` case of Woodall's conjecture on loopless digraphs on at least `2` vertices
having at least one dicut and at least `k` arcs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    3 ≤ k → 2 ≤ Fintype.card V → (∀ a ∈ E, a.1 ≠ a.2) →
    (∃ S : Finset V, IsDicutSet E S) → k ≤ E.card →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
      ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
        ∀ i j, i ≠ j → Disjoint (J i) (J j)

theorem main : H1 → H2 → type_of% @OMA.S_wp_woodall_s_conjecture.main := by
  intro h1 h2 V _ _ E k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
    · refine ⟨fun _ => E, fun _ => ⟨Finset.Subset.refl E, fun S hS => ?_⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      have hpos : 0 < (dicutEdges E S).card := by
        have := hk S hS; omega
      have hEq : E ∩ dicutEdges E S = dicutEdges E S :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hEq]
      exact Finset.card_pos.mp hpos
    · by_cases hex : ∃ S : Finset V, IsDicutSet E S
      · obtain ⟨S₀, hS₀⟩ := hex
        have hV2 : 2 ≤ Fintype.card V := by
          obtain ⟨u, hu⟩ := hS₀.1
          have hex_out : ∃ v : V, v ∉ S₀ := by
            by_contra hall
            push Not at hall
            exact hS₀.2.1 (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨v, hv⟩ := hex_out
          have hne : u ≠ v := fun hEq => hv (hEq ▸ hu)
          have hle := Finset.card_le_univ ({u, v} : Finset V)
          rw [Finset.card_pair hne] at hle
          exact hle
        let E' := E.filter (fun a => a.1 ≠ a.2)
        have hE'_loopless : ∀ a ∈ E', a.1 ≠ a.2 := fun a ha => (Finset.mem_filter.mp ha).2
        have hS₀' : IsDicutSet E' S₀ := (isDicutSet_loopless_iff E S₀).mpr hS₀
        have hk' : ∀ S : Finset V, IsDicutSet E' S → k ≤ (dicutEdges E' S).card := by
          intro S hS
          rw [dicutEdges_loopless_eq]
          exact hk S ((isDicutSet_loopless_iff E S).mp hS)
        have hE'_card : k ≤ E'.card :=
          (hk' S₀ hS₀').trans (Finset.card_le_card (Finset.filter_subset _ _))
        have hlift : (∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E' (J i)) ∧
            ∀ i j, i ≠ j → Disjoint (J i) (J j)) →
            ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
            ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
          rintro ⟨J, hJ, hdisj⟩
          refine ⟨J, fun i => ⟨(hJ i).1.trans (Finset.filter_subset _ _), fun S hS => ?_⟩, hdisj⟩
          rw [← dicutEdges_loopless_eq]
          exact (hJ i).2 S ((isDicutSet_loopless_iff E S).mpr hS)
        apply hlift
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
        · exact h1 V E' hV2 hE'_loopless ⟨S₀, hS₀'⟩ hE'_card hk'
        · exact h2 V E' k hk3 hV2 hE'_loopless ⟨S₀, hS₀'⟩ hE'_card hk'
      · push Not at hex
        exact ⟨fun _ => ∅, fun _ => ⟨Finset.empty_subset _, fun S hS => absurd hS (hex S)⟩,
          fun _ _ _ => Finset.disjoint_empty_left _⟩

end OMA.R_wp_woodall_s_conjecture_R2
