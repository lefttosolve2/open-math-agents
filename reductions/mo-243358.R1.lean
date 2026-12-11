import OMAStatements.S_mo_243358
import Mathlib

namespace OMA.R_mo_243358_R1

open OMA.S_mo_243358

/-- Compare ordered almost-induced matchings with induced matchings in a square
bipartite matrix. The input uses only entries strictly above its diagonal. -/
def H1 : Prop :=
  ∃ C N : ℕ, 0 < C ∧ ∀ n ≥ N, ∀ R : Fin n → Fin n → Prop,
    (∀ x y, R x y → x < y) →
    (∃ c : {p : Fin n × Fin n // R p.1 p.2} → Fin n,
      ∀ p q, p ≠ q → c p = c q →
        p.val.1 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2 ∧ ¬ (R p.val.1 q.val.2 ∧ R q.val.1 p.val.2)) →
    ∃ T : Fin n → Fin n → Prop,
      (∃ d : {p : Fin n × Fin n // T p.1 p.2} → Fin n,
        ∀ p q, p ≠ q → d p = d q →
          p.val.1 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2 ∧ ¬ T p.val.1 q.val.2 ∧ ¬ T q.val.1 p.val.2) ∧
      Nat.card {p : Fin n × Fin n // R p.1 p.2} ≤ C * Nat.card {p : Fin n × Fin n // T p.1 p.2}

/-- Convert a square bipartite induced-matching construction with at most `n`
labels into an `n`-vertex graph with exactly `n` labels, at constant cost. -/
def H2 : Prop :=
  ∃ D N : ℕ, 0 < D ∧ ∀ n ≥ N, ∀ T : Fin n → Fin n → Prop,
    (∃ d : {p : Fin n × Fin n // T p.1 p.2} → Fin n,
      ∀ p q, p ≠ q → d p = d q →
        p.val.1 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2 ∧ ¬ T p.val.1 q.val.2 ∧ ¬ T q.val.1 p.val.2) →
    ∃ H : SimpleGraph (Fin n), HasMatchingPartition H 0 ∧
      Nat.card {p : Fin n × Fin n // T p.1 p.2} ≤ D * Nat.card H.edgeSet

theorem main : H1 → H2 → type_of% @OMA.S_mo_243358.main := by
  classical
  intro hMatrix hCompress
  obtain ⟨C, N₁, hC, matrix⟩ := hMatrix
  obtain ⟨D, N₂, hD, compress⟩ := hCompress
  refine ⟨C * D, max N₁ N₂, Nat.mul_pos hC hD, ?_⟩
  intro n hn G hG
  obtain ⟨color, _, matching⟩ := hG
  let R (x y : Fin n) : Prop := x < y ∧ G.Adj x y
  let toEdge (p : {p : Fin n × Fin n // R p.1 p.2}) : G.edgeSet :=
    ⟨s(p.val.1, p.val.2), (SimpleGraph.mem_edgeSet (G := G)).mpr p.property.2⟩
  have inj : Function.Injective toEdge := by
    intro p q hpq
    apply Subtype.ext
    have eq := Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val hpq)
    rcases eq with heq | hswap
    · exact heq
    · have hfirst := congrArg Prod.fst hswap
      have hsecond := congrArg Prod.snd hswap
      have hp := p.property.1
      have hq := q.property.1
      change p.val.1 = q.val.2 at hfirst
      change p.val.2 = q.val.1 at hsecond
      rw [hfirst, hsecond] at hp
      exact (lt_asymm hp hq).elim
  have surj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj := (SimpleGraph.mem_edgeSet (G := G)).mp he
      rcases lt_or_gt_of_ne adj.ne with hxy | hyx
      · exact ⟨⟨(x, y), hxy, adj⟩, rfl⟩
      · exact ⟨⟨(y, x), hyx, adj.symm⟩, Subtype.ext (Sym2.eq_swap)⟩
  obtain ⟨T, labels, count⟩ := matrix n ((le_max_left _ _).trans hn) R (fun _ _ h => h.1) (by
    refine ⟨fun p => color (toEdge p), ?_⟩
    intro p q hpq hc
    obtain ⟨disjoint, crossBound⟩ := matching _ _ (fun he => hpq (inj he)) hc
    have first : p.val.1 ≠ q.val.1 := fun eq =>
      disjoint p.val.1 (Sym2.mem_iff.mpr (Or.inl rfl)) (Sym2.mem_iff.mpr (Or.inl eq))
    have second : p.val.2 ≠ q.val.2 := fun eq =>
      disjoint p.val.2 (Sym2.mem_iff.mpr (Or.inr rfl)) (Sym2.mem_iff.mpr (Or.inr eq))
    refine ⟨first, second, ?_⟩
    rintro ⟨h₁, h₂⟩
    let X := {xy : Fin n × Fin n // xy.1 ∈ (toEdge p).val ∧ xy.2 ∈ (toEdge q).val ∧ G.Adj xy.1 xy.2}
    let a : X := ⟨(p.val.1, q.val.2), Sym2.mem_iff.mpr (Or.inl rfl),
      Sym2.mem_iff.mpr (Or.inr rfl), h₁.2⟩
    let b : X := ⟨(p.val.2, q.val.1), Sym2.mem_iff.mpr (Or.inr rfl),
      Sym2.mem_iff.mpr (Or.inl rfl), h₂.2.symm⟩
    have hab : a ≠ b := fun eq => p.property.1.ne (congrArg (fun t : X => t.val.1) eq)
    have two : 1 < Nat.card X := by
      letI := Fintype.ofFinite X
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨a, b, hab⟩
    exact (not_lt_of_ge (show Nat.card X ≤ 1 from crossBound)) two)
  obtain ⟨H, partition, size⟩ := compress n ((le_max_right _ _).trans hn) T labels
  have eqCard := Nat.card_congr (Equiv.ofBijective toEdge ⟨inj, surj⟩)
  refine ⟨H, partition, ?_⟩
  rw [← eqCard, Nat.mul_assoc]
  exact count.trans (Nat.mul_le_mul_left C size)

end OMA.R_mo_243358_R1
