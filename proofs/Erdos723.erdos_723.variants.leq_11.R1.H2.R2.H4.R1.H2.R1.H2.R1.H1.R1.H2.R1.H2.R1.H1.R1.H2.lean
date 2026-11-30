import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Isolated middle rows in Case 46 of the weight-19 incidence problem

Two lines with disjoint marked supports meet outside them. The exterior balance forces
a second middle line through their intersection. The registered representatives rule
out that partner for every listed isolated row. The source of the marked supports and
all three relabellings is the imported reduction, Git blob
7b2280eaa7cac828190b383d5971b532a0e60f45 (upstream PR 115166).
The 6/37/68 decomposition is described in Bright et al., *A SAT-based Resolution of
Lam's Problem*, Figure 1, https://arxiv.org/abs/2012.04715.
-/

namespace Case46Data

def catalogueCheck
    (layout : Fin 19 → Finset (Fin 6))
    (representativeRow : Fin 50 → Fin 37 → Finset (Fin 19))
    (isolatedRows : List (Fin 50 × Fin 37)) : Bool :=
  isolatedRows.all fun ib =>
    decide ((∀ p ∈ representativeRow ib.1 ib.2, (5 : Fin 6) ∉ layout p) ∧
      ∀ d : Fin 37, d ≠ ib.2 → ∃ p ∈ representativeRow ib.1 d,
        p ∈ representativeRow ib.1 ib.2 ∨ (5 : Fin 6) ∈ layout p)

theorem isolated_obstruction {layout : Fin 19 → Finset (Fin 6)}
    {representativeRow : Fin 50 → Fin 37 → Finset (Fin 19)}
    {isolatedRows : List (Fin 50 × Fin 37)}
    (hCheck : catalogueCheck layout representativeRow isolatedRows = true)
    {i : Fin 50} {b : Fin 37} (h : (i, b) ∈ isolatedRows) :
    (∀ p ∈ representativeRow i b, (5 : Fin 6) ∉ layout p) ∧
    ∀ d : Fin 37, d ≠ b → ∃ p ∈ representativeRow i d,
      p ∈ representativeRow i b ∨ (5 : Fin 6) ∈ layout p :=
  of_decide_eq_true (List.all_eq_true.mp hCheck (i, b) h)

end Case46Data

namespace Erdos723.Isolated
open Finset

/-- When a heavy line and a middle line first meet outside the marked set, another middle
line through their meeting point avoids both of their marked supports. -/
theorem companion {A B C X Y : Type*} [Fintype A] [Fintype B]
    (M : A ⊕ (B ⊕ C) → X ⊕ Y → Bool)
    (intersection : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (balance : ∀ y : Y,
      (univ.filter fun b : B => M (.inr (.inl b)) (.inr y) = true).card +
        2 * (univ.filter fun a : A => M (.inl a) (.inr y) = true).card = 4)
    (a : A) (b : B)
    (disjoint : ∀ x : X, M (.inl a) (.inl x) = true →
      M (.inr (.inl b)) (.inl x) ≠ true) :
    ∃ c : B, c ≠ b ∧ ∀ x : X, M (.inr (.inl c)) (.inl x) = true →
      M (.inl a) (.inl x) ≠ true ∧ M (.inr (.inl b)) (.inl x) ≠ true := by
  obtain ⟨p, hp, _⟩ := intersection (.inl a) (.inr (.inl b)) (by simp)
  rcases p with x | y
  · exact (disjoint x hp.1 hp.2).elim
  · let heavy := univ.filter fun h : A => M (.inl h) (.inr y) = true
    let middle := univ.filter fun j : B => M (.inr (.inl j)) (.inr y) = true
    have ha : a ∈ heavy := (mem_filter_univ a).mpr hp.1
    have hb : b ∈ middle := (mem_filter_univ b).mpr hp.2
    have count : middle.card + 2 * heavy.card = 4 := balance y
    have thereA := card_pos.mpr ⟨a, ha⟩
    have thereB := card_pos.mpr ⟨b, hb⟩
    obtain ⟨c, hc, hne⟩ := exists_mem_ne (s := middle) (by omega) b
    have atY := (mem_filter_univ c).mp hc
    have separate {l m} (diff : l ≠ m) (hy : M l (.inr y) = true) (hy' : M m (.inr y) = true)
        {x : X} (hx : M l (.inl x) = true) (hx' : M m (.inl x) = true) : False := by
      have eq : (Sum.inl x : X ⊕ Y) = .inr y := (intersection l m diff).unique ⟨hx, hx'⟩ ⟨hy, hy'⟩
      cases eq
    refine ⟨c, hne, fun _ hx => ⟨separate (by simp) atY hp.1 hx, ?_⟩⟩
    exact separate (by simpa using hne) atY hp.2 hx

end Erdos723.Isolated

namespace Erdos723.Isolated
open Finset

/-- A canonical row obstruction excludes every labelling of its marked incidences. -/
theorem exclude_recorded
    {M : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) → Fin 19 ⊕ Fin 92 → Bool}
    {layout : Fin 19 → Finset (Fin 6)} {row : Fin 50 → Fin 37 → Finset (Fin 19)}
    {i : Fin 50} {listed : List (Fin 50 × Fin 37)}
    (intersection : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (balance : ∀ y : Fin 92,
      (univ.filter fun j : Fin 37 => M (.inr (.inl j)) (.inr y) = true).card +
        2 * (univ.filter fun h : Fin 6 => M (.inl h) (.inr y) = true).card = 4)
    (move : Equiv.Perm (Fin 19)) (heavy : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37))
    (hl : ∀ p j, j ∈ layout p ↔ M (.inl (heavy j)) (.inl (move p)) = true)
    (hr : ∀ j, (univ.filter fun p : Fin 19 => M (.inr (.inl j)) (.inl p) = true) =
      (row i (middle j)).map move.toEmbedding)
    (hi : i ∈ listed.map Prod.fst)
    (checked : Case46Data.catalogueCheck layout row listed = true) : False := by
  obtain ⟨⟨j,b⟩, hpair, heq⟩ := List.mem_map.mp hi
  change j = i at heq
  subst j
  obtain ⟨off, blocked⟩ := Case46Data.isolated_obstruction checked hpair
  let a : Fin 6 := 5
  have marked (j : Fin 37) (p : Fin 19) :
      M (.inr (.inl j)) (.inl (move p)) = true ↔ p ∈ row i (middle j) := by
    rw [← mem_filter_univ (p := fun t : Fin 19 => M (.inr (.inl j)) (.inl t) = true) (move p), hr j]
    simp only [mem_map_equiv, Equiv.symm_apply_apply]
  have start (p : Fin 19) :
      M (.inr (.inl (middle.symm b))) (.inl (move p)) = true ↔ p ∈ row i b := by
    simpa only [Equiv.apply_symm_apply] using marked (middle.symm b) p
  have disjoint (p : Fin 19) (ha : M (.inl (heavy a)) (.inl p) = true)
      (hb : M (.inr (.inl (middle.symm b))) (.inl p) = true) : False := by
    obtain ⟨p, rfl⟩ := move.surjective p
    exact off p ((start p).mp hb) ((hl p a).mpr ha)
  obtain ⟨j, hj, avoid⟩ := companion M intersection balance (heavy a) (middle.symm b) disjoint
  have other : middle j ≠ b := fun eq => hj (middle.eq_symm_apply.mpr eq)
  obtain ⟨p, hp, hb | ha⟩ := blocked (middle j) other
  · exact (avoid (move p) ((marked j p).mpr hp)).2 ((start p).mpr hb)
  · exact (avoid (move p) ((marked j p).mpr hp)).1 ((hl p a).mp ha)

end Erdos723.Isolated

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro M i h record hi
  obtain ⟨_, _, intersection, _, _, _, _, _, balance⟩ := h.1
  obtain ⟨move, heavy, middle, hl, hr⟩ := record
  exact Erdos723.Isolated.exclude_recorded (M := M) (i := i) intersection balance
    move heavy middle hl hr hi (by decide)
