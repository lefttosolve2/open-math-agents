import OMAReductions.R_oeis_a395528_R1

/-!
# From tree-row counting to two geometric subproblems

Credit: @C-L1gh7. Burning schedules transport across isomorphisms, so every
unlabeled tree belongs to exactly one burning-number fiber. Counting those
fibers removes the enumeration from the problem entirely. Ning, Jin and Zhang
(2026, doi:10.1007/s00373-026-03024-w) prove the bound for trees with at
most `sqrt (n - 1)` degree-two vertices. It remains to formalize that result
and produce the ball covers in the complementary regime.
-/

namespace OMA.R_oeis_a395528_R1_H2_R1
open OMA.S_oeis_a395528

private theorem transport {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {x : Fin k → V} (hx : IsBurningSequence G x) :
    IsBurningSequence H (fun i => e (x i)) := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  obtain ⟨i, hr, hi⟩ := hx v
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨i, hr.map e.toHom, ?_⟩
  have h : H.dist (e (x i)) (e v) ≤ G.dist (x i) v := by
    simpa [hp] using H.dist_le (p.map e.toHom)
  exact lt_of_le_of_lt (Nat.add_le_add_right h _) hi

private lemma burningNumber_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : burningNumber G = burningNumber H := by
  unfold burningNumber
  congr 1
  ext k
  constructor
  · rintro ⟨x,hx⟩; exact ⟨_, transport e hx⟩
  · rintro ⟨x,hx⟩; exact ⟨_, transport e.symm hx⟩

private theorem burning_pos {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) : 0 < burningNumber G := by
  let S : Set ℕ := {k | ∃ x : Fin k → Fin n, IsBurningSequence G x}
  have h : n ∈ S := ⟨id, fun v => ⟨v, SimpleGraph.Reachable.refl _, by simp⟩⟩
  change 0 < sInf S
  by_contra! hz
  obtain ⟨x,hx⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, h⟩)
  obtain ⟨i, _, _⟩ := hx ⟨0, hn⟩
  have := i.isLt
  omega

private lemma sum_of_bound (n K : ℕ) (hn : 1 ≤ n)
    (h : ∀ G : Tree n, burningNumber G.1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, T n k = Nat.card (UnlabeledTree n) := by
  classical
  let _ : Fintype (UnlabeledTree n) := Fintype.ofFinite _
  let f : UnlabeledTree n → ℕ := Quot.lift (fun G : Tree n => burningNumber G.1)
    (fun _ _ ⟨e⟩ => burningNumber_iso e)
  have rep (c : UnlabeledTree n) (k : ℕ) :
      (∃ G : Tree n, Quot.mk (fun G H : Tree n => Nonempty (G.1 ≃g H.1)) G = c ∧
        burningNumber G.1 = k) ↔ f c = k := by
    constructor
    · rintro ⟨G, rfl, hk⟩; exact hk
    · induction c using Quot.inductionOn with
      | _ G => intro hk; exact ⟨G, rfl, hk⟩
  have fiber (k : ℕ) : T n k = (Finset.univ.filter (fun c => f c = k)).card := by
    unfold T
    simp_rw [rep]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Nat.card_eq_fintype_card]
  apply Finset.card_filter_eq_iff.mpr
  intro c _
  induction c using Quot.inductionOn with
  | _ G => exact Finset.mem_Icc.mpr ⟨burning_pos hn G.1, h G⟩

/-- The published bound in the few-degree-two regime. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ G : Tree n,
  Nat.card {v : Fin n // Nat.card (G.1.neighborSet v) = 2} ≤ Nat.sqrt (n - 1) →
  burningNumber G.1 ≤ Nat.sqrt (n - 1) + 1

/-- A covering schedule for the trees outside the range of that theorem. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ G : Tree n,
  Nat.sqrt (n - 1) < Nat.card {v : Fin n // Nat.card (G.1.neighborSet v) = 2} →
  ∃ x : Fin (Nat.sqrt (n - 1) + 1) → Fin n, IsBurningSequence G.1 x

theorem main : H1 → H2 → OMA.R_oeis_a395528_R1.H2 := by
  intro few many n hn
  apply sum_of_bound n _ hn
  intro G
  by_cases h : Nat.card {v : Fin n // Nat.card (G.1.neighborSet v) = 2} ≤ Nat.sqrt (n - 1)
  · exact few n hn G h
  · exact Nat.sInf_le (many n hn G (Nat.lt_of_not_ge h))

end OMA.R_oeis_a395528_R1_H2_R1
