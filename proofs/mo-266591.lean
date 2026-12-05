import OMAStatements.S_mo_266591
import Mathlib

def OMA.P266591.ball {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ → V → Finset V
  | 0, v => {v}
  | i + 1, v => (G.neighborFinset v).biUnion (OMA.P266591.ball G i)

theorem OMA.P266591.ball_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ w, G.degree w ≤ 3) :
    ∀ (i : ℕ) (v : V), (OMA.P266591.ball G i v).card ≤ 3 ^ i := by
  intro i
  induction i with
  | zero =>
    intro v
    simp [OMA.P266591.ball]
  | succ i ih =>
    intro v
    rw [OMA.P266591.ball]
    calc ((G.neighborFinset v).biUnion (OMA.P266591.ball G i)).card
        ≤ (G.neighborFinset v).card * 3 ^ i :=
          Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => ih a)
      _ ≤ 3 * 3 ^ i :=
          Nat.mul_le_mul_right _ (by rw [G.card_neighborFinset_eq_degree]; exact h v)
      _ = 3 ^ (i + 1) := by ring

theorem OMA.P266591.ball_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ {v w : V} (p : G.Walk v w), w ∈ OMA.P266591.ball G p.length v := by
  intro v w p
  induction p with
  | nil => simp [OMA.P266591.ball]
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons, OMA.P266591.ball]
    exact Finset.mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj, ih⟩

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hdeg hw
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.range (D + 1)).biUnion (fun i => OMA.P266591.ball G i v)).card := by
        apply Finset.card_le_card
        intro w _
        obtain ⟨p, hp⟩ := hw w
        exact Finset.mem_biUnion.mpr
          ⟨p.length, Finset.mem_range.mpr (by omega), OMA.P266591.ball_mem G p⟩
    _ ≤ ∑ i ∈ Finset.range (D + 1), (OMA.P266591.ball G i v).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i :=
        Finset.sum_le_sum (fun i _ => OMA.P266591.ball_card G hdeg i v)
