import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Iterate

/-! Conjecture 1.1 of *Promotion digraphs*, https://arxiv.org/abs/2508.10969.
This is not Conjecture 3.28 on reconstructing tableaux from promotion digraphs. -/
namespace OMA.S_arxiv_2508_10969

abbrev Box (c : ℕ) := Fin 3 × Fin c
abbrev Tableau (c : ℕ) := Box c → ℕ

abbrev Adjacent {c : ℕ} (x y : Box c) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

def Increasing {c : ℕ} (q : ℕ) (T : Tableau c) : Prop :=
  (∀ x, 1 ≤ T x ∧ T x ≤ q) ∧
  (∀ r : Fin 3, ∀ i j : Fin c, i < j → T (r,i) < T (r,j)) ∧
  (∀ j : Fin c, ∀ r s : Fin 3, r < s → T (r,j) < T (s,j))

/-- A hole is encoded by 0. In one stage all exchanges are simultaneous. -/
def step {c : ℕ} (T : Tableau c) (a : ℕ) : Tableau c := fun x =>
  if T x = a ∧ (∃ y : Box c, Adjacent x y ∧ T y = 0) then 0
  else if T x = 0 ∧ (∃ y : Box c, Adjacent x y ∧ T y = a) then a
  else T x

/-- Remove the 1, exchange with 2 through q, replace holes with q,
and decrement all other entries. -/
def promote {c : ℕ} (q : ℕ) (T : Tableau c) : Tableau c :=
  let start : Tableau c := fun x => if T x = 1 then 0 else T x
  let moved := (List.range (q - 1)).foldl (fun t i => step t (i + 2)) start
  fun x => if moved x = 0 then q else moved x - 1

theorem main :
    ∀ {c q : ℕ} (hc : 0 < c) (T : Tableau c) (hT : Increasing q T),
      (promote q)^[q] T = T := by
  sorry

end OMA.S_arxiv_2508_10969
