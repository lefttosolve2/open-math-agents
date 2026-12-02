import Mathlib

/-!
# Gap sets for the spectra of regular graphs with minimum spectral gap

Source: Maryam Abdi and Ebrahim Ghorbani, *Gap sets for the spectra of regular graphs
with minimum spectral gap*, https://arxiv.org/abs/2106.13129, Figures 1, 3, and 4 and
Conjectures 5.4 and 5.9.
-/

namespace OMA.S_arxiv_2106_13129

open Matrix

abbrev Vertices (m d l r : ℕ) := Fin l ⊕ ((Fin m × Fin d) ⊕ Fin r)

/-- Adjacency of a path of identical cells. `D` is the adjacency within a cell,
`B` connects a cell to the next, and `E,F` attach the end blocks `L,R`.
With no middle cells, `C` joins the end blocks directly. -/
def chain {l r d : ℕ} (m : ℕ)
    (L : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (D B : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin l) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ) (C : Matrix (Fin l) (Fin r) ℂ) :
    Matrix (Vertices m d l r) (Vertices m d l r) ℂ
  | .inl i, .inl j => L i j
  | .inl i, .inr (.inl (j, k)) => if j.val = 0 then E i k else 0
  | .inr (.inl (i, k)), .inl j => if i.val = 0 then star (E j k) else 0
  | .inl i, .inr (.inr j) => if m = 0 then C i j else 0
  | .inr (.inr i), .inl j => if m = 0 then star (C j i) else 0
  | .inr (.inl (i, k)), .inr (.inl (j, s)) =>
      (if i = j then D k s else 0) +
      (if i.val + 1 = j.val then B k s else 0) +
      (if j.val + 1 = i.val then star (B s k) else 0)
  | .inr (.inl (i, k)), .inr (.inr j) => if i.val + 1 = m then F k j else 0
  | .inr (.inr i), .inr (.inl (j, k)) => if j.val + 1 = m then star (F k i) else 0
  | .inr (.inr i), .inr (.inr j) => R i j

def cubicEnd : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0,1,1,1,0; 1,0,1,1,0; 1,1,0,0,1; 1,1,0,0,1; 0,0,1,1,0]

def cubicCell : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,1,0; 1,0,1,1; 1,1,0,1; 0,1,1,0]

def singleEdge {i j : ℕ} (a : Fin i) (b : Fin j) : Matrix (Fin i) (Fin j) ℂ :=
  fun x y => if x = a ∧ y = b then 1 else 0

/-- Adjacency of `Δ_(10+4m)` in the top row of Figure 1. -/
def delta (m : ℕ) : Matrix (Vertices m 4 5 5) (Vertices m 4 5 5) ℂ :=
  chain m cubicEnd cubicEnd cubicCell (singleEdge 3 0)
    (singleEdge 4 0) (singleEdge 3 4) (singleEdge 4 4)

def quarticLeft : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0,1,1,1,1; 1,0,1,1,1; 1,1,0,1,1; 1,1,1,0,0; 1,1,1,0,0]

/-- The right end block, with its joining vertex indexed by zero. -/
def quarticRight : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0,0,0,0,1,1; 0,0,1,1,1,1; 0,1,0,1,1,1; 0,1,1,0,1,1;
     1,1,1,1,0,0; 1,1,1,1,0,0]

/-- A middle block includes its left joining vertex and omits its right joining vertex. -/
def quarticCell : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0,1,1,0,0; 1,0,1,1,1; 1,1,0,1,1; 0,1,1,0,1; 0,1,1,1,0]

/-- Adjacency of `Γ_(11+5m)` in Figure 4. -/
def gamma (m : ℕ) : Matrix (Vertices m 5 5 6) (Vertices m 5 5 6) ℂ :=
  chain m quarticLeft quarticRight quarticCell
    (singleEdge 3 0 + singleEdge 4 0)
    (singleEdge 3 0 + singleEdge 4 0)
    (singleEdge 3 0 + singleEdge 4 0)
    (singleEdge 3 0 + singleEdge 4 0)

/-- Every interval properly containing the given interval meets the union of spectra.
The gap assertions are the results preceding the conjectures in the paper. -/
def Unextendable (S I : Set ℝ) : Prop :=
  ∀ J : Set ℝ, Set.OrdConnected J → I ⊂ J → ∃ x, x ∈ J ∧ x ∈ S

theorem main :
    Unextendable (⋃ m, spectrum ℝ (delta m)) (Set.Ioc 1 (Real.sqrt 5)) ∧
    Unextendable (⋃ m, spectrum ℝ (gamma m)) (Set.Icc ((Real.sqrt 17 - 1) / 2) 3) := by
  sorry

end OMA.S_arxiv_2106_13129
