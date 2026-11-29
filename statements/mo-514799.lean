import Mathlib

/-!
# Value of the dice building game

Source: https://mathoverflow.net/questions/514799
Credit: @strickvl

The integer score counts wins minus losses among all equally likely face
pairs. After k further freely chosen pairs of faces, each player must put
their entire remaining budget on the last face. A round minimizes over
Alice's visible move and then maximizes over Biboo's response.
-/

namespace OMA.S_mo_514799

def score (alice biboo : List ℕ) : ℤ :=
  (biboo.map (fun b => (alice.map (fun a =>
    if a < b then (1 : ℤ) else if b < a then -1 else 0)).sum)).sum

def minimax : ℕ → ℕ → ℕ → List ℕ → List ℕ → ℤ
  | 0, u, v, a, b => score (u :: a) (v :: b)
  | k+1, u, v, a, b =>
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (u+1) =>
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (v+1) =>
        minimax k (u-i.val) (v-j.val) (i.val :: a) (j.val :: b)))

def value (n m : ℕ) : ℚ := (minimax (n-1) m m [] [] : ℚ) / (n : ℚ)^2

def three (m : ℕ) : ℚ :=
  if (m % 2 = 0 ∧ 20 ≤ m) ∨ (m % 2 = 1 ∧ 25 ≤ m) then 1/9 else 0

def four (m : ℕ) : ℚ :=
  let first : ℚ := if m ∈ ([9,11,19,21] : List ℕ) ∨ (23 ≤ m ∧ m ≤ 31) ∨
    33 ≤ m then 1 else 0
  let second : ℚ := if (m % 3 = 0 ∧ 108 ≤ m) ∨ (m % 3 = 1 ∧ 124 ≤ m) ∨
    (m % 3 = 2 ∧ 116 ≤ m) then 1 else 0
  (first+second)/16

theorem main : (∀ n : ℕ, 2 ≤ n → ∃ M p : ℕ, 0 < p ∧
      ∀ m : ℕ, M ≤ m → value n (m+p) = value n m) ∧
    (∀ n m : ℕ, 2 ≤ m → m ≤ n → value n m = 0) ∧
    (∀ m : ℕ, 2 ≤ m → value 2 m = 0 ∧ value 3 m = three m ∧
      value 4 m = four m) := by
  sorry

end OMA.S_mo_514799
