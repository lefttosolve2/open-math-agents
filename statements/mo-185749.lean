import Mathlib

namespace OMA.S_mo_185749
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def piece (q : V → I) (S : Finset V) (i : I) := S.filter (fun v => q v=i)
def cap (q : V → I) (i : I) := (piece q univ i).card
abbrev Counts (V I : Type*) [Fintype V] := I → Fin (Fintype.card V + 1)

def mass (w : I → I → ℕ) (x y : I → ℕ) := ∑ i, ∑ j, x i * y j * w i j

abbrev Cube (n : ℕ) := Fin n → ZMod 2
abbrev Vertex (n : ℕ) := Cube n → Cube n
abbrev Block (n : ℕ) := {f : Vertex n // f 0=0}

def center {n : ℕ} (f : Vertex n) : Block n :=
  ⟨fun x => f x - f 0, sub_self _⟩

def admissible {n : ℕ} (k : ℕ) (h : Vertex n) : Prop :=
  ∃ J : Finset (Fin n), J.card=k ∧
    ∀ x y : Cube n, (∀ j ∈ J, x j=y j) → h x=h y

noncomputable def witnesses {n : ℕ} (k : ℕ) (f g : Vertex n) : Finset (Vertex n) := by
  classical
  exact univ.filter fun h => admissible k h ∧ ∀ x, f x=h (g x)

noncomputable def edges {n : ℕ} (k : ℕ) (f g : Vertex n) :=
  (witnesses k f g).card

def betweenSets (w : V → V → ℕ) (S T : Finset V) := ∑ v ∈ S, ∑ u ∈ T, w v u

/-- The total weight of directed edges with at least one endpoint in S.
Internal edges, including loops, contribute once. -/
def incident (w : V → V → ℕ) (S : Finset V) :=
  betweenSets w S univ + betweenSets w univ S - betweenSets w S S

def passes (b : ℝ) (inside touching : ℕ) : Prop :=
  0 < touching ∧ b * (touching : ℝ) ≤ (inside : ℝ)

noncomputable def clusterTotal (n k a : ℕ) (b : ℝ) := by
  classical
  exact (univ.filter fun S : Finset (Vertex n) => S.card=a ∧
    passes b (betweenSets (edges k) S S) (incident (edges k) S)).card

noncomputable def occupiedTotal (n k a : ℕ) (b : ℝ) := by
  classical
  let w : Block n → Block n → ℕ := fun i j => edges k i.val j.val
  let N : Block n → ℕ := fun _ => 2^n
  exact ∑ x : Counts (Vertex n) (Block n),
    let t : Block n → ℕ := fun i => (x i).val
    let inside := mass w t t
    if (∑ i, t i)=a ∧ passes b inside (mass w t N + mass w N t - inside)
      then ∏ i, (N i).choose (t i) else 0

/-- Exact clustering count, with one edge per witness and uniform blocks of size `2^n`. -/
theorem main : ∀ n k a : ℕ, ∀ b : ℝ, clusterTotal n k a b = occupiedTotal n k a b := by
  sorry
end OMA.S_mo_185749
