import OMAStatements.S_oeis_a309791
import Mathlib

/-! The affine residue approach is due to @Air-crypto (desk note 797597).
This reduction uses one exact congruence per finite word. -/
namespace OMA.R_oeis_a309791_R2

open OMA.S_oeis_a309791

private def two (i : ℕ) : ℤ := 2^(i/2)
private def three (i : ℕ) : ℤ := 3^((i+1)/2)
private def slopeNum (i : ℕ) : ℤ := 8 * two i
private def slopeDen (i : ℕ) : ℤ := 3 * three i
private def shift (i : ℕ) : ℤ := three i - 3 * two i

-- For a word w, the composite is (scale w * x + offset w) / modulus w.
private def scale (w : List ℕ) : ℤ :=
  w.foldr (fun i a => a * slopeNum i) 1
private def modulus (w : List ℕ) : ℤ :=
  w.foldr (fun i d => slopeDen i * d) 1
private def offset (w : List ℕ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0
    (fun i tail c => scale tail * shift i + slopeDen i * c) w

private def follows (w : List ℕ) : ℕ → Prop :=
  List.rec (motive := fun _ => ℕ → Prop) (fun _ => True)
    (fun i _ next x => ∃ y, MapsTo i x y ∧ next y) w

private theorem prefix_follows (f z : ℕ → ℕ)
    (h : ∀ j, MapsTo (f j) (z j) (z (j+1))) (k : ℕ) :
    ∀ s, follows (List.ofFn fun j : Fin k => f (s+j.val)) (z s) := by
  induction k with
  | zero => simp [follows]
  | succ k ih =>
    intro s
    rw [List.ofFn_succ]
    refine ⟨z (s+1), by simpa using h s, ?_⟩
    simpa [follows, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (s+1)


/-- Uniformly eliminate a bounded interval of initial values using a finite
depth and bounded map labels. Every divisibility test involves integers only. -/
def H1 : Prop := ∀ M T : ℕ, ∃ k : ℕ, ∀ w : List ℕ,
  w.length = k → (∀ i ∈ w, i ≤ M) → ∀ x : ℕ, 0 < x → x ≤ T →
  ¬ modulus w ∣ scale w * (x : ℤ) + offset w

/-- A single linear congruence characterizes exactly the positive starts
of an entire word, including all the intermediate integrality tests. -/
def H2 : Prop := ∀ (w : List ℕ) (x : ℕ), 0 < x →
  (follows w x ↔ modulus w ∣ scale w * (x : ℤ) + offset w)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309791.main := by
  intro escape cylinders maps chain
  obtain ⟨z,hz⟩ := chain
  choose f hf hs using hz
  obtain ⟨k,hk⟩ := escape (maps.sup id) (z 0)
  let w := List.ofFn fun j : Fin k => f (0+j.val)
  have hw : ∀ i ∈ w, i ≤ maps.sup id := by
    intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact Finset.le_sup (f := id) (hf _)
  exact hk w (by simp [w]) hw (z 0) (hs 0).1 le_rfl
    ((cylinders w (z 0) (hs 0).1).mp (prefix_follows f z hs k 0))

end OMA.R_oeis_a309791_R2
