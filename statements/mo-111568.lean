import Mathlib

/-! Minimum-entropy recoding of a binary ring with inhibitory nearest-neighbor
interactions (MathOverflow 111568). Each occupied neighboring pair contributes
twice in the source energy. A code is given by its inverse permutation from
output words to source states. The histogram search aggregates assignments
that have the same energy counts for every output bit. It is exact for every
positive temperature. -/

namespace OMA.S_mo_111568

abbrev Word (n : ℕ) := Fin n → Bool

abbrev Level (n : ℕ) := Fin (n+1)

abbrev Signature (n : ℕ) := Option (Fin n) → Level n → ℕ

def nextSite {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def edgeCount {n : ℕ} (w : Word n) : Level n :=
  ⟨(Finset.univ.filter (fun i : Fin n => w i && w (nextSite i))).card,
    Nat.lt_succ_of_le (by
      have le := (Finset.univ.filter (fun i : Fin n => w i && w (nextSite i))).card_le_univ
      simpa using le)⟩

def flag {n : ℕ} (w : Word n) : Option (Fin n) → Bool
  | none => true
  | some i => w i

def bump {n : ℕ} (w : Word n) (e : Level n) : Signature n :=
  fun i h => if h=e ∧ flag w i=true then 1 else 0

def hist {n : ℕ} (l : List (Word n)) (f : Word n → Level n) : Signature n :=
  (l.map (fun w => bump w (f w))).sum

noncomputable def table {n : ℕ} : List (Word n) → Finset (Signature n)
  | [] => {0}
  | w::ws => Finset.univ.biUnion (fun e : Level n => (table ws).image (fun t => bump w e + t))

noncomputable def words (n : ℕ) : List (Word n) := (Finset.univ : Finset (Word n)).toList

noncomputable def candidates (n : ℕ) : Finset (Signature n) :=
  (table (words n)).filter (fun s => s none = hist (words n) edgeCount none)

noncomputable def mass {n : ℕ} (T : ℝ) (e : Level n) : ℝ := Real.exp (-2*(e.val : ℝ)/T)

noncomputable def levelsum {n : ℕ} (T : ℝ) (s : Signature n) (i : Option (Fin n)) : ℝ :=
  ∑ e, (s i e : ℝ)*mass T e

noncomputable def cost {n : ℕ} (T : ℝ) (s : Signature n) : ℝ :=
  ∑ i : Fin n, Real.binEntropy (levelsum T s (some i) / levelsum T s none)

noncomputable def gibbsEntropy {n : ℕ} (T : ℝ) (decode : Equiv.Perm (Word n)) : ℝ :=
  ∑ i : Fin n, Real.binEntropy
    ((∑ w : Word n, if w i then mass T (edgeCount (decode w)) else 0) /
      ∑ w : Word n, mass T (edgeCount (decode w)))

theorem main :
    (∀ n (s : Signature n), s∈candidates n ↔
      ∃ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d)=s) ∧
    (∀ n (T : ℝ), 0<T →
      ∃ s∈candidates n, (∀ t∈candidates n, cost T s≤cost T t) ∧
        (∃ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d)=s) ∧
        ∀ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d)=s →
          ∀ c : Equiv.Perm (Word n), gibbsEntropy T d ≤ gibbsEntropy T c) ∧
    (∀ n (l : List (Word n)), l.Nodup →
      (table l).card ≤ (l.length+1)^((n+1)^2)) := by
  sorry

end OMA.S_mo_111568
