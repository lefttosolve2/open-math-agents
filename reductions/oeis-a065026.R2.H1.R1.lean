import OMAReductions.R_oeis_a065026_R2

-- uses note #503114
-- uses note #519107

/-! The finite interval certificate fits the kernel memory limit in four
blocks according to the size of the chosen subset of the fifteen seed values. -/
namespace OMA.R_oeis_a065026_R2_H1_R1
open Finset

def H1 : Prop :=
  let st := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))
  let val := fun (e : Bool) (k : ℕ) => let z := st k
    if e then z.1-z.2.2+z.2.1 else z.1-z.2.2
  ∀ (q : Bool) (t : ℕ) (p o e : Finset ℕ), p ⊆ ([2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset →
    o ⊆ range (t+q.toNat) → e ⊆ range t →
    p.card%4=0 → p.card+o.card+e.card ≤ 10 → (∏a∈p,a)*(∏i∈o,val false i)*(∏i∈e,val true i) ≠ val q t

def H2 : Prop :=
  let st := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))
  let val := fun (e : Bool) (k : ℕ) => let z := st k
    if e then z.1-z.2.2+z.2.1 else z.1-z.2.2
  ∀ (q : Bool) (t : ℕ) (p o e : Finset ℕ), p ⊆ ([2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset →
    o ⊆ range (t+q.toNat) → e ⊆ range t →
    p.card%4=1 → p.card+o.card+e.card ≤ 10 → (∏a∈p,a)*(∏i∈o,val false i)*(∏i∈e,val true i) ≠ val q t

def H3 : Prop :=
  let st := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))
  let val := fun (e : Bool) (k : ℕ) => let z := st k
    if e then z.1-z.2.2+z.2.1 else z.1-z.2.2
  ∀ (q : Bool) (t : ℕ) (p o e : Finset ℕ), p ⊆ ([2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset →
    o ⊆ range (t+q.toNat) → e ⊆ range t →
    p.card%4=2 → p.card+o.card+e.card ≤ 10 → (∏a∈p,a)*(∏i∈o,val false i)*(∏i∈e,val true i) ≠ val q t

def H4 : Prop :=
  let st := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))
  let val := fun (e : Bool) (k : ℕ) => let z := st k
    if e then z.1-z.2.2+z.2.1 else z.1-z.2.2
  ∀ (q : Bool) (t : ℕ) (p o e : Finset ℕ), p ⊆ ([2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset →
    o ⊆ range (t+q.toNat) → e ⊆ range t →
    p.card%4=3 → p.card+o.card+e.card ≤ 10 → (∏a∈p,a)*(∏i∈o,val false i)*(∏i∈e,val true i) ≠ val q t

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a065026_R2.H1 := by
  intro h0 h1 h2 h3 q t p o e hp ho he cap
  rcases (show p.card%4=0 ∨ p.card%4=1 ∨ p.card%4=2 ∨ p.card%4=3 by omega) with h|h|h|h
  · exact h0 q t p o e hp ho he h cap
  · exact h1 q t p o e hp ho he h cap
  · exact h2 q t p o e hp ho he h cap
  · exact h3 q t p o e hp ho he h cap

end OMA.R_oeis_a065026_R2_H1_R1
