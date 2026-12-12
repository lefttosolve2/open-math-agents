import OMAReductions.R_oeis_a229130_R1
import Mathlib

namespace OMA.R_oeis_a229130_R1_H1_R1

/-- A finite collection of directly replayable paths. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 512 → n ≠ 2 → n ≠ 5 → n ≠ 11 →
  ∃ f : Equiv.Perm (Fin (n+1)), f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧ ∀ i,
    Nat.Coprime ((f i).val^2 + (f (i+1)).val) (n-1) ∧
    Nat.Coprime ((f i).val^2 + (f (i+1)).val) (n+1)

/-- Search the remaining interval with integer tables for the path and its inverse. -/
def H2 : Prop := ∀ n : ℕ, 512 < n → n < 2^195 →
  ∃ f g : Fin (n+1) → Fin (n+1), Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧ ∀ i,
      let h := (f i).val^2 + (f (i+1)).val
      h.Coprime (n-1) ∧ h.Coprime (n+1)

/-- The residue construction supplies a nonempty family of endpoint-fixed
assignments in which a transposition can strictly reduce any nonempty defect set.
The prime-product budget for this cutoff is in the accompanying written proof. -/
def H3 : Prop := ∀ n : ℕ, 2^195 ≤ n → Nat.log2 (Nat.log2 n) < 16384 →
  let defects := fun (f : Equiv.Perm (Fin (n+1))) =>
    Finset.univ.filter fun i =>
      let s := (f i).val^2 + (f (i+1)).val
      ¬(s.Coprime (n-1) ∧ s.Coprime (n+1))
  ∃ S : Finset (Equiv.Perm (Fin (n+1))), S.Nonempty ∧
    ∀ f ∈ S, f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧
      ((defects f).Nonempty → ∃ i j : Fin (n+1),
        let g := (Equiv.swap i j).trans f
        g ∈ S ∧ defects g ⊂ defects f)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a229130_R1.H1 := by
  classical
  intro low middle upper n hrange hn h2 h5 h11
  by_cases hl : n ≤ 512
  · exact low n hn hl h2 h5 h11
  by_cases hm : n < 2^195
  · obtain ⟨f,g,l,r,z,top,h⟩ := middle n (Nat.lt_of_not_ge hl) hm
    exact ⟨⟨f,g,l,r⟩,z,top,h⟩
  obtain ⟨S,ne,repair⟩ := upper n (Nat.le_of_not_gt hm) hrange
  let defects := fun (f : Equiv.Perm (Fin (n+1))) =>
    Finset.univ.filter fun i =>
      let s := (f i).val^2 + (f (i+1)).val
      ¬(s.Coprime (n-1) ∧ s.Coprime (n+1))
  obtain ⟨f,hf,best⟩ := S.exists_min_image (fun g => (defects g).card) ne
  obtain ⟨h0,hn',step⟩ := repair f hf
  refine ⟨f,h0,hn',fun i => ?_⟩
  by_contra bad
  have mem : i ∈ defects f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
  obtain ⟨i,j,hs,lt⟩ := step ⟨_,mem⟩
  exact (Nat.not_lt_of_ge (best _ hs)) (Finset.card_lt_card lt)

end OMA.R_oeis_a229130_R1_H1_R1
