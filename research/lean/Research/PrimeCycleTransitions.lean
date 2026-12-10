import Mathlib

/-!
# Forced transitions in Sun's circular prime permutations

In A229082, an edge from x to y is admissible when 2(x² + y) + 1 is prime.
Sun observed that the cyclic predecessor of zero must be one.
Source: https://oeis.org/A229082
-/

namespace PrimeCycleTransitions

private theorem forced_edge {x y : ℕ} (hx : ¬ 3 ∣ x) (hy : 3 ∣ y)
    (hp : (2*(x^2+y)+1).Prime) : x = 1 ∧ y = 0 := by
  have h₁ : x%3 = 1 ∨ x%3 = 2 := by omega
  have h₂ : y%3 = 0 := by omega
  have hd : 3 ∣ 2*(x^2+y)+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.add_mod (x^2) y, Nat.pow_mod]
    rcases h₁ with h|h <;> simp [h,h₂]
  have e : 2*(x^2+y)+1=3 := by
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have hpos : 0<x := by omega
  have hx1 : x=1 := by nlinarith
  subst x
  exact ⟨rfl,by simp at e; omega⟩

/-- In every admissible cycle there is exactly one crossing from a
nonmultiple of three into a multiple: the edge from one to zero. -/
theorem unique_crossing_into_multiples {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (n+1)))
    (hp : ∀ k : Fin (n+1), (2*((σ k).val^2+(σ (k+1)).val)+1).Prime) :
    ∃! k : Fin (n+1), ¬3 ∣ (σ k).val ∧ 3 ∣ (σ (k+1)).val := by
  classical
  let one : Fin (n+1) := ⟨1,by omega⟩
  let u := σ.symm one
  let v := σ.symm 0
  let P (d : ℕ) : Prop := 3 ∣ (σ (u+(Fin.ofNat (n+1) d))).val
  have hzero : ¬P 0 := by simp [P,u,one]
  have hex : ∃ d, P d := by
    refine ⟨(v-u).val,?_⟩
    simp [P, v]
  let d := Nat.find hex
  have hPd : P d := Nat.find_spec hex
  have hd : d ≠ 0 := fun h => hzero (h ▸ hPd)
  obtain ⟨j,hej⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hj : ¬P j := Nat.find_min hex (by change j<d; omega)
  let k := u+(Fin.ofNat (n+1) j)
  have hk : ¬3∣(σ k).val ∧ 3∣(σ (k+1)).val := by
    refine ⟨hj,?_⟩
    have ho : (1 : Fin (n+1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n+1)]
    have hs : Fin.ofNat (n+1) (j+1) = Fin.ofNat (n+1) j + 1 := by rw [Fin.ofNat_add,ho]
    simpa only [P,hej,hs,← add_assoc,k] using hPd
  exact ⟨k,hk,fun k' hk' => σ.injective <| Fin.ext <|
    (forced_edge hk'.1 hk'.2 (hp k')).1.trans (forced_edge hk.1 hk.2 (hp k)).1.symm⟩

/-- The vertex immediately preceding zero is one. -/
theorem predecessor_of_zero {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (n+1)))
    (hp : ∀ k : Fin (n+1), (2*((σ k).val^2+(σ (k+1)).val)+1).Prime)
    {i : Fin (n+1)} (hi : (σ (i+1)).val=0) : (σ i).val=1 := by
  obtain ⟨k,hk,_⟩ := unique_crossing_into_multiples hn σ hp
  have hf := forced_edge hk.1 hk.2 (hp k)
  have e : i+1=k+1 := σ.injective (Fin.ext (hi.trans hf.2.symm))
  exact add_right_cancel e ▸ hf.1

end PrimeCycleTransitions

#print axioms PrimeCycleTransitions.unique_crossing_into_multiples
#print axioms PrimeCycleTransitions.predecessor_of_zero
