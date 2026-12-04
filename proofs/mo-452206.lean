import OMAStatements.S_mo_452206

namespace OMA.X_mo_452206

open OMA.S_mo_452206
open scoped BigOperators Classical

private abbrev Parts (L M : ℕ) := {u : Fin L → Fin (M+1) // Antitone u}

private noncomputable def weight {R : Type} [CommSemiring R] {L M : ℕ}
    (a : ℕ → ℕ → R) (u : Parts L M) : Polynomial R :=
  Polynomial.monomial (∑ i, (u.val i).val) (∏ i, partWeight a i.val (u.val i).val)

private theorem bounded_sum {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    bounded a L M = ∑ u : Parts L M, weight a u := by
  rw [bounded, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rfl

private theorem bounded_zero_left {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (M : ℕ) :
    bounded a 0 M = 1 := by
  let u0 : Parts 0 M := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let : Unique (Parts 0 M) := ⟨⟨u0⟩, fun u => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  rw [bounded_sum, Fintype.sum_unique]
  simp [weight]

private theorem bounded_zero_right {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L : ℕ) :
    bounded a L 0 = 1 := by
  let u0 : Parts L 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let : Unique (Parts L 0) := ⟨⟨u0⟩, fun u => Subtype.ext (funext (fun i => Fin.ext (by
    have hi := (u.val i).isLt
    change (u.val i).val = 0
    omega)))⟩
  rw [bounded_sum, Fintype.sum_unique]
  change weight a u0 = 1
  simp [weight, u0, partWeight]

private abbrev IsSmall {L M : ℕ} (u : Parts (L+1) (M+1)) : Prop :=
  u.val 0 ≠ Fin.last (M+1)

private def lowEquiv (L M : ℕ) : Parts (L+1) M ≃ {u : Parts (L+1) (M+1) // IsSmall u} where
  toFun u := ⟨⟨fun i => (u.val i).castSucc, fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr
    (u.property h)⟩, Fin.castSucc_lt_last _ |>.ne⟩
  invFun u := ⟨fun i => (u.val.val i).castLT
    ((u.val.property (Fin.zero_le i)).trans_lt (Fin.lt_last_iff_ne_last.mpr u.property)),
    fun _ _ h => u.val.property h⟩
  left_inv u := by apply Subtype.ext; funext i; exact Fin.ext rfl
  right_inv u := by apply Subtype.ext; apply Subtype.ext; funext i; exact Fin.ext rfl

private def highEquiv (L M : ℕ) : Parts L (M+1) ≃ {u : Parts (L+1) (M+1) // ¬IsSmall u} where
  toFun u := ⟨⟨Fin.cons (Fin.last (M+1)) u.val, by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      rw [Fin.cons_zero]
      exact Fin.le_last _
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact (not_le_of_gt (Fin.succ_pos i') hij).elim
      · intro hij
        simp only [Fin.cons_succ]
        exact u.property (Fin.succ_le_succ_iff.mp hij)⟩, by simp⟩
  invFun u := ⟨Fin.tail u.val.val, fun _ _ h => u.val.property (Fin.succ_le_succ_iff.mpr h)⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (L+1) => Fin ((M+1)+1))
      (Fin.last (M+1)) u.val i
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Fin.cons (Fin.last (M+1)) (Fin.tail u.val.val) 0 = u.val.val 0
      rw [Fin.cons_zero]
      exact (not_not.mp u.property).symm
    · change Fin.cons (Fin.last (M+1)) (Fin.tail u.val.val) j.succ = u.val.val j.succ
      rw [Fin.cons_succ]
      rfl

private theorem high_weight {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ)
    (u : Parts L (M+1)) :
    weight a (highEquiv L M u).val =
      Polynomial.monomial (M+1) (partWeight a 0 (M+1)) *
        weight (fun i v => a (i+1) v) u := by
  simp only [weight, Polynomial.monomial_mul_monomial, highEquiv, Equiv.coe_fn_mk,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_last,
    Fin.val_zero, Fin.val_succ]
  rfl

private theorem recurrence {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    bounded a (L+1) (M+1) = bounded a (L+1) M +
      Polynomial.monomial (M+1) (partWeight a 0 (M+1)) * bounded (fun i v => a (i+1) v) L (M+1) := by
  simp only [bounded_sum]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Parts (L+1) (M+1) => IsSmall u),
    Finset.mul_sum]
  congr 1
  · exact (Fintype.sum_equiv (lowEquiv L M) _ _ (fun u => rfl)).symm
  · exact (Fintype.sum_equiv (highEquiv L M) _ _ (fun u => (high_weight a L M u).symm)).symm

private theorem sensitive (n : ℕ) (p : Nat.Partition n)
    (f : (Σ m : ℕ, Nat.Partition m) → ℕ) :
    ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
      (∀ q, q ≠ ⟨n,p⟩ → g q = f q) ∧ generalCoeff f n < generalCoeff g n := by
  let g := Function.update f ⟨n,p⟩ (f ⟨n,p⟩ + 1)
  refine ⟨g, fun q hq => Function.update_of_ne hq _ _, ?_⟩
  unfold generalCoeff
  apply Finset.sum_lt_sum
  · intro q _
    apply Nat.mul_le_mul_right
    by_cases hq : q = p
    · subst q
      simp [g]
    · rw [show g ⟨n,q⟩ = f ⟨n,q⟩ from Function.update_of_ne (by simpa using hq) _ _]
  · refine ⟨p, Finset.mem_univ p, ?_⟩
    have hp : 0 < (p.parts.map Nat.factorial).prod := by
      apply Multiset.prod_pos
      intro m hm
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hm
      exact Nat.factorial_pos i
    dsimp [g]
    rw [Function.update_self]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp

end OMA.X_mo_452206

open OMA.X_mo_452206 in
theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  exact ⟨fun n _ => sensitive n, fun _ _ a =>
    ⟨bounded_zero_left a, bounded_zero_right a, recurrence a⟩⟩
