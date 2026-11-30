import OMAStatements.S_mo_109635

open OMA.S_mo_109635
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109635.main) := by
  classical
  rintro ⟨c, hc, N, h⟩
  let n := max 5 N
  have hn : 5 ≤ n := le_max_left ..
  let zero : Cube n := fun _ => false
  let one : Cube n := fun _ => true
  let S : Set (Cube n) := {zero, one}
  have hdist : hammingDist zero one = n := by simp [hammingDist, zero, one]
  have hS : S.Pairwise (fun x y => 5 ≤ hammingDist x y) := by
    intro x hx y hy hxy
    change x = zero ∨ x = one at hx
    change y = zero ∨ y = one at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · simpa [hdist] using hn
    · simpa [hammingDist_comm one zero, hdist] using hn
    · exact (hxy rfl).elim
  let e (p : Equiv.Perm (Fin n)) : Equiv.Perm (Cube n) :=
    { toFun := fun x i => x (p i)
      invFun := fun x i => x (p.symm i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp }
  have he (p : Equiv.Perm (Fin n)) (x y : Cube n) :
      hammingDist (e p x) (e p y) = hammingDist x y := by
    simp only [hammingDist, Finset.card_filter]
    exact Equiv.sum_comp p (fun i => if x i ≠ y i then 1 else 0)
  let emb (p : Equiv.Perm (Fin n)) : CodeAut S :=
    ⟨e p, he p, fun x => by
      change e p x = zero ∨ e p x = one ↔ x = zero ∨ x = one
      have hz : e p zero = zero := rfl
      have ho : e p one = one := rfl
      constructor
      · rintro (h | h)
        · exact Or.inl ((e p).injective (h.trans hz.symm))
        · exact Or.inr ((e p).injective (h.trans ho.symm))
      · rintro (rfl | rfl)
        · exact Or.inl hz
        · exact Or.inr ho⟩
  have hinj : Function.Injective emb := by
    intro p q hpq
    have heq : e p = e q := congrArg Subtype.val hpq
    apply Equiv.ext
    intro i
    have hi := congrArg (fun t : Equiv.Perm (Cube n) => t (fun j => decide (j = p i)) i) heq
    change decide (p i = p i) = decide (q i = p i) at hi
    simpa [eq_comm] using hi.symm
  have : Finite (CodeAut S) := inferInstanceAs (Finite {e : Equiv.Perm (Cube n) // _})
  have hcard : n.factorial ≤ Nat.card (CodeAut S) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using Nat.card_le_card_of_injective emb hinj
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hd : 1 < (n : ℝ) ^ (c * n) := Real.one_lt_rpow hnr (mul_pos hc (by linarith))
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hlt : (n.factorial : ℝ) / (n : ℝ) ^ (c * n) < n.factorial :=
    (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  exact (not_lt_of_ge (show (n.factorial : ℝ) ≤ Nat.card (CodeAut S) by exact_mod_cast hcard))
    ((h n (le_max_right ..) S hS).trans_lt hlt)
