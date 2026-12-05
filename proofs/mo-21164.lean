import OMAStatements.S_mo_21164

/-!
Proof of the three graphical-calculus identities for the IRF model.

1. Closed contraction: expand the product over sites of the copy-tensor sums into a sum over
   spin assignments `s : Site → A` (`Fintype.prod_sum`), swap sums, regroup the product over
   sites of products over incident legs into one product over all legs (`Finset.prod_fiberwise`),
   and observe that this product is the indicator of `x = fun l => s (corner l.1 l.2)`, so the
   sum over leg labellings `x` collapses to the face-model partition function.
2. Strip evaluation: induction on `k`, splitting `Fin (k+1) → Row` as `Fin.cons`
   and using `T ^ (k+2) = T * T ^ (k+1)`.
3. Closing the strip: specialise 2 to `v = u` and sum the diagonal.
-/

namespace OMA.S_mo_21164

theorem closed_part (m n : ℕ) [NeZero m] [NeZero n]
    (A : Type) [Fintype A] [DecidableEq A] (W : (Fin 4 → A) → ℝ) :
    (∑ s : Site m n → A, ∏ f : Site m n, W (fun k => s (corner f k))) =
    ∑ x : Leg m n → A,
      (∏ f : Site m n, W (fun k => x (f, k))) *
      ∏ v : Site m n, (∑ a : A,
        ∏ l ∈ Finset.univ.filter (fun l : Leg m n => corner l.1 l.2 = v),
          copyLeg a (x l)) := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have key : ∀ x : Leg m n → A,
      (∏ v : Site m n, ∏ l ∈ Finset.univ.filter (fun l : Leg m n => corner l.1 l.2 = v),
          copyLeg (s v) (x l)) =
        if x = (fun l : Leg m n => s (corner l.1 l.2)) then 1 else 0 := by
    intro x
    have h1 : (∏ v : Site m n, ∏ l ∈ Finset.univ.filter (fun l : Leg m n => corner l.1 l.2 = v),
          copyLeg (s v) (x l)) =
        ∏ v : Site m n, ∏ l ∈ Finset.univ.filter (fun l : Leg m n => corner l.1 l.2 = v),
          copyLeg (s (corner l.1 l.2)) (x l) := by
      refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun l hl => ?_))
      rw [(Finset.mem_filter.1 hl).2]
    rw [h1, Finset.prod_fiberwise]
    split_ifs with hx
    · subst hx
      exact Finset.prod_eq_one (fun l _ => by simp [copyLeg])
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [copyLeg, Ne.symm hl])
  simp_rw [key, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem strip_part (n : ℕ) [NeZero n] (A : Type) [Fintype A] [DecidableEq A]
    (W : (Fin 4 → A) → ℝ) :
    ∀ k (u v : Row n A), (∑ t : Fin k → Row n A, path (transfer (n := n) W) u (List.ofFn t) v) =
      ((transfer (n := n) W) ^ (k+1)) u v := by
  intro k
  induction k with
  | zero => intro u v; simp [path]
  | succ k ih =>
    intro u v
    rw [← (Fin.consEquiv (fun _ => Row n A)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, path]
    simp_rw [← Finset.mul_sum, ih]
    rw [pow_succ' (transfer (n := n) W) (k+1), Matrix.mul_apply]

end OMA.S_mo_21164

open OMA.S_mo_21164 in
theorem OMA.solution : type_of% @OMA.S_mo_21164.main := by
  intro m n _ _ A _ _ W
  refine ⟨closed_part m n A W, ?_⟩
  refine ⟨strip_part n A W, ?_⟩
  intro k
  rw [Matrix.trace]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [strip_part n A W k u u]
  rfl
