import OMAStatements.S_mo_296253

/-!
# Explicit trace-radical element in Brauer algebras for `n < k` (MO 296253)

Proves `OMA.S_mo_296253.main`:
1. `through : Equiv.Perm (Fin k) → Diagram k` is injective, so evaluating `antisym k` at
   `through 1` yields `1 ≠ 0`, showing `antisym k ≠ 0`.
2. For `n < k` and any `a b : Fin k → Fin n`, pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`)
   gives distinct `i ≠ j` with `a i = a j`. Right multiplication by `Equiv.swap i j` flips the
   permutation sign while preserving `entry (through p) a b`, forcing the `(a, b)` inner sum
   and hence the full pairing `(antisym k).sum (fun d c => c * pairing n d e)` to vanish.
-/

namespace OMA.P_mo_296253

private lemma through_inj {k : ℕ} : Function.Injective (@OMA.S_mo_296253.through k) := by
  intro p q hpq
  exact Equiv.ext fun i =>
    @Sum.inr.inj (Fin k) (Fin k) (p i) (q i)
      (by simpa [OMA.S_mo_296253.through] using congrArg (fun d => d.val (Sum.inl i)) hpq)

private lemma entry_through_iff {k n : ℕ} (p : Equiv.Perm (Fin k))
    (a b : Fin k → Fin n) :
    (∀ v, Sum.elim a b ((OMA.S_mo_296253.through p).val v) = Sum.elim a b v) ↔
      ∀ x, b (p x) = a x := by
  constructor
  · intro h x
    simpa [OMA.S_mo_296253.through] using h (Sum.inl x)
  · intro h v
    cases v with
    | inl x => simpa [OMA.S_mo_296253.through] using h x
    | inr y =>
        have hy := h (p.symm y)
        simpa [OMA.S_mo_296253.through] using hy.symm

private lemma sum_antisym_pairing {k n : ℕ} (e : OMA.S_mo_296253.Diagram k) :
    (OMA.S_mo_296253.antisym k).sum
        (fun d c => c * OMA.S_mo_296253.pairing n d e) =
      ∑ p : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p : ℤ) : ℚ) *
          OMA.S_mo_296253.pairing n (OMA.S_mo_296253.through p) e := by
  unfold OMA.S_mo_296253.antisym
  classical
  have hsum :
      ∀ s : Finset (Equiv.Perm (Fin k)),
        (∑ p ∈ s, Finsupp.single (OMA.S_mo_296253.through p)
          ((Equiv.Perm.sign p : ℤ) : ℚ)).sum
            (fun d c => c * OMA.S_mo_296253.pairing n d e) =
          ∑ p ∈ s, ((Equiv.Perm.sign p : ℤ) : ℚ) *
            OMA.S_mo_296253.pairing n (OMA.S_mo_296253.through p) e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
        rw [Finset.sum_insert hps, Finset.sum_insert hps]
        rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
        rw [Finsupp.sum_single_index (zero_mul _), ih]
  exact hsum Finset.univ

end OMA.P_mo_296253

theorem OMA.solution : type_of% @OMA.S_mo_296253.main := by
  intro n k hnk
  refine ⟨?_, ?_⟩
  · intro hzero
    have heval := congrArg (fun f => f (OMA.S_mo_296253.through (1 : Equiv.Perm (Fin k)))) hzero
    simp only [Finsupp.coe_zero, Pi.zero_apply] at heval
    unfold OMA.S_mo_296253.antisym at heval
    classical
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      OMA.P_mo_296253.through_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      map_one, Units.val_one, Int.cast_one] at heval
    exact one_ne_zero heval
  · intro e
    rw [OMA.P_mo_296253.sum_antisym_pairing]
    simp only [OMA.S_mo_296253.pairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner :
        ∀ a : Fin k → Fin n,
          (∑ p : Equiv.Perm (Fin k),
            ∑ b : Fin k → Fin n,
              ((Equiv.Perm.sign p : ℤ) : ℚ) *
                (OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b *
                  OMA.S_mo_296253.entry e b a)) = 0 := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin k) := by simpa using hnk
      obtain ⟨i, j, hij, haij⟩ := Fintype.exists_ne_map_eq_of_card_lt a hcard
      let τ : Equiv.Perm (Fin k) := Equiv.swap i j
      have haτ : ∀ x, a (τ x) = a x := by
        intro x
        by_cases hxi : x = i
        · subst hxi; simp [τ, haij]
        · by_cases hxj : x = j
          · subst hxj; simp [τ, haij]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      have hentry :
          ∀ p : Equiv.Perm (Fin k),
            OMA.S_mo_296253.entry (OMA.S_mo_296253.through (p * τ)) a b =
              OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b := by
        intro p
        simp only [OMA.S_mo_296253.entry, OMA.P_mo_296253.entry_through_iff]
        congr 1
        refine propext ⟨fun h x => ?_, fun h x => ?_⟩
        · have hx := h (τ x)
          simpa [τ, Equiv.Perm.mul_apply, haτ x] using hx
        · simp only [Equiv.Perm.mul_apply]
          exact (h (τ x)).trans (haτ x)
      have hS :
          (∑ p : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign p : ℤ) : ℚ) *
              (OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b *
                OMA.S_mo_296253.entry e b a)) =
          -(∑ p : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign p : ℤ) : ℚ) *
              (OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b *
                OMA.S_mo_296253.entry e b a)) := by
        calc
          (∑ p : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign p : ℤ) : ℚ) *
              (OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b *
                OMA.S_mo_296253.entry e b a))
              = ∑ p : Equiv.Perm (Fin k),
                  ((Equiv.Perm.sign (p * τ) : ℤ) : ℚ) *
                    (OMA.S_mo_296253.entry (OMA.S_mo_296253.through (p * τ)) a b *
                      OMA.S_mo_296253.entry e b a) := by
                exact (Equiv.sum_comp (Equiv.mulRight τ) _).symm
          _ = ∑ p : Equiv.Perm (Fin k),
                -(((Equiv.Perm.sign p : ℤ) : ℚ) *
                  (OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b *
                    OMA.S_mo_296253.entry e b a)) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, hentry p]
                simp [neg_mul]
          _ = -(∑ p : Equiv.Perm (Fin k),
                ((Equiv.Perm.sign p : ℤ) : ℚ) *
                  (OMA.S_mo_296253.entry (OMA.S_mo_296253.through p) a b *
                    OMA.S_mo_296253.entry e b a)) := by
                rw [Finset.sum_neg_distrib]
      linarith
    exact Finset.sum_eq_zero fun a _ => hinner a
