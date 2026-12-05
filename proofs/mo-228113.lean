import OMAStatements.S_mo_228113
import Mathlib

/-!
Generic transfer lemma: if `ι : X → S` is injective, its image is exactly `{s | s * t = e}` and
`ι x * ι y = e ↔ r x y`, then every formula holds in `X` iff its translation holds in `S`
(induction on the formula). For one direction take `X = {s | s * t = e}`; for the other take
`S = X ⊕ Fin 3` with a product whose values are only `inr 1` (true) or `inr 2` (false), which is
associative because both bracketings give `inr 2`.
-/

open OMA.S_mo_228113 in
theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  have key : ∀ (S X : Type) [Semigroup S] (t e : S) (r : X → X → Prop) (ι : X → S),
      Function.Injective ι → (∀ s, s * t = e ↔ ∃ x, s = ι x) → (∀ x y, ι x * ι y = e ↔ r x y) →
      ∀ n (p : F MemAt n) (v : Fin n → X) (w : Fin n → S), (∀ i, w i = ι (v i)) →
        (Holds (mi r) p v ↔ Holds (si t e) (tr p) w) := by
    intro S X _ t e r ι hinj htest hmem n p
    induction p with
    | a q =>
      intro v w hw
      cases q with
      | eq i j =>
        show v i = v j ↔ w i = w j
        rw [hw, hw]
        exact hinj.eq_iff.symm
      | mem i j =>
        show r (v i) (v j) ↔ w i * w j = e
        rw [hw, hw]
        exact (hmem _ _).symm
    | bot => intro v w _; exact Iff.rfl
    | imp p q ihp ihq => intro v w hw; exact imp_congr (ihp v w hw) (ihq v w hw)
    | @all k p ih =>
      intro v w hw
      have hc : ∀ x i, (Fin.cons (ι x) w : Fin (k + 1) → S) i
          = ι ((Fin.cons x v : Fin (k + 1) → X) i) := by
        intro x i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cons_zero, Fin.cons_zero]
        · rw [Fin.cons_succ, Fin.cons_succ]
          exact hw j
      constructor
      · intro h s hs
        have hs' : (Fin.cons s w : Fin (k + 1) → S) 0 * t = e := hs
        rw [Fin.cons_zero] at hs'
        obtain ⟨x, rfl⟩ := (htest s).1 hs'
        exact (ih (Fin.cons x v) (Fin.cons (ι x) w) (hc x)).1 (h x)
      · intro h x
        have hx : (Fin.cons (ι x) w : Fin (k + 1) → S) 0 * t = e := by
          rw [Fin.cons_zero]
          exact (htest _).2 ⟨x, rfl⟩
        exact (ih (Fin.cons x v) (Fin.cons (ι x) w) (hc x)).2 (h (ι x) hx)
  intro T
  constructor
  · rintro ⟨X, ⟨x0⟩, r, hT⟩
    classical
    let P : X ⊕ Fin 3 → X ⊕ Fin 3 → Prop := fun u w =>
      match u, w with
      | Sum.inl x, Sum.inl y => r x y
      | Sum.inl _, Sum.inr k => k = 0
      | Sum.inr _, _ => False
    let m : X ⊕ Fin 3 → X ⊕ Fin 3 → X ⊕ Fin 3 := fun u w =>
      if P u w then Sum.inr 1 else Sum.inr 2
    have hA : ∀ (k : Fin 3) w, m (Sum.inr k) w = Sum.inr 2 := by
      intro k w
      cases w <;> simp [m, P]
    have hz : ∀ u (k : Fin 3), k ≠ 0 → m u (Sum.inr k) = Sum.inr 2 := by
      intro u k hk
      cases u <;> simp [m, P, hk]
    have hA' : ∀ u v w, m (m u v) w = Sum.inr 2 := by
      intro u v w
      by_cases h : P u v
      · rw [show m u v = Sum.inr 1 from if_pos h]
        exact hA 1 w
      · rw [show m u v = Sum.inr 2 from if_neg h]
        exact hA 2 w
    have hB : ∀ u v w, m u (m v w) = Sum.inr 2 := by
      intro u v w
      by_cases h : P v w
      · rw [show m v w = Sum.inr 1 from if_pos h]
        exact hz u 1 (by decide)
      · rw [show m v w = Sum.inr 2 from if_neg h]
        exact hz u 2 (by decide)
    let inst : Semigroup (X ⊕ Fin 3) :=
      { mul := m
        mul_assoc := fun u v w => by
          show m (m u v) w = m u (m v w)
          rw [hA', hB] }
    have htest : ∀ s, m s (Sum.inr 0) = Sum.inr 1 ↔ ∃ x, s = Sum.inl x := by
      intro s
      cases s <;> simp [m, P]
    have hmem : ∀ x y, m (Sum.inl x) (Sum.inl y) = Sum.inr 1 ↔ r x y := by
      intro x y
      by_cases h : r x y <;> simp [m, P, h]
    refine ⟨X ⊕ Fin 3, inst, Sum.inr 0, Sum.inr 1, ⟨Sum.inl x0, (htest _).2 ⟨x0, rfl⟩⟩, ?_⟩
    intro p hp
    exact (@key (X ⊕ Fin 3) X inst (Sum.inr 0) (Sum.inr 1) r Sum.inl Sum.inl_injective htest hmem
      0 p Fin.elim0 Fin.elim0 (fun i => i.elim0)).1 (hT p hp)
  · rintro ⟨S, inst, t, e, ⟨x0, hx0⟩, hT⟩
    have htest : ∀ s : S, s * t = e ↔ ∃ x : {x : S // x * t = e}, s = x.1 := by
      intro s
      constructor
      · intro h
        exact ⟨⟨s, h⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.2
    refine ⟨{x : S // x * t = e}, ⟨⟨x0, hx0⟩⟩, fun x y => x.1 * y.1 = e, fun p hp => ?_⟩
    exact (@key S {x : S // x * t = e} inst t e (fun x y => x.1 * y.1 = e) Subtype.val
      Subtype.val_injective htest (fun _ _ => Iff.rfl) 0 p Fin.elim0 Fin.elim0
      (fun i => i.elim0)).2 (hT p hp)
