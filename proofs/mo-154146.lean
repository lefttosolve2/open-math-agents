import OMAStatements.S_mo_154146
import Mathlib

open Matrix OMA.S_mo_154146

theorem OMA.semi {α β : Type*} (f : Equiv.Perm α) (g : Equiv.Perm β) (φ : α → β)
    (h : ∀ a, φ (f a) = g (φ a)) (k : ℤ) : ∀ a, φ ((f ^ k) a) = (g ^ k) (φ a) := by
  induction k using Int.induction_on with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
  | pred n ih =>
    intro a
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    have := h (f⁻¹ a)
    rw [show f (f⁻¹ a) = a from f.apply_symm_apply a] at this
    rw [this]
    exact (g.symm_apply_apply _).symm

def OMA.orb {α : Type*} (f : Equiv.Perm α) : Setoid α where
  r x y := ∃ k : ℤ, (f ^ k) x = y
  iseqv := ⟨fun x => ⟨0, by simp⟩,
    fun ⟨k, h⟩ => ⟨-k, by rw [← h, ← Equiv.Perm.mul_apply, ← _root_.zpow_add]; simp⟩,
    fun ⟨k1, h1⟩ ⟨k2, h2⟩ => ⟨k2 + k1, by rw [_root_.zpow_add, Equiv.Perm.mul_apply, h1, h2]⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_154146.main := by
  intro q A _ _ _ _ h1 hA
  refine ⟨?_, ?_⟩
  · rintro rfl u
    constructor
    · intro h
      have h0 : u 0 = 0 := by
        have := h 0
        simp only [mul_zero, zero_mul] at this
        apply Matrix.eq_zero_of_mulVec_eq_zero h1
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← this, sub_self]
      funext x
      by_cases hx : x = 0
      · subst hx; exact h0
      · have := h x
        simp only [zero_mul, h0] at this
        exact Matrix.eq_zero_of_mulVec_eq_zero (hA x hx) this.symm
    · rintro rfl
      intro x
      simp
  · intro hq d T
    have hd : ∀ y : NonzeroReal, (d y : ℝ) = q * y := fun y => rfl
    have hT : ∀ p : NonzeroReal × Vector, T p = (d p.1, A p.1 *ᵥ p.2) := fun p => rfl
    have hfst : ∀ (k : ℤ) (p : NonzeroReal × Vector), ((T ^ k) p).1 = (d ^ k) p.1 :=
      fun k p => OMA.semi T d Prod.fst (fun a => by rw [hT]) k p
    refine ⟨fun x => @Quotient.out _ (OMA.orb d) (Quotient.mk (OMA.orb d) x), ?_, ?_, ?_⟩
    · intro x
      exact @Quotient.mk_out _ (OMA.orb d) x
    · intro x
      show @Quotient.out _ (OMA.orb d) (Quotient.mk (OMA.orb d) (d x)) =
        @Quotient.out _ (OMA.orb d) (Quotient.mk (OMA.orb d) x)
      congr 1
      apply Quotient.sound
      exact ⟨-1, by simp⟩
    · intro u
      constructor
      · intro h
        refine ⟨?_, fun y => u y, ?_⟩
        · have := h 0
          simp only [mul_zero, zero_mul] at this
          apply Matrix.eq_zero_of_mulVec_eq_zero h1
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← this, sub_self]
        · intro x k hk
          have L := OMA.semi d T (fun y => (y, u y)) (fun a => by
            rw [hT]; simp only [hd]; rw [h]) k
          rw [← L, hk]
      · rintro ⟨h0, b, hb⟩ x
        dsimp only at hb
        by_cases hx : x = 0
        · subst hx; simp [h0]
        · set x' : NonzeroReal := ⟨x, hx⟩
          set r := @Quotient.out _ (OMA.orb d) (Quotient.mk (OMA.orb d) x')
          obtain ⟨k, hk⟩ : ∃ k : ℤ, (d ^ k) r = x' := @Quotient.mk_out _ (OMA.orb d) x'
          have hr : @Quotient.out _ (OMA.orb d) (Quotient.mk (OMA.orb d) (d x')) = r := by
            congr 1
            apply Quotient.sound
            exact ⟨-1, by simp⟩
          have e1 := hb (d x') (1 + k) (by rw [hr, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hk])
          have e2 := hb x' k hk
          rw [hr] at e1
          have : q * x = ((d x' : NonzeroReal) : ℝ) := rfl
          have e2' : u x = ((T ^ k) (r, b r)).2 := e2
          rw [this, e1, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hT, hfst, hk, e2']
