import OMAStatements.S_mo_404667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404667.main := by
  constructor
  · refine ⟨Unit, fun _ _ => True, inferInstance, ?_⟩
    refine ⟨⟨Unit.unit⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      trivial
    · intro _ _ _ _ _
      trivial
    · intro x y _ _
      exact Subsingleton.elim x y
    · intro _ _ h
      exact (h trivial).elim
    · intro S hS
      refine ⟨Unit.unit, ?_⟩
      intro _
      constructor
      · intro _
        obtain ⟨s, hs⟩ := hS
        exact ⟨s, hs, Unit.unit, trivial, trivial⟩
      · intro _
        exact ⟨Unit.unit, trivial, trivial⟩
  · intro N mem h
    classical
    rcases h with ⟨_, ⟨e, he⟩, hpair⟩
    let singleton : N → N := fun x => Classical.choose (hpair x x)
    have hsingleton (x : N) :
        ∀ z, mem z (singleton x) ↔ z = x ∨ z = x := by
      intro z
      exact Classical.choose_spec (hpair x x) z
    have hmem (x : N) : mem x (singleton x) := by
      exact (hsingleton x x).mpr (Or.inl rfl)
    have hsingleton_inj : Function.Injective singleton := by
      intro x y hxy
      have hx : mem x (singleton y) := by
        rw [← hxy]
        exact hmem x
      rcases (hsingleton y x).mp hx with h | h <;> exact h
    let a : ℕ → N := fun n => Nat.rec e (fun _ x => singleton x) n
    have ha_zero : a 0 = e := rfl
    have ha_succ (n : ℕ) : a (n + 1) = singleton (a n) := rfl
    have ha_ne_empty (n : ℕ) : a (n + 1) ≠ e := by
      intro h
      have hm : mem (a n) (a (n + 1)) := by
        rw [ha_succ]
        exact hmem (a n)
      rw [h] at hm
      exact he (a n) hm
    have ha_inj : Function.Injective a := by
      intro m
      induction m with
      | zero =>
        intro n hmn
        cases n with
        | zero => rfl
        | succ n =>
          exfalso
          exact ha_ne_empty n (hmn.symm.trans ha_zero)
      | succ m ihm =>
        intro n hmn
        cases n with
        | zero =>
          exfalso
          exact ha_ne_empty m (hmn.trans ha_zero)
        | succ n =>
          have hs : singleton (a m) = singleton (a n) := by
            rw [← ha_succ m, ← ha_succ n]
            exact hmn
          have hprev : a m = a n := hsingleton_inj hs
          exact congrArg Nat.succ (ihm hprev)
    exact Infinite.of_injective a ha_inj
