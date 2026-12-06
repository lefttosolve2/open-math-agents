import OMAStatements.S_mo_376168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376168.main := by
  intro I X G
  constructor
  · intro hloop
    let S : Setoid I :=
      { r := fun i j => ∃ e : X i ≃ X j, OMA.S_mo_376168.Generated G e
        iseqv := ⟨fun i => ⟨Equiv.refl _, OMA.S_mo_376168.Generated.id i⟩,
          fun ⟨e, he⟩ => ⟨e.symm, he.inv⟩,
          fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e.trans f, he.comp hf⟩⟩ }
    have uniq : ∀ i j (e f : X i ≃ X j), OMA.S_mo_376168.Generated G e →
        OMA.S_mo_376168.Generated G f → e = f := by
      intro i j e f he hf
      have h := hloop i (e.trans f.symm) (he.comp hf.inv)
      ext x
      have := congrArg (fun g => f (g x)) h
      simpa using this
    have hmk : ∀ i, ∃ e : X i ≃ X (Quotient.out (Quotient.mk S i)),
        OMA.S_mo_376168.Generated G e := by
      intro i
      obtain ⟨e, he⟩ := Quotient.mk_out (s := S) i
      exact ⟨e.symm, he.inv⟩
    let n : ∀ i, X i ≃ X (Quotient.out (Quotient.mk S i)) := fun i => Classical.choose (hmk i)
    have hn : ∀ i, OMA.S_mo_376168.Generated G (n i) := fun i => Classical.choose_spec (hmk i)
    have key : ∀ i j (w z : Quotient S) (h : w = z) (a : X i ≃ X w.out) (b : X j ≃ X z.out),
        OMA.S_mo_376168.Generated G a → OMA.S_mo_376168.Generated G b →
        OMA.S_mo_376168.Generated G
          ((a.trans (Equiv.cast (congrArg (fun w : Quotient S => X w.out) h))).trans b.symm) := by
      intro i j w z h a b ha hb
      subst h
      have : Equiv.cast (congrArg (fun w : Quotient S => X w.out) (rfl : w = w)) = Equiv.refl _ :=
        Equiv.cast_refl _
      rw [this, Equiv.trans_refl]
      exact ha.comp hb.inv
    refine ⟨Quotient S, Quotient.mk S, fun w => X w.out, n, Quotient.mk_surjective, ?_⟩
    intro i j e
    constructor
    · intro he
      have p : Quotient.mk S i = Quotient.mk S j := Quotient.sound ⟨e, he⟩
      exact ⟨p, uniq i j _ _ he (key i j _ _ p (n i) (n j) (hn i) (hn j))⟩
    · rintro ⟨p, rfl⟩
      exact key i j _ _ p (n i) (n j) (hn i) (hn j)
  · rintro ⟨U, code, El, n, -, hiff⟩ i e he
    obtain ⟨p, rfl⟩ := (hiff i i e).1 he
    ext x
    simp
