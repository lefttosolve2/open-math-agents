import OMAStatements.S_mo_376168
import Mathlib

/-!
(←) a generated loop corresponds to a code path `code i = code i`, which is trivial, so the loop is
the identity. (→) take the quotient of `I` by the relation of being linked by a generated
equivalence; `El q := X q.out` and `n i` is a chosen generated equivalence to the representative.
Uniqueness of generated loops makes every generated equivalence equal to the transport.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376168.main := by
  intro I X G
  refine ⟨fun H => ?_, ?_⟩
  swap
  · rintro ⟨U, code, El, n, -, hiff⟩ i e he
    obtain ⟨p, rfl⟩ := (hiff i i e).mp he
    ext x
    simp
  · have castGen : ∀ (a b : I) (h : a = b),
        OMA.S_mo_376168.Generated G (Equiv.cast (congrArg X h)) := by
      intro a b h
      subst h
      exact OMA.S_mo_376168.Generated.id a
    have castUniq : ∀ (a b : I) (h : a = b) (c : X a ≃ X b),
        OMA.S_mo_376168.Generated G c → c = Equiv.cast (congrArg X h) := by
      intro a b h
      subst h
      intro c hc
      exact H a c hc
    obtain ⟨s, hs⟩ : ∃ s : Setoid I,
        ∀ i j, s i j ↔ ∃ e : X i ≃ X j, OMA.S_mo_376168.Generated G e :=
      ⟨⟨fun i j => ∃ e : X i ≃ X j, OMA.S_mo_376168.Generated G e,
        ⟨fun i => ⟨Equiv.refl _, .id i⟩, fun ⟨e, he⟩ => ⟨e.symm, .inv he⟩,
          fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e.trans f, .comp he hf⟩⟩⟩, fun _ _ => Iff.rfl⟩
    have hn : ∀ i, ∃ m : X i ≃ X (Quotient.mk s i).out, OMA.S_mo_376168.Generated G m := by
      intro i
      obtain ⟨e, he⟩ := (hs _ _).mp (Quotient.mk_out (s := s) i)
      exact ⟨e.symm, .inv he⟩
    choose n hn using hn
    refine ⟨Quotient s, Quotient.mk s, fun q => X q.out, n, Quotient.mk_surjective,
      fun i j e => ⟨fun he => ?_, ?_⟩⟩
    · have p : Quotient.mk s i = Quotient.mk s j := Quotient.sound ((hs i j).mpr ⟨e, he⟩)
      refine ⟨p, ?_⟩
      have hc := castUniq _ _ (congrArg Quotient.out p) ((n i).symm.trans (e.trans (n j)))
        (.comp (.inv (hn i)) (.comp he (hn j)))
      ext x
      have h2 := Equiv.congr_fun hc (n i x)
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.cast_apply] at h2 ⊢
      rw [← h2, Equiv.symm_apply_apply]
    · rintro ⟨p, rfl⟩
      exact .comp (.comp (hn i) (castGen _ _ (congrArg Quotient.out p))) (.inv (hn j))
