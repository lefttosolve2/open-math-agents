import OMAStatements.S_mo_476950

-- Credit: @Oceanswave

/-!
# Projection and universal property of commuting idempotent `sSupHom`s (MO 476950)

For commuting idempotent complete join homomorphisms `f, g : sSupHom X X`, their composite
`p = f.comp g` is idempotent, has range `{x | f x = x ∧ g x = x}`, absorbs both `f` and `g` on
the right, and satisfies the coequalizer universal property
`(q.comp f = q ∧ q.comp g = q) ↔ q.comp p = q` for every `q : sSupHom X Y`.
-/

namespace OMA.P_mo_476950

lemma comp_right_f {X : Type} [CompleteLattice X] {f g : sSupHom X X}
    (hf : f.comp f = f) (hfg : f.comp g = g.comp f) :
    (f.comp g).comp f = f.comp g := by
  calc
    (f.comp g).comp f = f.comp (g.comp f) := sSupHom.comp_assoc f g f
    _ = f.comp (f.comp g) := by rw [← hfg]
    _ = (f.comp f).comp g := (sSupHom.comp_assoc f f g).symm
    _ = f.comp g := by rw [hf]

lemma comp_right_g {X : Type} [CompleteLattice X] {f g : sSupHom X X}
    (hg : g.comp g = g) :
    (f.comp g).comp g = f.comp g := by
  rw [sSupHom.comp_assoc, hg]

end OMA.P_mo_476950

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  dsimp only
  have hpf : (f.comp g).comp f = f.comp g := OMA.P_mo_476950.comp_right_f hf hfg
  have hpg : (f.comp g).comp g = f.comp g := OMA.P_mo_476950.comp_right_g hg
  have hpp : (f.comp g).comp (f.comp g) = f.comp g := by
    rw [← sSupHom.comp_assoc, hpf, hpg]
  refine ⟨hpp, ?_, hpf, hpg, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hff : f.comp (f.comp g) = f.comp g := by
        rw [← sSupHom.comp_assoc, hf]
      have hgf : g.comp (f.comp g) = f.comp g := by
        rw [← sSupHom.comp_assoc, ← hfg, hpg]
      exact ⟨DFunLike.congr_fun hff y, DFunLike.congr_fun hgf y⟩
    · rintro ⟨hfx, hgx⟩
      refine ⟨x, ?_⟩
      show f (g x) = x
      rw [hgx, hfx]
  · intro Y _ q
    constructor
    · rintro ⟨hqf, hqg⟩
      rw [← sSupHom.comp_assoc, hqf, hqg]
    · intro hqp
      refine ⟨?_, ?_⟩
      · calc
          q.comp f = (q.comp (f.comp g)).comp f := by rw [hqp]
          _ = q.comp ((f.comp g).comp f) := sSupHom.comp_assoc q (f.comp g) f
          _ = q.comp (f.comp g) := by rw [hpf]
          _ = q := hqp
      · calc
          q.comp g = (q.comp (f.comp g)).comp g := by rw [hqp]
          _ = q.comp ((f.comp g).comp g) := sSupHom.comp_assoc q (f.comp g) g
          _ = q.comp (f.comp g) := by rw [hpg]
          _ = q := hqp
