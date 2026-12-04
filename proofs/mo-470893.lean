import OMAStatements.S_mo_470893

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    have h0 : f 1 = 0 := by simpa using (hf 1 1).symm
    let s : G →* (Multiplicative A ⋊[α] G) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
        map_one' := by simp [h0]
        map_mul' := fun g h => by
          apply SemidirectProduct.ext
          · exact congrArg Multiplicative.ofAdd (hf g h)
          · rfl }
    refine ⟨s, ⟨MonoidHom.ext fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rintro s' ⟨hr, hl⟩
    ext g
    · exact congrArg Multiplicative.ofAdd (hl g)
    · exact DFunLike.congr_fun hr g
  · rintro ⟨s, ⟨hr, hl⟩, _⟩ g h
    have eq := congrArg (fun y : Multiplicative A ⋊[α] G => y.left.toAdd) (map_mul s g h)
    have hrg : (s g).right = g := DFunLike.congr_fun hr g
    change (s (g*h)).left.toAdd = (s g).left.toAdd + (α (s g).right (s h).left).toAdd at eq
    rw [hl, hl, hrg] at eq
    rw [show (s h).left = Multiplicative.ofAdd (f h) from congrArg Multiplicative.ofAdd (hl h)] at eq
    exact eq
