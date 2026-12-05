import OMAStatements.S_mo_470893

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    have h₁ : f 1 = 0 := by
      have h := hf 1 1
      simpa using h
    let s : G →* (Multiplicative A ⋊[α] G) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
        map_one' := by ext <;> simp [h₁]
        map_mul' := fun g h => SemidirectProduct.ext (hf g h) rfl }
    refine ⟨s, ⟨rfl, fun _ => rfl⟩, ?_⟩
    rintro t ⟨ht, hleft⟩
    apply MonoidHom.ext
    intro g
    have hright : (t g).right = g := DFunLike.congr_fun ht g
    apply SemidirectProduct.ext
    · exact hleft g
    · exact hright
  · rintro ⟨s, ⟨hs, hleft⟩, _⟩ g h
    have hright : ∀ x, (s x).right = x := DFunLike.congr_fun hs
    have hm := congrArg (fun x : Multiplicative A ⋊[α] G => x.left.toAdd) (s.map_mul g h)
    change (s (g * h)).left.toAdd = (s g).left.toAdd +
      (α (s g).right (Multiplicative.ofAdd ((s h).left.toAdd))).toAdd at hm
    simpa only [hleft, hright] using hm
