import OMAStatements.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g ⟨hf0, hfdef, hftri, hfmul⟩ ⟨hg0, hgdef, hgtri, hgmul⟩
  refine ⟨fun x => add_nonneg (hf0 x) (hg0 x), fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · dsimp only
    constructor
    · intro h
      have hfx : f x = 0 := by linarith [hf0 x, hg0 x]
      exact (hfdef x).mp hfx
    · intro hx
      rw [(hfdef x).mpr hx, (hgdef x).mpr hx]
      ring
  · dsimp only
    linarith [hftri x y, hgtri x y]
  · dsimp only
    have h1 : 0 ≤ f x * g y := mul_nonneg (hf0 x) (hg0 y)
    have h2 : 0 ≤ g x * f y := mul_nonneg (hg0 x) (hf0 y)
    calc f (x * y) + g (x * y)
      _ ≤ f x * f y + g x * g y := add_le_add (hfmul x y) (hgmul x y)
      _ ≤ f x * f y + g x * g y + f x * g y + g x * f y := by linarith
      _ = (f x + g x) * (f y + g y) := by ring
