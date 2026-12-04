import OMAStatements.S_arxiv_1809_08921

open OMA.S_arxiv_1809_08921

namespace OMA.P_arxiv_1809_08921
end OMA.P_arxiv_1809_08921

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', h1, h2, h3, h4, h5, h6⟩
    refine ⟨{ toFun := u', invFun := u, left_inv := h3, right_inv := h4, map_mul' := map_mul u',
              continuous_toFun := u'.continuous, continuous_invFun := u.continuous },
            LinearIsometryEquiv.mk
              { f.toLinearMap with invFun := f', left_inv := h1, right_inv := h2 } f.norm_map, ?_⟩
    intro g v
    have := h5 (u' g) v
    rw [h3 g] at this
    exact this
  · rintro ⟨u, f, h⟩
    refine ⟨f.toLinearIsometry, f.symm.toLinearIsometry,
      ⟨u.symm.toMulEquiv.toMonoidHom, u.symm.continuous⟩, ⟨u.toMulEquiv.toMonoidHom, u.continuous⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; exact f.symm_apply_apply v
    · intro v; exact f.apply_symm_apply v
    · intro g; exact u.symm_apply_apply g
    · intro g; exact u.apply_symm_apply g
    · intro g v
      have := h (u.symm g) v
      rw [u.apply_symm_apply] at this
      exact this
    · intro g w
      have := h g (f.symm w)
      rw [f.apply_symm_apply] at this
      show f.symm (τ (u g) w) = ρ g (f.symm w)
      rw [← this, f.symm_apply_apply]
