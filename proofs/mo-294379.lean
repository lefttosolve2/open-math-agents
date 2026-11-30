import OMAStatements.S_mo_294379

/-! Alexander Osipov, https://mathoverflow.net/questions/294379, third question.
For a singleton domain the pointwise function space is just the unit interval.
Every interval self-homeomorphism is monotone or antitone, so neither kind
sends its least point to its midpoint. Formalization: @AndrewG179. -/

namespace MO294379
open OMA.S_mo_294379

private abbrev I := Set.Icc (0 : ℝ) 1

private def constHomeo : I ≃ₜ Space Unit where
  toFun t := ⟨fun _ => t, upperSemicontinuous_const⟩
  invFun f := f.val ()
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext x
    cases x
    rfl
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _
  continuous_invFun := (continuous_apply ()).comp continuous_subtype_val

private theorem noMove (u : I) (h0 : ⊥ < u) (h1 : u < ⊤) (e : I ≃ₜ I) :
    e ⊥ ≠ u := by
  intro he
  rcases e.continuous.strictMono_of_inj_boundedOrder' e.injective with hm | ha
  · have hx := hm.monotone (bot_le : (⊥ : I) ≤ e.symm ⊥)
    rw [he, e.apply_symm_apply] at hx
    exact (not_le_of_gt h0) hx
  · have hx := ha.antitone (bot_le : (⊥ : I) ≤ e.symm ⊤)
    rw [he, e.apply_symm_apply] at hx
    exact (not_le_of_gt h1) hx

end MO294379

open MO294379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro h
  let u : I := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨e, he⟩ := h Unit (constHomeo ⊥) (constHomeo u)
  apply noMove u (by change (0 : ℝ) < 1/2; norm_num) (by change (1/2 : ℝ) < 1; norm_num)
    ((constHomeo.trans e).trans constHomeo.symm)
  change constHomeo.symm (e (constHomeo ⊥)) = u
  rw [he, constHomeo.symm_apply_apply]
