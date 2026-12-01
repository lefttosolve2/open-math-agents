import OMAStatements.S_mo_361580
open OMA.S_mo_361580

theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro h
    let F : G → (X → H) ⋊[onFunctions G X H] G := fun g => ⟨fun x => φ g (g⁻¹ • x), g⟩
    have hm : ∀ g k, F (g * k) = F g * F k := by
      intro g k
      refine SemidirectProduct.ext ?_ rfl
      funext x
      change φ (g * k) ((g * k)⁻¹ • x) = φ g (g⁻¹ • x) * φ k (k⁻¹ • (g⁻¹ • x))
      rw [h]
      simp [mul_smul]
    refine ⟨MonoidHom.mk' F hm, fun _ => rfl, ?_⟩
    intro g x
    change φ g (g⁻¹ • (g • x)) = φ g x
    simp
  · rintro ⟨s, hr, hl⟩ g k x
    rw [← hl (g*k) x, map_mul, SemidirectProduct.mul_left]
    change (s g).left ((g*k) • x) * (s k).left ((s g).right⁻¹ • ((g*k) • x)) = _
    simp [hr, mul_smul, hl]
