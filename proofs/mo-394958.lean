import OMAStatements.S_mo_394958

namespace OMA.H394958

theorem conj1 {X : Type*} [Group X] (k : X) (h : ∀ x, k*x = x*k) (x : X) : k*x*k⁻¹ = x := by
  rw [h, mul_inv_cancel_right]

theorem conj2 {X : Type*} [Group X] (k : X) (h : ∀ x, k*x = x*k) (x : X) : k⁻¹*x*k = x := by
  rw [mul_assoc, ← h, inv_mul_cancel_left]

theorem key {X : Type*} [Group X] (tg th tgh ug uh ugh vg vh vgh : X)
    (h1 : ∀ x, (th*(vh*uh)⁻¹)*x = x*(th*(vh*uh)⁻¹))
    (h2 : ∀ x, (tgh*(vgh*ugh)⁻¹)*x = x*(tgh*(vgh*ugh)⁻¹))
    (h3 : ∀ x, (ug*uh*ugh⁻¹)*x = x*(ug*uh*ugh⁻¹)) :
    tg*th*tgh⁻¹ * (ug*uh*ugh⁻¹)⁻¹ =
      (tg*(vg*ug)⁻¹ * (th*(vh*uh)⁻¹) * (tgh*(vgh*ugh)⁻¹)⁻¹) * (vg*(ug*vh*ug⁻¹)*vgh⁻¹) := by
  obtain ⟨cg, rfl⟩ : ∃ c, tg = c*(vg*ug) := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  obtain ⟨ch, rfl⟩ : ∃ c, th = c*(vh*uh) := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  obtain ⟨cgh, rfl⟩ : ∃ c, tgh = c*(vgh*ugh) := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  obtain ⟨F, rfl⟩ : ∃ F, ugh = F⁻¹*ug*uh := ⟨ug*uh*ugh⁻¹, by group⟩
  have hF : ug*uh*(F⁻¹*ug*uh)⁻¹ = F := by group
  simp only [mul_inv_cancel_right, hF] at h1 h2 h3 ⊢
  calc cg*(vg*ug) * (ch*(vh*uh)) * (cgh*(vgh*(F⁻¹*ug*uh)))⁻¹ * F⁻¹
      = cg*ch*cgh⁻¹ * (cgh * ((ch⁻¹*(vg*ug)*ch) * (vh*ug⁻¹) * (F*vgh⁻¹*F⁻¹)) * cgh⁻¹)
          * (cgh * (F * cgh⁻¹ * F⁻¹)) := by group
    _ = _ := by
      rw [conj2 ch h1, conj1 F h3, conj1 F h3, conj1 cgh h2]
      group

end OMA.H394958

open OMA.H394958 in
theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s hs _ a _ p _ hp u v t hu hv ht
  refine ⟨fun g => ⟨t g * (v g * u g)⁻¹, by simp [MonoidHom.mem_ker, hu, hv, ht]⟩,
    fun g h => ?_⟩
  unfold OMA.S_mo_394958.fac
  have hc : ∀ i, ∀ x, (t i * (v i * u i)⁻¹) * x = x * (t i * (v i * u i)⁻¹) := fun i x =>
    hp ⟨t i * (v i * u i)⁻¹, by simp [MonoidHom.mem_ker, hu, hv, ht]⟩ x
  have hF : ∀ x, (u g * u h * (u (g*h))⁻¹) * x = x * (u g * u h * (u (g*h))⁻¹) := fun x =>
    hp ⟨u g * u h * (u (g*h))⁻¹, by simp [MonoidHom.mem_ker, hu]⟩ x
  exact key _ _ _ _ _ _ _ _ _ (hc h) (hc (g*h)) hF
