import OMAStatements.S_mo_149701
import Mathlib

private lemma liftMap {R X A B C : Type} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hi : Function.Injective f) (he : Function.Exact f g)
    (p : X →ₗ[R] B) (hp : ∀ x, g (p x) = 0) : ∃ u : X →ₗ[R] A, ∀ x, f (u x) = p x := by
  have hh : ∀ x, ∃ a, f a = p x := fun x => (he _).mp (hp x)
  choose w hw using hh
  exact ⟨{ toFun := w
           map_add' := fun x y => hi (by simp [hw])
           map_smul' := fun r x => hi (by simp [hw]) }, hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hfg hk hkh hβ hα
  have hb : ∀ a, β (f a) = k (γ a) := DFunLike.congr_fun hβ
  constructor
  · rintro ⟨s,t,hs,ht,hst⟩
    refine ⟨⟨s,t,hs,ht⟩, ?_⟩
    intro s₀ t₀ hs₀ ht₀
    obtain ⟨u,hu⟩ := liftMap f g hf hfg (s - s₀) (fun x => by
      simp only [LinearMap.sub_apply, map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun (hs.trans hs₀.symm) x))
    obtain ⟨v,hv⟩ := liftMap k h hk hkh (t - t₀) (fun x => by
      simp only [LinearMap.sub_apply, map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun (ht.trans ht₀.symm) x))
    refine ⟨v.comp α - γ.comp u, ?_, u, v, by abel⟩
    ext x
    have hx : β (s x) = t (α x) := DFunLike.congr_fun hst x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hv, ← hb, hu, hx]
    abel
  · rintro ⟨⟨s,t,hs,ht⟩,hall⟩
    obtain ⟨σ,hσ,u,v,huv⟩ := hall s t hs ht
    refine ⟨s + f.comp u, t + k.comp v, ?_, ?_, ?_⟩
    · ext x
      have hz : g (f (u x)) = 0 := (hfg _).mpr ⟨_, rfl⟩
      simpa [hz] using (show g (s x) + g (f (u x)) = x by rw [hz, add_zero]; exact DFunLike.congr_fun hs x)
    · ext x
      have hz : h (k (v x)) = 0 := (hkh _).mpr ⟨_, rfl⟩
      simpa [hz] using (show h (t x) + h (k (v x)) = x by rw [hz, add_zero]; exact DFunLike.congr_fun ht x)
    · ext x
      have h1 : k (σ x) = β (s x) - t (α x) := DFunLike.congr_fun hσ x
      have h2 : γ (u x) + σ x = v (α x) := DFunLike.congr_fun huv x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hb, ← h2, h1]
      abel
