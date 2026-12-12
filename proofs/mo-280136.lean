import OMAStatements.S_mo_280136
import Mathlib
-- Credit: @pankajarm

theorem OMA.sol280136_p1 : ∀ (k M Y : Type) [CommRing k] [AddCommGroup M] [AddCommGroup Y] [Module k M] [Module k Y]
      (dM : M →ₗ[k] M) (dY : Y →ₗ[k] Y),
      (∀ m, dM (dM m) = 0) →
      (∀ y, dY (dY y) = 0) →
      let D : ℤ → (M →ₗ[k] Y) → (M → Y) :=
        fun σ f m => dY (f m) - σ • f (dM m)
      (∀ (σ : ℤ) (f : M →ₗ[k] Y) (m : M),
        dY (D σ f m) - (-σ) • D σ f (dM m) = 0) ∧
      (∀ f : M →ₗ[k] Y, (∀ m, D 1 f m = 0) ↔ (∀ m, dY (f m) = f (dM m))) ∧
      (∀ f g h : M →ₗ[k] Y,
        (∀ m, f m - g m = D (-1) h m) ↔ (∀ m, f m - g m = dY (h m) + h (dM m))) := by
  intro k M Y _ _ _ _ _ dM dY hM hY D
  refine ⟨?_, ?_, ?_⟩
  · intro σ f m
    simp only [D, map_sub, map_zsmul, hM, hY, map_zero, smul_zero, sub_zero, zero_sub, neg_smul,
      sub_neg_eq_add]
    abel
  · intro f
    simp only [D, one_smul, sub_eq_zero]
  · intro f g h
    simp only [D, neg_smul, one_smul, sub_neg_eq_add]

theorem OMA.sol280136_p2 : (∀ (X A M T : Type) [AddCommGroup X] [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
        (dX εX : X →+ X) (dA εA : A →+ A) (dM : M →+ M)
        (actR : X →+ A →+ X) (actL : A →+ M →+ M)
        (ten : X →+ M →+ T),
        (∀ x, εX (εX x) = x) →
        (∀ x, dX (dX x) = 0) →
        (∀ x, dX (εX x) = -εX (dX x)) →
        (∀ m, dM (dM m) = 0) →
        (∀ x a, dX (actR x a) = actR (dX x) a + actR (εX x) (dA a)) →
        (∀ x a, εX (actR x a) = actR (εX x) (εA a)) →
        (∀ a m, dM (actL a m) = actL (dA a) m + actL (εA a) (dM m)) →
        let dTen : X → M → T := fun x m => ten (dX x) m + ten (εX x) (dM m)
        (∀ x m, dTen (dX x) m + dTen (εX x) (dM m) = 0) ∧
        (∀ x a m,
          dTen (actR x a) m - dTen x (actL a m) =
            (ten (actR (dX x) a) m - ten (dX x) (actL a m)) +
            (ten (actR (εX x) (dA a)) m - ten (εX x) (actL (dA a) m)) +
            (ten (actR (εX x) (εA a)) (dM m) - ten (εX x) (actL (εA a) (dM m))))) := by
  intro X A M T _ _ _ _ dX εX dA εA dM actR actL ten h1 h2 h3 h4 h5 h6 h7 dTen
  refine ⟨?_, ?_⟩
  · intro x m
    simp only [dTen, h1, h2, h3, h4, map_zero, map_neg, AddMonoidHom.zero_apply,
      AddMonoidHom.neg_apply]
    abel
  · intro x a m
    simp only [dTen, h5, h6, h7, map_add, AddMonoidHom.add_apply]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨OMA.sol280136_p1, ⟨OMA.sol280136_p2, ?_⟩, ?_, ?_, ?_⟩
  · intro I J A _ B _ X _ M _ Y _ dX εX dM dY actX actML actMR actY IsBalanced IsAdjMap curry uncurry
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro Φ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b x α m; exact h1 a a' b x α m
      · intro a b b' x m β; exact h2 a b b' x m β
      · intro a b x m
        show Φ a b (dX a x) m = dY b (Φ a b x m) - Φ a b (εX a x) (dM a b m)
        rw [h3]; abel
    · rintro Ψ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b x α m; exact h1 a a' b x α m
      · intro a b b' x m β; exact h2 a b b' x m β
      · intro a b x m
        show dY b (Ψ a x b m) = Ψ a (dX a x) b m + Ψ a (εX a x) b (dM a b m)
        rw [h3]; abel
    · intro Φ; funext a b; ext x m; rfl
    · intro Ψ; funext a; ext x; rfl
  · intro I J a₀ A _ B _ M _ Y _ idA compA dA εA dM dY actML actMR actY hc hid hcomp hassoc hd hε hdM
      IsYB IsBMor toBMor fromBMor
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro Φ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_⟩
      · intro b b' m β; exact h2 a₀ b b' (idA a₀) m β
      · intro b m
        show dY b (Φ a₀ b (idA a₀) m) = Φ a₀ b (idA a₀) (dM a₀ b m)
        rw [h3, hd, hε]; simp
    · rintro g ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b α γ m
        show g b (actML (compA α γ) m) = g b (actML α (actML γ m))
        rw [hcomp]
      · intro a b b' α m β
        show g b' (actML α (actMR m β)) = actY (g b (actML α m)) β
        rw [hassoc, h1]
      · intro a b α m
        show dY b (g b (actML α m)) = g b (actML (dA a a₀ α) m) + g b (actML (εA a a₀ α) (dM a b m))
        rw [h2, hdM, map_add]
    · rintro Φ ⟨h1, h2, h3⟩
      funext a b; ext α m
      show Φ a₀ b (idA a₀) (actML α m) = Φ a b α m
      rw [← h1, hc]
    · intro g; funext b; ext m
      show g b (actML (idA a₀) m) = g b m
      rw [hid]
  · intro k M Y Z _ _ _ _ _ _ _ dM dY dZ p hp D_Y D_Z σ f m
    simp only [D_Y, D_Z, map_sub, map_zsmul, LinearMap.comp_apply, hp]
  · intro E F _ _ dE dF P hE hF hP hsurj hker
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨e, rfl⟩ := hsurj z
      obtain ⟨e', he'1, he'2⟩ := hker (dE e) (hE e) (by rw [← hP, hz])
      refine ⟨e - e', ?_, ?_⟩
      · rw [map_sub, he'2, sub_self]
      · rw [map_sub, he'1, sub_zero]
    · rintro e he ⟨w, hw⟩
      obtain ⟨u0, rfl⟩ := hsurj w
      obtain ⟨e', he'1, he'2⟩ := hker (e - dE u0) (by rw [map_sub, he, hE, sub_self])
        (by rw [map_sub, hw, hP, sub_self])
      exact ⟨u0 + e', by rw [map_add, he'2]; abel⟩
