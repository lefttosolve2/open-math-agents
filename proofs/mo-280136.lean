import OMAStatements.S_mo_280136
import Mathlib

/-!
Every conjunct is a direct algebraic verification: the twisted differentials square to zero
by the hypotheses dd = 0 and d ε = - ε d, the balanced / adjoint conditions are rearrangements
of one another, the Yoneda correspondence uses the unit and associativity of the action, and the
last statement is the usual diagram chase for a surjective chain map with acyclic kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k M Y _ _ _ _ _ dM dY hM hY D
    refine ⟨?_, ?_, ?_⟩
    · intro σ f m
      simp only [D]
      rw [map_sub, map_zsmul, hY, hM, map_zero, smul_zero, sub_zero, neg_smul, sub_neg_eq_add,
        zero_sub, neg_add_cancel]
    · intro f
      simp only [D, one_smul, sub_eq_zero]
    · intro f g h
      simp only [D, neg_smul, one_smul, sub_neg_eq_add]
  · intro X A M T _ _ _ _ dX εX dA εA dM actR actL ten _ hdd hdε hMM hdR hεR hdL dTen
    refine ⟨?_, ?_⟩
    · intro x m
      simp [dTen, hdd, hMM, hdε]
    · intro x a m
      simp only [dTen]
      rw [hdR, hεR, hdL]
      simp only [map_add, AddMonoidHom.add_apply]
      abel
  · intro I J A _ B _ X _ M _ Y _ dX εX dM dY actX actML actMR actY IsBalanced IsAdjMap
      curry uncurry
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Φ hΦ
      obtain ⟨h1, h2, h3⟩ := hΦ
      exact ⟨fun a a' b x α m => h1 a a' b x α m, fun a b b' x m β => h2 a b b' x m β,
        fun a b x m => eq_sub_of_add_eq (h3 a b x m).symm⟩
    · intro Ψ hΨ
      obtain ⟨h1, h2, h3⟩ := hΨ
      refine ⟨fun a a' b x α m => h1 a a' b x α m, fun a b b' x m β => h2 a b b' x m β,
        fun a b x m => ?_⟩
      show dY b (Ψ a x b m) = Ψ a (dX a x) b m + Ψ a (εX a x) b (dM a b m)
      rw [h3 a b x m, sub_add_cancel]
    · intro Φ
      funext a b
      ext x m
      rfl
    · intro Ψ
      funext a
      ext x b m
      rfl
  · intro I J a₀ A _ B _ M _ Y _ idA compA dA εA dM dY actML actMR actY hcomp hid hassoc
      hcommR hdid hεid hdML IsYB IsBMor toBMor fromBMor
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Φ hΦ
      obtain ⟨_, h2, h3⟩ := hΦ
      refine ⟨fun b b' m β => h2 a₀ b b' (idA a₀) m β, fun b m => ?_⟩
      show dY b (Φ a₀ b (idA a₀) m) = Φ a₀ b (idA a₀) (dM a₀ b m)
      rw [h3 a₀ b (idA a₀) m, hdid, hεid, map_zero, AddMonoidHom.zero_apply, zero_add]
    · intro g hg
      obtain ⟨g1, g2⟩ := hg
      refine ⟨fun a a' b α γ m => ?_, fun a b b' α m β => ?_, fun a b α m => ?_⟩
      · show g b (actML (compA α γ) m) = g b (actML α (actML γ m))
        rw [hassoc]
      · show g b' (actML α (actMR m β)) = actY (g b (actML α m)) β
        rw [hcommR, g1]
      · show dY b (g b (actML α m)) =
          g b (actML (dA a a₀ α) m) + g b (actML (εA a a₀ α) (dM a b m))
        rw [g2, hdML, map_add]
    · intro Φ hΦ
      obtain ⟨h1, _, _⟩ := hΦ
      funext a b
      ext α m
      show Φ a₀ b (idA a₀) (actML α m) = Φ a b α m
      rw [← h1 a a₀ b (idA a₀) α m, hcomp]
    · intro g
      funext b
      ext m
      show g b (actML (idA a₀) m) = g b m
      rw [hid]
  · intro k M Y Z _ _ _ _ _ _ _ dM dY dZ p hp D_Y D_Z σ f m
    show dZ (p (f m)) - σ • p (f (dM m)) = p (dY (f m) - σ • f (dM m))
    rw [map_sub, map_zsmul, hp]
  · intro E F _ _ dE dF P hE _ hP hsurj hacyc
    refine ⟨fun z hz => ?_, fun e he hw => ?_⟩
    · obtain ⟨e0, rfl⟩ := hsurj z
      have h1 : P (dE e0) = 0 := by rw [← hP, hz]
      obtain ⟨e', he'P, he'd⟩ := hacyc (dE e0) (hE e0) h1
      exact ⟨e0 - e', by rw [map_sub, he'd, sub_self], by rw [map_sub, he'P, sub_zero]⟩
    · obtain ⟨w, hw⟩ := hw
      obtain ⟨w', rfl⟩ := hsurj w
      have h1 : P (e - dE w') = 0 := by rw [map_sub, ← hP, hw, sub_self]
      have h2 : dE (e - dE w') = 0 := by rw [map_sub, he, hE, sub_self]
      obtain ⟨e', -, he'd⟩ := hacyc _ h2 h1
      exact ⟨e' + w', by rw [map_add, he'd, sub_add_cancel]⟩
