import OMAStatements.S_mo_280136
import Mathlib.Tactic.Abel

open OMA.S_mo_280136

theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k M Y _ _ _ _ _ dM dY hdM hdY
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro σ f m
      rw [map_sub, map_zsmul, hdY, hdM, map_zero, smul_zero, sub_zero, neg_smul]
      abel
    · intro f
      simp only [one_zsmul, sub_eq_zero]
    · intro f g h
      simp only [neg_smul, one_zsmul, sub_neg_eq_add]
  · constructor
    · intro X A M T _ _ _ _ dX εX dA εA dM actR actL ten
        hε hdX hanti hdM hR hεR hL
      dsimp only
      constructor
      · intro x m
        rw [hdX, hanti, hε, hdM]
        simp only [map_zero, map_neg, AddMonoidHom.zero_apply, AddMonoidHom.neg_apply,
          zero_add, add_zero, add_neg_cancel]
      · intro x a m
        rw [hR, hεR, hL]
        simp only [map_add, AddMonoidHom.add_apply]
        abel
    · intro I J A _ B _ X _ M _ Y _ dX εX dM dY actX actML actMR actY
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro Φ ⟨hA, hB, hd⟩
        refine ⟨hA, hB, ?_⟩
        intro a b x m
        exact eq_sub_iff_add_eq.mpr (hd a b x m).symm
      · rintro Ψ ⟨hA, hB, hd⟩
        refine ⟨hA, hB, ?_⟩
        intro a b x m
        exact (eq_sub_iff_add_eq.mp (hd a b x m)).symm
      · intro Φ
        funext a b
        apply AddMonoidHom.ext
        intro x
        rfl
      · intro Ψ
        funext a
        apply AddMonoidHom.ext
        intro x
        rfl
  · intro I J a₀ A _ B _ M _ Y _ idA compA dA εA dM dY actML actMR actY
      hid hunit hassoc hcomm hdid hεid hd
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro Φ ⟨hA, hB, hchain⟩
      refine ⟨fun b b' m β => hB a₀ b b' (idA a₀) m β, ?_⟩
      intro b m
      simpa only [hdid, hεid, map_zero, AddMonoidHom.zero_apply, zero_add]
        using hchain a₀ b (idA a₀) m
    · rintro g ⟨hB, hchain⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b α γ m
        change g b (actML (compA α γ) m) = g b (actML α (actML γ m))
        rw [hassoc]
      · intro a b b' α m β
        change g b' (actML α (actMR m β)) = actY (g b (actML α m)) β
        rw [hcomm, hB]
      · intro a b α m
        change dY b (g b (actML α m)) =
          g b (actML (dA a a₀ α) m) + g b (actML (εA a a₀ α) (dM a b m))
        rw [hchain, hd, map_add]
    · rintro Φ ⟨hA, hB, hchain⟩
      funext a b
      apply AddMonoidHom.ext
      intro α
      apply AddMonoidHom.ext
      intro m
      change Φ a₀ b (idA a₀) (actML α m) = Φ a b α m
      simpa only [hid] using (hA a a₀ b (idA a₀) α m).symm
    · intro g
      funext b
      apply AddMonoidHom.ext
      intro m
      change g b (actML (idA a₀) m) = g b m
      rw [hunit]
  · constructor
    · intro k M Y Z _ _ _ _ _ _ _ dM dY dZ p hp
      dsimp only
      intro σ f m
      change dZ (p (f m)) - σ • p (f (dM m)) = p (dY (f m) - σ • f (dM m))
      rw [hp, map_sub, map_zsmul]
    · intro E F _ _ dE dF P hdE hdF hP hsurj hac
      constructor
      · intro z hz
        obtain ⟨v, hv⟩ := hsurj z
        have hPv : P (dE v) = 0 := by rw [← hP, hv, hz]
        obtain ⟨w, hw, hdw⟩ := hac (dE v) (hdE v) hPv
        exact ⟨v - w, by rw [map_sub, hdw, sub_self], by rw [map_sub, hv, hw, sub_zero]⟩
      · rintro e he ⟨w, hw⟩
        obtain ⟨v, hv⟩ := hsurj w
        have hd : dE (e - dE v) = 0 := by rw [map_sub, he, hdE, sub_self]
        have hker : P (e - dE v) = 0 := by rw [map_sub, ← hP, hv, hw, sub_self]
        obtain ⟨u, _, hu⟩ := hac (e - dE v) hd hker
        exact ⟨u + v, by rw [map_add, hu, sub_add_cancel]⟩
