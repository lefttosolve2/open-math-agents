import OMAStatements.S_mo_270587
import Mathlib

/-!
All four parts are elementary diagram chases with additive group homomorphisms.
Part 3c composes the dimension-shifting isomorphisms by induction on m; part 3d
composes the connecting map with it. In part 4 the relation pairs the classes of
cocycles zA and zB with ιB zB = e1 (ιA zA).
-/

theorem OMA.solution : type_of% @OMA.S_mo_270587.main := by
  refine ⟨⟨fun n hn x => ⟨x / n, mul_div_cancel₀ x (Int.cast_ne_zero.mpr hn)⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro tMul onePoly
    refine ⟨fun q₁ q₂ h => funext fun k => congrFun h (k + 1), ?_⟩
    rintro ⟨q, hq⟩
    have := congrFun hq 0
    simp [tMul, onePoly] at this
  · intro TK TL TM TZ TH _ _ _ _ _ Tf Tg Tι Tf' Tπ h1 h2 h3 _ h5 h6 h7
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := h5 h
      exact ⟨Tι z, h2 z, z, rfl, rfl⟩
    · rintro y₁ y₂ z₁ z₂ rfl rfl
      constructor
      · intro hπ
        obtain ⟨x, hx⟩ := h7 (z₁ - z₂) (by rw [map_sub, hπ, sub_self])
        exact ⟨x, by rw [← map_sub, ← hx, h1]⟩
      · rintro ⟨x, hx⟩
        have hι : Tι (z₁ - z₂) = Tι (Tf' x) := by rw [map_sub, h1]; exact hx
        rw [← sub_eq_zero, ← map_sub, h3 _ _ hι, h6]
  · intro H0Z H0J H _ _ _ ι0 π0 δ0 δ hι0 hπι hπex hδπ hδex hδs hδi hδs' d
    have hinj : ∀ k a b, ι0 k a = ι0 k b → a = b := fun k a b h =>
      sub_eq_zero.mp (hι0 k _ (by rw [map_sub, h, sub_self]))
    have hc : ∀ m k, ∃ (f : H 1 (k + m) →+ H (m + 1) k),
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
      intro m
      induction m with
      | zero => intro k; exact ⟨AddMonoidHom.id _, fun x hx => hx, fun y => ⟨y, rfl⟩⟩
      | succ m ih =>
        intro k
        obtain ⟨f, hf1, hf2⟩ := ih (k + 1)
        rw [show k + (m + 1) = k + 1 + m by omega]
        refine ⟨(δ (m + 1) k (by omega)).comp f, fun x hx => hf1 x (hδi _ _ _ _ hx),
          fun y => ?_⟩
        obtain ⟨x1, rfl⟩ := hδs' (m + 1) k (by omega) y
        obtain ⟨x, rfl⟩ := hf2 x1
        exact ⟨x, rfl⟩
    refine ⟨fun k y => ?_, ⟨fun x => ?_, fun x₁ x₂ h => hinj 0 _ _ h, fun y hy => ?_⟩, hc,
      fun m => ⟨fun y => ?_, ?_⟩⟩
    · show ι0 (k + 1 + 1) (π0 (k + 1) (ι0 (k + 1) (π0 k y))) = 0
      rw [hπι, map_zero]
    · show ι0 (0 + 1) (π0 0 (ι0 0 x)) = 0
      rw [hπι, map_zero]
    · have h1 : ι0 (0 + 1) (π0 0 y) = 0 := hy
      exact hπex 0 y (hι0 _ _ h1)
    · constructor
      · intro hy
        have h1 : ι0 (m + 1 + 1) (π0 (m + 1) y) = 0 := hy
        exact hπex _ _ (hι0 _ _ h1)
      · rintro ⟨z, rfl⟩
        show ι0 (m + 1 + 1) (π0 (m + 1) (ι0 (m + 1) z)) = 0
        rw [hπι, map_zero]
    · obtain ⟨f, hf1, hf2⟩ : ∃ f : H 1 m →+ H (m + 1) 0,
          (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
        have := hc m 0
        rwa [Nat.zero_add] at this
      refine ⟨f.comp (δ0 m), fun h => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
      · obtain ⟨x, rfl⟩ := hf2 h
        obtain ⟨z, rfl⟩ := hδs m x
        exact ⟨z, rfl⟩
      · obtain ⟨y, hy⟩ := hδex m z (hf1 _ hz)
        exact ⟨y, by show ι0 (m + 1) (π0 m y) = ι0 (m + 1) z; rw [hy]⟩
      · rintro ⟨x, hx⟩
        show f (δ0 m z) = 0
        rw [← hinj _ _ _ hx, hδπ, map_zero]
  · intro A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB _ _ _ _ _ _ _ _ _ _ dA0 dA1 dB0 dB1 e0 e1 e2 ιA qA ιB qB
      he1 he2 _ hA1 hqA hqA0 _ hB1 hqB hqB0
    have hex : ∀ zA : ZA, ∃ zB : ZB, ιB zB = e1 (ιA zA) := fun zA =>
      (hB1 (e1 (ιA zA))).mp (by rw [← he2, (hA1 _).mpr ⟨zA, rfl⟩, map_zero])
    have hex' : ∀ zB : ZB, ∃ zA : ZA, e1 (ιA zA) = ιB zB := fun zB => by
      have h0 : dA1 (e1.symm (ιB zB)) = 0 := by
        apply e2.injective
        rw [he2, AddEquiv.apply_symm_apply, (hB1 _).mpr ⟨zB, rfl⟩, map_zero]
      obtain ⟨zA, hzA⟩ := (hA1 _).mp h0
      exact ⟨zA, by rw [hzA, AddEquiv.apply_symm_apply]⟩
    refine ⟨fun hA hB => ∃ zA zB, qA zA = hA ∧ qB zB = hB ∧ ιB zB = e1 (ιA zA), ?_, ?_,
      ⟨0, 0, map_zero _, map_zero _, by simp only [map_zero]⟩, ?_⟩
    · intro hA
      obtain ⟨zA, rfl⟩ := hqA hA
      obtain ⟨zB, hzB⟩ := hex zA
      refine ⟨qB zB, ⟨zA, zB, rfl, rfl, hzB⟩, ?_⟩
      rintro _ ⟨zA', zB', hzA', rfl, hzB'⟩
      obtain ⟨x, hx⟩ := (hqA0 (zA' - zA)).mp (by rw [map_sub, hzA', sub_self])
      rw [← sub_eq_zero, ← map_sub]
      apply (hqB0 _).mpr
      refine ⟨e0 x, ?_⟩
      rw [← he1, hx]
      simp only [map_sub, hzB, hzB']
    · intro hB
      obtain ⟨zB, rfl⟩ := hqB hB
      obtain ⟨zA, hzA⟩ := hex' zB
      refine ⟨qA zA, ⟨zA, zB, rfl, rfl, hzA.symm⟩, ?_⟩
      rintro _ ⟨zA', zB', rfl, hzB', hzAB'⟩
      obtain ⟨y, hy⟩ := (hqB0 (zB' - zB)).mp (by rw [map_sub, hzB', sub_self])
      rw [← sub_eq_zero, ← map_sub]
      apply (hqA0 _).mpr
      refine ⟨e0.symm y, e1.injective ?_⟩
      rw [he1, AddEquiv.apply_symm_apply, hy]
      simp only [map_sub, hzAB', hzA]
    · rintro _ _ _ _ ⟨a1, b1, rfl, rfl, h1⟩ ⟨a2, b2, rfl, rfl, h2⟩
      exact ⟨a1 + a2, b1 + b2, map_add _ _ _, map_add _ _ _, by simp only [map_add, h1, h2]⟩
