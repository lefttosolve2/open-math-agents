import OMAStatements.S_mo_275349
import Mathlib.Tactic.Abel

/-
Crux: the Leibniz rule for the cone product.
∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
    (mulM : A_M → A_M → A_M) (mulS : A_S → A_S → A_S),
    (∀ a b c, mulS (a - b) c = mulS a c - mulS b c) →
    (∀ p q ω₁ ω₂, fStar (p + q) (mulM ω₁ ω₂) = mulS (fStar p ω₁) (fStar q ω₂)) →
    (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
    (∀ p q ω₁ ω₂,
      dM (p + q) (mulM ω₁ ω₂) =
        mulM (dM p ω₁) ω₂ + signAction p (mulM ω₁ (dM q ω₂))) →
    (∀ p q θ₁ θ₂,
      dS (p + q) (mulS θ₁ θ₂) =
        mulS (dS p θ₁) θ₂ + signAction p (mulS θ₁ (dS q θ₂))) →
    (∀ p q x₁ x₂,
      coneDiff dM dS fStar (p + q) (coneProd mulM mulS fStar q x₁ x₂) =
        coneProd mulM mulS fStar q (coneDiff dM dS fStar p x₁) x₂ +
          (signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).1,
           signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).2))
-/

open OMA.S_mo_275349

theorem OMA.solution : type_of% @OMA.S_mo_275349.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A_M A_S _ _ dM dS fStar hMadd hSsub hFadd hMsq hSsq hchain
    have hMzero (q : ℤ) : dM q 0 = 0 := by
      have h := congrArg (fun a => a - dM q 0) (hMadd q 0 0)
      simpa only [zero_add, sub_self, add_sub_cancel_right] using h.symm
    have hFzero (q : ℤ) : fStar q 0 = 0 := by
      have h := congrArg (fun a => a - fStar q 0) (hFadd q 0 0)
      simpa only [zero_add, sub_self, add_sub_cancel_right] using h.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q x
      have hs := hSsq (q - 1) x.2
      rw [show q - 1 + 1 = q by omega] at hs
      apply Prod.ext
      · exact hMsq q x.1
      · change fStar (q + 1) (dM q x.1) -
          dS (q + 1 - 1) (fStar q x.1 - dS (q - 1) x.2) = 0
        rw [show q + 1 - 1 = q by omega, hSsub, hchain, hs, sub_zero, sub_self]
    · intro θ
      rfl
    · intro θ₁ θ₂ h
      exact congrArg Prod.snd h
    · intro ω
      exact ⟨(ω, 0), rfl⟩
    · rintro ⟨ω, θ⟩
      constructor
      · intro h
        exact ⟨θ, Prod.ext h.symm rfl⟩
      · rintro ⟨ψ, h⟩
        exact (congrArg Prod.fst h).symm
    · intro q θ
      apply Prod.ext
      · exact hMzero (q + 1)
      · change fStar (q + 1) 0 - dS (q + 1 - 1) θ = -dS q θ
        rw [hFzero, show q + 1 - 1 = q by omega, zero_sub]
    · intros
      rfl
  · intro A_M A_S _ _ dM dS fStar hMzero hSsub hSzero _ hFsub _ _ hchain
    refine ⟨?_, ?_, ?_⟩
    · intro q ω hω
      constructor
      · rintro ⟨⟨a, b⟩, hcycle, η, hη⟩
        change a - ω = dM (q - 1) η at hη
        have hb : fStar q a - dS (q - 1) b = 0 := congrArg Prod.snd hcycle
        have hab := sub_eq_zero.mp hb
        have hFη := congrArg (fStar q) hη
        rw [hFsub] at hFη
        have hc := hchain (q - 1) η
        rw [show q - 1 + 1 = q by omega] at hc
        refine ⟨b - fStar (q - 1) η, ?_⟩
        rw [hSsub, hc, ← hab, ← hFη]
        abel
      · rintro ⟨θ, hθ⟩
        refine ⟨(ω, θ), Prod.ext hω (sub_eq_zero.mpr hθ), 0, ?_⟩
        change ω - ω = dM (q - 1) 0
        rw [sub_self, hMzero]
    · intro q θ _
      constructor
      · rintro ⟨⟨ω, η⟩, h⟩
        have hM : dM q ω = 0 := congrArg Prod.fst h
        have hS : fStar q ω - dS (q - 1) η = θ := congrArg Prod.snd h
        refine ⟨ω, 0 - η, hM, ?_⟩
        rw [hSsub, hSzero, ← hS]
        abel
      · rintro ⟨ω, η, hM, hS⟩
        refine ⟨(ω, 0 - η), Prod.ext hM ?_⟩
        change fStar q ω - dS (q - 1) (0 - η) = θ
        rw [hSsub, hSzero, ← hS]
        abel
    · intro q x hx
      constructor
      · rintro ⟨θ, _, y, hy⟩
        have h : x.1 - 0 = dM q y.1 := congrArg Prod.fst hy
        exact ⟨y.1, (sub_zero x.1).symm.trans h⟩
      · rintro ⟨η, hη⟩
        change x.1 = dM q η at hη
        have hxS : fStar (q + 1) x.1 - dS (q + 1 - 1) x.2 = 0 :=
          congrArg Prod.snd hx
        rw [show q + 1 - 1 = q by omega, hη, ← hchain] at hxS
        refine ⟨x.2 - fStar q η, ?_, (η, 0), Prod.ext ?_ ?_⟩
        · rw [hSsub]
          exact sub_eq_zero.mpr (sub_eq_zero.mp hxS).symm
        · change x.1 - 0 = dM q η
          rw [sub_zero, hη]
        · change x.2 - (x.2 - fStar q η) = fStar q η - dS (q - 1) 0
          rw [hSzero]
          abel
  · intro A_M A_S _ _ dM dS fStar mulM mulS hMassoc hSassoc hSleft _ hFmul hchain
      hMleibniz hSleibniz
    refine ⟨?_, ?_, ?_⟩
    · intro p q x₁ x₂
      apply Prod.ext
      · exact hMleibniz p q x₁.1 x₂.1
      · change fStar (p + q) (mulM x₁.1 x₂.1) -
          dS (p + q - 1) (mulS x₁.2 (fStar q x₂.1)) =
          mulS (fStar p x₁.1 - dS (p - 1) x₁.2) (fStar q x₂.1) +
            signAction p (mulS x₁.2 (fStar (q + 1) (dM q x₂.1)))
        rw [hFmul, show p + q - 1 = (p - 1) + q by omega, hSleibniz, hSleft, ← hchain]
        by_cases hp : p % 2 = 0
        · have hp' : (p - 1) % 2 ≠ 0 := by omega
          simp only [signAction, hp, hp', if_true, if_false]
          abel
        · have hp' : (p - 1) % 2 = 0 := by omega
          simp only [signAction, hp, hp', if_true, if_false]
          abel
    · intro q r x₁ x₂ x₃
      apply Prod.ext
      · exact hMassoc x₁.1 x₂.1 x₃.1
      · change mulS (mulS x₁.2 (fStar q x₂.1)) (fStar r x₃.1) =
          mulS x₁.2 (fStar (q + r) (mulM x₂.1 x₃.1))
        rw [hFmul, hSassoc]
    · intros
      rfl
  · intro A_M A_S _ _ dM dS fStar gStar K hSsub hK
    refine ⟨?_, ?_, ?_⟩
    · intro q x
      apply Prod.ext
      · rfl
      · change fStar q x.1 - dS (q - 1) x.2 - K (q + 1) (dM q x.1) =
          gStar q x.1 - dS (q - 1) (x.2 - K q x.1)
        rw [hSsub]
        calc
          _ = gStar q x.1 + (fStar q x.1 - gStar q x.1) -
                dS (q - 1) x.2 - K (q + 1) (dM q x.1) := by abel
          _ = _ := by rw [hK]; abel
    · intro q x
      apply Prod.ext
      · rfl
      · change x.2 - K q x.1 - -K q x.1 = x.2
        abel
    · intro q x
      apply Prod.ext
      · rfl
      · change x.2 - -K q x.1 - K q x.1 = x.2
        abel
  · intro A_M A_S _ _ dM dS fStar hMsub hMsq hSzero hFsub hchain hsurj
    constructor
    · intro q x hx
      obtain ⟨η, hη⟩ := hsurj (q - 1) x.2
      have hM : dM q x.1 = 0 := congrArg Prod.fst hx
      have hS : fStar q x.1 - dS (q - 1) x.2 = 0 := congrArg Prod.snd hx
      have hindex : q - 1 + 1 = q := by omega
      have hdM := hMsq (q - 1) η
      have hF := hchain (q - 1) η
      rw [hindex] at hdM hF
      refine ⟨x.1 - dM (q - 1) η, η, ?_, ?_, Prod.ext ?_ ?_⟩
      · rw [hMsub, hM, hdM, sub_zero]
      · rw [hFsub, ← hF, hη]
        exact hS
      · change x.1 - (x.1 - dM (q - 1) η) = dM (q - 1) η
        abel
      · change x.2 - 0 = fStar (q - 1) η - dS (q - 1 - 1) 0
        rw [hη, hSzero]
    · intro q ω y _ hy
      have hM : ω = dM (q - 1) y.1 := congrArg Prod.fst hy
      have hS : 0 = fStar (q - 1) y.1 - dS (q - 1 - 1) y.2 := congrArg Prod.snd hy
      obtain ⟨ζ, hζ⟩ := hsurj (q - 1 - 1) y.2
      have hindex : q - 1 - 1 + 1 = q - 1 := by omega
      have hdM := hMsq (q - 1 - 1) ζ
      have hF := hchain (q - 1 - 1) ζ
      rw [hindex] at hdM hF
      refine ⟨y.1 - dM (q - 1 - 1) ζ, ?_, ?_⟩
      · rw [hFsub, ← hF, hζ]
        exact hS.symm
      · rw [hMsub, hdM, sub_zero]
        exact hM
