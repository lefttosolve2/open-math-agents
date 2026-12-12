-- Upstream: statements/mo-275349.lean (declaration OMA.S_mo_275349.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_275349
import Mathlib

namespace OMA.S_mo_275349



theorem sb_main :
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S),
      (∀ q a b, dM q (a + b) = dM q a + dM q b) →
      (∀ q a b, dS q (a - b) = dS q a - dS q b) →
      (∀ q a b, fStar q (a + b) = fStar q a + fStar q b) →
      (∀ q ω, dM (q + 1) (dM q ω) = 0) →
      (∀ q θ, dS (q + 1) (dS q θ) = 0) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ q x, coneDiff dM dS fStar (q + 1) (coneDiff dM dS fStar q x) = 0) ∧
      (∀ θ : A_S, coneBeta (coneAlpha (A_M := A_M) θ) = 0) ∧
      Function.Injective (coneAlpha (A_M := A_M) (A_S := A_S)) ∧
      Function.Surjective (coneBeta (A_M := A_M) (A_S := A_S)) ∧
      (∀ x : A_M × A_S, coneBeta x = 0 ↔ ∃ θ, coneAlpha θ = x) ∧
      (∀ q θ, coneDiff dM dS fStar (q + 1) (coneAlpha θ) = coneAlpha (-dS q θ)) ∧
      (∀ q x, dM q (coneBeta x) = coneBeta (coneDiff dM dS fStar q x))) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S),
      (∀ q, dM q 0 = 0) →
      (∀ q a b, dS q (a - b) = dS q a - dS q b) →
      (∀ q, dS q 0 = 0) →
      (∀ q, fStar q 0 = 0) →
      (∀ q a b, fStar q (a - b) = fStar q a - fStar q b) →
      (∀ q ω, dM (q + 1) (dM q ω) = 0) →
      (∀ q θ, dS (q + 1) (dS q θ) = 0) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ q ω, dM q ω = 0 →
        ((∃ x : A_M × A_S, coneDiff dM dS fStar q x = 0 ∧ ∃ η, coneBeta x - ω = dM (q - 1) η) ↔
         (∃ θ, fStar q ω = dS (q - 1) θ))) ∧
      (∀ q θ, dS q θ = 0 →
        ((∃ x : A_M × A_S, coneDiff dM dS fStar q x = coneAlpha θ) ↔
         (∃ ω η, dM q ω = 0 ∧ θ - fStar q ω = dS (q - 1) η))) ∧
      (∀ q x, coneDiff dM dS fStar (q + 1) x = 0 →
        ((∃ θ, dS q θ = 0 ∧ ∃ y, x - coneAlpha θ = coneDiff dM dS fStar q y) ↔
         (∃ η, coneBeta x = dM q η)))) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
      (mulM : A_M → A_M → A_M) (mulS : A_S → A_S → A_S),
      (∀ a b c, mulM (mulM a b) c = mulM a (mulM b c)) →
      (∀ a b c, mulS (mulS a b) c = mulS a (mulS b c)) →
      (∀ a b c, mulS (a - b) c = mulS a c - mulS b c) →
      (∀ a b, mulS a (-b) = -mulS a b) →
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
             signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).2)) ∧
      (∀ q r x₁ x₂ x₃,
        coneProd mulM mulS fStar r (coneProd mulM mulS fStar q x₁ x₂) x₃ =
          coneProd mulM mulS fStar (q + r) x₁ (coneProd mulM mulS fStar r x₂ x₃)) ∧
      (∀ q x₁ x₂,
        coneBeta (coneProd mulM mulS fStar q x₁ x₂) = mulM (coneBeta x₁) (coneBeta x₂))) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar gStar K : ℤ → A_M → A_S),
      (∀ q a b, dS q (a - b) = dS q a - dS q b) →
      (∀ q ω, fStar q ω - gStar q ω = dS (q - 1) (K q ω) + K (q + 1) (dM q ω)) →
      (∀ q x, coneHomotopyMap K (q + 1) (coneDiff dM dS fStar q x) =
        coneDiff dM dS gStar q (coneHomotopyMap K q x)) ∧
      (∀ q x, coneHomotopyMap (fun i ω => -K i ω) q (coneHomotopyMap K q x) = x) ∧
      (∀ q x, coneHomotopyMap K q (coneHomotopyMap (fun i ω => -K i ω) q x) = x)) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S),
      (∀ q a b, dM q (a - b) = dM q a - dM q b) →
      (∀ q ω, dM (q + 1) (dM q ω) = 0) →
      (∀ q, dS q 0 = 0) →
      (∀ q a b, fStar q (a - b) = fStar q a - fStar q b) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ q, Function.Surjective (fStar q)) →
      (∀ q x, coneDiff dM dS fStar q x = 0 →
        ∃ ω η, dM q ω = 0 ∧ fStar q ω = 0 ∧
          x - coneEmbed ω = coneDiff dM dS fStar (q - 1) (coneEmbed η)) ∧
      (∀ q ω y, fStar q ω = 0 →
        coneEmbed ω = coneDiff dM dS fStar (q - 1) y →
        ∃ η, fStar (q - 1) η = 0 ∧ ω = dM (q - 1) η)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A_M A_S _ _ dM dS fStar hM hS hF hM2 hS2 hc
    have dM0 : ∀ q, dM q 0 = 0 := fun q => by simpa using hM q 0 0
    have fS0 : ∀ q, fStar q 0 = 0 := fun q => by simpa using hF q 0 0
    refine ⟨fun q x => ?_, fun θ => rfl, fun a b h => congrArg Prod.snd h, fun ω => ⟨(ω, 0), rfl⟩,
      fun x => ⟨fun h => ⟨x.2, Prod.ext h.symm rfl⟩, fun ⟨θ, h⟩ => by subst h; rfl⟩,
      fun q θ => ?_, fun q x => rfl⟩
    · show (dM (q + 1) (dM q x.1), fStar (q + 1) (dM q x.1) - dS (q + 1 - 1) (fStar q x.1 - dS (q - 1) x.2)) = 0
      have h2 := hS2 (q - 1) x.2
      rw [sub_add_cancel] at h2
      rw [add_sub_cancel_right, hS, hc, hM2, h2, sub_zero, sub_self]
      rfl
    · show (dM (q + 1) 0, fStar (q + 1) 0 - dS (q + 1 - 1) θ) = (0, -dS q θ)
      rw [dM0, fS0, add_sub_cancel_right, zero_sub]
  · intro A_M A_S _ _ dM dS fStar dM0 hS dS0 fS0 hF hM2 hS2 hc
    have dSneg : ∀ q b, dS q (-b) = -dS q b := fun q b => by
      have := hS q 0 b
      rwa [zero_sub, dS0, zero_sub] at this
    refine ⟨fun q ω hω => ⟨?_, ?_⟩, fun q θ hθ => ⟨?_, ?_⟩, fun q ⟨a, b⟩ hx => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨a, b⟩, hx, η, hη⟩
      have h2 : fStar q a - dS (q - 1) b = 0 := congrArg Prod.snd hx
      have hω' : ω = a - dM (q - 1) η := by
        have e : a - ω = dM (q - 1) η := hη
        rw [← e]; abel
      refine ⟨b - fStar (q - 1) η, ?_⟩
      have hc' := hc (q - 1) η
      rw [sub_add_cancel] at hc'
      rw [hω', hF, hS, hc', sub_eq_zero.1 h2]
    · rintro ⟨θ, hθ⟩
      refine ⟨(ω, θ), ?_, 0, ?_⟩
      · show (dM q ω, fStar q ω - dS (q - 1) θ) = 0
        rw [hω, hθ, sub_self]
        rfl
      · show ω - ω = dM (q - 1) 0
        rw [sub_self, dM0]
    · rintro ⟨⟨a, b⟩, hx⟩
      have h1 : dM q a = 0 := congrArg Prod.fst hx
      have h2 : fStar q a - dS (q - 1) b = θ := congrArg Prod.snd hx
      refine ⟨a, -b, h1, ?_⟩
      rw [dSneg, ← h2]
      abel
    · rintro ⟨ω, η, h1, h2⟩
      refine ⟨(ω, -η), ?_⟩
      show (dM q ω, fStar q ω - dS (q - 1) (-η)) = (0, θ)
      rw [h1, dSneg, ← h2, Prod.mk.injEq]
      exact ⟨rfl, by abel⟩
    · have h2 : fStar (q + 1) a - dS (q + 1 - 1) b = 0 := congrArg Prod.snd hx
      rw [add_sub_cancel_right] at h2
      rintro ⟨θ, _, ⟨y1, y2⟩, hy⟩
      refine ⟨y1, ?_⟩
      have e := congrArg Prod.fst hy
      simpa [coneAlpha, coneDiff, coneBeta] using e
    · have h2 : fStar (q + 1) a - dS (q + 1 - 1) b = 0 := congrArg Prod.snd hx
      rw [add_sub_cancel_right] at h2
      rintro ⟨η, hη⟩
      have hη' : a = dM q η := hη
      refine ⟨b - fStar q η, ?_, (η, 0), ?_⟩
      · rw [hS, hc, ← sub_eq_zero.1 h2, ← hη', sub_self]
      · show (a, b) - (0, b - fStar q η) = (dM q η, fStar q η - dS (q - 1) 0)
        rw [dS0, sub_zero, ← hη', Prod.mk_sub_mk, sub_zero, sub_sub_cancel]
  · intro A_M A_S _ _ dM dS fStar mulM mulS hMa hSa hSsub hSneg hFm hc hLM hLS
    have sgn : ∀ (p : ℤ) (z : A_S), signAction (p - 1) z = -signAction p z := by
      intro p z
      unfold signAction
      rcases Int.emod_two_eq_zero_or_one p with h | h
      · have h' : (p - 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (p - 1) % 2 = 0 := by omega
        simp [h, h']
    refine ⟨fun p q x₁ x₂ => ?_, fun q r x₁ x₂ x₃ => ?_, fun q x₁ x₂ => rfl⟩
    · obtain ⟨a1, b1⟩ := x₁
      obtain ⟨a2, b2⟩ := x₂
      simp only [coneDiff, coneProd, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨hLM p q a1 a2, ?_⟩
      have hL := hLS (p - 1) q b1 (fStar q a2)
      rw [show p - 1 + q = p + q - 1 by ring, hc, sgn] at hL
      rw [hL, hFm, hSsub]
      abel
    · obtain ⟨a1, b1⟩ := x₁
      obtain ⟨a2, b2⟩ := x₂
      obtain ⟨a3, b3⟩ := x₃
      simp only [coneProd, Prod.mk.injEq]
      exact ⟨hMa _ _ _, by rw [hFm, hSa]⟩
  · intro A_M A_S _ _ dM dS fStar gStar K hS hK
    refine ⟨fun q x => ?_, fun q x => ?_, fun q x => ?_⟩
    · obtain ⟨a, b⟩ := x
      show (dM q a, fStar q a - dS (q - 1) b - K (q + 1) (dM q a)) =
        (dM q a, gStar q a - dS (q - 1) (b - K q a))
      have e : fStar q a = gStar q a + (dS (q - 1) (K q a) + K (q + 1) (dM q a)) := by
        rw [← hK]; abel
      rw [hS, e, Prod.mk.injEq]
      exact ⟨rfl, by abel⟩
    · obtain ⟨a, b⟩ := x
      show (a, b - K q a - -K q a) = (a, b)
      rw [sub_neg_eq_add, sub_add_cancel]
    · obtain ⟨a, b⟩ := x
      show (a, b - -K q a - K q a) = (a, b)
      rw [sub_neg_eq_add, add_sub_cancel_right]
  · intro A_M A_S _ _ dM dS fStar hM hM2 dS0 hF hc hsurj
    refine ⟨fun q x hx => ?_, fun q ω y hω hy => ?_⟩
    · obtain ⟨a, b⟩ := x
      have h1 : dM q a = 0 := congrArg Prod.fst hx
      have h2 : fStar q a - dS (q - 1) b = 0 := congrArg Prod.snd hx
      obtain ⟨η, hη⟩ := hsurj (q - 1) b
      have hc' := hc (q - 1) η
      rw [sub_add_cancel] at hc'
      have hM2' := hM2 (q - 1) η
      rw [sub_add_cancel] at hM2'
      refine ⟨a - dM (q - 1) η, η, ?_, ?_, ?_⟩
      · rw [hM, h1, hM2', sub_zero]
      · rw [hF, ← hc', hη, sub_eq_zero.1 h2, sub_self]
      · show (a, b) - (a - dM (q - 1) η, 0) = (dM (q - 1) η, fStar (q - 1) η - dS (q - 1 - 1) 0)
        rw [dS0, sub_zero, hη, Prod.mk_sub_mk, sub_sub_cancel, sub_zero]
    · obtain ⟨y1, y2⟩ := y
      have e1 : ω = dM (q - 1) y1 := congrArg Prod.fst hy
      have e2 : (0 : A_S) = fStar (q - 1) y1 - dS (q - 1 - 1) y2 := congrArg Prod.snd hy
      obtain ⟨z, hz⟩ := hsurj (q - 1 - 1) y2
      have hc' := hc (q - 1 - 1) z
      rw [sub_add_cancel] at hc'
      have hM2' := hM2 (q - 1 - 1) z
      rw [sub_add_cancel] at hM2'
      refine ⟨y1 - dM (q - 1 - 1) z, ?_, ?_⟩
      · rw [hF, ← hc', hz, ← sub_eq_zero.1 e2.symm, sub_self]
      · rw [hM, hM2', sub_zero, e1]

end OMA.S_mo_275349

theorem OMA.solution : type_of% @OMA.S_mo_275349.main := OMA.S_mo_275349.sb_main
