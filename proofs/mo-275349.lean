import OMAStatements.S_mo_275349

namespace OMA.P_mo_275349

open OMA.S_mo_275349

section Helpers

private theorem signAction_sub_one {A : Type} [AddCommGroup A] (p : ℤ) (a : A) :
    signAction (p - 1) a = -signAction p a := by
  dsimp only [signAction]
  rcases Int.emod_two_eq_zero_or_one p with hp | hp
  · have hm : (p - 1) % 2 ≠ 0 := by omega
    rw [if_neg hm, if_pos hp]
  · have hm : (p - 1) % 2 = 0 := by omega
    rw [if_pos hm, if_neg (by omega : p % 2 ≠ 0), neg_neg]

private theorem map_zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by
    rw [← hf 0 0, add_zero, add_zero]
  exact add_left_cancel h

private theorem sub_add_neg_eq {A : Type} [AddCommGroup A] (a b c : A) :
    a - (b + -c) = a - b + c := by
  rw [sub_eq_add_neg, neg_add_rev, neg_neg, sub_eq_add_neg, add_assoc]
  rw [add_comm c (-b), ← add_assoc]

end Helpers

section FiveParts

private theorem part1_ses {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
    (hdM_add : ∀ q a b, dM q (a + b) = dM q a + dM q b)
    (hdS_sub : ∀ q a b, dS q (a - b) = dS q a - dS q b)
    (hf_add : ∀ q a b, fStar q (a + b) = fStar q a + fStar q b)
    (hdM2 : ∀ q ω, dM (q + 1) (dM q ω) = 0)
    (hdS2 : ∀ q θ, dS (q + 1) (dS q θ) = 0)
    (hf_comm : ∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) :
    (∀ q x, coneDiff dM dS fStar (q + 1) (coneDiff dM dS fStar q x) = 0) ∧
    (∀ θ : A_S, coneBeta (coneAlpha (A_M := A_M) θ) = 0) ∧
    Function.Injective (coneAlpha (A_M := A_M) (A_S := A_S)) ∧
    Function.Surjective (coneBeta (A_M := A_M) (A_S := A_S)) ∧
    (∀ x : A_M × A_S, coneBeta x = 0 ↔ ∃ θ, coneAlpha θ = x) ∧
    (∀ q θ, coneDiff dM dS fStar (q + 1) (coneAlpha θ) = coneAlpha (-dS q θ)) ∧
    (∀ q x, dM q (coneBeta x) = coneBeta (coneDiff dM dS fStar q x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q ⟨ω, θ⟩
    dsimp only [coneDiff]
    have h1 : dM (q + 1) (dM q ω) = 0 := hdM2 q ω
    have h2 : fStar (q + 1) (dM q ω) - dS (q + 1 - 1) (fStar q ω - dS (q - 1) θ) = 0 := by
      rw [Int.add_sub_cancel, hdS_sub q (fStar q ω) (dS (q - 1) θ), hf_comm q ω]
      have hdS_q : dS q (dS (q - 1) θ) = 0 := by
        have := hdS2 (q - 1) θ
        rwa [Int.sub_add_cancel] at this
      rw [hdS_q, sub_zero, sub_self]
    exact Prod.ext h1 h2
  · intro _; rfl
  · intro a b h; exact congrArg Prod.snd h
  · intro ω; exact ⟨(ω, 0), rfl⟩
  · rintro ⟨ω, θ⟩
    constructor
    · intro h; dsimp only [coneBeta] at h; subst h; exact ⟨θ, rfl⟩
    · rintro ⟨θ', h⟩; rw [← h]; rfl
  · intro q θ
    dsimp only [coneDiff, coneAlpha]
    have hM0 : dM (q + 1) 0 = 0 := map_zero_of_add (dM (q + 1)) (hdM_add (q + 1))
    have hF0 : fStar (q + 1) 0 = 0 := map_zero_of_add (fStar (q + 1)) (hf_add (q + 1))
    rw [hM0, hF0, Int.add_sub_cancel, zero_sub]
  · intro _ _; rfl

private theorem part2_les {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
    (hdM0 : ∀ q, dM q 0 = 0)
    (hdS_sub : ∀ q a b, dS q (a - b) = dS q a - dS q b)
    (hdS0 : ∀ q, dS q 0 = 0)
    (_hf0 : ∀ q, fStar q 0 = 0)
    (hf_sub : ∀ q a b, fStar q (a - b) = fStar q a - fStar q b)
    (_hdM2 : ∀ q ω, dM (q + 1) (dM q ω) = 0)
    (_hdS2 : ∀ q θ, dS (q + 1) (dS q θ) = 0)
    (hf_comm : ∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) :
    (∀ q ω, dM q ω = 0 →
      ((∃ x : A_M × A_S, coneDiff dM dS fStar q x = 0 ∧ ∃ η, coneBeta x - ω = dM (q - 1) η) ↔
       (∃ θ, fStar q ω = dS (q - 1) θ))) ∧
    (∀ q θ, dS q θ = 0 →
      ((∃ x : A_M × A_S, coneDiff dM dS fStar q x = coneAlpha θ) ↔
       (∃ ω η, dM q ω = 0 ∧ θ - fStar q ω = dS (q - 1) η))) ∧
    (∀ q x, coneDiff dM dS fStar (q + 1) x = 0 →
      ((∃ θ, dS q θ = 0 ∧ ∃ y, x - coneAlpha θ = coneDiff dM dS fStar q y) ↔
       (∃ η, coneBeta x = dM q η))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q ω hω
    constructor
    · rintro ⟨⟨ω', θ'⟩, hx, η, hη⟩
      dsimp only [coneDiff] at hx
      dsimp only [coneBeta] at hη
      have hx2 : fStar q ω' - dS (q - 1) θ' = 0 := congrArg Prod.snd hx
      have hfw' : fStar q ω' = dS (q - 1) θ' := sub_eq_zero.mp hx2
      have hf_diff : fStar q (ω' - ω) = fStar q (dM (q - 1) η) := congrArg (fStar q) hη
      rw [hf_sub q ω' ω, hfw'] at hf_diff
      have hf_comm' : dS (q - 1) (fStar (q - 1) η) = fStar q (dM (q - 1) η) := by
        have := hf_comm (q - 1) η
        rwa [Int.sub_add_cancel] at this
      rw [← hf_comm'] at hf_diff
      refine ⟨θ' - fStar (q - 1) η, ?_⟩
      rw [hdS_sub (q - 1) θ' (fStar (q - 1) η), ← hf_diff, sub_sub_cancel]
    · rintro ⟨θ, hθ⟩
      refine ⟨(ω, θ), ?_, 0, ?_⟩
      · exact Prod.ext hω (by dsimp only [coneDiff]; rw [hθ, sub_self]; rfl)
      · dsimp only [coneBeta]; rw [sub_self, hdM0 (q - 1)]
  · intro q θ _hθ
    constructor
    · rintro ⟨⟨ω, η⟩, hx⟩
      dsimp only [coneDiff, coneAlpha] at hx
      have h1 : dM q ω = 0 := congrArg Prod.fst hx
      have h2 : fStar q ω - dS (q - 1) η = θ := congrArg Prod.snd hx
      refine ⟨ω, -η, h1, ?_⟩
      have hdS_neg : dS (q - 1) (-η) = -dS (q - 1) η := by
        rw [← zero_sub η, hdS_sub (q - 1) 0 η, hdS0 (q - 1), zero_sub]
      rw [hdS_neg, ← h2]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      rw [add_comm (fStar q ω) (-dS (q - 1) η), add_assoc, add_neg_cancel, add_zero]
    · rintro ⟨ω, η, h1, h2⟩
      refine ⟨(ω, -η), ?_⟩
      have hdS_neg : dS (q - 1) (-η) = -dS (q - 1) η := by
        rw [← zero_sub η, hdS_sub (q - 1) 0 η, hdS0 (q - 1), zero_sub]
      refine Prod.ext h1 ?_
      dsimp only [coneDiff, coneAlpha]
      rw [hdS_neg, sub_neg_eq_add]
      have h2' : θ = dS (q - 1) η + fStar q ω := eq_add_of_sub_eq h2
      rw [h2', add_comm]
  · intro q ⟨ω, θ'⟩ hx
    dsimp only [coneDiff] at hx
    have hx2 : fStar (q + 1) ω - dS (q + 1 - 1) θ' = 0 := congrArg Prod.snd hx
    rw [Int.add_sub_cancel] at hx2
    have hfω : fStar (q + 1) ω = dS q θ' := sub_eq_zero.mp hx2
    constructor
    · rintro ⟨θ, _hθ, ⟨η, ζ⟩, hy⟩
      dsimp only [coneAlpha, coneDiff] at hy
      have hy1 : ω - 0 = dM q η := congrArg Prod.fst hy
      rw [sub_zero] at hy1
      exact ⟨η, hy1⟩
    · rintro ⟨η, hη⟩
      dsimp only [coneBeta] at hη
      refine ⟨θ' - fStar q η, ?_, (η, 0), ?_⟩
      · rw [hdS_sub q θ' (fStar q η), ← hfω, hf_comm q η, hη, sub_self]
      · dsimp only [coneAlpha, coneDiff]
        refine Prod.ext ?_ ?_
        · change ω - 0 = dM q η; rw [sub_zero]; exact hη
        · change θ' - (θ' - fStar q η) = fStar q η - dS (q - 1) 0; rw [hdS0 (q - 1), sub_zero, sub_sub_cancel]

private theorem part3_algebra {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
    (mulM : A_M → A_M → A_M) (mulS : A_S → A_S → A_S)
    (hmulM_assoc : ∀ a b c, mulM (mulM a b) c = mulM a (mulM b c))
    (hmulS_assoc : ∀ a b c, mulS (mulS a b) c = mulS a (mulS b c))
    (hmulS_sub_left : ∀ a b c, mulS (a - b) c = mulS a c - mulS b c)
    (_hmulS_neg_right : ∀ a b, mulS a (-b) = -mulS a b)
    (hf_mul : ∀ p q ω₁ ω₂, fStar (p + q) (mulM ω₁ ω₂) = mulS (fStar p ω₁) (fStar q ω₂))
    (hf_comm : ∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω))
    (hdM_leibniz : ∀ p q ω₁ ω₂,
      dM (p + q) (mulM ω₁ ω₂) = mulM (dM p ω₁) ω₂ + signAction p (mulM ω₁ (dM q ω₂)))
    (hdS_leibniz : ∀ p q θ₁ θ₂,
      dS (p + q) (mulS θ₁ θ₂) = mulS (dS p θ₁) θ₂ + signAction p (mulS θ₁ (dS q θ₂))) :
    (∀ p q x₁ x₂,
      coneDiff dM dS fStar (p + q) (coneProd mulM mulS fStar q x₁ x₂) =
        coneProd mulM mulS fStar q (coneDiff dM dS fStar p x₁) x₂ +
          (signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).1,
           signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).2)) ∧
    (∀ q r x₁ x₂ x₃,
      coneProd mulM mulS fStar r (coneProd mulM mulS fStar q x₁ x₂) x₃ =
        coneProd mulM mulS fStar (q + r) x₁ (coneProd mulM mulS fStar r x₂ x₃)) ∧
    (∀ q x₁ x₂,
      coneBeta (coneProd mulM mulS fStar q x₁ x₂) = mulM (coneBeta x₁) (coneBeta x₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q ⟨ω₁, θ₁⟩ ⟨ω₂, θ₂⟩
    refine Prod.ext ?_ ?_
    · exact hdM_leibniz p q ω₁ ω₂
    · dsimp only [coneDiff, coneProd]
      have hdeg : p + q - 1 = (p - 1) + q := by omega
      rw [hf_mul p q ω₁ ω₂, hdeg, hdS_leibniz (p - 1) q θ₁ (fStar q ω₂)]
      rw [hf_comm q ω₂, signAction_sub_one p (mulS θ₁ (fStar (q + 1) (dM q ω₂)))]
      rw [sub_add_neg_eq, hmulS_sub_left]
      rfl
  · intro q r ⟨ω₁, θ₁⟩ ⟨ω₂, θ₂⟩ ⟨ω₃, θ₃⟩
    dsimp only [coneProd]
    refine Prod.ext (hmulM_assoc ω₁ ω₂ ω₃) ?_
    rw [hmulS_assoc, ← hf_mul q r ω₂ ω₃]
  · intro _ _ _; rfl

private theorem part4_homotopy {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar gStar K : ℤ → A_M → A_S)
    (hdS_sub : ∀ q a b, dS q (a - b) = dS q a - dS q b)
    (hK : ∀ q ω, fStar q ω - gStar q ω = dS (q - 1) (K q ω) + K (q + 1) (dM q ω)) :
    (∀ q x, coneHomotopyMap K (q + 1) (coneDiff dM dS fStar q x) =
      coneDiff dM dS gStar q (coneHomotopyMap K q x)) ∧
    (∀ q x, coneHomotopyMap (fun i ω => -K i ω) q (coneHomotopyMap K q x) = x) ∧
    (∀ q x, coneHomotopyMap K q (coneHomotopyMap (fun i ω => -K i ω) q x) = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q ⟨ω, θ⟩
    dsimp only [coneHomotopyMap, coneDiff]
    refine Prod.ext rfl ?_
    rw [hdS_sub (q - 1) θ (K q ω)]
    have hKq := hK q ω
    have hfg : fStar q ω - K (q + 1) (dM q ω) = gStar q ω + dS (q - 1) (K q ω) := by
      have hsum : fStar q ω = dS (q - 1) (K q ω) + K (q + 1) (dM q ω) + gStar q ω :=
        eq_add_of_sub_eq hKq
      rw [hsum, sub_eq_add_neg]
      rw [add_assoc (dS (q - 1) (K q ω)) (K (q + 1) (dM q ω)) (gStar q ω),
        add_comm (K (q + 1) (dM q ω)) (gStar q ω), ← add_assoc]
      rw [add_assoc (dS (q - 1) (K q ω) + gStar q ω) (K (q + 1) (dM q ω)) (-K (q + 1) (dM q ω)),
        add_neg_cancel, add_zero, add_comm]
    have hre2 : fStar q ω - dS (q - 1) θ - K (q + 1) (dM q ω) =
        fStar q ω - K (q + 1) (dM q ω) - dS (q - 1) θ := sub_right_comm _ _ _
    rw [hre2, hfg]
    rw [sub_sub_eq_add_sub, add_comm (gStar q ω) (dS (q - 1) (K q ω)), add_sub_assoc]
  · intro q ⟨ω, θ⟩
    dsimp only [coneHomotopyMap]
    refine Prod.ext rfl (by rw [sub_neg_eq_add, sub_add_cancel])
  · intro q ⟨ω, θ⟩
    dsimp only [coneHomotopyMap]
    refine Prod.ext rfl (by rw [sub_neg_eq_add, add_sub_cancel_right])

private theorem part5_sheaf_qis {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
    (hdM_sub : ∀ q a b, dM q (a - b) = dM q a - dM q b)
    (hdM2 : ∀ q ω, dM (q + 1) (dM q ω) = 0)
    (hdS0 : ∀ q, dS q 0 = 0)
    (hf_sub : ∀ q a b, fStar q (a - b) = fStar q a - fStar q b)
    (hf_comm : ∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω))
    (hf_surj : ∀ q, Function.Surjective (fStar q)) :
    (∀ q x, coneDiff dM dS fStar q x = 0 →
      ∃ ω η, dM q ω = 0 ∧ fStar q ω = 0 ∧
        x - coneEmbed ω = coneDiff dM dS fStar (q - 1) (coneEmbed η)) ∧
    (∀ q ω y, fStar q ω = 0 →
      coneEmbed ω = coneDiff dM dS fStar (q - 1) y →
      ∃ η, fStar (q - 1) η = 0 ∧ ω = dM (q - 1) η) := by
  refine ⟨?_, ?_⟩
  · intro q ⟨ω₀, θ₀⟩ hx
    dsimp only [coneDiff] at hx
    have h1 : dM q ω₀ = 0 := congrArg Prod.fst hx
    have h2 : fStar q ω₀ - dS (q - 1) θ₀ = 0 := congrArg Prod.snd hx
    have hfω₀ : fStar q ω₀ = dS (q - 1) θ₀ := sub_eq_zero.mp h2
    rcases hf_surj (q - 1) θ₀ with ⟨η, hη⟩
    have hf_dM : fStar q (dM (q - 1) η) = dS (q - 1) θ₀ := by
      have := hf_comm (q - 1) η
      rw [Int.sub_add_cancel, hη] at this
      exact this.symm
    have hdM_q : dM q (dM (q - 1) η) = 0 := by
      have := hdM2 (q - 1) η
      rwa [Int.sub_add_cancel] at this
    refine ⟨ω₀ - dM (q - 1) η, η, ?_, ?_, ?_⟩
    · rw [hdM_sub q ω₀ (dM (q - 1) η), h1, hdM_q, sub_self]
    · rw [hf_sub q ω₀ (dM (q - 1) η), hfω₀, hf_dM, sub_self]
    · dsimp only [coneEmbed, coneDiff]
      refine Prod.ext (sub_sub_cancel ω₀ (dM (q - 1) η)) ?_
      change θ₀ - 0 = fStar (q - 1) η - dS (q - 1 - 1) 0
      rw [sub_zero, hdS0 (q - 1 - 1), sub_zero, hη]
  · intro q ω ⟨η₀, ζ₀⟩ _hω hy
    dsimp only [coneEmbed, coneDiff] at hy
    have h1 : ω = dM (q - 1) η₀ := congrArg Prod.fst hy
    have h2 : (0 : A_S) = fStar (q - 1) η₀ - dS (q - 1 - 1) ζ₀ := congrArg Prod.snd hy
    have hfη₀ : fStar (q - 1) η₀ = dS (q - 1 - 1) ζ₀ := sub_eq_zero.mp h2.symm
    rcases hf_surj (q - 1 - 1) ζ₀ with ⟨ξ, hξ⟩
    have hcomm : dS (q - 1 - 1) ζ₀ = fStar (q - 1) (dM (q - 1 - 1) ξ) := by
      have := hf_comm (q - 1 - 1) ξ
      rwa [Int.sub_add_cancel, hξ] at this
    have hdM_q1 : dM (q - 1) (dM (q - 1 - 1) ξ) = 0 := by
      have := hdM2 (q - 1 - 1) ξ
      rwa [Int.sub_add_cancel] at this
    refine ⟨η₀ - dM (q - 1 - 1) ξ, ?_, ?_⟩
    · rw [hf_sub (q - 1) η₀ (dM (q - 1 - 1) ξ), hfη₀, hcomm, sub_self]
    · rw [hdM_sub (q - 1) η₀ (dM (q - 1 - 1) ξ), hdM_q1, sub_zero, h1]

end FiveParts

end OMA.P_mo_275349

theorem OMA.solution : type_of% @OMA.S_mo_275349.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A_M A_S _ _ dM dS fStar hdM_add hdS_sub hf_add hdM2 hdS2 hf_comm
    exact OMA.P_mo_275349.part1_ses dM dS fStar hdM_add hdS_sub hf_add hdM2 hdS2 hf_comm
  · intro A_M A_S _ _ dM dS fStar hdM0 hdS_sub hdS0 hf0 hf_sub hdM2 hdS2 hf_comm
    exact OMA.P_mo_275349.part2_les dM dS fStar hdM0 hdS_sub hdS0 hf0 hf_sub hdM2 hdS2 hf_comm
  · intro A_M A_S _ _ dM dS fStar mulM mulS hM_assoc hS_assoc hS_sub hS_neg hf_mul hf_comm hdM_L hdS_L
    exact OMA.P_mo_275349.part3_algebra dM dS fStar mulM mulS hM_assoc hS_assoc hS_sub hS_neg hf_mul hf_comm hdM_L hdS_L
  · intro A_M A_S _ _ dM dS fStar gStar K hdS_sub hK
    exact OMA.P_mo_275349.part4_homotopy dM dS fStar gStar K hdS_sub hK
  · intro A_M A_S _ _ dM dS fStar hdM_sub hdM2 hdS0 hf_sub hf_comm hf_surj
    exact OMA.P_mo_275349.part5_sheaf_qis dM dS fStar hdM_sub hdM2 hdS0 hf_sub hf_comm hf_surj
