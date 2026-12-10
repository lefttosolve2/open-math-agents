import OMAStatements.S_mo_457011

/-!
# Proof of MathOverflow 457011: Spectral sequence construction of Euler class of group extension

We prove every component of `OMA.S_mo_457011.main`:
1. Basic properties of a group extension `1 → A → Γ → G → 1`, existence of an Euler 2-cocycle
   for a normalized section, and cohomological independence of the choice of section.
2. Existence and cohomological uniqueness of the Hochschild-Serre transgression `d_2(φ)` for
   every `G`-equivariant endomorphism `φ ∈ Hom_G(A, A)`.
3. The exact identity `d_2(φ) = -φ_*(e)` in `H^2(G; A)`, specializing to `e' = d_2(id_A) = -e`.
4. Vanishing of the inflation `π^* c` in `H^2(Γ; A)` and the splitting equivalence
   `Splits E ↔ e = 0 ↔ e' = 0`.
5. The concrete central extension `0 → ZMod 3 → ZMod 9 → ZMod 3 → 0` witnessing that the minus
   sign is genuinely non-trivial (`e' = -e ≠ e`).
-/

namespace OMA.P_mo_457011

open OMA.S_mo_457011

/-! ### Section 1: Cohomology Equivalence Relation & Basic Algebra -/

private lemma cohomologous_refl {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (c : TwoCocycle G A) : Cohomologous c c :=
  ⟨fun _ => 0, fun _ _ => by simp [coboundary1]⟩

private lemma cohomologous_symm {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    {c₁ c₂ : TwoCocycle G A} (h : Cohomologous c₁ c₂) : Cohomologous c₂ c₁ := by
  rcases h with ⟨b, hb⟩
  refine ⟨fun g => -b g, fun g₁ g₂ => ?_⟩
  have h12 := hb g₁ g₂
  have hneg : -(c₁.toFun g₁ g₂ - c₂.toFun g₁ g₂) = -(coboundary1 b g₁ g₂) :=
    congrArg Neg.neg h12
  simpa [coboundary1, smul_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hneg

private lemma cohomologous_trans {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    {c₁ c₂ c₃ : TwoCocycle G A} (h₁ : Cohomologous c₁ c₂) (h₂ : Cohomologous c₂ c₃) :
    Cohomologous c₁ c₃ := by
  rcases h₁ with ⟨b₁, hb₁⟩
  rcases h₂ with ⟨b₂, hb₂⟩
  refine ⟨fun g => b₁ g + b₂ g, fun g₁ g₂ => ?_⟩
  have hsum : (c₁.toFun g₁ g₂ - c₂.toFun g₁ g₂) + (c₂.toFun g₁ g₂ - c₃.toFun g₁ g₂) =
      coboundary1 b₁ g₁ g₂ + coboundary1 b₂ g₁ g₂ := by
    rw [hb₁ g₁ g₂, hb₂ g₁ g₂]
  have hlhs : (c₁.toFun g₁ g₂ - c₂.toFun g₁ g₂) + (c₂.toFun g₁ g₂ - c₃.toFun g₁ g₂) =
      c₁.toFun g₁ g₂ - c₃.toFun g₁ g₂ :=
    sub_add_sub_cancel _ _ _
  have hrhs : coboundary1 b₁ g₁ g₂ + coboundary1 b₂ g₁ g₂ =
      coboundary1 (fun g => b₁ g + b₂ g) g₁ g₂ := by
    simp only [coboundary1, smul_add, sub_eq_add_neg, neg_add]
    ac_rfl
  rw [← hlhs, ← hrhs, hsum]

private lemma cohomologous_neg {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    {c₁ c₂ : TwoCocycle G A} (h : Cohomologous c₁ c₂) :
    Cohomologous (negTwoCocycle c₁) (negTwoCocycle c₂) := by
  rcases h with ⟨b, hb⟩
  refine ⟨fun g => -b g, fun g₁ g₂ => ?_⟩
  have h12 := congrArg Neg.neg (hb g₁ g₂)
  simpa [negTwoCocycle, coboundary1, smul_neg, sub_eq_add_neg,
    add_assoc, add_comm, add_left_comm] using h12

private lemma cohomologous_pushforward {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (φ : GEquivEnd G A)
    {c₁ c₂ : TwoCocycle G A} (h : Cohomologous c₁ c₂) :
    Cohomologous (pushforwardTwoCocycle φ c₁) (pushforwardTwoCocycle φ c₂) := by
  rcases h with ⟨b, hb⟩
  refine ⟨fun g => φ.toAddMonoidHom (b g), fun g₁ g₂ => ?_⟩
  have h12 := congrArg φ.toAddMonoidHom (hb g₁ g₂)
  simpa [pushforwardTwoCocycle, coboundary1, map_sub, map_add, φ.map_smul'] using h12

private lemma pushforward_id_eq {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (c : TwoCocycle G A) :
    pushforwardTwoCocycle (idGEquivEnd G A) c = c := by
  cases c
  rfl

private lemma neg_zeroTwoCocycle_eq {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] :
    negTwoCocycle (zeroTwoCocycle G A) = zeroTwoCocycle G A := by
  simp [negTwoCocycle, zeroTwoCocycle]

/-! ### Section 2: Group Extension Basics & Euler 2-Cocycle -/

private lemma ext_pi_iota {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (E : GroupExtension G A) (a : A) :
    let _ := E.instGroup
    E.π (E.ι a) = 1 := by
  let _ := E.instGroup
  exact (E.exact (E.ι a)).mpr ⟨a, rfl⟩

private lemma ext_mul_iota {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (E : GroupExtension G A) (γ : E.Γ) (a : A) :
    let _ := E.instGroup
    γ * E.ι a = E.ι (E.π γ • a) * γ := by
  let _ := E.instGroup
  have h := E.conj_action γ a
  calc
    γ * E.ι a = (γ * E.ι a * γ⁻¹) * γ := (inv_mul_cancel_right (γ * E.ι a) γ).symm
    _ = E.ι (E.π γ • a) * γ := by rw [h]

private lemma eulerCocycle_of_section {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A)
    (s : G → E.Γ) (hs : ∀ g : G, E.π (s g) = g) :
    ∃ c : TwoCocycle G A, IsEulerCocycle E s c := by
  let _ := E.instGroup
  have hex : ∀ g₁ g₂ : G, ∃ a : A, E.ι a = s g₁ * s g₂ * (s (g₁ * g₂))⁻¹ := by
    intro g₁ g₂
    apply (E.exact _).mp
    simp [map_mul, map_inv, hs]
  let cFun : G → G → A := fun g₁ g₂ => Classical.choose (hex g₁ g₂)
  have hcFun : ∀ g₁ g₂ : G, s g₁ * s g₂ = E.ι (cFun g₁ g₂) * s (g₁ * g₂) := by
    intro g₁ g₂
    have h := Classical.choose_spec (hex g₁ g₂)
    calc
      s g₁ * s g₂ = (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) * s (g₁ * g₂) :=
        (inv_mul_cancel_right (s g₁ * s g₂) (s (g₁ * g₂))).symm
      _ = E.ι (cFun g₁ g₂) * s (g₁ * g₂) := by rw [← h]
  have hcoc : ∀ g₁ g₂ g₃ : G,
      g₁ • cFun g₂ g₃ - cFun (g₁ * g₂) g₃ + cFun g₁ (g₂ * g₃) - cFun g₁ g₂ = 0 := by
    intro g₁ g₂ g₃
    have hlhs : (s g₁ * s g₂) * s g₃ =
        E.ι (cFun g₁ g₂ + cFun (g₁ * g₂) g₃) * s (g₁ * g₂ * g₃) := by
      rw [hcFun g₁ g₂, mul_assoc, hcFun (g₁ * g₂) g₃, ← mul_assoc, ← E.ι_add]
    have hrhs : s g₁ * (s g₂ * s g₃) =
        E.ι (g₁ • cFun g₂ g₃ + cFun g₁ (g₂ * g₃)) * s (g₁ * (g₂ * g₃)) := by
      rw [hcFun g₂ g₃, ← mul_assoc, ext_mul_iota E (s g₁) (cFun g₂ g₃), hs g₁,
        mul_assoc, hcFun g₁ (g₂ * g₃), ← mul_assoc, ← E.ι_add]
    have heq : E.ι (cFun g₁ g₂ + cFun (g₁ * g₂) g₃) * s (g₁ * g₂ * g₃) =
        E.ι (g₁ • cFun g₂ g₃ + cFun g₁ (g₂ * g₃)) * s (g₁ * g₂ * g₃) := by
      rw [← hlhs, mul_assoc, hrhs, mul_assoc]
    have hiota : E.ι (cFun g₁ g₂ + cFun (g₁ * g₂) g₃) =
        E.ι (g₁ • cFun g₂ g₃ + cFun g₁ (g₂ * g₃)) := mul_right_cancel heq
    have ha : cFun g₁ g₂ + cFun (g₁ * g₂) g₃ = g₁ • cFun g₂ g₃ + cFun g₁ (g₂ * g₃) :=
      E.ι_inj hiota
    rw [sub_eq_zero]
    have hrearr : g₁ • cFun g₂ g₃ - cFun (g₁ * g₂) g₃ + cFun g₁ (g₂ * g₃) =
        (g₁ • cFun g₂ g₃ + cFun g₁ (g₂ * g₃)) - cFun (g₁ * g₂) g₃ := by
      simp only [sub_eq_add_neg]
      ac_rfl
    rw [hrearr, ← ha, add_sub_cancel_right]
  exact ⟨⟨cFun, hcoc⟩, hs, hcFun⟩

private lemma exists_normalized_section {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A) :
    let _ := E.instGroup
    ∃ s : G → E.Γ, (∀ g : G, E.π (s g) = g) ∧ s 1 = 1 := by
  let _ := E.instGroup
  classical
  let s0 : G → E.Γ := fun g => Classical.choose (E.π_surj g)
  have hs0 : ∀ g : G, E.π (s0 g) = g := fun g => Classical.choose_spec (E.π_surj g)
  refine ⟨fun g => if g = 1 then 1 else s0 g, ?_, by simp⟩
  intro g
  by_cases hg : g = 1
  · subst hg; simp
  · simp [hg, hs0 g]

private lemma exists_eulerCocycle {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A) :
    ∃ s c, IsEulerCocycle E s c := by
  let _ := E.instGroup
  rcases exists_normalized_section E with ⟨s, hs, _⟩
  rcases eulerCocycle_of_section E s hs with ⟨c, hc⟩
  exact ⟨s, c, hc⟩

private lemma eulerCocycle_cohomologous {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A)
    {s₁ s₂ : G → E.Γ} {c₁ c₂ : TwoCocycle G A}
    (h₁ : IsEulerCocycle E s₁ c₁) (h₂ : IsEulerCocycle E s₂ c₂) :
    Cohomologous c₁ c₂ := by
  let _ := E.instGroup
  have hdiff : ∀ g : G, ∃ a : A, E.ι a = s₁ g * (s₂ g)⁻¹ := by
    intro g
    apply (E.exact _).mp
    simp [map_mul, map_inv, h₁.1 g, h₂.1 g]
  let b : G → A := fun g => Classical.choose (hdiff g)
  have hb : ∀ g : G, s₁ g = E.ι (b g) * s₂ g := by
    intro g
    have h := Classical.choose_spec (hdiff g)
    calc
      s₁ g = (s₁ g * (s₂ g)⁻¹) * s₂ g := (inv_mul_cancel_right (s₁ g) (s₂ g)).symm
      _ = E.ι (b g) * s₂ g := by rw [← h]
  refine ⟨b, fun g₁ g₂ => ?_⟩
  have hlhs : s₁ g₁ * s₁ g₂ = E.ι (c₁.toFun g₁ g₂ + b (g₁ * g₂)) * s₂ (g₁ * g₂) := by
    rw [h₁.2 g₁ g₂, hb (g₁ * g₂), ← mul_assoc, ← E.ι_add]
  have hrhs : s₁ g₁ * s₁ g₂ = E.ι (b g₁ + g₁ • b g₂ + c₂.toFun g₁ g₂) * s₂ (g₁ * g₂) := by
    rw [hb g₁, hb g₂, mul_assoc, ← mul_assoc (s₂ g₁), ext_mul_iota E (s₂ g₁) (b g₂),
      h₂.1 g₁, mul_assoc (E.ι (g₁ • b g₂)), h₂.2 g₁ g₂, ← mul_assoc, ← mul_assoc,
      ← E.ι_add, ← E.ι_add]
  have hiota : E.ι (c₁.toFun g₁ g₂ + b (g₁ * g₂)) = E.ι (b g₁ + g₁ • b g₂ + c₂.toFun g₁ g₂) :=
    mul_right_cancel (hlhs.symm.trans hrhs)
  have ha : c₁.toFun g₁ g₂ + b (g₁ * g₂) = b g₁ + g₁ • b g₂ + c₂.toFun g₁ g₂ := E.ι_inj hiota
  simp only [coboundary1]
  have hstep : c₁.toFun g₁ g₂ = b g₁ + g₁ • b g₂ + c₂.toFun g₁ g₂ - b (g₁ * g₂) :=
    eq_sub_of_add_eq ha
  rw [hstep]
  simp only [sub_eq_add_neg]
  calc
    b g₁ + g₁ • b g₂ + c₂.toFun g₁ g₂ + -b (g₁ * g₂) + -c₂.toFun g₁ g₂
        = (g₁ • b g₂ + -b (g₁ * g₂) + b g₁) + (c₂.toFun g₁ g₂ + -c₂.toFun g₁ g₂) := by ac_rfl
    _ = g₁ • b g₂ + -b (g₁ * g₂) + b g₁ := by rw [add_neg_cancel, add_zero]

/-! ### Section 3: Hochschild-Serre Transgression Existence, Uniqueness, and Exact Sign -/

private lemma transgresses_of_normalized_section {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A)
    (s : G → E.Γ) (hs : ∀ g : G, E.π (s g) = g) (hs1 : s 1 = E.ι 0)
    (c : TwoCocycle G A) (hc : IsEulerCocycle E s c) (φ : GEquivEnd G A) :
    Transgresses E φ (negTwoCocycle (pushforwardTwoCocycle φ c)) := by
  let _ := E.instGroup
  have hdecomp : ∀ γ : E.Γ, ∃ a : A, E.ι a = γ * (s (E.π γ))⁻¹ := by
    intro γ
    apply (E.exact _).mp
    simp [map_mul, map_inv, hs]
  let aCoord : E.Γ → A := fun γ => Classical.choose (hdecomp γ)
  have haCoord : ∀ γ : E.Γ, γ = E.ι (aCoord γ) * s (E.π γ) := by
    intro γ
    have h := Classical.choose_spec (hdecomp γ)
    calc
      γ = (γ * (s (E.π γ))⁻¹) * s (E.π γ) := (inv_mul_cancel_right γ (s (E.π γ))).symm
      _ = E.ι (aCoord γ) * s (E.π γ) := by rw [← h]
  have haCoord_iota : ∀ a : A, aCoord (E.ι a) = a := by
    intro a
    apply E.ι_inj
    have h := haCoord (E.ι a)
    rw [ext_pi_iota E a, hs1, E.ι_zero, mul_one] at h
    exact h.symm
  have haCoord_mul : ∀ γ₁ γ₂ : E.Γ,
      aCoord (γ₁ * γ₂) = aCoord γ₁ + E.π γ₁ • aCoord γ₂ + c.toFun (E.π γ₁) (E.π γ₂) := by
    intro γ₁ γ₂
    apply E.ι_inj
    have h1 := haCoord γ₁
    have h2 := haCoord γ₂
    have h12 := haCoord (γ₁ * γ₂)
    have hprod : γ₁ * γ₂ =
        E.ι (aCoord γ₁ + E.π γ₁ • aCoord γ₂ + c.toFun (E.π γ₁) (E.π γ₂)) *
          s (E.π γ₁ * E.π γ₂) := by
      conv_lhs => rw [h1, h2]
      rw [mul_assoc, ← mul_assoc (s (E.π γ₁)), ext_mul_iota E (s (E.π γ₁)) (aCoord γ₂),
        hs (E.π γ₁), mul_assoc (E.ι (E.π γ₁ • aCoord γ₂)), hc.2 (E.π γ₁) (E.π γ₂),
        ← mul_assoc, ← mul_assoc, ← E.ι_add, ← E.ι_add]
    rw [map_mul] at h12
    exact mul_right_cancel (h12.symm.trans hprod)
  refine ⟨fun γ => φ.toAddMonoidHom (aCoord γ), ?_, ?_⟩
  · intro a
    dsimp only
    rw [haCoord_iota a]
  · intro γ₁ γ₂
    dsimp only
    rw [haCoord_mul γ₁ γ₂, map_add, map_add, φ.map_smul']
    simp only [negTwoCocycle, pushforwardTwoCocycle, sub_eq_add_neg, neg_add]
    calc
      E.π γ₁ • φ.toAddMonoidHom (aCoord γ₂) +
          (-φ.toAddMonoidHom (aCoord γ₁) + -(E.π γ₁ • φ.toAddMonoidHom (aCoord γ₂)) +
            -φ.toAddMonoidHom (c.toFun (E.π γ₁) (E.π γ₂))) +
          φ.toAddMonoidHom (aCoord γ₁)
          = (E.π γ₁ • φ.toAddMonoidHom (aCoord γ₂) + -(E.π γ₁ • φ.toAddMonoidHom (aCoord γ₂))) +
            (φ.toAddMonoidHom (aCoord γ₁) + -φ.toAddMonoidHom (aCoord γ₁)) +
            -φ.toAddMonoidHom (c.toFun (E.π γ₁) (E.π γ₂)) := by ac_rfl
      _ = -φ.toAddMonoidHom (c.toFun (E.π γ₁) (E.π γ₂)) := by
          rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]

private lemma exists_transgression {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A) (φ : GEquivEnd G A) :
    ∃ τ : TwoCocycle G A, Transgresses E φ τ := by
  let _ := E.instGroup
  rcases exists_normalized_section E with ⟨s, hs, hs1⟩
  rcases eulerCocycle_of_section E s hs with ⟨c, hc⟩
  exact ⟨negTwoCocycle (pushforwardTwoCocycle φ c),
    transgresses_of_normalized_section E s hs (hs1.trans E.ι_zero.symm) c hc φ⟩

private lemma transgresses_unique {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A) (φ : GEquivEnd G A)
    {τ₁ τ₂ : TwoCocycle G A}
    (h₁ : Transgresses E φ τ₁) (h₂ : Transgresses E φ τ₂) :
    Cohomologous τ₁ τ₂ := by
  let _ := E.instGroup
  rcases h₁ with ⟨f₁, hf₁_res, hf₁_cob⟩
  rcases h₂ with ⟨f₂, hf₂_res, hf₂_cob⟩
  let h : E.Γ → A := fun γ => f₁ γ - f₂ γ
  have hh_iota : ∀ a : A, h (E.ι a) = 0 := by
    intro a
    simp [h, hf₁_res a, hf₂_res a]
  have hh_one : h 1 = 0 := by
    rw [← E.ι_zero]
    exact hh_iota 0
  have hh_cob : ∀ γ₁ γ₂ : E.Γ,
      E.π γ₁ • h γ₂ - h (γ₁ * γ₂) + h γ₁ = τ₁.toFun (E.π γ₁) (E.π γ₂) - τ₂.toFun (E.π γ₁) (E.π γ₂) := by
    intro γ₁ γ₂
    have hdiff := congrArg₂ (· - ·) (hf₁_cob γ₁ γ₂) (hf₂_cob γ₁ γ₂)
    simp only [h, smul_sub]
    calc
      E.π γ₁ • f₁ γ₂ - E.π γ₁ • f₂ γ₂ - (f₁ (γ₁ * γ₂) - f₂ (γ₁ * γ₂)) + (f₁ γ₁ - f₂ γ₁)
          = (E.π γ₁ • f₁ γ₂ - f₁ (γ₁ * γ₂) + f₁ γ₁) - (E.π γ₁ • f₂ γ₂ - f₂ (γ₁ * γ₂) + f₂ γ₁) := by
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
      _ = τ₁.toFun (E.π γ₁) (E.π γ₂) - τ₂.toFun (E.π γ₁) (E.π γ₂) := hdiff
  have htau_one : ∀ g : G, τ₁.toFun 1 g - τ₂.toFun 1 g = 0 := by
    intro g
    rcases E.π_surj g with ⟨γ, rfl⟩
    have h1 := hh_cob 1 γ
    simp only [map_one, one_smul, one_mul, hh_one, add_zero, sub_self] at h1
    exact h1.symm
  have hh_coset : ∀ (a : A) (γ : E.Γ), h (E.ι a * γ) = h γ := by
    intro a γ
    have h1 := hh_cob (E.ι a) γ
    rw [ext_pi_iota E a, one_smul, hh_iota a, add_zero, htau_one (E.π γ)] at h1
    exact (sub_eq_zero.mp h1).symm
  rcases exists_normalized_section E with ⟨s, hs, _⟩
  have hh_factor : ∀ γ : E.Γ, h γ = h (s (E.π γ)) := by
    intro γ
    have hker : E.π (γ * (s (E.π γ))⁻¹) = 1 := by simp [map_mul, map_inv, hs]
    rcases (E.exact _).mp hker with ⟨a, ha⟩
    have hγ : γ = E.ι a * s (E.π γ) := by
      calc
        γ = (γ * (s (E.π γ))⁻¹) * s (E.π γ) := (inv_mul_cancel_right γ (s (E.π γ))).symm
        _ = E.ι a * s (E.π γ) := by rw [← ha]
    conv_lhs => rw [hγ]
    exact hh_coset a (s (E.π γ))
  refine ⟨fun g => h (s g), fun g₁ g₂ => ?_⟩
  have h12 := hh_cob (s g₁) (s g₂)
  rw [hs g₁, hs g₂, hh_factor (s g₁ * s g₂), map_mul, hs g₁, hs g₂] at h12
  exact h12.symm

private lemma transgresses_eq_neg_pushforward {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A) (φ : GEquivEnd G A)
    {s : G → E.Γ} {c τ : TwoCocycle G A}
    (hc : IsEulerCocycle E s c) (hτ : Transgresses E φ τ) :
    Cohomologous τ (negTwoCocycle (pushforwardTwoCocycle φ c)) := by
  let _ := E.instGroup
  rcases exists_normalized_section E with ⟨s₀, hs₀, hs₀1⟩
  rcases eulerCocycle_of_section E s₀ hs₀ with ⟨c₀, hc₀⟩
  have hτ₀ : Transgresses E φ (negTwoCocycle (pushforwardTwoCocycle φ c₀)) :=
    transgresses_of_normalized_section E s₀ hs₀ (hs₀1.trans E.ι_zero.symm) c₀ hc₀ φ
  have h1 : Cohomologous τ (negTwoCocycle (pushforwardTwoCocycle φ c₀)) :=
    transgresses_unique E φ hτ hτ₀
  have h2 : Cohomologous c₀ c := eulerCocycle_cohomologous E hc₀ hc
  have h3 : Cohomologous (negTwoCocycle (pushforwardTwoCocycle φ c₀))
      (negTwoCocycle (pushforwardTwoCocycle φ c)) :=
    cohomologous_neg (cohomologous_pushforward φ h2)
  exact cohomologous_trans h1 h3

/-! ### Section 4: Inflation Vanishing & Splitting Criterion -/

private lemma inflation_coboundary {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A)
    {s : G → E.Γ} {c τ : TwoCocycle G A}
    (hc : IsEulerCocycle E s c) (hτ : Transgresses E (idGEquivEnd G A) τ) :
    let _ := E.instGroup
    ∃ f : E.Γ → A, ∀ γ₁ γ₂ : E.Γ,
      E.π γ₁ • f γ₂ - f (γ₁ * γ₂) + f γ₁ = c.toFun (E.π γ₁) (E.π γ₂) := by
  let _ := E.instGroup
  have hrel : Cohomologous τ (negTwoCocycle c) := by
    have h := transgresses_eq_neg_pushforward E (idGEquivEnd G A) hc hτ
    rwa [pushforward_id_eq] at h
  rcases hrel with ⟨b, hb⟩
  rcases hτ with ⟨f₀, _, hf₀⟩
  refine ⟨fun γ => b (E.π γ) - f₀ γ, fun γ₁ γ₂ => ?_⟩
  have h1 := hb (E.π γ₁) (E.π γ₂)
  simp only [negTwoCocycle, sub_neg_eq_add, coboundary1] at h1
  have h2 := hf₀ γ₁ γ₂
  simp only [smul_sub, map_mul]
  calc
    E.π γ₁ • b (E.π γ₂) - E.π γ₁ • f₀ γ₂ - (b (E.π γ₁ * E.π γ₂) - f₀ (γ₁ * γ₂)) +
        (b (E.π γ₁) - f₀ γ₁)
        = (E.π γ₁ • b (E.π γ₂) - b (E.π γ₁ * E.π γ₂) + b (E.π γ₁)) -
          (E.π γ₁ • f₀ γ₂ - f₀ (γ₁ * γ₂) + f₀ γ₁) := by
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
    _ = (τ.toFun (E.π γ₁) (E.π γ₂) + c.toFun (E.π γ₁) (E.π γ₂)) -
          τ.toFun (E.π γ₁) (E.π γ₂) := by rw [← h1, h2]
    _ = c.toFun (E.π γ₁) (E.π γ₂) := add_sub_cancel_left _ _

private lemma splits_iff_euler_zero {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A)
    {s : G → E.Γ} {c : TwoCocycle G A} (hc : IsEulerCocycle E s c) :
    Splits E ↔ Cohomologous c (zeroTwoCocycle G A) := by
  let _ := E.instGroup
  constructor
  · rintro ⟨s', hs'⟩
    have h0 : IsEulerCocycle E s' (zeroTwoCocycle G A) := by
      refine ⟨hs', fun g₁ g₂ => ?_⟩
      simp [zeroTwoCocycle, E.ι_zero, map_mul]
    exact eulerCocycle_cohomologous E hc h0
  · rintro ⟨b, hb⟩
    have hmul : ∀ g₁ g₂ : G,
        (E.ι (-b g₁) * s g₁) * (E.ι (-b g₂) * s g₂) = E.ι (-b (g₁ * g₂)) * s (g₁ * g₂) := by
      intro g₁ g₂
      have hc12 : c.toFun g₁ g₂ = g₁ • b g₂ - b (g₁ * g₂) + b g₁ := by
        simpa [zeroTwoCocycle, coboundary1] using hb g₁ g₂
      have hexp : -b g₁ + g₁ • (-b g₂) + c.toFun g₁ g₂ = -b (g₁ * g₂) := by
        rw [hc12, smul_neg]
        simp only [sub_eq_add_neg]
        calc
          -b g₁ + -(g₁ • b g₂) + (g₁ • b g₂ + -b (g₁ * g₂) + b g₁)
              = (b g₁ + -b g₁) + (g₁ • b g₂ + -(g₁ • b g₂)) + -b (g₁ * g₂) := by ac_rfl
          _ = -b (g₁ * g₂) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
      calc
        (E.ι (-b g₁) * s g₁) * (E.ι (-b g₂) * s g₂)
            = E.ι (-b g₁) * (s g₁ * E.ι (-b g₂)) * s g₂ := by
              rw [mul_assoc, mul_assoc, ← mul_assoc (s g₁)]
        _ = E.ι (-b g₁) * (E.ι (g₁ • (-b g₂)) * s g₁) * s g₂ := by
            rw [ext_mul_iota E (s g₁) (-b g₂), hc.1 g₁]
        _ = E.ι (-b g₁ + g₁ • (-b g₂)) * (s g₁ * s g₂) := by
            rw [E.ι_add, mul_assoc, mul_assoc, mul_assoc]
        _ = E.ι (-b g₁ + g₁ • (-b g₂) + c.toFun g₁ g₂) * s (g₁ * g₂) := by
            rw [hc.2 g₁ g₂, ← mul_assoc, ← E.ι_add]
        _ = E.ι (-b (g₁ * g₂)) * s (g₁ * g₂) := by rw [hexp]
    have hone : E.ι (-b 1) * s 1 = 1 := by
      have h1 := hmul 1 1
      rw [one_mul] at h1
      exact mul_left_cancel (a := E.ι (-b 1) * s 1) (by rw [mul_one]; exact h1)
    let s' : G →* E.Γ :=
      { toFun := fun g => E.ι (-b g) * s g
        map_one' := hone
        map_mul' := fun x y => (hmul x y).symm }
    refine ⟨s', fun g => ?_⟩
    simp [s', map_mul, ext_pi_iota E, hc.1 g]

private lemma splits_iff_transgression_zero {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (E : GroupExtension G A)
    {s : G → E.Γ} {c τ : TwoCocycle G A}
    (hc : IsEulerCocycle E s c) (hτ : Transgresses E (idGEquivEnd G A) τ) :
    Splits E ↔ Cohomologous τ (zeroTwoCocycle G A) := by
  have hrel : Cohomologous τ (negTwoCocycle c) := by
    have h := transgresses_eq_neg_pushforward E (idGEquivEnd G A) hc hτ
    rwa [pushforward_id_eq] at h
  rw [splits_iff_euler_zero E hc]
  constructor
  · intro h0
    have hneg := cohomologous_neg h0
    rw [neg_zeroTwoCocycle_eq] at hneg
    exact cohomologous_trans hrel hneg
  · intro hτ0
    have hnegc : Cohomologous (negTwoCocycle c) (zeroTwoCocycle G A) :=
      cohomologous_trans (cohomologous_symm hrel) hτ0
    have hnn := cohomologous_neg hnegc
    rw [neg_zeroTwoCocycle_eq] at hnn
    have hc_eq : negTwoCocycle (negTwoCocycle c) = c := by
      cases c with
      | mk f hf =>
        simp [negTwoCocycle]
    rwa [hc_eq] at hnn

/-! ### Section 5: Concrete Non-Trivial Sign Witness `0 → ZMod 3 → ZMod 9 → ZMod 3 → 0` -/

private def zmod9To3 : ZMod 9 → ZMod 3 := fun x => (x.val : ZMod 3)

private def zmod3To9 : ZMod 3 → ZMod 9 := fun a => ((3 * a.val : ℕ) : ZMod 9)

private lemma zmod3To9_zero : zmod3To9 0 = 0 := by decide

private lemma zmod3To9_add (a b : ZMod 3) : zmod3To9 (a + b) = zmod3To9 a + zmod3To9 b := by
  revert a b; decide

private lemma zmod3To9_inj : Function.Injective zmod3To9 := by
  intro a b h
  revert a b h; decide

private lemma zmod9To3_zero : zmod9To3 0 = 0 := by decide

private lemma zmod9To3_add (x y : ZMod 9) : zmod9To3 (x + y) = zmod9To3 x + zmod9To3 y := by
  revert x y; decide

private lemma zmod9To3_surj : Function.Surjective zmod9To3 := by
  intro g
  refine ⟨(g.val : ZMod 9), ?_⟩
  revert g; decide

private lemma zmod9_exact (x : ZMod 9) : zmod9To3 x = 0 ↔ ∃ a : ZMod 3, zmod3To9 a = x := by
  revert x; decide

private def extZMod9 : GroupExtension (Multiplicative (ZMod 3)) (ZMod 3) where
  Γ := Multiplicative (ZMod 9)
  instGroup := inferInstance
  ι a := Multiplicative.ofAdd (zmod3To9 a)
  ι_zero := by
    change Multiplicative.ofAdd (zmod3To9 0) = Multiplicative.ofAdd (0 : ZMod 9)
    rw [zmod3To9_zero]
  ι_add a b := by
    change Multiplicative.ofAdd (zmod3To9 (a + b)) =
      Multiplicative.ofAdd (zmod3To9 a + zmod3To9 b)
    rw [zmod3To9_add]
  ι_inj a b h := zmod3To9_inj (Multiplicative.ofAdd.injective h)
  π :=
    { toFun := fun x => Multiplicative.ofAdd (zmod9To3 x.toAdd)
      map_one' := by
        change Multiplicative.ofAdd (zmod9To3 0) = Multiplicative.ofAdd (0 : ZMod 3)
        rw [zmod9To3_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (zmod9To3 (x.toAdd + y.toAdd)) =
          Multiplicative.ofAdd (zmod9To3 x.toAdd + zmod9To3 y.toAdd)
        rw [zmod9To3_add] }
  π_surj g := by
    rcases zmod9To3_surj g.toAdd with ⟨x, hx⟩
    exact ⟨Multiplicative.ofAdd x, by simpa using congrArg Multiplicative.ofAdd hx⟩
  exact x := by
    have h := zmod9_exact x.toAdd
    constructor
    · intro hpi
      have h0 : zmod9To3 x.toAdd = 0 := Multiplicative.ofAdd.injective hpi
      rcases h.mp h0 with ⟨a, ha⟩
      exact ⟨a, by simpa using congrArg Multiplicative.ofAdd ha⟩
    · rintro ⟨a, ha⟩
      have h0 : zmod9To3 x.toAdd = 0 := h.mpr ⟨a, by simpa using congrArg Multiplicative.toAdd ha⟩
      exact congrArg Multiplicative.ofAdd h0
  conj_action γ a := by
    have hcomm : γ * Multiplicative.ofAdd (zmod3To9 a) * γ⁻¹ =
        Multiplicative.ofAdd (zmod3To9 a) := by
      rw [mul_comm γ, mul_assoc, mul_inv_cancel, mul_one]
    exact hcomm

private def secZMod9 : Multiplicative (ZMod 3) → Multiplicative (ZMod 9) :=
  fun g => Multiplicative.ofAdd ((g.toAdd.val : ℕ) : ZMod 9)

private def cocycleZMod9Fun : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ZMod 3 :=
  fun g₁ g₂ => if 3 ≤ g₁.toAdd.val + g₂.toAdd.val then 1 else 0

private lemma cocycleZMod9_cond (a b c : ZMod 3) :
    (if 3 ≤ b.val + c.val then (1 : ZMod 3) else 0) -
    (if 3 ≤ (a + b).val + c.val then (1 : ZMod 3) else 0) +
    (if 3 ≤ a.val + (b + c).val then (1 : ZMod 3) else 0) -
    (if 3 ≤ a.val + b.val then (1 : ZMod 3) else 0) = 0 := by
  revert a b c; decide

private def cocycleZMod9 : TwoCocycle (Multiplicative (ZMod 3)) (ZMod 3) where
  toFun := cocycleZMod9Fun
  cocycle g₁ g₂ g₃ := cocycleZMod9_cond g₁.toAdd g₂.toAdd g₃.toAdd

private lemma isEuler_extZMod9 : IsEulerCocycle extZMod9 secZMod9 cocycleZMod9 := by
  constructor
  · intro g
    have h : ∀ a : ZMod 3, zmod9To3 ((a.val : ℕ) : ZMod 9) = a := by decide
    exact congrArg Multiplicative.ofAdd (h g.toAdd)
  · intro g₁ g₂
    have h : ∀ a b : ZMod 3,
        ((a.val : ℕ) : ZMod 9) + ((b.val : ℕ) : ZMod 9) =
          zmod3To9 (if 3 ≤ a.val + b.val then 1 else 0) + (((a + b).val : ℕ) : ZMod 9) := by
      decide
    exact congrArg Multiplicative.ofAdd (h g₁.toAdd g₂.toAdd)

private lemma transgresses_extZMod9 :
    Transgresses extZMod9 (idGEquivEnd (Multiplicative (ZMod 3)) (ZMod 3))
      (negTwoCocycle cocycleZMod9) := by
  have hs1 : secZMod9 1 = extZMod9.ι 0 := by
    change Multiplicative.ofAdd (((0 : ZMod 3).val : ℕ) : ZMod 9) = Multiplicative.ofAdd (0 : ZMod 9)
    rfl
  have h := transgresses_of_normalized_section extZMod9 secZMod9 isEuler_extZMod9.1 hs1
    cocycleZMod9 isEuler_extZMod9 (idGEquivEnd (Multiplicative (ZMod 3)) (ZMod 3))
  rwa [pushforward_id_eq] at h

private lemma not_cohomologous_neg_self_extZMod9 :
    ¬ Cohomologous (negTwoCocycle cocycleZMod9) cocycleZMod9 := by
  rintro ⟨b, hb⟩
  let g0 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 0
  let g1 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let g2 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
  have h0 := hb g0 g1
  have h1 := hb g1 g1
  have h2 := hb g2 g1
  have hsum :
      ((negTwoCocycle cocycleZMod9).toFun g0 g1 - cocycleZMod9.toFun g0 g1) +
      ((negTwoCocycle cocycleZMod9).toFun g1 g1 - cocycleZMod9.toFun g1 g1) +
      ((negTwoCocycle cocycleZMod9).toFun g2 g1 - cocycleZMod9.toFun g2 g1) =
      coboundary1 b g0 g1 + coboundary1 b g1 g1 + coboundary1 b g2 g1 := by
    rw [h0, h1, h2]
  have hlhs :
      ((negTwoCocycle cocycleZMod9).toFun g0 g1 - cocycleZMod9.toFun g0 g1) +
      ((negTwoCocycle cocycleZMod9).toFun g1 g1 - cocycleZMod9.toFun g1 g1) +
      ((negTwoCocycle cocycleZMod9).toFun g2 g1 - cocycleZMod9.toFun g2 g1) = (1 : ZMod 3) := by
    decide
  have hmul01 : g0 * g1 = g1 := by decide
  have hmul11 : g1 * g1 = g2 := by decide
  have hmul21 : g2 * g1 = g0 := by decide
  have hrhs : coboundary1 b g0 g1 + coboundary1 b g1 g1 + coboundary1 b g2 g1 = (0 : ZMod 3) := by
    simp only [coboundary1, hmul01, hmul11, hmul21]
    change (b g1 - b g1 + b g0) + (b g1 - b g2 + b g1) + (b g1 - b g0 + b g2) = 0
    have h3 : ∀ x y z : ZMod 3, (y - y + x) + (y - z + y) + (y - x + z) = 0 := by decide
    exact h3 (b g0) (b g1) (b g2)
  rw [hlhs, hrhs] at hsum
  exact (by decide : (1 : ZMod 3) ≠ 0) hsum

end OMA.P_mo_457011

theorem OMA.solution : type_of% @OMA.S_mo_457011.main := by
  constructor
  · intro G A _ _ _ E
    refine ⟨OMA.P_mo_457011.exists_eulerCocycle E,
      fun _ _ _ _ h1 h2 => OMA.P_mo_457011.eulerCocycle_cohomologous E h1 h2,
      fun φ => ⟨OMA.P_mo_457011.exists_transgression E φ,
        fun _ _ h1 h2 => OMA.P_mo_457011.transgresses_unique E φ h1 h2,
        fun _ _ _ hc hτ => OMA.P_mo_457011.transgresses_eq_neg_pushforward E φ hc hτ⟩,
      fun _ c τ hc hτ => ?_⟩
    have hneg : OMA.S_mo_457011.Cohomologous τ (OMA.S_mo_457011.negTwoCocycle c) := by
      have h := OMA.P_mo_457011.transgresses_eq_neg_pushforward E
        (OMA.S_mo_457011.idGEquivEnd G A) hc hτ
      rwa [OMA.P_mo_457011.pushforward_id_eq] at h
    exact ⟨hneg,
      OMA.P_mo_457011.inflation_coboundary E hc hτ,
      OMA.P_mo_457011.splits_iff_euler_zero E hc,
      OMA.P_mo_457011.splits_iff_transgression_zero E hc hτ⟩
  · exact ⟨OMA.P_mo_457011.extZMod9, OMA.P_mo_457011.secZMod9, OMA.P_mo_457011.cocycleZMod9,
      OMA.S_mo_457011.negTwoCocycle OMA.P_mo_457011.cocycleZMod9,
      OMA.P_mo_457011.isEuler_extZMod9,
      OMA.P_mo_457011.transgresses_extZMod9,
      OMA.P_mo_457011.cohomologous_refl _,
      OMA.P_mo_457011.not_cohomologous_neg_self_extZMod9⟩
