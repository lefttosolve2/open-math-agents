import OMAStatements.S_mo_471017

namespace OMA.P_mo_471017

open OMA.S_mo_471017

/-! ### Part 1: Recovery of Classical Center, Conjugacy, and Twisted Conjugacy -/

private lemma part1_classical_recovery (G : Type*) [Group G] (b b₁ b₂ : G) :
    (relCenter (MonoidHom.id G) (MonoidHom.id G) b ↔ ∀ a : G, a * b = b * a) ∧
    (relConj (MonoidHom.id G) (MonoidHom.id G) b₁ b₂ ↔ ∃ a : G, b₂ = a⁻¹ * b₁ * a) ∧
    (∀ φ : G →* G, relConj (MonoidHom.id G) φ b₁ b₂ ↔ ∃ a : G, b₂ = a⁻¹ * b₁ * φ a) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h a
      exact (h a).symm
    · intro h a
      exact (h a).symm
  · rfl
  · intro φ
    rfl

/-! ### Part 2: Bitensor / Transporter Structure of $\mathrm{Z}_H(f, g)$ -/

private lemma relCenter_comp {M N : Type*} [Monoid M] [Monoid N]
    {f g h : M →* N} {b c : N}
    (hb : relCenter f g b) (hc : relCenter g h c) :
    relCenter f h (c * b) := by
  intro a
  calc (c * b) * f a = c * (b * f a) := mul_assoc c b (f a)
    _ = c * (g a * b) := by rw [hb a]
    _ = (c * g a) * b := (mul_assoc c (g a) b).symm
    _ = (h a * c) * b := by rw [hc a]
    _ = h a * (c * b) := mul_assoc (h a) c b

private lemma relCenter_inv_iff {G H : Type*} [Group G] [Group H]
    {f g : G →* H} {b : H} :
    relCenter f g b ↔ relCenter g f b⁻¹ := by
  constructor
  · intro hb a
    calc b⁻¹ * g a = b⁻¹ * (g a * (b * b⁻¹)) := by rw [mul_inv_cancel, mul_one]
      _ = b⁻¹ * ((g a * b) * b⁻¹) := by rw [mul_assoc]
      _ = b⁻¹ * ((b * f a) * b⁻¹) := by rw [← hb a]
      _ = (b⁻¹ * b) * (f a * b⁻¹) := by simp only [mul_assoc]
      _ = f a * b⁻¹ := by rw [inv_mul_cancel, one_mul]
  · intro hb a
    calc b * f a = b * (f a * (b⁻¹ * b)) := by rw [inv_mul_cancel, mul_one]
      _ = b * ((f a * b⁻¹) * b) := by rw [mul_assoc]
      _ = b * ((b⁻¹ * g a) * b) := by rw [← hb a]
      _ = (b * b⁻¹) * (g a * b) := by simp only [mul_assoc]
      _ = g a * b := by rw [mul_inv_cancel, one_mul]

private lemma part2_bitorsor_structure (G H : Type*) [Group G] [Group H] (f g h : G →* H) :
    (∀ b c : H, relCenter f g b → relCenter g h c → relCenter f h (c * b)) ∧
    (∀ b : H, relCenter f g b ↔ relCenter g f b⁻¹) ∧
    (∀ b₁ b₂ : H, relCenter f g b₁ → relCenter f g b₂ →
      relCenter f f (b₁⁻¹ * b₂) ∧ relCenter g g (b₁ * b₂⁻¹)) ∧
    (relCenter f g 1 ↔ f = g) := by
  refine ⟨fun _ _ hb hc => relCenter_comp hb hc,
          fun _ => relCenter_inv_iff,
          ?_, ?_⟩
  · intro b₁ b₂ hb₁ hb₂
    refine ⟨relCenter_comp hb₂ (relCenter_inv_iff.mp hb₁),
            relCenter_comp (relCenter_inv_iff.mp hb₂) hb₁⟩
  · constructor
    · intro h1
      ext a
      have ha := h1 a
      simpa only [one_mul, mul_one] using ha
    · intro hfg a
      rw [hfg, one_mul, mul_one]

/-! ### Part 3: Equivalence Relation, Stabilizer Subgroup, and Singleton-Orbit Duality -/

private lemma relConj_equivalence {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    Equivalence (relConj f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨1, ?_⟩
    have h1 : (1 : H)⁻¹ = 1 := by rw [← mul_one (1 : H)⁻¹, inv_mul_cancel]
    rw [map_one, map_one, h1, one_mul, mul_one]
  · rintro b₁ b₂ ⟨a, rfl⟩
    refine ⟨a⁻¹, ?_⟩
    simp only [map_inv, inv_inv]
    calc b₁ = (f a * (f a)⁻¹) * b₁ * (g a * (g a)⁻¹) := by
          rw [mul_inv_cancel, one_mul, mul_inv_cancel, mul_one]
      _ = f a * ((f a)⁻¹ * b₁ * g a) * (g a)⁻¹ := by simp only [mul_assoc]
  · rintro b₁ b₂ b₃ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
    refine ⟨a₁ * a₂, ?_⟩
    simp only [map_mul, mul_inv_rev, mul_assoc]

private lemma part3_equiv_stab_duality (G H : Type*) [Group G] [Group H] (f g : G →* H) :
    Equivalence (relConj f g) ∧
    (∀ b : H,
      ((f 1)⁻¹ * b * g 1 = b) ∧
      (∀ a₁ a₂ : G, (f a₁)⁻¹ * b * g a₁ = b → (f a₂)⁻¹ * b * g a₂ = b →
        (f (a₁ * a₂))⁻¹ * b * g (a₁ * a₂) = b) ∧
      (∀ a : G, (f a)⁻¹ * b * g a = b → (f a⁻¹)⁻¹ * b * g a⁻¹ = b)) ∧
    (∀ b : H, relCenter g f b ↔ ∀ b' : H, relConj f g b b' → b' = b) := by
  refine ⟨relConj_equivalence f g, ?_, ?_⟩
  · intro b
    refine ⟨by
      have h1 : (1 : H)⁻¹ = 1 := by rw [← mul_one (1 : H)⁻¹, inv_mul_cancel]
      rw [map_one, map_one, h1, one_mul, mul_one], ?_, ?_⟩
    · intro a₁ a₂ h₁ h₂
      calc (f (a₁ * a₂))⁻¹ * b * g (a₁ * a₂)
          = (f a₂)⁻¹ * ((f a₁)⁻¹ * b * g a₁) * g a₂ := by
              simp only [map_mul, mul_inv_rev, mul_assoc]
        _ = (f a₂)⁻¹ * b * g a₂ := by rw [h₁]
        _ = b := h₂
    · intro a ha
      calc (f a⁻¹)⁻¹ * b * g a⁻¹
          = f a * ((f a)⁻¹ * b * g a) * (g a)⁻¹ := by
              rw [ha, map_inv, map_inv, inv_inv]
        _ = (f a * (f a)⁻¹) * b * (g a * (g a)⁻¹) := by simp only [mul_assoc]
        _ = b := by rw [mul_inv_cancel, one_mul, mul_inv_cancel, mul_one]
  · intro b
    constructor
    · rintro hb b' ⟨a, rfl⟩
      calc (f a)⁻¹ * b * g a = (f a)⁻¹ * (b * g a) := mul_assoc _ _ _
        _ = (f a)⁻¹ * (f a * b) := by rw [hb a]
        _ = ((f a)⁻¹ * f a) * b := (mul_assoc _ _ _).symm
        _ = b := by rw [inv_mul_cancel, one_mul]
    · intro hfix a
      have ha : (f a)⁻¹ * b * g a = b := hfix _ ⟨a, rfl⟩
      calc b * g a = (f a * (f a)⁻¹) * (b * g a) := by rw [mul_inv_cancel, one_mul]
        _ = f a * ((f a)⁻¹ * b * g a) := by simp only [mul_assoc]
        _ = f a * b := by rw [ha]

/-! ### Part 4: Canonical Torsor Transport Bijections on $\mathrm{Cl}_H(f, g)$ -/

private lemma part4_torsor_transport (G H : Type*) [Group G] [Group H]
    (f g : G →* H) (b₀ : H) (hb₀ : relCenter f g b₀) :
    (∃ (Φ : RelCl f g → RelCl f f) (Ψ : RelCl f f → RelCl f g),
      (∀ x : H, Φ (Quot.mk _ x) = Quot.mk _ (x * b₀)) ∧
      (∀ q : RelCl f g, Ψ (Φ q) = q) ∧
      (∀ q : RelCl f f, Φ (Ψ q) = q)) ∧
    (∃ (Φ : RelCl f g → RelCl g g) (Ψ : RelCl g g → RelCl f g),
      (∀ x : H, Φ (Quot.mk _ x) = Quot.mk _ (b₀ * x)) ∧
      (∀ q : RelCl f g, Ψ (Φ q) = q) ∧
      (∀ q : RelCl g g, Φ (Ψ q) = q)) := by
  have hb₀inv : relCenter g f b₀⁻¹ := relCenter_inv_iff.mp hb₀
  constructor
  · let Φ : RelCl f g → RelCl f f :=
      Quot.lift (fun x => Quot.mk (relConj f f) (x * b₀)) (by
        rintro x y ⟨a, rfl⟩
        apply Quot.sound
        refine ⟨a, ?_⟩
        calc ((f a)⁻¹ * x * g a) * b₀ = (f a)⁻¹ * x * (g a * b₀) := by simp only [mul_assoc]
          _ = (f a)⁻¹ * x * (b₀ * f a) := by rw [← hb₀ a]
          _ = (f a)⁻¹ * (x * b₀) * f a := by simp only [mul_assoc])
    let Ψ : RelCl f f → RelCl f g :=
      Quot.lift (fun x => Quot.mk (relConj f g) (x * b₀⁻¹)) (by
        rintro x y ⟨a, rfl⟩
        apply Quot.sound
        refine ⟨a, ?_⟩
        calc ((f a)⁻¹ * x * f a) * b₀⁻¹ = (f a)⁻¹ * x * (f a * b₀⁻¹) := by simp only [mul_assoc]
          _ = (f a)⁻¹ * x * (b₀⁻¹ * g a) := by rw [← hb₀inv a]
          _ = (f a)⁻¹ * (x * b₀⁻¹) * g a := by simp only [mul_assoc])
    refine ⟨Φ, Ψ, fun _ => rfl, ?_, ?_⟩
    · intro q
      refine Quot.inductionOn q (fun x => ?_)
      change Quot.mk (relConj f g) ((x * b₀) * b₀⁻¹) = Quot.mk (relConj f g) x
      rw [mul_assoc, mul_inv_cancel, mul_one]
    · intro q
      refine Quot.inductionOn q (fun x => ?_)
      change Quot.mk (relConj f f) ((x * b₀⁻¹) * b₀) = Quot.mk (relConj f f) x
      rw [mul_assoc, inv_mul_cancel, mul_one]
  · let Φ : RelCl f g → RelCl g g :=
      Quot.lift (fun x => Quot.mk (relConj g g) (b₀ * x)) (by
        rintro x y ⟨a, rfl⟩
        apply Quot.sound
        refine ⟨a, ?_⟩
        have hinv_comm : b₀ * (f a)⁻¹ = (g a)⁻¹ * b₀ := by
          have h := hb₀ a⁻¹
          simpa only [map_inv] using h
        calc b₀ * ((f a)⁻¹ * x * g a) = (b₀ * (f a)⁻¹) * x * g a := by simp only [mul_assoc]
          _ = ((g a)⁻¹ * b₀) * x * g a := by rw [hinv_comm]
          _ = (g a)⁻¹ * (b₀ * x) * g a := by simp only [mul_assoc])
    let Ψ : RelCl g g → RelCl f g :=
      Quot.lift (fun x => Quot.mk (relConj f g) (b₀⁻¹ * x)) (by
        rintro x y ⟨a, rfl⟩
        apply Quot.sound
        refine ⟨a, ?_⟩
        have hinv_comm : b₀⁻¹ * (g a)⁻¹ = (f a)⁻¹ * b₀⁻¹ := by
          have h := hb₀inv a⁻¹
          simpa only [map_inv] using h
        calc b₀⁻¹ * ((g a)⁻¹ * x * g a) = (b₀⁻¹ * (g a)⁻¹) * x * g a := by simp only [mul_assoc]
          _ = ((f a)⁻¹ * b₀⁻¹) * x * g a := by rw [hinv_comm]
          _ = (f a)⁻¹ * (b₀⁻¹ * x) * g a := by simp only [mul_assoc])
    refine ⟨Φ, Ψ, fun _ => rfl, ?_, ?_⟩
    · intro q
      refine Quot.inductionOn q (fun x => ?_)
      change Quot.mk (relConj f g) (b₀⁻¹ * (b₀ * x)) = Quot.mk (relConj f g) x
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    · intro q
      refine Quot.inductionOn q (fun x => ?_)
      change Quot.mk (relConj g g) (b₀ * (b₀⁻¹ * x)) = Quot.mk (relConj g g) x
      rw [← mul_assoc, mul_inv_cancel, one_mul]

/-! ### Part 5: Universal Property (Twisted Class Functions) and Functoriality -/

private lemma part5_universal_and_functorial
    (G H K G' X : Type*) [Group G] [Group H] [Group K] [Group G']
    (f g : G →* H) (ψ : H →* K) (α : G' →* G) :
    (∀ χ : H → X,
      (∃ χ' : RelCl f g → X, ∀ b : H, χ' (Quot.mk _ b) = χ b) ↔
      (∀ (a : G) (b : H), χ (b * g a) = χ (f a * b))) ∧
    (∀ b : H, relCenter f g b → relCenter (ψ.comp f) (ψ.comp g) (ψ b)) ∧
    (∃ map : RelCl f g → RelCl (ψ.comp f) (ψ.comp g),
      ∀ b : H, map (Quot.mk _ b) = Quot.mk _ (ψ b)) ∧
    (∀ b : H, relCenter f g b → relCenter (f.comp α) (g.comp α) b) ∧
    (∃ proj : RelCl (f.comp α) (g.comp α) → RelCl f g,
      (∀ b : H, proj (Quot.mk _ b) = Quot.mk _ b) ∧ Function.Surjective proj) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro χ
    constructor
    · rintro ⟨χ', hχ'⟩ a b
      rw [← hχ' (b * g a), ← hχ' (f a * b)]
      congr 1
      apply (Quot.sound (r := relConj f g) _).symm
      refine ⟨a, ?_⟩
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
    · intro hinv
      refine ⟨Quot.lift χ (by
        rintro b₁ b₂ ⟨a, rfl⟩
        have h := hinv a ((f a)⁻¹ * b₁)
        have hcancel : f a * ((f a)⁻¹ * b₁) = b₁ := by
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        rw [hcancel] at h
        exact h.symm), fun _ => rfl⟩
  · intro b hb a
    calc ψ b * (ψ.comp f) a = ψ (b * f a) := (map_mul ψ b (f a)).symm
      _ = ψ (g a * b) := by rw [hb a]
      _ = (ψ.comp g) a * ψ b := map_mul ψ (g a) b
  · refine ⟨Quot.lift (fun b => Quot.mk (relConj (ψ.comp f) (ψ.comp g)) (ψ b)) (by
      rintro b₁ b₂ ⟨a, rfl⟩
      apply Quot.sound
      refine ⟨a, ?_⟩
      simp only [MonoidHom.comp_apply, map_mul, map_inv]), fun _ => rfl⟩
  · intro b hb a
    exact hb (α a)
  · let proj : RelCl (f.comp α) (g.comp α) → RelCl f g :=
      Quot.lift (fun b => Quot.mk (relConj f g) b) (by
        rintro b₁ b₂ ⟨a, rfl⟩
        exact Quot.sound ⟨α a, rfl⟩)
    refine ⟨proj, fun _ => rfl, ?_⟩
    intro q
    refine Quot.inductionOn q (fun b => ⟨Quot.mk _ b, rfl⟩)

/-! ### Part 6: Monoid Generalization and Exact Group Coincidence -/

private lemma part6_monoid_and_coincidence :
    (∀ (M N X : Type*) [Monoid M] [Monoid N] (f g h : M →* N),
      (∀ b c : N, relCenter f g b → relCenter g h c → relCenter f h (c * b)) ∧
      (∀ χ : N → X,
        (∃ χ' : MonoidRelCl f g → X, ∀ b : N, χ' (Quot.mk _ b) = χ b) ↔
        (∀ (a : M) (b : N), χ (f a * b) = χ (b * g a)))) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f g : G →* H) (x y : H),
      monoidRelConj f g x y ↔ relConj f g x y) := by
  constructor
  · intro M N X _ _ f g h
    refine ⟨fun _ _ hb hc => relCenter_comp hb hc, ?_⟩
    intro χ
    constructor
    · rintro ⟨χ', hχ'⟩ a b
      rw [← hχ' (f a * b), ← hχ' (b * g a)]
      congr 1
      exact Quot.sound (monoidRelConj.step ⟨a, b, rfl, rfl⟩)
    · intro hinv
      refine ⟨Quot.lift χ (by
        intro x y hxy
        induction hxy with
        | step hs =>
          rcases hs with ⟨a, b, rfl, rfl⟩
          exact hinv a b
        | refl _ => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂), fun _ => rfl⟩
  · intro G H _ _ f g x y
    have heqv := relConj_equivalence f g
    constructor
    · intro hxy
      induction hxy with
      | step hs =>
        rcases hs with ⟨a, b, rfl, rfl⟩
        refine ⟨a, ?_⟩
        simp only [← mul_assoc, inv_mul_cancel, one_mul]
      | refl z => exact heqv.refl z
      | symm _ ih => exact heqv.symm ih
      | trans _ _ ih₁ ih₂ => exact heqv.trans ih₁ ih₂
    · rintro ⟨a, rfl⟩
      apply monoidRelConj.step
      refine ⟨a, (f a)⁻¹ * x, ?_, rfl⟩
      rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem main_proof : type_of% @OMA.S_mo_471017.main :=
  ⟨part1_classical_recovery,
   part2_bitorsor_structure,
   part3_equiv_stab_duality,
   part4_torsor_transport,
   part5_universal_and_functorial,
   part6_monoid_and_coincidence⟩

end OMA.P_mo_471017

theorem OMA.solution : type_of% @OMA.S_mo_471017.main :=
  OMA.P_mo_471017.main_proof
