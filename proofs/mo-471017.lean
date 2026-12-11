import OMAStatements.S_mo_471017

namespace OMA.S_mo_471017

private theorem centerComp {M N : Type*} [Monoid M] [Monoid N] {f g h : M →* N}
    {b c : N} (hb : relCenter f g b) (hc : relCenter g h c) :
    relCenter f h (c * b) := by
  intro a
  rw [mul_assoc, hb a, ← mul_assoc, hc a, mul_assoc]

private theorem centerInv {G H : Type*} [Group G] [Group H] {f g : G →* H}
    {b : H} (hb : relCenter f g b) : relCenter g f b⁻¹ := by
  intro a
  calc
    b⁻¹ * g a = b⁻¹ * ((g a * b) * b⁻¹) := by rw [mul_inv_cancel_right]
    _ = b⁻¹ * ((b * f a) * b⁻¹) := by rw [← hb a]
    _ = f a * b⁻¹ := by rw [← mul_assoc, inv_mul_cancel_left]

private def twist {G H : Type*} [Group G] [Group H] (f g : G →* H) (a : G) (x : H) : H :=
  (f a)⁻¹ * x * g a

private theorem twistOne {G H : Type*} [Group G] [Group H] (f g : G →* H) (x : H) :
    twist f g 1 x = x := by
  unfold twist
  rw [map_one, map_one, mul_one]
  simpa only [one_mul] using inv_mul_cancel_left (1 : H) x

private theorem twistMul {G H : Type*} [Group G] [Group H] (f g : G →* H)
    (a c : G) (x : H) : twist f g (a * c) x = twist f g c (twist f g a x) := by
  simp [twist, map_mul, mul_inv_rev, mul_assoc]

private theorem twistInv {G H : Type*} [Group G] [Group H] (f g : G →* H)
    (a : G) (x : H) : twist f g a⁻¹ (twist f g a x) = x := by
  rw [← twistMul]
  rw [mul_inv_cancel, twistOne]

private theorem conjEquivalence {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    Equivalence (relConj f g) where
  refl x := ⟨1, (twistOne f g x).symm⟩
  symm := by
    rintro x y ⟨a, rfl⟩
    exact ⟨a⁻¹, (twistInv f g a x).symm⟩
  trans := by
    rintro x y z ⟨a, rfl⟩ ⟨c, rfl⟩
    exact ⟨a * c, (twistMul f g a c x).symm⟩

private theorem conjStep {G H : Type*} [Group G] [Group H] (f g : G →* H)
    (a : G) (b : H) : relConj f g (f a * b) (b * g a) :=
  ⟨a, by rw [inv_mul_cancel_left]⟩

private def rightTransport {G H : Type*} [Group G] [Group H] {f g h : G →* H}
    {t : H} (ht : relCenter h g t) : RelCl f g → RelCl f h :=
  Quot.lift (fun x => Quot.mk _ (x * t)) (by
    rintro x y ⟨a, rfl⟩
    apply Quot.sound
    refine ⟨a, ?_⟩
    simp only [mul_assoc, ht a])

private def leftTransport {G H : Type*} [Group G] [Group H] {f g h : G →* H}
    {t : H} (ht : relCenter f h t) : RelCl f g → RelCl h g :=
  Quot.lift (fun x => Quot.mk _ (t * x)) (by
    rintro x y ⟨a, rfl⟩
    apply Quot.sound
    refine ⟨a, ?_⟩
    have hs : t * (f a)⁻¹ = (h a)⁻¹ * t := by
      simpa only [map_inv] using ht a⁻¹
    change t * ((f a)⁻¹ * x * g a) = (h a)⁻¹ * (t * x) * g a
    calc
      _ = (t * (f a)⁻¹) * x * g a := by simp only [mul_assoc]
      _ = _ := by simp only [hs, mul_assoc])

private theorem monoidStep {M N : Type*} [Monoid M] [Monoid N] (f g : M →* N)
    (a : M) (b : N) : monoidRelConj f g (f a * b) (b * g a) :=
  .step ⟨a, b, rfl, rfl⟩

end OMA.S_mo_471017

open OMA.S_mo_471017 in
theorem OMA.solution : type_of% @OMA.S_mo_471017.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ b b₁ b₂
    exact ⟨⟨fun h a => (h a).symm, fun h a => (h a).symm⟩, Iff.rfl, fun _ => Iff.rfl⟩
  · intro G H _ _ f g h
    refine ⟨fun _ _ => centerComp, ?_, ?_, ?_⟩
    · intro b
      refine ⟨centerInv, fun hb => ?_⟩
      simpa only [inv_inv] using centerInv hb
    · intro b₁ b₂ hb₁ hb₂
      exact ⟨centerComp hb₂ (centerInv hb₁), centerComp (centerInv hb₂) hb₁⟩
    · constructor
      · intro h₁
        apply MonoidHom.ext
        intro a
        simpa only [one_mul, mul_one] using h₁ a
      · rintro rfl a
        simp
  · intro G H _ _ f g
    refine ⟨conjEquivalence f g, ?_, ?_⟩
    · intro b
      refine ⟨twistOne f g b, ?_, ?_⟩
      · intro a c ha hc
        change twist f g a b = b at ha
        change twist f g c b = b at hc
        change twist f g (a * c) b = b
        rw [twistMul, ha, hc]
      · intro a ha
        change twist f g a b = b at ha
        change twist f g a⁻¹ b = b
        simpa only [ha] using twistInv f g a b
    · intro b
      constructor
      · rintro hb _ ⟨a, rfl⟩
        rw [mul_assoc, hb a, inv_mul_cancel_left]
      · intro hb a
        have ha := hb ((f a)⁻¹ * b * g a) ⟨a, rfl⟩
        calc
          b * g a = f a * ((f a)⁻¹ * b * g a) := by
            rw [← mul_assoc, mul_inv_cancel_left]
          _ = f a * b := by rw [ha]
  · intro G H _ _ f g t ht
    have hi := centerInv ht
    constructor
    · refine ⟨rightTransport ht, rightTransport hi, fun _ => rfl, ?_, ?_⟩
      · intro q
        refine Quot.inductionOn q (fun x => ?_)
        change Quot.mk (relConj f g) (x * t * t⁻¹) = Quot.mk _ x
        rw [mul_inv_cancel_right]
      · intro q
        refine Quot.inductionOn q (fun x => ?_)
        change Quot.mk (relConj f f) (x * t⁻¹ * t) = Quot.mk _ x
        rw [inv_mul_cancel_right]
    · refine ⟨leftTransport ht, leftTransport hi, fun _ => rfl, ?_, ?_⟩
      · intro q
        refine Quot.inductionOn q (fun x => ?_)
        change Quot.mk (relConj f g) (t⁻¹ * (t * x)) = Quot.mk _ x
        rw [inv_mul_cancel_left]
      · intro q
        refine Quot.inductionOn q (fun x => ?_)
        change Quot.mk (relConj g g) (t * (t⁻¹ * x)) = Quot.mk _ x
        rw [mul_inv_cancel_left]
  · intro G H K G' X _ _ _ _ f g ψ α
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro χ
      constructor
      · rintro ⟨χ', hχ'⟩ a b
        calc
          χ (b * g a) = χ' (Quot.mk _ (b * g a)) := (hχ' _).symm
          _ = χ' (Quot.mk _ (f a * b)) :=
            congrArg χ' (Quot.sound (conjStep f g a b)).symm
          _ = χ (f a * b) := hχ' _
      · intro hχ
        refine ⟨Quot.lift χ ?_, fun _ => rfl⟩
        rintro x y ⟨a, rfl⟩
        simpa only [mul_inv_cancel_left] using (hχ a ((f a)⁻¹ * x)).symm
    · intro b hb a
      simpa only [MonoidHom.comp_apply, map_mul] using congrArg (fun x => ψ x) (hb a)
    · refine ⟨Quot.lift (fun b => Quot.mk _ (ψ b)) ?_, fun _ => rfl⟩
      rintro x y ⟨a, rfl⟩
      apply Quot.sound
      refine ⟨a, ?_⟩
      simp only [MonoidHom.comp_apply, map_mul, map_inv]
    · intro b hb a
      exact hb (α a)
    · let proj : RelCl (f.comp α) (g.comp α) → RelCl f g :=
        Quot.lift (fun b => Quot.mk _ b) (by
          rintro x y ⟨a, ha⟩
          exact Quot.sound ⟨α a, ha⟩)
      refine ⟨proj, fun _ => rfl, ?_⟩
      intro q
      exact Quot.inductionOn q (fun b => ⟨Quot.mk _ b, rfl⟩)
  · constructor
    · intro M N X _ _ f g h
      refine ⟨fun _ _ => centerComp, ?_⟩
      intro χ
      constructor
      · rintro ⟨χ', hχ'⟩ a b
        calc
          χ (f a * b) = χ' (Quot.mk _ (f a * b)) := (hχ' _).symm
          _ = χ' (Quot.mk _ (b * g a)) :=
            congrArg χ' (Quot.sound (monoidStep f g a b))
          _ = χ (b * g a) := hχ' _
      · intro hχ
        refine ⟨Quot.lift χ ?_, fun _ => rfl⟩
        intro x y hxy
        induction hxy with
        | step hs =>
          rcases hs with ⟨a, b, rfl, rfl⟩
          exact hχ a b
        | refl => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro G H _ _ f g x y
      have he := conjEquivalence f g
      constructor
      · intro hxy
        induction hxy with
        | step hs =>
          rcases hs with ⟨a, b, rfl, rfl⟩
          exact conjStep f g a b
        | refl => exact he.refl _
        | symm _ ih => exact he.symm ih
        | trans _ _ ih₁ ih₂ => exact he.trans ih₁ ih₂
      · rintro ⟨a, rfl⟩
        exact .step ⟨a, (f a)⁻¹ * x, (mul_inv_cancel_left _ _).symm, rfl⟩
