import OMAStatements.S_mo_86861

/-!
# Proof of OMA.S_mo_86861.main

Every negation-normal-form ring condition `c : Cond V` over `ℚ` is equivalent to the
vanishing of a single integer polynomial with existentially quantified auxiliary variables
over `ℚ`:
- `.zero q`: uses `q` with empty auxiliary variables;
- `.nonzero q`: Rabinowitsch trick `q * w - 1 = 0`;
- `.conj a b`: sum of squares `p₁² + p₂² = 0` in the formally real field `ℚ`;
- `.disj a b`: product `p₁ * p₂ = 0` in the integral domain `ℚ`.
Applying this transformation to the formulas in both parts yields the required polynomials.
-/

namespace OMA.P_mo_86861

open OMA.S_mo_86861

private lemma val_add {V : Type} (p q : RPoly V) (x : V → ℚ) :
    val (p + q) x = val p x + val q x :=
  map_add (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x) p q

private lemma val_sub {V : Type} (p q : RPoly V) (x : V → ℚ) :
    val (p - q) x = val p x - val q x :=
  map_sub (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x) p q

private lemma val_mul {V : Type} (p q : RPoly V) (x : V → ℚ) :
    val (p * q) x = val p x * val q x :=
  map_mul (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x) p q

private lemma val_pow {V : Type} (p : RPoly V) (n : ℕ) (x : V → ℚ) :
    val (p ^ n) x = val p x ^ n :=
  map_pow (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x) p n

private lemma val_one {V : Type} (x : V → ℚ) :
    val (1 : RPoly V) x = 1 :=
  map_one (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x)

private lemma val_X {V : Type} (v : V) (y : V → ℚ) :
    val (MvPolynomial.X v : RPoly V) y = y v := by
  simp [val]

private lemma val_rename {V U : Type} (f : V → U) (p : RPoly V) (y : U → ℚ) :
    val (MvPolynomial.rename f p) y = val p (y ∘ f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [val]
  | add p q hp hq =>
    rw [map_add, val_add, hp, hq, val_add]
  | mul_X p v hp =>
    rw [map_mul, MvPolynomial.rename_X, val_mul, val_mul, hp, val_X, val_X]
    rfl

private lemma val_rename_inl {V W₁ W₂ : Type} (p : RPoly (V ⊕ W₁))
    (x : V → ℚ) (w : (W₁ ⊕ W₂) → ℚ) :
    val (MvPolynomial.rename (Sum.map id Sum.inl) p) (Sum.elim x w) =
      val p (Sum.elim x (w ∘ Sum.inl)) := by
  rw [val_rename]
  congr 1
  funext v
  cases v <;> rfl

private lemma val_rename_inr {V W₁ W₂ : Type} (p : RPoly (V ⊕ W₂))
    (x : V → ℚ) (w : (W₁ ⊕ W₂) → ℚ) :
    val (MvPolynomial.rename (Sum.map id Sum.inr) p) (Sum.elim x w) =
      val p (Sum.elim x (w ∘ Sum.inr)) := by
  rw [val_rename]
  congr 1
  funext v
  cases v <;> rfl

private lemma cond_to_poly {V : Type} (c : Cond V) :
    ∃ (W : Type) (_ : Fintype W) (p : RPoly (V ⊕ W)),
      ∀ x : V → ℚ, holds c x ↔ ∃ w : W → ℚ, val p (Sum.elim x w) = 0 := by
  induction c with
  | zero q =>
    refine ⟨Empty, inferInstance, MvPolynomial.rename Sum.inl q, fun x => ?_⟩
    have hval : ∀ w : Empty → ℚ, val (MvPolynomial.rename Sum.inl q) (Sum.elim x w) = val q x :=
      fun w => by rw [val_rename]; rfl
    constructor
    · intro hq
      exact ⟨Empty.elim, by rw [hval]; exact hq⟩
    · rintro ⟨w, hw⟩
      rw [hval] at hw
      exact hw
  | nonzero q =>
    let p : RPoly (V ⊕ Unit) := MvPolynomial.rename Sum.inl q * MvPolynomial.X (Sum.inr ()) - 1
    refine ⟨Unit, inferInstance, p, fun x => ?_⟩
    have hval : ∀ w : Unit → ℚ, val p (Sum.elim x w) = val q x * w () - 1 := fun w => by
      dsimp [p]
      rw [val_sub, val_mul, val_one, val_rename, val_X]
      rfl
    constructor
    · intro hnz
      refine ⟨fun _ => (val q x)⁻¹, ?_⟩
      rw [hval, mul_inv_cancel₀ hnz, sub_self]
    · rintro ⟨w, hw⟩ hz
      rw [hval, hz, zero_mul, zero_sub] at hw
      norm_num at hw
  | conj a b iha ihb =>
    obtain ⟨W₁, _, p₁, hp₁⟩ := iha
    obtain ⟨W₂, _, p₂, hp₂⟩ := ihb
    let p₁' : RPoly (V ⊕ (W₁ ⊕ W₂)) := MvPolynomial.rename (Sum.map id Sum.inl) p₁
    let p₂' : RPoly (V ⊕ (W₁ ⊕ W₂)) := MvPolynomial.rename (Sum.map id Sum.inr) p₂
    refine ⟨W₁ ⊕ W₂, inferInstance, p₁' ^ 2 + p₂' ^ 2, fun x => ?_⟩
    have hval : ∀ w : (W₁ ⊕ W₂) → ℚ,
        val (p₁' ^ 2 + p₂' ^ 2) (Sum.elim x w) =
          val p₁ (Sum.elim x (w ∘ Sum.inl)) ^ 2 + val p₂ (Sum.elim x (w ∘ Sum.inr)) ^ 2 :=
      fun w => by
        rw [val_add, val_pow, val_pow]
        dsimp [p₁', p₂']
        rw [val_rename_inl, val_rename_inr]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨w₁, hw₁⟩ := (hp₁ x).mp ha
      obtain ⟨w₂, hw₂⟩ := (hp₂ x).mp hb
      refine ⟨Sum.elim w₁ w₂, ?_⟩
      rw [hval]
      have hl : Sum.elim w₁ w₂ ∘ Sum.inl = w₁ := rfl
      have hr : Sum.elim w₁ w₂ ∘ Sum.inr = w₂ := rfl
      rw [hl, hr, hw₁, hw₂]
      norm_num
    · rintro ⟨w, hw⟩
      rw [hval] at hw
      have hsq1 : val p₁ (Sum.elim x (w ∘ Sum.inl)) = 0 := by
        nlinarith [sq_nonneg (val p₁ (Sum.elim x (w ∘ Sum.inl))),
          sq_nonneg (val p₂ (Sum.elim x (w ∘ Sum.inr)))]
      have hsq2 : val p₂ (Sum.elim x (w ∘ Sum.inr)) = 0 := by
        nlinarith [sq_nonneg (val p₁ (Sum.elim x (w ∘ Sum.inl))),
          sq_nonneg (val p₂ (Sum.elim x (w ∘ Sum.inr)))]
      exact ⟨(hp₁ x).mpr ⟨w ∘ Sum.inl, hsq1⟩, (hp₂ x).mpr ⟨w ∘ Sum.inr, hsq2⟩⟩
  | disj a b iha ihb =>
    obtain ⟨W₁, _, p₁, hp₁⟩ := iha
    obtain ⟨W₂, _, p₂, hp₂⟩ := ihb
    let p₁' : RPoly (V ⊕ (W₁ ⊕ W₂)) := MvPolynomial.rename (Sum.map id Sum.inl) p₁
    let p₂' : RPoly (V ⊕ (W₁ ⊕ W₂)) := MvPolynomial.rename (Sum.map id Sum.inr) p₂
    refine ⟨W₁ ⊕ W₂, inferInstance, p₁' * p₂', fun x => ?_⟩
    have hval : ∀ w : (W₁ ⊕ W₂) → ℚ,
        val (p₁' * p₂') (Sum.elim x w) =
          val p₁ (Sum.elim x (w ∘ Sum.inl)) * val p₂ (Sum.elim x (w ∘ Sum.inr)) :=
      fun w => by
        rw [val_mul]
        dsimp [p₁', p₂']
        rw [val_rename_inl, val_rename_inr]
    constructor
    · rintro (ha | hb)
      · obtain ⟨w₁, hw₁⟩ := (hp₁ x).mp ha
        refine ⟨Sum.elim w₁ (fun _ => 0), ?_⟩
        rw [hval]
        have hl : Sum.elim w₁ (fun _ : W₂ => (0 : ℚ)) ∘ Sum.inl = w₁ := rfl
        rw [hl, hw₁, zero_mul]
      · obtain ⟨w₂, hw₂⟩ := (hp₂ x).mp hb
        refine ⟨Sum.elim (fun _ => 0) w₂, ?_⟩
        rw [hval]
        have hr : Sum.elim (fun _ : W₁ => (0 : ℚ)) w₂ ∘ Sum.inr = w₂ := rfl
        rw [hr, hw₂, mul_zero]
    · rintro ⟨w, hw⟩
      rw [hval, mul_eq_zero] at hw
      rcases hw with hw1 | hw2
      · exact Or.inl ((hp₁ x).mpr ⟨w ∘ Sum.inl, hw1⟩)
      · exact Or.inr ((hp₂ x).mpr ⟨w ∘ Sum.inr, hw2⟩)

end OMA.P_mo_86861

open OMA.S_mo_86861 OMA.P_mo_86861 in
theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
  constructor
  · intro n c hc
    obtain ⟨W, hW, p, hp⟩ := cond_to_poly c
    refine ⟨W, hW, p, fun t => ?_⟩
    rw [hc t, not_not]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (hp _).mp hu⟩
    · rintro ⟨u, w, hw⟩
      exact ⟨u, (hp _).mpr ⟨w, hw⟩⟩
  · intro n m c hc
    obtain ⟨W, hW, p, hp⟩ := cond_to_poly c
    refine ⟨W, hW, p, fun t => ?_⟩
    rw [hc t]
    simp only [hp]
