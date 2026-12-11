import OMAStatements.S_mo_509753

-- Crux: ∀ (n : ℕ) (c : Fin (n + 1) →₀ ℕ),
--   (∑ j : Fin (n + 1), j.val * c j) = n →
--   ∀ (k : Position n) (w : Word n c),
--     (∑ i : Position n, i * (((rotate n c k w).val i).val : Position n)) =
--       (∑ i : Position n, i * ((w.val i).val : Position n)) + k.

open scoped BigOperators
open OMA.S_mo_509753

namespace OMA

private theorem wordWeight (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (w : Word n c) :
    (∑ i : Position n, (w.val i).val) = n := by
  have count (j : Fin (n + 1)) :
      c j = ∑ i : Position n, if w.val i = j then 1 else 0 := by
    calc
      c j = content n w.val j :=
        congrArg (fun f : Fin (n + 1) →₀ ℕ => f j) w.property.symm
      _ = _ := by simp [content, Finsupp.single_apply]
  calc
    (∑ i : Position n, (w.val i).val) =
        ∑ i : Position n, ∑ j : Fin (n + 1), j.val * (if w.val i = j then 1 else 0) := by
      simp [mul_ite]
    _ = ∑ j : Fin (n + 1), j.val * c j := by
      rw [Finset.sum_comm]
      simp only [count, Finset.mul_sum]
    _ = n := h

private noncomputable def phase (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (w : Word n c) : Position n :=
  ∑ i : Position n, i * ((w.val i).val : Position n)

private theorem phase_rotate (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (k : Position n) (w : Word n c) :
    phase n c (rotate n c k w) = phase n c w + k := by
  have weight : (∑ i : Position n, ((w.val i).val : Position n)) = (n : Position n) := by
    rw [← Nat.cast_sum, wordWeight n c h w]
  have cast_n : (n : Position n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_self (n + 1))
  calc
    phase n c (rotate n c k w) =
        ∑ i : Position n, (i - k) * ((w.val i).val : Position n) := by
      simpa [phase, rotate] using
        (Equiv.sum_comp (Equiv.addRight k)
          (fun i : Position n => (i - k) * ((w.val i).val : Position n)))
    _ = phase n c w + k := by
      simp only [phase, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, weight, cast_n,
        mul_neg, mul_one, sub_neg_eq_add]

private theorem rotate_zero (n : ℕ) (c : Fin (n + 1) →₀ ℕ) (w : Word n c) :
    rotate n c 0 w = w := by
  apply Subtype.ext
  funext i
  change w.val (i + 0) = w.val i
  rw [add_zero]

private theorem rotate_add (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (k l : Position n) (w : Word n c) :
    rotate n c k (rotate n c l w) = rotate n c (k + l) w := by
  apply Subtype.ext
  funext i
  change w.val ((i + k) + l) = w.val (i + (k + l))
  rw [add_assoc]

private abbrev ZeroPhase (n : ℕ) (c : Fin (n + 1) →₀ ℕ) :=
  {w : Word n c // phase n c w = 0}

private noncomputable def normalize (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (w : Word n c) : ZeroPhase n c :=
  ⟨rotate n c (-phase n c w) w, by rw [phase_rotate n c h, add_neg_cancel]⟩

private theorem normalize_rotate (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (k : Position n) (w : Word n c) :
    normalize n c h (rotate n c k w) = normalize n c h w := by
  apply Subtype.ext
  change rotate n c (-phase n c (rotate n c k w)) (rotate n c k w) =
    rotate n c (-phase n c w) w
  rw [phase_rotate n c h, rotate_add]
  congr 1
  abel

private theorem normalize_zero (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (w : ZeroPhase n c) :
    normalize n c h w.val = w := by
  apply Subtype.ext
  change rotate n c (-phase n c w.val) w.val = w.val
  rw [w.property, neg_zero, rotate_zero]

private theorem rotate_normalize (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (w : Word n c) :
    rotate n c (phase n c w) (normalize n c h w).val = w := by
  change rotate n c (phase n c w) (rotate n c (-phase n c w) w) = w
  rw [rotate_add, add_neg_cancel, rotate_zero]

private noncomputable def wordEquiv (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) :
    Word n c ≃ Position n × ZeroPhase n c where
  toFun w := (phase n c w, normalize n c h w)
  invFun p := rotate n c p.1 p.2.val
  left_inv w := rotate_normalize n c h w
  right_inv p := by
    apply Prod.ext
    · change phase n c (rotate n c p.1 p.2.val) = p.1
      rw [phase_rotate n c h, p.2.property, zero_add]
    · change normalize n c h (rotate n c p.1 p.2.val) = p.2
      rw [normalize_rotate, normalize_zero]

private theorem character_add (n : ℕ) (χ : Multiplicative (Position n) →* ℂˣ)
    (k l : Position n) :
    characterValue χ (k + l) = characterValue χ k * characterValue χ l :=
  congrArg (fun u : ℂˣ => (u : ℂ)) (map_mul χ (Multiplicative.ofAdd k) (Multiplicative.ofAdd l))

private theorem character_zero (n : ℕ) (χ : Multiplicative (Position n) →* ℂˣ) :
    characterValue χ (0 : Position n) = 1 :=
  congrArg (fun u : ℂˣ => (u : ℂ)) (map_one χ)

private noncomputable def characterEquiv (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (h : (∑ j : Fin (n + 1), j.val * c j) = n) (χ : Multiplicative (Position n) →* ℂˣ) :
    characterSpace n c χ ≃ₗ[ℂ] (ZeroPhase n c → ℂ) where
  toFun f w := f.val w.val
  invFun g := ⟨fun w => characterValue χ (phase n c w) * g (normalize n c h w), by
    intro k w
    change characterValue χ (phase n c (rotate n c k w)) *
        g (normalize n c h (rotate n c k w)) =
      characterValue χ k * (characterValue χ (phase n c w) * g (normalize n c h w))
    rw [phase_rotate n c h, normalize_rotate, character_add]
    ac_rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    have hf := f.property (phase n c w) (normalize n c h w).val
    rw [rotate_normalize] at hf
    exact hf.symm
  right_inv g := by
    funext w
    change characterValue χ (phase n c w.val) * g (normalize n c h w.val) = g w
    rw [normalize_zero, w.property, character_zero, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coefficient_card (n : ℕ) (c : Fin (n + 1) →₀ ℕ) [Fintype (Word n c)] :
    chernCoefficient n c = Fintype.card (Word n c) := by
  classical
  have hpow :
      ((∑ j : Fin (n + 1), MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ) ^ (n + 1)) =
        ∏ _ : Position n, ∑ j : Fin (n + 1), MvPolynomial.X j := by
    rw [Finset.prod_const, Finset.card_univ, ZMod.card]
  have hprod (w : Position n → Fin (n + 1)) :
      (∏ i : Position n, MvPolynomial.X (w i)) =
        MvPolynomial.monomial (content n w) (1 : ℕ) := by
    have part (s : Finset (Position n)) :
        (∏ i ∈ s, MvPolynomial.X (w i)) =
          MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (w i) 1) (1 : ℕ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul, one_mul]
    exact part Finset.univ
  calc
    chernCoefficient n c = ∑ w : Position n → Fin (n + 1), if content n w = c then 1 else 0 := by
      unfold chernCoefficient
      rw [hpow, Fintype.prod_sum (fun (_ : Position n) (j : Fin (n + 1)) =>
        (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)), MvPolynomial.coeff_sum]
      simp_rw [hprod, MvPolynomial.coeff_monomial]
    _ = Fintype.card (Word n c) := by
      rw [Fintype.card_subtype, ← Finset.sum_filter]
      simp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_509753.main := by
  intro n c h χ
  letI : Fintype (Word n c) := Fintype.ofFinite _
  letI : Fintype (OMA.ZeroPhase n c) := Fintype.ofFinite _
  rw [OMA.coefficient_card, Fintype.card_congr (OMA.wordEquiv n c h), Fintype.card_prod, ZMod.card,
    (OMA.characterEquiv n c h χ).finrank_eq, Module.finrank_fintype_fun_eq_card]
