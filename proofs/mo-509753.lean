import OMAStatements.S_mo_509753
import Mathlib

-- Problem: mo-509753
-- Upstream: https://mathoverflow.net/questions/509753
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_509753

open OMA.S_mo_509753

private theorem product_X (n : ℕ) (w : Position n → Fin (n + 1))
    (s : Finset (Position n)) :
    (∏ i ∈ s, (MvPolynomial.X (w i) : MvPolynomial (Fin (n + 1)) ℕ)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (w i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul, one_mul]

private theorem coefficient_eq_card (n : ℕ) (c : Fin (n + 1) →₀ ℕ) :
    chernCoefficient n c = Nat.card (Word n c) := by
  classical
  have hexpand :
      ((∑ j : Fin (n + 1), MvPolynomial.X j) : MvPolynomial (Fin (n + 1)) ℕ) ^ (n + 1) =
        ∑ w : Position n → Fin (n + 1), ∏ i, MvPolynomial.X (w i) := by
    calc
      _ = ∏ _i : Position n, (∑ j : Fin (n + 1), MvPolynomial.X j) := by
        rw [Finset.prod_const, Finset.card_univ, ZMod.card]
      _ = _ := Fintype.prod_sum (fun (_ : Position n) (j : Fin (n + 1)) =>
        (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ))
  unfold chernCoefficient
  rw [hexpand, MvPolynomial.coeff_sum]
  simp only [product_X, MvPolynomial.coeff_monomial]
  change (∑ w : Position n → Fin (n + 1), if content n w = c then 1 else 0) = _
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private theorem word_weight {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n) (w : Word n c) :
    (∑ i, (w.val i).val) = n := by
  calc
    _ = ∑ j : Fin (n + 1), j.val * content n w.val j := by
      simp only [content, Finsupp.finsetSum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finsupp.single_apply, mul_ite]
    _ = ∑ j : Fin (n + 1), j.val * c j :=
      congrArg (fun d : Fin (n + 1) →₀ ℕ => ∑ j : Fin (n + 1), j.val * d j) w.property
    _ = n := hc

private theorem rotate_zero {n : ℕ} {c : Fin (n + 1) →₀ ℕ} (w : Word n c) :
    rotate n c 0 w = w := by
  apply Subtype.ext
  funext i
  change w.val (i + 0) = w.val i
  rw [add_zero]

private theorem rotate_rotate {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (k l : Position n) (w : Word n c) :
    rotate n c k (rotate n c l w) = rotate n c (k + l) w := by
  apply Subtype.ext
  funext i
  change w.val ((i + k) + l) = w.val (i + (k + l))
  rw [add_assoc]

private noncomputable def moment {n : ℕ} {c : Fin (n + 1) →₀ ℕ} (w : Word n c) :
    Position n :=
  ∑ i, i * ((w.val i).val : Position n)

private theorem moment_rotate {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (k : Position n) (w : Word n c) :
    moment (rotate n c k w) = moment w + k := by
  have hweight : (∑ i, ((w.val i).val : Position n)) = (n : Position n) := by
    rw [← Nat.cast_sum, word_weight hc w]
  have hmod : (n : Position n) + 1 = 0 := ZMod.natCast_self' n
  calc
    moment (rotate n c k w) =
        ∑ i : Position n, (i - k) * ((w.val i).val : Position n) := by
      have h := Equiv.sum_comp (Equiv.addRight k)
        (fun i : Position n => (i - k) * ((w.val i).val : Position n))
      change (∑ i : Position n, (i + k - k) * ((w.val (i + k)).val : Position n)) = _ at h
      simp only [add_sub_cancel_right] at h
      exact h
    _ = moment w - k * (n : Position n) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hweight, moment]
    _ = moment w + k := by
      linear_combination -k * hmod

private abbrev Slice (n : ℕ) (c : Fin (n + 1) →₀ ℕ) :=
  {w : Word n c // moment w = 0}

private noncomputable def normalize {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n) (w : Word n c) : Slice n c :=
  ⟨rotate n c (-moment w) w, by rw [moment_rotate hc, add_neg_cancel]⟩

private theorem normalize_rotate {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n) (k : Position n) (w : Word n c) :
    normalize hc (rotate n c k w) = normalize hc w := by
  apply Subtype.ext
  change rotate n c (-moment (rotate n c k w)) (rotate n c k w) =
    rotate n c (-moment w) w
  have hk : -(moment w + k) + k = -moment w := by abel
  rw [moment_rotate hc, rotate_rotate, hk]

private theorem normalize_slice {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n) (s : Slice n c) :
    normalize hc s.val = s := by
  apply Subtype.ext
  change rotate n c (-moment s.val) s.val = s.val
  rw [s.property, neg_zero, rotate_zero]

private theorem rotate_normalize {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n) (w : Word n c) :
    rotate n c (moment w) (normalize hc w).val = w := by
  change rotate n c (moment w) (rotate n c (-moment w) w) = w
  rw [rotate_rotate, add_neg_cancel, rotate_zero]

private noncomputable def wordEquiv {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n) :
    Position n × Slice n c ≃ Word n c where
  toFun p := rotate n c p.1 p.2.val
  invFun w := (moment w, normalize hc w)
  left_inv := by
    rintro ⟨k, s⟩
    apply Prod.ext
    · change moment (rotate n c k s.val) = k
      rw [moment_rotate hc, s.property, zero_add]
    · change normalize hc (rotate n c k s.val) = s
      rw [normalize_rotate, normalize_slice]
  right_inv := rotate_normalize hc

private theorem character_add {n : ℕ} (χ : Multiplicative (Position n) →* ℂˣ)
    (k l : Position n) :
    characterValue χ (k + l) = characterValue χ k * characterValue χ l := by
  exact congrArg (fun u : ℂˣ => (u : ℂ))
    (χ.map_mul (Multiplicative.ofAdd k) (Multiplicative.ofAdd l))

private theorem character_zero {n : ℕ} (χ : Multiplicative (Position n) →* ℂˣ) :
    characterValue χ 0 = 1 := by
  exact congrArg (fun u : ℂˣ => (u : ℂ)) χ.map_one

private noncomputable def characterEquiv {n : ℕ} {c : Fin (n + 1) →₀ ℕ}
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (χ : Multiplicative (Position n) →* ℂˣ) :
    characterSpace n c χ ≃ₗ[ℂ] (Slice n c → ℂ) where
  toFun f s := f.val s.val
  invFun g := ⟨fun w => characterValue χ (moment w) * g (normalize hc w), by
    intro k w
    change characterValue χ (moment (rotate n c k w)) * g (normalize hc (rotate n c k w)) =
      characterValue χ k * (characterValue χ (moment w) * g (normalize hc w))
    rw [moment_rotate hc, normalize_rotate, add_comm (moment w), character_add, mul_assoc]⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext w
    change characterValue χ (moment w) * f.val (normalize hc w).val = f.val w
    have hf : ∀ k v, f.val (rotate n c k v) = characterValue χ k * f.val v := f.property
    rw [← hf, rotate_normalize]
  right_inv := by
    intro g
    funext s
    change characterValue χ (moment s.val) * g (normalize hc s.val) = g s
    rw [s.property, character_zero, one_mul, normalize_slice]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_eq_finrank (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (χ : Multiplicative (Position n) →* ℂˣ) :
    chernCoefficient n c = (n + 1) * Module.finrank ℂ (characterSpace n c χ) := by
  classical
  let _ : Fintype (Slice n c) := Fintype.ofFinite _
  rw [coefficient_eq_card, ← Nat.card_congr (wordEquiv hc), Nat.card_prod,
    (characterEquiv hc χ).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card]

end OMA.Aux_mo_509753

theorem OMA.solution : type_of% @OMA.S_mo_509753.main := by
  exact OMA.Aux_mo_509753.coefficient_eq_finrank
