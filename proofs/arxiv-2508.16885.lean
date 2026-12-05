import OMAStatements.S_arxiv_2508_16885

/-!
The curve y² = x⁸ + 1 has 8, 92, and 344 points over the first three
extensions of F₇. Its three Weil pairs over F₇ have trace zero. Squaring
the roots makes all three linear coefficients equal to 14 over F₄₉.
-/

open Polynomial Complex
open scoped BigOperators ComplexConjugate

noncomputable section

namespace SupersingularCounterexample

open OMA.S_arxiv_2508_16885

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def curve : (ZMod 7)[X] := X ^ 8 - C (-1)

private abbrev Affine (K : Type) [Field K] :=
  {pt : K × K // pt.2 ^ 2 = pt.1 ^ 8 + 1}

private abbrev Hyperbola (K : Type) [Field K] :=
  {pt : K × K // pt.2 ^ 2 = pt.1 ^ 2 + 1}

private def hyperbolaEquiv (K : Type) [Field K] (h₂ : (2 : K) ≠ 0) :
    Hyperbola K ≃ Kˣ where
  toFun p := Units.mk0 (p.1.2 - p.1.1) (by
    have hp : (p.1.2 - p.1.1) * (p.1.2 + p.1.1) = 1 := by linear_combination p.2
    intro h
    simp [h] at hp)
  invFun u := ⟨⟨((↑u⁻¹ : K) - ↑u) / 2, ((↑u⁻¹ : K) + ↑u) / 2⟩, by
    have hu : (↑u : K) * ↑u⁻¹ = 1 := Units.mul_inv u
    dsimp
    field_simp
    linear_combination 4 * hu⟩
  left_inv p := by
    have hp : (p.1.2 - p.1.1) * (p.1.2 + p.1.1) = 1 := by linear_combination p.2
    have hn : (p.1.2 - p.1.1) ≠ 0 := by intro h; simp [h] at hp
    have hInv : (p.1.2 - p.1.1)⁻¹ = p.1.2 + p.1.1 := by
      apply inv_eq_of_mul_eq_one_right
      exact hp
    apply Subtype.ext
    apply Prod.ext <;> simp only [Units.val_inv_eq_inv_val, Units.val_mk0] <;>
      rw [hInv] <;> field_simp <;> ring
  right_inv u := by
    apply Units.ext
    dsimp
    field_simp
    ring

private def moveX {K : Type} [Field K] (e : K ≃ K) (he : ∀ x, (e x) ^ 2 = x ^ 8) :
    Affine K ≃ Hyperbola K where
  toFun p := ⟨⟨e p.1.1, p.1.2⟩, by simpa only [he] using p.2⟩
  invFun p := ⟨⟨e.symm p.1.1, p.1.2⟩, by
    rw [← he, Equiv.apply_symm_apply]
    exact p.2⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

private theorem affine_odd (K : Type) [Field K] [Fintype K] [CharP K 7]
    (hc : Fintype.card K = 7 ∨ Fintype.card K = 343) :
    Nat.card (Affine K) = Nat.card K - 1 := by
  have h₂ : (2 : K) ≠ 0 := by
    exact_mod_cast ((CharP.cast_eq_zero_iff K 7 2).not.mpr (by decide))
  suffices ∃ e : K ≃ K, ∀ x, (e x) ^ 2 = x ^ 8 by
    obtain ⟨e, he⟩ := this
    calc
      _ = Nat.card Kˣ := Nat.card_congr ((moveX e he).trans (hyperbolaEquiv K h₂))
      _ = _ := Nat.card_units K
  rcases hc with hc | hc
  · refine ⟨Equiv.refl K, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have h := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hc] at h
      change x ^ 6 = 1 at h
      change x ^ 2 = x ^ 8
      calc
        x ^ 2 = x ^ 2 * x ^ 6 := by rw [h, mul_one]
        _ = _ := (pow_add x 2 6).symm
  · have hF (x : K) (hx : x ≠ 0) : x ^ 342 = 1 := by
      simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
    have hinv (x : K) : x ^ (175 * 43) = x := by
      by_cases hx : x = 0
      · simp [hx]
      · change x ^ (1 + 342 * 22) = x
        rw [pow_add, pow_mul, hF x hx, one_pow, pow_one, mul_one]
    refine ⟨{ toFun := fun x => x ^ 175
              invFun := fun x => x ^ 43
              left_inv := fun x => by dsimp; rw [← pow_mul]; exact hinv x
              right_inv := fun x => by dsimp; rw [← pow_mul]; exact hinv x }, ?_⟩
    intro x
    change (x ^ 175) ^ 2 = x ^ 8
    by_cases hx : x = 0
    · simp [hx]
    rw [← pow_mul]
    change x ^ (8 + 342) = x ^ 8
    rw [pow_add, hF x hx, mul_one]

private theorem card_squares (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (a : K) (ha : IsSquare a) :
    Nat.card {y : K // y ^ 2 = a} = if a = 0 then 1 else 2 := by
  classical
  have h := quadraticChar_card_sqrts hchar a
  rw [Set.toFinset_card] at h
  rw [Nat.card_eq_fintype_card]
  by_cases hz : a = 0
  · subst a
    simpa using h
  · rw [(quadraticChar_one_iff_isSquare hz).mpr ha] at h
    simp [hz]
    exact_mod_cast h

private theorem affine_49 (K : Type) [Field K] [Fintype K] [CharP K 7]
    (hc : Fintype.card K = 49) : Nat.card (Affine K) = 90 := by
  classical
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K 7]; decide
  have hF (x : K) (hx : x ≠ 0) : x ^ 48 = 1 := by
    simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
  have sq (x : K) : IsSquare (x ^ 8 + 1) := by
    by_cases hz : x ^ 8 + 1 = 0
    · simp [hz]
    have hfix : (x ^ 8 + 1) ^ 7 = x ^ 8 + 1 := by
      rw [add_pow_char _ _ 7, one_pow, ← pow_mul]
      by_cases hx : x = 0
      · simp [hx]
      change x ^ (8 + 48) + 1 = _
      rw [pow_add, hF x hx, mul_one]
    have h6 : (x ^ 8 + 1) ^ 6 = 1 := by
      apply mul_left_cancel₀ hz
      rw [mul_one, ← pow_succ']
      exact hfix
    rw [FiniteField.isSquare_iff hchar hz, hc]
    change (x ^ 8 + 1) ^ (6 * 4) = 1
    rw [pow_mul, h6, one_pow]
  let g : K[X] := X ^ 8 - C (-1)
  have hdeg : g.natDegree = 8 := natDegree_X_pow_sub_C
  have hg : g ≠ 0 := by intro h; simp [h] at hdeg
  have hgsep : g.Separable :=
    separable_X_pow_sub_C' 7 8 (-1) (by decide) (neg_ne_zero.mpr one_ne_zero)
  have hsp : (X ^ 49 - X : K[X]).Splits := by
    simpa [Nat.card_eq_fintype_card, hc] using
      (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
  have hn : (X ^ 49 - X : K[X]) ≠ 0 := by
    intro h
    have he := congrArg (fun p : K[X] => p.coeff 49) h
    norm_num [coeff_sub, coeff_X_pow, coeff_X] at he
  have hgdvd : g ∣ (X ^ 49 - X : K[X]) := by
    refine ⟨X * (X ^ 40 - X ^ 32 + X ^ 24 - X ^ 16 + X ^ 8 - 1), ?_⟩
    simp [g]
    ring
  have hroots : Fintype.card {x : K // x ^ 8 + 1 = 0} = 8 := by
    have h := card_rootSet_eq_natDegree (K := K) hgsep (by simpa using hsp.of_dvd hn hgdvd)
    rw [hdeg] at h
    let iso : {x : K // x ^ 8 + 1 = 0} ≃ g.rootSet K :=
      Equiv.subtypeEquivRight (fun x => by
        rw [mem_rootSet_of_ne hg]
        simp [g])
    exact (Fintype.card_congr iso).trans h
  let S := Finset.univ.filter (fun x : K => x ^ 8 + 1 = 0)
  have hS : S.card = 8 := by
    exact (Fintype.card_of_subtype (p := fun x : K => x ^ 8 + 1 = 0) S
      (by simp [S])).symm.trans hroots
  let iso : Affine K ≃ Σ x : K, {y : K // y ^ 2 = x ^ 8 + 1} :=
    { toFun := fun a => ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr iso, Nat.card_sigma]
  simp_rw [card_squares K hchar _ (sq _)]
  rw [Finset.sum_ite]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset K)) (fun x => x ^ 8 + 1 = 0)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hc] at *
  change S.card + _ = _ at hcompl
  change S.card + _ = _
  omega

private theorem point_formula (E : Type) [Field E] [Fintype E] [Algebra (ZMod 7) E]
    [CharP E 7] : pointCount (ZMod 7) E curve = Nat.card (Affine E) + 2 := by
  have hd : curve.natDegree = 8 := natDegree_X_pow_sub_C
  have hl : curve.leadingCoeff = 1 := leadingCoeff_X_pow_sub_C (by decide)
  have hchar : ringChar E ≠ 2 := by rw [ringChar.eq E 7]; decide
  classical
  unfold pointCount
  simp only [hd, show ¬ (8 : ℕ) = 7 by decide, if_false, hl, map_one]
  congr 1
  · apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x => by simp [curve])
  · rw [card_squares E hchar 1 (by exact ⟨1, by simp⟩), if_neg (one_ne_zero (α := E))]

private def w : Fin 3 → ℂ := fun _ => (↑(Real.sqrt 7) : ℂ) * I

private theorem sqrt_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

private theorem conj_w (i : Fin 3) : conj (w i) = -(w i) := by
  simp [w]

private theorem w_sq (i : Fin 3) : (w i) ^ 2 = -7 := by
  unfold w
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sqrt_sq]
  norm_num

private theorem w_norm (i : Fin 3) : normSq (w i) = 7 := by
  rw [w, normSq_mul, normSq_I, mul_one, normSq_ofReal, ← pow_two, sqrt_sq]

private theorem power_one : powerSum w 1 = 0 := by simp [powerSum, conj_w]

private theorem power_two : powerSum w 2 = -42 := by
  norm_num [powerSum, conj_w, w_sq, Fin.sum_univ_three]

private theorem power_three : powerSum w 3 = 0 := by
  simp [powerSum, conj_w, pow_succ]

end SupersingularCounterexample

open OMA.S_arxiv_2508_16885 SupersingularCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro h
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fintype (GaloisField 7 2) := Fintype.ofFinite _
  let _ : Fintype (GaloisField 7 3) := Fintype.ofFinite _
  have hf : Nat.card (ZMod 7) = 7 := by simp [Nat.card_eq_fintype_card]
  have h₂ : Nat.card (GaloisField 7 2) = 49 := by
    simpa using GaloisField.card 7 (n := 2) (by decide)
  have h₃ : Nat.card (GaloisField 7 3) = 343 := by
    simpa using GaloisField.card 7 (n := 3) (by decide)
  have hc₁ : pointCount (ZMod 7) (ZMod 7) curve = 8 := by
    rw [point_formula, affine_odd (ZMod 7) (Or.inl (ZMod.card 7)), hf]
  have hc₂ : pointCount (ZMod 7) (GaloisField 7 2) curve = 92 := by
    rw [point_formula, affine_49 _ (by simpa [Nat.card_eq_fintype_card] using h₂)]
  have hc₃ : pointCount (ZMod 7) (GaloisField 7 3) curve = 344 := by
    rw [point_formula, affine_odd _ (Or.inr (by simpa [Nat.card_eq_fintype_card] using h₃)), h₃]
  have hsep : curve.Separable :=
    separable_X_pow_sub_C' 7 8 (-1) (by decide) (neg_ne_zero.mpr one_ne_zero)
  have hd : curve.natDegree = 8 := natDegree_X_pow_sub_C
  let a : Fin 3 → ℤ := fun _ => 14
  apply h (ZMod 7) (GaloisField 7 2) (GaloisField 7 3) 7 1 2
    (by decide) (by decide) (by decide) (by decide)
    (by simp [hf]) (by rw [hf, h₂] <;> decide) (by rw [hf, h₃] <;> decide)
    curve hsep (.inr hd) w (by simpa [hf] using w_norm)
    (by norm_num [power_one, hf, hc₁]) (by norm_num [power_two, hf, hc₂])
    (by norm_num [power_three, hf, hc₃]) a (fun _ _ _ => le_rfl)
    (fun i => by norm_num [a, conj_w, w_sq]) (fun _ => by norm_num [a])
  exact Or.inr ⟨by norm_num [a], by norm_num [a]⟩
