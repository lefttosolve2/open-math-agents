import OMAStatements.S_mo_416273

/-!
# Proof of MathOverflow 416273 (`mo-416273`)

We prove that if `F₁, F₂ ∈ ℝ[w, v]` have total degree `6` and the system
`w^4 * v^4 + F₁(w, v) = 0`, `w^4 * v^4 + F₂(w, v) = 0` has more than `64 = 8 * 8` distinct real
solutions, then its real solution set contains an injective continuous image of an open interval.

## Proof outline
1. **Bivariate-to-iterated polynomial equivalence and shear (`Section 1`):**
   We identify `MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ)` (`X 0 ↦ C X`, `X 1 ↦ Y`)
   and prove `totalDegree (P * Q) = totalDegree P + totalDegree Q` for nonzero bivariate
   polynomials over `ℝ` via lexicographic leading monomials. For any finite set `S ⊆ ℝ × ℝ` and
   nonzero `P, Q`, a shear `(X 0, X 1) ↦ (X 0 + c * X 1, X 1)` makes `P, Q` have nonzero constant
   leading coefficients in `Y` of degrees equal to their total degrees, while making
   `(x, y) ↦ x - c * y` injective on `S`.
2. **Sylvester resultant and affine Bézout bound (`Section 2`):**
   For `f, g ∈ ℝ[X][Y]` of total degrees `≤ m, n` with nonzero constant leading coefficients of
   degrees `m, n` and no nonconstant common factor in `ℝ[X][Y]`, Gauss's lemma gives coprimality in
   `Frac(ℝ[X])[Y]`. The `(m + n) × (m + n)` Sylvester determinant `res ∈ ℝ[X]` is nonzero, has
   degree `≤ m * n` (by a direct Leibniz permutation sum), and vanishes at the `X`-coordinate of
   every common root `(x, y) ∈ ℝ²`. Hence `P, Q` have at most `m * n` common real zeros.
3. **Regular real zero ⇒ continuous injective open arc (`Section 3`):**
   At any real zero `(x₀, y₀)` of `H ∈ ℝ[X, Y]` with `∇H(x₀, y₀) ≠ 0`, strict monotonicity and the
   1D intermediate value theorem on a small box produce a continuous injective graph `γ : (a, b) → ℝ × ℝ`
   inside `{H = 0}`.
4. **Strong induction on `m + n` (`Section 4`):**
   If nonzero `P, Q ∈ ℝ[X, Y]` of degrees `≤ m, n` have `> m * n` common real zeros, then either
   they are coprime (impossible by Bézout) or we peel off a minimal-positive-degree common divisor
   `H` of degree `d ≥ 1`. If `H` has a regular real zero in `S`, Section 3 yields an arc. Otherwise
   every zero of `H` in `S` is a common zero of `H` and a nonzero partial derivative `H'` of degree
   `≤ d - 1` (which is coprime to `H` by minimality of `d`), giving at most `d * (d - 1)` zeros of
   `H`. Since `(m - d) * (n - d) + d * (d - 1) ≤ m * n`, the quotients `P / H, Q / H` retain strictly
   more than `(m - d) * (n - d)` common real zeros and induction concludes.
-/

namespace OMA.P_mo_416273

open Polynomial MvPolynomial

abbrev P2 := MvPolynomial (Fin 2) ℝ
abbrev RX := Polynomial ℝ
abbrev RXY := Polynomial (Polynomial ℝ)

/-! ### Section 1: Equivalence `P2 ≃ₐ[ℝ] RXY`, total degree, and shears -/

/-- Evaluation of `P : MvPolynomial (Fin 2) ℝ` at `(x, y) : ℝ × ℝ`. -/
private noncomputable def eval2 (P : P2) (x y : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y] P

/-- Evaluation of `f : Polynomial (Polynomial ℝ)` at `(x, y) : ℝ × ℝ`. -/
private noncomputable def evalRXY (f : RXY) (x y : ℝ) : ℝ :=
  (f.map (Polynomial.evalRingHom x)).eval y

/-- Forward `ℝ`-algebra homomorphism `MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ)`
sending `X 0 ↦ C X` and `X 1 ↦ X`. -/
private noncomputable def toRXY : P2 →ₐ[ℝ] RXY :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

/-- Inverse `ℝ`-algebra homomorphism `Polynomial (Polynomial ℝ) →ₐ[ℝ] MvPolynomial (Fin 2) ℝ`
sending `C X ↦ X 0` and `X ↦ X 1`. -/
private noncomputable def ofRXY : RXY →ₐ[ℝ] P2 :=
  Polynomial.aeval (R := ℝ) (MvPolynomial.X (1 : Fin 2))
    |>.comp (Polynomial.mapAlgHom (R := ℝ) (Polynomial.aeval (R := ℝ) (MvPolynomial.X (0 : Fin 2)) : RX →ₐ[ℝ] P2))

private lemma toRXY_X0 : toRXY (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toRXY]

private lemma toRXY_X1 : toRXY (MvPolynomial.X 1) = Polynomial.X := by
  simp [toRXY]

private lemma ofRXY_C (p : RX) :
    ofRXY (Polynomial.C p) = Polynomial.aeval (R := ℝ) (MvPolynomial.X (0 : Fin 2)) p := by
  simp [ofRXY]

private lemma ofRXY_X : ofRXY Polynomial.X = MvPolynomial.X 1 := by
  simp [ofRXY]

private lemma ofRXY_toRXY (P : P2) : ofRXY (toRXY P) = P := by
  have h : ofRXY.comp toRXY = AlgHom.id ℝ P2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [toRXY_X0, ofRXY_C]
    · simp [toRXY_X1, ofRXY_X]
  exact AlgHom.congr_fun h P

private lemma toRXY_ofRXY (f : RXY) : toRXY (ofRXY f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      ofRXY_X, toRXY_X1, ofRXY_C]
    congr 1
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      have hC : toRXY ((Polynomial.aeval (R := ℝ) (MvPolynomial.X (0 : Fin 2))) (Polynomial.C c)) =
          Polynomial.C (Polynomial.C c) := by
        simp only [Polynomial.aeval_C]
        change toRXY (algebraMap ℝ P2 c) = Polynomial.C (Polynomial.C c)
        rw [AlgHom.commutes]; rfl
      rw [hC, Polynomial.aeval_X, toRXY_X0, ← Polynomial.C_pow, ← Polynomial.C_mul]

/-- `ℝ`-algebra equivalence `MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ)`. -/
private noncomputable def equivRXY : P2 ≃ₐ[ℝ] RXY :=
  AlgEquiv.ofAlgHom toRXY ofRXY (AlgHom.ext toRXY_ofRXY) (AlgHom.ext ofRXY_toRXY)

private lemma evalRXY_toRXY (P : P2) (x y : ℝ) : evalRXY (toRXY P) x y = eval2 P x y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : toRXY (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
      change toRXY (algebraMap ℝ P2 a) = Polynomial.C (Polynomial.C a)
      rw [AlgHom.commutes]; rfl
    simp [evalRXY, eval2, hC]
  | add p q hp hq =>
    simp only [evalRXY, eval2, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalRXY, eval2, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    fin_cases i
    · simp [toRXY_X0]
    · simp [toRXY_X1]

private lemma evalRXY_ofRXY (f : RXY) (x y : ℝ) : eval2 (ofRXY f) x y = evalRXY f x y := by
  rw [← evalRXY_toRXY, toRXY_ofRXY]

/-- Helper: expand `monomial d a` in `MvPolynomial (Fin 2) ℝ`. -/
private lemma monomial_eq_mul (d : Fin 2 →₀ ℕ) (a : ℝ) :
    MvPolynomial.monomial d a =
      MvPolynomial.C a * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, mul_assoc]

/-- Total degree bound on `Polynomial (Polynomial ℝ)`: every nonzero `Y^j` coefficient `p`
satisfies `deg_X(p) + j ≤ m`. -/
private def HasTotalDegLe (f : RXY) (m : ℕ) : Prop :=
  ∀ j : ℕ, f.coeff j ≠ 0 → (f.coeff j).natDegree + j ≤ m

private lemma coeff_toRXY_monomial (d : Fin 2 →₀ ℕ) (a : ℝ) (j : ℕ) :
    (toRXY (MvPolynomial.monomial d a)).coeff j =
      if j = d 1 then Polynomial.C a * Polynomial.X ^ (d 0) else 0 := by
  rw [monomial_eq_mul, map_mul, map_mul, map_pow, map_pow, toRXY_X0, toRXY_X1]
  have hC : toRXY (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
    change toRXY (algebraMap ℝ P2 a) = Polynomial.C (Polynomial.C a)
    rw [AlgHom.commutes]
    rfl
  rw [hC, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]

private lemma toRXY_hasTotalDegLe (P : P2) : HasTotalDegLe (toRXY P) P.totalDegree := by
  intro j hj
  have hex : ∃ d ∈ P.support, d 1 = j ∧ (toRXY (MvPolynomial.monomial d (P.coeff d))).coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hj
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    by_cases h1 : d 1 = j
    · exact hall d hd h1
    · rw [coeff_toRXY_monomial, if_neg (Ne.symm h1)]
  have hsum : (toRXY P).coeff j =
      ∑ d ∈ P.support, (toRXY (MvPolynomial.monomial d (P.coeff d))).coeff j := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
  have hdeg : ((toRXY P).coeff j).natDegree ≤ P.totalDegree - j := by
    rw [hsum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun d hd => ?_
    dsimp only [Function.comp_apply]
    rw [coeff_toRXY_monomial]
    split_ifs with h1
    · have hle : d 0 + d 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hd
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h
      have hnd : (Polynomial.C (P.coeff d) * Polynomial.X ^ (d 0)).natDegree ≤ d 0 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      omega
    · simp
  obtain ⟨d, hd, h1, _⟩ := hex
  have hle : d 0 + d 1 ≤ P.totalDegree := by
    have h := MvPolynomial.le_totalDegree hd
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h
  omega

private lemma hasTotalDegLe_mono {f : RXY} {m m' : ℕ} (h : HasTotalDegLe f m) (hle : m ≤ m') :
    HasTotalDegLe f m' := fun j hj => (h j hj).trans hle

private lemma natDegree_le_of_hasTotalDegLe {f : RXY} {m : ℕ} (h : HasTotalDegLe f m) :
    f.natDegree ≤ m := by
  by_cases hf : f = 0
  · simp [hf]
  · have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    have := h f.natDegree hlc
    omega

private lemma coeff_natDegree_le_of_hasTotalDegLe {f : RXY} {m : ℕ} (h : HasTotalDegLe f m)
    (j : ℕ) : (f.coeff j).natDegree ≤ m - j := by
  by_cases hj : f.coeff j = 0
  · simp [hj]
  · have := h j hj
    omega

private lemma totalDegree_ofRXY_ge_natDegree (f : RXY) :
    f.natDegree ≤ (ofRXY f).totalDegree := by
  have h := toRXY_hasTotalDegLe (ofRXY f)
  rw [toRXY_ofRXY] at h
  exact natDegree_le_of_hasTotalDegLe h

/-- Exact additivity of `totalDegree` for nonzero polynomials in `MvPolynomial (Fin 2) ℝ`. -/
private lemma totalDegree_mul_eq {P Q : P2} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).totalDegree = P.totalDegree + Q.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul P Q)
  -- Compare monomials lexicographically by `(d 0 + d 1, d 0)`!
  let key : (Fin 2 →₀ ℕ) → ℕ ×ₗ ℕ := fun d => toLex (d 0 + d 1, d 0)
  have hkey_inj : Function.Injective key := by
    intro d₁ d₂ h
    have h1 : d₁ 0 + d₁ 1 = d₂ 0 + d₂ 1 := congrArg (fun p => (ofLex p).1) h
    have h2 : d₁ 0 = d₂ 0 := congrArg (fun p => (ofLex p).2) h
    ext i
    fin_cases i
    · exact h2
    · change d₁ 1 = d₂ 1; omega
  have hkey_add : ∀ d₁ d₂, key (d₁ + d₂) = toLex ((ofLex (key d₁)).1 + (ofLex (key d₂)).1,
      (ofLex (key d₁)).2 + (ofLex (key d₂)).2) := by
    intro d₁ d₂; dsimp [key]; congr 1; simp; ring
  have hPne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  have hQne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  obtain ⟨dP, hdP, hdP_max⟩ := P.support.exists_max_image key hPne
  obtain ⟨dQ, hdQ, hdQ_max⟩ := Q.support.exists_max_image key hQne
  have hdP_deg : dP 0 + dP 1 = P.totalDegree := by
    apply le_antisymm
    · simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hdP
    · rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd => ?_
      have hle := hdP_max d hd
      have h1 : d 0 + d 1 ≤ dP 0 + dP 1 := by
        rcases (Prod.Lex.le_iff (x := key d) (y := key dP)).mp hle with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
  have hdQ_deg : dQ 0 + dQ 1 = Q.totalDegree := by
    apply le_antisymm
    · simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hdQ
    · rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd => ?_
      have hle := hdQ_max d hd
      have h1 : d 0 + d 1 ≤ dQ 0 + dQ 1 := by
        rcases (Prod.Lex.le_iff (x := key d) (y := key dQ)).mp hle with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
  -- Show `(P * Q).coeff (dP + dQ) = P.coeff dP * Q.coeff dQ ≠ 0`!
  have hcoeff : (P * Q).coeff (dP + dQ) = P.coeff dP * Q.coeff dQ := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_single (dP, dQ) (fun ab hab hne => ?_) (fun hnot => ?_)
    · by_cases ha : ab.1 ∈ P.support
      · by_cases hb : ab.2 ∈ Q.support
        · exfalso
          have hsum : ab.1 + ab.2 = dP + dQ := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have ha_le := hdP_max ab.1 ha
          have hb_le := hdQ_max ab.2 hb
          have hsum_key : key (ab.1 + ab.2) = key (dP + dQ) := congrArg key hsum
          rw [hkey_add, hkey_add] at hsum_key
          have h1 : (ab.1 0 + ab.1 1) + (ab.2 0 + ab.2 1) = (dP 0 + dP 1) + (dQ 0 + dQ 1) :=
            congrArg (fun p => (ofLex p).1) hsum_key
          have h2 : ab.1 0 + ab.2 0 = dP 0 + dQ 0 :=
            congrArg (fun p => (ofLex p).2) hsum_key
          have ha1 : ab.1 0 + ab.1 1 ≤ dP 0 + dP 1 := by
            rcases (Prod.Lex.le_iff (x := key ab.1) (y := key dP)).mp ha_le with h | ⟨h, _⟩
            · exact le_of_lt h
            · exact le_of_eq h
          have hb1 : ab.2 0 + ab.2 1 ≤ dQ 0 + dQ 1 := by
            rcases (Prod.Lex.le_iff (x := key ab.2) (y := key dQ)).mp hb_le with h | ⟨h, _⟩
            · exact le_of_lt h
            · exact le_of_eq h
          have ha1_eq : ab.1 0 + ab.1 1 = dP 0 + dP 1 := by omega
          have hb1_eq : ab.2 0 + ab.2 1 = dQ 0 + dQ 1 := by omega
          have ha2 : ab.1 0 ≤ dP 0 := by
            rcases (Prod.Lex.le_iff (x := key ab.1) (y := key dP)).mp ha_le with h | ⟨_, h⟩
            · exact absurd h (by dsimp [key]; omega)
            · exact h
          have hb2 : ab.2 0 ≤ dQ 0 := by
            rcases (Prod.Lex.le_iff (x := key ab.2) (y := key dQ)).mp hb_le with h | ⟨_, h⟩
            · exact absurd h (by dsimp [key]; omega)
            · exact h
          have ha_eq : ab.1 = dP := hkey_inj (by dsimp [key]; congr 1; ext <;> dsimp <;> omega)
          have hb_eq : ab.2 = dQ := hkey_inj (by dsimp [key]; congr 1; ext <;> dsimp <;> omega)
          exact hne (Prod.ext ha_eq hb_eq)
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    · exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) hnot
  have hmem : dP + dQ ∈ (P * Q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hdP) (MvPolynomial.mem_support_iff.mp hdQ)
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
  simp only [Finsupp.coe_add, Pi.add_apply] at hle
  omega

/-- Total degree `0` means the polynomial is a constant. -/
private lemma eq_C_of_totalDegree_eq_zero {P : P2} (hP : P.totalDegree = 0) :
    ∃ a : ℝ, P = MvPolynomial.C a := by
  refine ⟨P.coeff 0, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have hmem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hall := (MvPolynomial.totalDegree_eq_zero_iff (Fin 2) P).mp hP d hmem
    exact hd (Finsupp.ext fun i => hall i)

/-- Shear automorphism `(X 0, X 1) ↦ (X 0 + c * X 1, X 1)`. -/
private noncomputable def shearHom (c : ℝ) : P2 →ₐ[ℝ] P2 :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1]

private lemma shearHom_comp (c₁ c₂ : ℝ) :
    (shearHom c₁).comp (shearHom c₂) = shearHom (c₁ + c₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [shearHom, map_add]; ring
  · simp [shearHom]

private lemma shearHom_zero : shearHom 0 = AlgHom.id ℝ P2 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [shearHom]

private noncomputable def shearEquiv (c : ℝ) : P2 ≃ₐ[ℝ] P2 :=
  AlgEquiv.ofAlgHom (shearHom c) (shearHom (-c))
    (by rw [shearHom_comp, add_neg_cancel, shearHom_zero])
    (by rw [shearHom_comp, neg_add_cancel, shearHom_zero])

private lemma eval2_shearHom (c : ℝ) (P : P2) (x y : ℝ) :
    eval2 (shearHom c P) x y = eval2 P (x + c * y) y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : shearHom c (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes (shearHom c) a
    simp [eval2, hC]
  | add p q hp hq =>
    simp only [eval2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [eval2, map_mul] at hp ⊢; rw [hp]
    fin_cases i <;> simp [shearHom]

private lemma totalDegree_shearHom_le (c : ℝ) (P : P2) :
    (shearHom c P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [monomial_eq_mul, map_mul, map_mul, map_pow, map_pow]
  have hC : (shearHom c) (MvPolynomial.C (P.coeff d)) = MvPolynomial.C (P.coeff d) :=
    AlgHom.commutes (shearHom c) (P.coeff d)
  rw [hC]
  have hX0 : (shearHom c (MvPolynomial.X 0)).totalDegree ≤ 1 := by
    have heq : shearHom c (MvPolynomial.X 0) =
        MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) := by
      simp [shearHom]
    rw [heq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · calc (MvPolynomial.C c * MvPolynomial.X (1 : Fin 2)).totalDegree
          ≤ (MvPolynomial.C c).totalDegree + (MvPolynomial.X (1 : Fin 2)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := add_le_add (by simp) (MvPolynomial.totalDegree_X (1 : Fin 2)).le
        _ = 1 := by omega
  have hX1 : (shearHom c (MvPolynomial.X 1)).totalDegree ≤ 1 := by
    have heq : shearHom c (MvPolynomial.X 1) = MvPolynomial.X (1 : Fin 2) := by simp [shearHom]
    rw [heq]
    exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have h1 : (MvPolynomial.C (P.coeff d) * shearHom c (MvPolynomial.X 0) ^ (d 0) *
      shearHom c (MvPolynomial.X 1) ^ (d 1)).totalDegree ≤ d 0 + d 1 := by
    calc (MvPolynomial.C (P.coeff d) * shearHom c (MvPolynomial.X 0) ^ (d 0) *
          shearHom c (MvPolynomial.X 1) ^ (d 1)).totalDegree
        ≤ (MvPolynomial.C (P.coeff d) * shearHom c (MvPolynomial.X 0) ^ (d 0)).totalDegree +
          (shearHom c (MvPolynomial.X 1) ^ (d 1)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (P.coeff d)).totalDegree + (shearHom c (MvPolynomial.X 0) ^ (d 0)).totalDegree) +
          (shearHom c (MvPolynomial.X 1) ^ (d 1)).totalDegree :=
            add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ = (shearHom c (MvPolynomial.X 0) ^ (d 0)).totalDegree +
          (shearHom c (MvPolynomial.X 1) ^ (d 1)).totalDegree := by simp
      _ ≤ d 0 * (shearHom c (MvPolynomial.X 0)).totalDegree +
          d 1 * (shearHom c (MvPolynomial.X 1)).totalDegree :=
            add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
      _ ≤ d 0 * 1 + d 1 * 1 := add_le_add (Nat.mul_le_mul_left _ hX0) (Nat.mul_le_mul_left _ hX1)
      _ = d 0 + d 1 := by ring
  have h2 : d 0 + d 1 ≤ P.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hd
  exact h1.trans h2

private lemma totalDegree_shearHom (c : ℝ) (P : P2) :
    (shearHom c P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_shearHom_le c P)
  have h := totalDegree_shearHom_le (-c) (shearHom c P)
  have hid : shearHom (-c) (shearHom c P) = P := (shearEquiv c).symm_apply_apply P
  rwa [hid] at h

/-- Top-degree univariate polynomial `c ↦ P_top(c, 1)` governing the `Y^m` coefficient after a shear. -/
private noncomputable def topPoly (P : P2) : RX :=
  ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = P.totalDegree),
    Polynomial.C (P.coeff d) * Polynomial.X ^ (d 0)

private lemma topPoly_ne_zero {P : P2} (hP : P ≠ 0) : topPoly P ≠ 0 := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨d₀, hd₀, hd₀_max⟩ := P.support.exists_max_image (fun d => d 0 + d 1) hne
  have hd₀_deg : d₀ 0 + d₀ 1 = P.totalDegree := by
    apply le_antisymm
    · simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hd₀
    · rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd => ?_
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hd₀_max d hd
  intro h0
  have hcoeff := congrArg (fun p : RX => p.coeff (d₀ 0)) h0
  rw [Polynomial.coeff_zero, topPoly, Polynomial.finsetSum_coeff] at hcoeff
  have hsingle : (∑ d ∈ P.support.filter (fun d => d 0 + d 1 = P.totalDegree),
      (Polynomial.C (P.coeff d) * Polynomial.X ^ (d 0)).coeff (d₀ 0)) = P.coeff d₀ := by
    refine Finset.sum_eq_single d₀ (fun d hd hne' => ?_) (fun hnot => ?_)
    · have hsum : d 0 + d 1 = P.totalDegree := (Finset.mem_filter.mp hd).2
      have h0ne : d 0 ≠ d₀ 0 := by
        intro heq
        apply hne'
        ext i; fin_cases i
        · exact heq
        · change d 1 = d₀ 1; omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm h0ne)]
    · exact absurd (Finset.mem_filter.mpr ⟨hd₀, hd₀_deg⟩) hnot
  rw [hsingle] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff

private lemma coeff_top_toRXY_shearHom (c : ℝ) (P : P2) :
    (toRXY (shearHom c P)).coeff P.totalDegree = Polynomial.C ((topPoly P).eval c) := by
  set m := P.totalDegree
  have hmon_coeff : ∀ d ∈ P.support,
      (toRXY (shearHom c (MvPolynomial.monomial d (P.coeff d)))).coeff m =
        if d 0 + d 1 = m then Polynomial.C (P.coeff d * c ^ (d 0)) else 0 := by
    intro d hd
    rw [monomial_eq_mul, map_mul, map_mul, map_pow, map_pow]
    have hC1 : shearHom c (MvPolynomial.C (P.coeff d)) = MvPolynomial.C (P.coeff d) :=
      AlgHom.commutes (shearHom c) _
    have hX0 : shearHom c (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
      simp [shearHom]
    have hX1 : shearHom c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [shearHom]
    rw [hC1, hX0, hX1, map_mul, map_mul, map_pow, map_pow, map_add, map_mul, toRXY_X0, toRXY_X1]
    have hC2 : ∀ r : ℝ, toRXY (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := fun r => by
      change toRXY (algebraMap ℝ P2 r) = Polynomial.C (Polynomial.C r)
      rw [AlgHom.commutes]; rfl
    rw [hC2, hC2]
    -- Expand `(C X + C (C c) * X) ^ (d 0)` by the binomial theorem!
    rw [add_pow]
    rw [Finset.mul_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
    have hle : d 0 + d 1 ≤ m := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hd
    have hterm : ∀ k ∈ Finset.range (d 0 + 1),
        (Polynomial.C (Polynomial.C (P.coeff d)) *
          ((Polynomial.C Polynomial.X) ^ k * (Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (d 0 - k) *
            ↑((d 0).choose k)) * Polynomial.X ^ (d 1)).coeff m =
          if m = d 0 - k + d 1 then
            Polynomial.C (P.coeff d) * Polynomial.X ^ k * Polynomial.C (c ^ (d 0 - k)) * ↑((d 0).choose k)
          else 0 := by
      intro k _
      have heq : Polynomial.C (Polynomial.C (P.coeff d)) *
          ((Polynomial.C Polynomial.X) ^ k * (Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (d 0 - k) *
            ↑((d 0).choose k)) * Polynomial.X ^ (d 1) =
          Polynomial.C (Polynomial.C (P.coeff d) * Polynomial.X ^ k *
            Polynomial.C (c ^ (d 0 - k)) * ↑((d 0).choose k)) * Polynomial.X ^ (d 0 - k + d 1) := by
        rw [mul_pow, pow_add]
        simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]
        ring
      rw [heq, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hdeg
    · -- Only `k = 0` satisfies `m = d 0 - k + d 1`!
      rw [Finset.sum_eq_single 0]
      · simp [hdeg, Polynomial.C_mul]
      · intro k hk hk0
        have hk_le : k ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : m ≠ d 0 - k + d 1 := by omega
        rw [if_neg hne]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : m ≠ d 0 - k + d 1 := by omega
      rw [if_neg hne]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hmon_coeff]
  rw [← Finset.sum_filter]
  simp only [topPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum]

/-! ### Section 2: Sylvester matrix, Gauss's lemma, and affine Bézout bound -/

/-- The `(m + n) × (m + n)` Sylvester matrix of `f, g ∈ ℝ[X][Y]` with degree parameters `m, n`.
Rows `0 .. n-1` hold shifts of `f`, rows `n .. n+m-1` hold shifts of `g`. -/
private noncomputable def sylMatrix (f g : RXY) (m n : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) RX :=
  Matrix.of fun i j =>
    if i.val < n then
      if i.val ≤ j.val ∧ j.val ≤ i.val + m then f.coeff (m + i.val - j.val) else 0
    else
      let r := i.val - n
      if r ≤ j.val ∧ j.val ≤ r + n then g.coeff (n + r - j.val) else 0

/-- Degree bound: `(sylMatrix f g m n).det.natDegree ≤ m * n` whenever `f` has total degree `≤ m`
and `g` has total degree `≤ n`. -/
private lemma sylMatrix_det_natDegree_le {f g : RXY} {m n : ℕ}
    (hf : HasTotalDegLe f m) (hg : HasTotalDegLe g n) :
    (sylMatrix f g m n).det.natDegree ≤ m * n := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 : (((Equiv.Perm.sign σ : ℤ) : RX) * ∏ i : Fin (m + n), sylMatrix f g m n (σ i) i).natDegree ≤
      (∏ i : Fin (m + n), sylMatrix f g m n (σ i) i).natDegree := by
    have hC : ((Equiv.Perm.sign σ : ℤ) : RX) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      simp
    rw [hC]
    exact Polynomial.natDegree_C_mul_le _ _
  refine h1.trans ?_
  by_cases hprod : ∏ i : Fin (m + n), sylMatrix f g m n (σ i) i = 0
  · simp [hprod]
  · have hne : ∀ i : Fin (m + n), sylMatrix f g m n (σ i) i ≠ 0 := by
      intro i hi
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hbound : ∀ i : Fin (m + n),
        ((sylMatrix f g m n (σ i) i).natDegree : ℤ) ≤
          (i.val : ℤ) - (if (σ i).val < n then ((σ i).val : ℤ) else ((σ i).val : ℤ) - (n : ℤ)) := by
      intro i
      have hi := hne i
      dsimp only [sylMatrix, Matrix.of_apply] at hi ⊢
      split_ifs at hi ⊢ with hlt hrange hrange2
      · have hd := coeff_natDegree_le_of_hasTotalDegLe hf (m + (σ i).val - i.val)
        omega
      · exact absurd rfl hi
      · have hd := coeff_natDegree_le_of_hasTotalDegLe hg (n + ((σ i).val - n) - i.val)
        omega
      · exact absurd rfl hi
    have hsum_int :
        (∑ i : Fin (m + n), ((sylMatrix f g m n (σ i) i).natDegree : ℤ)) ≤ (m * n : ℤ) := by
      calc (∑ i : Fin (m + n), ((sylMatrix f g m n (σ i) i).natDegree : ℤ))
          ≤ ∑ i : Fin (m + n),
              ((i.val : ℤ) - (if (σ i).val < n then ((σ i).val : ℤ) else ((σ i).val : ℤ) - (n : ℤ))) :=
            Finset.sum_le_sum fun i _ => hbound i
        _ = (∑ i : Fin (m + n), (i.val : ℤ)) -
            (∑ i : Fin (m + n), if (σ i).val < n then ((σ i).val : ℤ) else ((σ i).val : ℤ) - (n : ℤ)) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin (m + n), (i.val : ℤ)) -
            (∑ i : Fin (m + n), if i.val < n then (i.val : ℤ) else (i.val : ℤ) - (n : ℤ)) := by
            rw [Equiv.sum_comp σ (fun i : Fin (m + n) =>
              if i.val < n then (i.val : ℤ) else (i.val : ℤ) - (n : ℤ))]
        _ = ∑ i : Fin (m + n),
              ((i.val : ℤ) - (if i.val < n then (i.val : ℤ) else (i.val : ℤ) - (n : ℤ))) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i : Fin (m + n), (if i.val < n then (0 : ℤ) else (n : ℤ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
        _ = (Finset.univ.filter (fun i : Fin (m + n) => ¬ i.val < n)).card * (n : ℤ) := by
            rw [← Finset.sum_filter_not]
            simp
        _ = (m * n : ℤ) := by
            have hcard : (Finset.univ.filter (fun i : Fin (m + n) => ¬ i.val < n)).card = m := by
              have hbij : Finset.card (Finset.univ.filter (fun i : Fin (m + n) => ¬ i.val < n)) =
                  Finset.card (Finset.univ : Finset (Fin m)) := by
                refine Finset.card_bij (fun i hi => ⟨i.val - n, by
                  have hnot : ¬ i.val < n := (Finset.mem_filter.mp hi).2; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun i₁ hi₁ i₂ hi₂ heq => by
                    have h1 : ¬ i₁.val < n := (Finset.mem_filter.mp hi₁).2
                    have h2 : ¬ i₂.val < n := (Finset.mem_filter.mp hi₂).2
                    have hv : i₁.val - n = i₂.val - n := congrArg Fin.val heq
                    exact Fin.ext (by omega))
                  (fun r _ => ⟨⟨n + r.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩)
              simpa using hbij
            rw [hcard]
    exact_mod_cast hsum_int

/-- Common root `(x, y)` of `f, g` makes the Sylvester determinant vanish at `x`. -/
private lemma sylMatrix_det_eval_eq_zero {f g : RXY} {m n : ℕ}
    (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n) (hpos : 0 < m + n)
    {x y : ℝ} (hfx : evalRXY f x y = 0) (hgx : evalRXY g x y = 0) :
    (sylMatrix f g m n).det.eval x = 0 := by
  let ev : RX →+* ℝ := Polynomial.evalRingHom x
  have hdet : (sylMatrix f g m n).det.eval x = ((sylMatrix f g m n).map ev).det := by
    simpa [ev] using (RingHom.map_det ev (sylMatrix f g m n))
  rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  let v : Fin (m + n) → ℝ := fun j => y ^ (m + n - 1 - j.val)
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have hlast := congrFun hv0 ⟨m + n - 1, by omega⟩
    simp [v] at hlast
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    dsimp only [sylMatrix, Matrix.of_apply]
    split_ifs with hlt
    · -- Row `i < n`: sum equals `y ^ (n - 1 - i) * evalRXY f x y = 0`!
      have hsum : ∑ j : Fin (m + n),
          ev (if i.val ≤ j.val ∧ j.val ≤ i.val + m then f.coeff (m + i.val - j.val) else 0) *
            v j =
          y ^ (n - 1 - i.val) * ∑ k ∈ Finset.range (m + 1), (f.coeff k).eval x * y ^ k := by
        rw [Finset.mul_sum]
        have hfilt : (∑ j : Fin (m + n),
            ev (if i.val ≤ j.val ∧ j.val ≤ i.val + m then f.coeff (m + i.val - j.val) else 0) * v j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => i.val ≤ j.val ∧ j.val ≤ i.val + m),
            (f.coeff (m + i.val - j.val)).eval x * y ^ (m + n - 1 - j.val) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp [ev, v]
        rw [hfilt]
        refine Finset.sum_bij (fun j _ => m + i.val - j.val)
          (fun j hj => by
            have hr := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega))
          (fun j₁ hj₁ j₂ hj₂ heq => by
            have hr1 := (Finset.mem_filter.mp hj₁).2
            have hr2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun k hk => by
            have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine ⟨⟨m + i.val - k, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
          (fun j hj => by
            have hr := (Finset.mem_filter.mp hj).2
            have hexp : m + n - 1 - j.val = (n - 1 - i.val) + (m + i.val - j.val) := by omega
            rw [hexp, pow_add]; ring)
      rw [hsum]
      have heval : ∑ k ∈ Finset.range (m + 1), (f.coeff k).eval x * y ^ k = evalRXY f x y := by
        rw [evalRXY, Polynomial.eval_eq_sum_range' (n := m + 1)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp
        · exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hm) (Nat.lt_succ_self m)
      rw [heval, hfx, mul_zero]
    · -- Row `i ≥ n`: sum equals `y ^ (m - 1 - (i - n)) * evalRXY g x y = 0`!
      set r := i.val - n
      have hr_lt : r < m := by omega
      have hsum : ∑ j : Fin (m + n),
          ev (if r ≤ j.val ∧ j.val ≤ r + n then g.coeff (n + r - j.val) else 0) * v j =
          y ^ (m - 1 - r) * ∑ k ∈ Finset.range (n + 1), (g.coeff k).eval x * y ^ k := by
        rw [Finset.mul_sum]
        have hfilt : (∑ j : Fin (m + n),
            ev (if r ≤ j.val ∧ j.val ≤ r + n then g.coeff (n + r - j.val) else 0) * v j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) => r ≤ j.val ∧ j.val ≤ r + n),
            (g.coeff (n + r - j.val)).eval x * y ^ (m + n - 1 - j.val) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp [ev, v]
        rw [hfilt]
        refine Finset.sum_bij (fun j _ => n + r - j.val)
          (fun j hj => by
            have hr := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega))
          (fun j₁ hj₁ j₂ hj₂ heq => by
            have hr1 := (Finset.mem_filter.mp hj₁).2
            have hr2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun k hk => by
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine ⟨⟨n + r - k, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
          (fun j hj => by
            have hr := (Finset.mem_filter.mp hj).2
            have hexp : m + n - 1 - j.val = (m - 1 - r) + (n + r - j.val) := by omega
            rw [hexp, pow_add]; ring)
      rw [hsum]
      have heval : ∑ k ∈ Finset.range (n + 1), (g.coeff k).eval x * y ^ k = evalRXY g x y := by
        rw [evalRXY, Polynomial.eval_eq_sum_range' (n := n + 1)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp
        · exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hn) (Nat.lt_succ_self n)
      rw [heval, hgx, mul_zero]

/-- If `f, g ∈ ℝ[X][Y]` have no nonconstant common factor in `ℝ[X][Y]`, then their images in
`Frac(ℝ[X])[Y]` are coprime. -/
private lemma isCoprime_map_fractionRing {f g : RXY} (hf0 : f ≠ 0)
    (hcop : ∀ h : RXY, h ∣ f → h ∣ g → h.natDegree = 0) :
    IsCoprime (f.map (algebraMap RX (FractionRing RX)))
      (g.map (algebraMap RX (FractionRing RX))) := by
  let K := FractionRing RX
  let ι : RX →+* K := algebraMap RX K
  have hι_inj : Function.Injective ι := IsFractionRing.injective RX K
  let fK : Polynomial K := f.map ι
  let gK : Polynomial K := g.map ι
  let dK : Polynomial K := EuclideanDomain.gcd fK gK
  have hdK_f : dK ∣ fK := EuclideanDomain.gcd_dvd_left fK gK
  have hdK_g : dK ∣ gK := EuclideanDomain.gcd_dvd_right fK gK
  have hfK_ne : fK ≠ 0 := by
    intro h0
    apply hf0
    exact Polynomial.map_injective ι hι_inj (by simpa [fK] using h0)
  have hdK_ne : dK ≠ 0 := fun h0 => hfK_ne (zero_dvd_iff.mp (h0 ▸ hdK_f))
  -- Clear denominators of `dK` and take its primitive part in `RXY`!
  let d0 : RXY := IsLocalization.integerNormalization (nonZeroDivisors RX) dK
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors RX) dK
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hιb_ne : ι b ≠ 0 := by
    intro h0; exact hb_ne (hι_inj (by simpa using h0))
  have hd0_map : d0.map ι = Polynomial.C (ι b) * dK := by
    rw [hb_eq]
    ext k
    simp [Algebra.smul_def, ι]
  -- Now take `d := d0.primPart` (`IsPrimitive`)!
  let d : RXY := d0.primPart
  have hd_prim : d.IsPrimitive := d0.isPrimitive_primPart
  have hd0_ne : d0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hd0_map
    have hmul : Polynomial.C (ι b) * dK = 0 := hd0_map.symm
    rcases mul_eq_zero.mp hmul with hC | hdK0
    · exact hιb_ne (Polynomial.C_eq_zero.mp hC)
    · exact hdK_ne hdK0
  have hcont_ne : d0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hd0_ne
  have hιc_ne : ι d0.content ≠ 0 := fun h0 => hcont_ne (hι_inj (by simpa using h0))
  have hd_map_dvd_dK : d.map ι ∣ dK := by
    have h1 := congrArg (Polynomial.map ι) d0.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, Polynomial.map_C, hd0_map] at h1
    refine ⟨Polynomial.C ((ι b)⁻¹ * ι d0.content), ?_⟩
    have h2 : Polynomial.C (ι b) * (d.map ι * Polynomial.C ((ι b)⁻¹ * ι d0.content)) =
        Polynomial.C (ι b) * dK := by
      calc Polynomial.C (ι b) * (d.map ι * Polynomial.C ((ι b)⁻¹ * ι d0.content))
          = Polynomial.C (ι b * (ι b)⁻¹) * (Polynomial.C (ι d0.content) * d.map ι) := by
              rw [Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (ι d0.content) * d.map ι := by rw [mul_inv_cancel₀ hιb_ne, map_one, one_mul]
        _ = Polynomial.C (ι b) * dK := h1.symm
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hιb_ne) h2.symm.symm
  have hd_f : d ∣ f := (hd_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr (hd_map_dvd_dK.trans hdK_f)
  have hd_g : d ∣ g := (hd_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr (hd_map_dvd_dK.trans hdK_g)
  have hd_deg0 : d.natDegree = 0 := hcop d hd_f hd_g
  have hd0_deg0 : d0.natDegree = 0 := by rw [← d0.natDegree_primPart]; exact hd_deg0
  have hdK_deg0 : dK.natDegree = 0 := by
    have h1 : (d0.map ι).natDegree = d0.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj d0
    rw [hd0_map, Polynomial.natDegree_C_mul hιb_ne] at h1
    omega
  have hdK_unit : IsUnit dK := Polynomial.isUnit_iff_degree_eq_zero.mpr
    (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hdK_deg0 |>.antisymm
      (Polynomial.degree_eq_natDegree hdK_ne ▸ by simp))
  -- From `EuclideanDomain.gcd_eq_gcd_ab`, `dK = fK * gcdA + gK * gcdB`, divide by the unit `dK`!
  obtain ⟨u, hu⟩ := hdK_unit
  refine ⟨EuclideanDomain.gcdA fK gK * ↑u⁻¹, EuclideanDomain.gcdB fK gK * ↑u⁻¹, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab fK gK
  change dK = fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK at hbez
  calc EuclideanDomain.gcdA fK gK * ↑u⁻¹ * fK + EuclideanDomain.gcdB fK gK * ↑u⁻¹ * gK
      = (fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK) * ↑u⁻¹ := by ring
    _ = dK * ↑u⁻¹ := by rw [← hbez]
    _ = (u : Polynomial K) * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

/-- Coprimality in `Frac(ℝ[X])[Y]` implies the Sylvester determinant is nonzero. -/
private lemma sylMatrix_det_ne_zero {f g : RXY} {m n : ℕ}
    (hm : f.natDegree = m) (hn : g.natDegree = n)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hcop : ∀ h : RXY, h ∣ f → h ∣ g → h.natDegree = 0) :
    (sylMatrix f g m n).det ≠ 0 := by
  let K := FractionRing RX
  let ι : RX →+* K := algebraMap RX K
  have hι_inj : Function.Injective ι := IsFractionRing.injective RX K
  let fK : Polynomial K := f.map ι
  let gK : Polynomial K := g.map ι
  have hcopK : IsCoprime fK gK := isCoprime_map_fractionRing hf0 hcop
  have hfK_deg : fK.natDegree = m := (Polynomial.natDegree_map_eq_of_injective hι_inj f).trans hm
  have hgK_deg : gK.natDegree = n := (Polynomial.natDegree_map_eq_of_injective hι_inj g).trans hn
  have hfK_ne : fK ≠ 0 := fun h0 => hf0 (Polynomial.map_injective ι hι_inj (by simpa [fK] using h0))
  intro hdet0
  have hdetK : ((sylMatrix f g m n).map ι).det = 0 := by
    have hm' : ((sylMatrix f g m n).map ι).det = ι (sylMatrix f g m n).det :=
      (RingHom.map_det ι (sylMatrix f g m n)).symm
    rw [hm', hdet0, map_zero]
  obtain ⟨w, hw_ne, hw_ker⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hdetK
  -- Build `A : Polynomial K` (`deg < n`) and `B : Polynomial K` (`deg < m`) from `w`!
  let A : Polynomial K := ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < n),
    Polynomial.C (w i) * Polynomial.X ^ (n - 1 - i.val)
  let B : Polynomial K := ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => ¬ i.val < n),
    Polynomial.C (w i) * Polynomial.X ^ (m - 1 - (i.val - n))
  have hA_coeff : ∀ k : ℕ, A.coeff k =
      if hk : k < n then w ⟨n - 1 - k, by omega⟩ else 0 := by
    intro k
    dsimp only [A]
    rw [Polynomial.finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨n - 1 - k, by omega⟩]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by dsimp; omega)]
      · intro i hi hne
        have hi_lt : i.val < n := (Finset.mem_filter.mp hi).2
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro heq; exact hne (Fin.ext (by dsimp; omega))
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) hnot
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i.val < n := (Finset.mem_filter.mp hi).2
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  have hB_coeff : ∀ k : ℕ, B.coeff k =
      if hk : k < m then w ⟨n + (m - 1 - k), by omega⟩ else 0 := by
    intro k
    dsimp only [B]
    rw [Polynomial.finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨n + (m - 1 - k), by omega⟩]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by dsimp; omega)]
      · intro i hi hne
        have hi_ge : ¬ i.val < n := (Finset.mem_filter.mp hi).2
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro heq; exact hne (Fin.ext (by dsimp; omega))
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) hnot
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hi_ge : ¬ i.val < n := (Finset.mem_filter.mp hi).2
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  -- Show `A * fK + B * gK = 0`!
  have hAB : A * fK + B * gK = 0 := by
    ext t
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    by_cases ht : t < m + n
    · -- Match with `(w ᵥ* M_K) ⟨m + n - 1 - t, _⟩ = 0`!
      let j : Fin (m + n) := ⟨m + n - 1 - t, by omega⟩
      have hj0 := congrFun hw_ker j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj0
      rw [← hj0]
      -- Split `∑ i : Fin (m + n)` into `i < n` and `¬ i < n`
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + n) => i.val < n)]
      congr 1
      · -- `(A * fK).coeff t = ∑_{i < n} w i * ι (syl i j)`
        rw [Polynomial.coeff_mul]
        have h1 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal t, A.coeff ab.1 * fK.coeff ab.2 =
            ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal t).filter (fun ab => ab.1 < n ∧ ab.2 ≤ m),
              w ⟨n - 1 - ab.1, by omega⟩ * ι (f.coeff ab.2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [hA_coeff ab.1]
          split_ifs with h1 h2 h2
          · simp [fK]
          · have hzero : fK.coeff ab.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hzero, mul_zero]
          · omega
          · simp
        rw [h1]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => i.val < n),
              w i * ι (sylMatrix f g m n i j) =
            ∑ i ∈ (Finset.univ.filter (fun i : Fin (m + n) => i.val < n)).filter
              (fun i => i.val ≤ j.val ∧ j.val ≤ i.val + m),
              w i * ι (f.coeff (m + i.val - j.val)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i.val < n := (Finset.mem_filter.mp hi).2
          dsimp only [sylMatrix, Matrix.of_apply]
          rw [if_pos hi_lt]
          split_ifs <;> simp
        rw [h2]
        refine Finset.sum_bij (fun ab hab => ⟨n - 1 - ab.1, by
            have h := (Finset.mem_filter.mp hab).2; omega⟩)
          (fun ab hab => by
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1
            have h := (Finset.mem_filter.mp hab).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by dsimp [j]; omega⟩)
          (fun ab₁ h₁ ab₂ h₂ heq => by
            have hs1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h₁).1
            have hs2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h₂).1
            have hr1 := (Finset.mem_filter.mp h₁).2
            have hr2 := (Finset.mem_filter.mp h₂).2
            have hv : n - 1 - ab₁.1 = n - 1 - ab₂.1 := congrArg Fin.val heq
            exact Prod.ext (by omega) (by omega))
          (fun i hi => by
            have hi_lt : i.val < n := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hr := (Finset.mem_filter.mp hi).2
            refine ⟨(n - 1 - i.val, m + i.val - j.val),
              Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp [j]; omega),
                by dsimp [j]; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun ab hab => by
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1
            have h := (Finset.mem_filter.mp hab).2
            congr 2
            dsimp [j]; omega)
      · -- `(B * gK).coeff t = ∑_{i ≥ n} w i * ι (syl i j)`
        rw [Polynomial.coeff_mul]
        have h1 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal t, B.coeff ab.1 * gK.coeff ab.2 =
            ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal t).filter (fun ab => ab.1 < m ∧ ab.2 ≤ n),
              w ⟨n + (m - 1 - ab.1), by omega⟩ * ι (g.coeff ab.2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [hB_coeff ab.1]
          split_ifs with h1 h2 h2
          · simp [gK]
          · have hzero : gK.coeff ab.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hzero, mul_zero]
          · omega
          · simp
        rw [h1]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => ¬ i.val < n),
              w i * ι (sylMatrix f g m n i j) =
            ∑ i ∈ (Finset.univ.filter (fun i : Fin (m + n) => ¬ i.val < n)).filter
              (fun i => i.val - n ≤ j.val ∧ j.val ≤ i.val - n + n),
              w i * ι (g.coeff (n + (i.val - n) - j.val)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_ge : ¬ i.val < n := (Finset.mem_filter.mp hi).2
          dsimp only [sylMatrix, Matrix.of_apply]
          rw [if_neg hi_ge]
          split_ifs <;> simp
        rw [h2]
        refine Finset.sum_bij (fun ab hab => ⟨n + (m - 1 - ab.1), by
            have h := (Finset.mem_filter.mp hab).2; omega⟩)
          (fun ab hab => by
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1
            have h := (Finset.mem_filter.mp hab).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by dsimp [j]; omega⟩)
          (fun ab₁ h₁ ab₂ h₂ heq => by
            have hs1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h₁).1
            have hs2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h₂).1
            have hr1 := (Finset.mem_filter.mp h₁).2
            have hr2 := (Finset.mem_filter.mp h₂).2
            have hv : n + (m - 1 - ab₁.1) = n + (m - 1 - ab₂.1) := congrArg Fin.val heq
            exact Prod.ext (by omega) (by omega))
          (fun i hi => by
            have hi_ge : ¬ i.val < n := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hr := (Finset.mem_filter.mp hi).2
            refine ⟨(m - 1 - (i.val - n), n + (i.val - n) - j.val),
              Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp [j]; omega),
                by dsimp [j]; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun ab hab => by
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1
            have h := (Finset.mem_filter.mp hab).2
            congr 2
            dsimp [j]; omega)
    · -- `t ≥ m + n`: both `(A * fK).coeff t` and `(B * gK).coeff t` vanish!
      have h1 : (A * fK).coeff t = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : ab.1 < n
        · have hb : fK.natDegree < ab.2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
        · rw [hA_coeff, dif_neg ha, zero_mul]
      have h2 : (B * gK).coeff t = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : ab.1 < m
        · have hb : gK.natDegree < ab.2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
        · rw [hB_coeff, dif_neg ha, zero_mul]
      rw [h1, h2, add_zero]
  -- Now `fK ∣ B` with `deg B < m = deg fK`, so `B = 0`, hence `A = 0`, hence `w = 0`!
  have hfK_dvd_B : fK ∣ B := by
    have hmul : fK ∣ B * gK := ⟨-A, by
      have h := eq_neg_of_add_eq_zero_right hAB; rw [h]; ring⟩
    exact hcopK.dvd_of_dvd_mul_right hmul
  have hB0 : B = 0 := by
    by_contra hBne
    have hle : fK.natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hfK_dvd_B hBne
    have hBlt : B.natDegree < m := by
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hBne
      by_contra hge
      exact hne (by rw [Polynomial.leadingCoeff, hB_coeff, dif_neg hge])
    omega
  have hA0 : A = 0 := by
    rw [hB0, zero_mul, add_zero] at hAB
    exact (mul_eq_zero.mp hAB).resolve_right hfK_ne
  apply hw_ne
  ext i
  by_cases hi : i.val < n
  · have h := congrArg (fun p : Polynomial K => p.coeff (n - 1 - i.val)) hA0
    rw [hA_coeff, dif_pos (by omega), Polynomial.coeff_zero] at h
    have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin (m + n)) = i := Fin.ext (by dsimp; omega)
    rwa [hidx] at h
  · have h := congrArg (fun p : Polynomial K => p.coeff (m - 1 - (i.val - n))) hB0
    rw [hB_coeff, dif_pos (by omega), Polynomial.coeff_zero] at h
    have hidx : (⟨n + (m - 1 - (m - 1 - (i.val - n))), by omega⟩ : Fin (m + n)) = i :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at h

/-- Affine Bézout bound: two nonzero polynomials `P, Q ∈ ℝ[X, Y]` of total degrees `≤ m, n` with no
nonconstant common factor have at most `m * n` common real zeros. -/
private lemma bezout_coprime {P Q : P2} {m n : ℕ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hPm : P.totalDegree ≤ m) (hQn : Q.totalDegree ≤ n)
    (hcop : ∀ H : P2, H ∣ P → H ∣ Q → H.totalDegree = 0)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ z ∈ S, eval2 P z.1 z.2 = 0 ∧ eval2 Q z.1 z.2 = 0) :
    S.card ≤ m * n := by
  by_cases hm0 : P.totalDegree = 0
  · obtain ⟨a, rfl⟩ := eq_C_of_totalDegree_eq_zero hm0
    have ha : a ≠ 0 := by intro h; exact hP0 (by simp [h])
    have hS0 : S = ∅ := by
      ext z; simp only [Finset.notMem_empty, iff_false]
      intro hz; exact ha (by simpa [eval2] using (hS z hz).1)
    simp [hS0]
  by_cases hn0 : Q.totalDegree = 0
  · obtain ⟨b, rfl⟩ := eq_C_of_totalDegree_eq_zero hn0
    have hb : b ≠ 0 := by intro h; exact hQ0 (by simp [h])
    have hS0 : S = ∅ := by
      ext z; simp only [Finset.notMem_empty, iff_false]
      intro hz; exact hb (by simpa [eval2] using (hS z hz).2)
    simp [hS0]
  set m' := P.totalDegree
  set n' := Q.totalDegree
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero hm0
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero hn0
  -- Choose `c ∈ ℝ` avoiding roots of `topPoly P`, `topPoly Q`, and all pairwise slopes in `S`!
  let badSlopes : Finset ℝ :=
    (S ×ˢ S).image fun zz => (zz.1.1 - zz.2.1) / (zz.1.2 - zz.2.2)
  let bad : Finset ℝ := (topPoly P).roots.toFinset ∪ (topPoly Q).roots.toFinset ∪ badSlopes
  have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨c, -, hc_not⟩ := (hinf.sdiff bad.finite_toSet).nonempty
  have hc_P : (topPoly P).eval c ≠ 0 := by
    intro h0
    apply hc_not
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (topPoly_ne_zero hP0)]
    exact h0
  have hc_Q : (topPoly Q).eval c ≠ 0 := by
    intro h0
    apply hc_not
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (topPoly_ne_zero hQ0)]
    exact h0
  have hc_inj : Set.InjOn (fun z : ℝ × ℝ => z.1 - c * z.2) (S : Set (ℝ × ℝ)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases hy : z₁.2 = z₂.2
    · exact Prod.ext (by rw [hy] at heq; linarith) hy
    · exfalso
      apply hc_not
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, ?_⟩
      have hne : z₁.2 - z₂.2 ≠ 0 := sub_ne_zero.mpr hy
      field_simp [hne]
      linarith
  -- Apply shear `c` and pass to `RXY`!
  let f : RXY := toRXY (shearHom c P)
  let g : RXY := toRXY (shearHom c Q)
  have hf_deg_le : HasTotalDegLe f m' := by
    have h := toRXY_hasTotalDegLe (shearHom c P)
    rwa [totalDegree_shearHom] at h
  have hg_deg_le : HasTotalDegLe g n' := by
    have h := toRXY_hasTotalDegLe (shearHom c Q)
    rwa [totalDegree_shearHom] at h
  have hf_top : f.coeff m' ≠ 0 := by
    dsimp only [f]
    rw [coeff_top_toRXY_shearHom]
    exact Polynomial.C_ne_zero.mpr hc_P
  have hg_top : g.coeff n' ≠ 0 := by
    dsimp only [g]
    rw [coeff_top_toRXY_shearHom]
    exact Polynomial.C_ne_zero.mpr hc_Q
  have hf_natDeg : f.natDegree = m' :=
    le_antisymm (natDegree_le_of_hasTotalDegLe hf_deg_le) (Polynomial.le_natDegree_of_ne_zero hf_top)
  have hg_natDeg : g.natDegree = n' :=
    le_antisymm (natDegree_le_of_hasTotalDegLe hg_deg_le) (Polynomial.le_natDegree_of_ne_zero hg_top)
  have hf0 : f ≠ 0 := fun h0 => hf_top (by simp [h0])
  have hg0 : g ≠ 0 := fun h0 => hg_top (by simp [h0])
  have hcop_fg : ∀ h : RXY, h ∣ f → h ∣ g → h.natDegree = 0 := by
    intro h hhf hhg
    let H : P2 := shearHom (-c) (ofRXY h)
    have hHP : H ∣ P := by
      rcases hhf with ⟨q, hq⟩
      refine ⟨shearHom (-c) (ofRXY q), ?_⟩
      have h1 := congrArg (fun r => shearHom (-c) (ofRXY r)) hq
      have hinv : shearHom (-c) (shearHom c P) = P := (shearEquiv c).symm_apply_apply P
      simpa [f, H, ofRXY_toRXY, hinv] using h1
    have hHQ : H ∣ Q := by
      rcases hhg with ⟨q, hq⟩
      refine ⟨shearHom (-c) (ofRXY q), ?_⟩
      have h1 := congrArg (fun r => shearHom (-c) (ofRXY r)) hq
      have hinv : shearHom (-c) (shearHom c Q) = Q := (shearEquiv c).symm_apply_apply Q
      simpa [g, H, ofRXY_toRXY, hinv] using h1
    have hH0 : H.totalDegree = 0 := hcop H hHP hHQ
    have hof0 : (ofRXY h).totalDegree = 0 := by
      rwa [← totalDegree_shearHom (-c) (ofRXY h)]
    have hle := totalDegree_ofRXY_ge_natDegree h
    omega
  -- Compute Sylvester resultant `res = (sylMatrix f g m' n').det`!
  let res : RX := (sylMatrix f g m' n').det
  have hres_ne : res ≠ 0 := sylMatrix_det_ne_zero hf_natDeg hg_natDeg hf0 hg0 hcop_fg
  have hres_deg : res.natDegree ≤ m' * n' := sylMatrix_det_natDegree_le hf_deg_le hg_deg_le
  -- Every `(x, y) ∈ S` maps to a root `x - c * y` of `res`!
  have himg_sub : S.image (fun z : ℝ × ℝ => z.1 - c * z.2) ⊆ res.roots.toFinset := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hres_ne]
    refine sylMatrix_det_eval_eq_zero (le_of_eq hf_natDeg) (le_of_eq hg_natDeg) (by omega)
      (y := z.2) ?_ ?_
    · dsimp only [f]
      rw [evalRXY_toRXY, eval2_shearHom]
      simpa [sub_add_cancel] using (hS z hz).1
    · dsimp only [g]
      rw [evalRXY_toRXY, eval2_shearHom]
      simpa [sub_add_cancel] using (hS z hz).2
  calc S.card = (S.image (fun z : ℝ × ℝ => z.1 - c * z.2)).card :=
        (Finset.card_image_of_injOn hc_inj).symm
    _ ≤ res.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ res.roots.card := Multiset.toFinset_card_le _
    _ ≤ res.natDegree := Polynomial.card_roots' _
    _ ≤ m' * n' := hres_deg
    _ ≤ m * n := Nat.mul_le_mul hPm hQn

/-! ### Section 3: Regular real zero ⇒ continuous injective open arc -/

private lemma continuous_eval2 (P : P2) : Continuous (fun z : ℝ × ℝ => eval2 P z.1 z.2) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (fun z : ℝ × ℝ => eval2 (MvPolynomial.C a) z.1 z.2) = fun _ => a := by
      ext z; simp [eval2]
    rw [this]; exact continuous_const
  | add p q hp hq =>
    have : (fun z : ℝ × ℝ => eval2 (p + q) z.1 z.2) =
        fun z => eval2 p z.1 z.2 + eval2 q z.1 z.2 := by
      ext z; simp [eval2]
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have hX : Continuous (fun z : ℝ × ℝ => eval2 (MvPolynomial.X i) z.1 z.2) := by
      fin_cases i
      · have : (fun z : ℝ × ℝ => eval2 (MvPolynomial.X (0 : Fin 2)) z.1 z.2) = Prod.fst := by
          ext z; simp [eval2]
        rw [this]; exact continuous_fst
      · have : (fun z : ℝ × ℝ => eval2 (MvPolynomial.X (1 : Fin 2)) z.1 z.2) = Prod.snd := by
          ext z; simp [eval2]
        rw [this]; exact continuous_snd
    have : (fun z : ℝ × ℝ => eval2 (p * MvPolynomial.X i) z.1 z.2) =
        fun z => eval2 p z.1 z.2 * eval2 (MvPolynomial.X i) z.1 z.2 := by
      ext z; simp [eval2]
    rw [this]; exact hp.mul hX

private lemma hasDerivAt_eval2_snd (P : P2) (x y : ℝ) :
    HasDerivAt (fun t => eval2 P x t) (eval2 (MvPolynomial.pderiv 1 P) x y) y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : (fun t : ℝ => eval2 (MvPolynomial.C a) x t) = fun _ => a := by
      ext t; simp [eval2]
    have h2 : eval2 (MvPolynomial.pderiv 1 (MvPolynomial.C a)) x y = 0 := by
      simp [eval2, MvPolynomial.pderiv_C]
    rw [h1, h2]; exact hasDerivAt_const y a
  | add p q hp hq =>
    have h1 : (fun t : ℝ => eval2 (p + q) x t) = fun t => eval2 p x t + eval2 q x t := by
      ext t; simp [eval2]
    have h2 : eval2 (MvPolynomial.pderiv 1 (p + q)) x y =
        eval2 (MvPolynomial.pderiv 1 p) x y + eval2 (MvPolynomial.pderiv 1 q) x y := by
      simp [eval2]
    rw [h1, h2]; exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun t : ℝ => eval2 (MvPolynomial.X i) x t)
        (eval2 (MvPolynomial.pderiv 1 (MvPolynomial.X i)) x y) y := by
      fin_cases i
      · have h1 : (fun t : ℝ => eval2 (MvPolynomial.X (0 : Fin 2)) x t) = fun _ => x := by
          ext t; simp [eval2]
        have h2 : eval2 (MvPolynomial.pderiv 1 (MvPolynomial.X (0 : Fin 2))) x y = 0 := by
          simp [eval2, MvPolynomial.pderiv_X]
        rw [h1, h2]; exact hasDerivAt_const y x
      · have h1 : (fun t : ℝ => eval2 (MvPolynomial.X (1 : Fin 2)) x t) = fun t => t := by
          ext t; simp [eval2]
        have h2 : eval2 (MvPolynomial.pderiv 1 (MvPolynomial.X (1 : Fin 2))) x y = 1 := by
          simp [eval2, MvPolynomial.pderiv_X]
        rw [h1, h2]; exact hasDerivAt_id y
    have h1 : (fun t : ℝ => eval2 (p * MvPolynomial.X i) x t) =
        fun t => eval2 p x t * eval2 (MvPolynomial.X i) x t := by
      ext t; simp [eval2]
    have h2 : eval2 (MvPolynomial.pderiv 1 (p * MvPolynomial.X i)) x y =
        eval2 (MvPolynomial.pderiv 1 p) x y * eval2 (MvPolynomial.X i) x y +
        eval2 p x y * eval2 (MvPolynomial.pderiv 1 (MvPolynomial.X i)) x y := by
      rw [Derivation.leibniz]
      simp only [eval2, smul_eq_mul, map_add, map_mul]
      ring
    rw [h1, h2]; exact hp.mul hX

/-- Coordinate swap automorphism `X 0 ↔ X 1` on `MvPolynomial (Fin 2) ℝ`. -/
private noncomputable def swapPoly : P2 →ₐ[ℝ] P2 :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]

private lemma eval2_swapPoly (P : P2) (x y : ℝ) : eval2 (swapPoly P) x y = eval2 P y x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : swapPoly (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes swapPoly a
    simp [eval2, hC]
  | add p q hp hq =>
    simp only [eval2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [eval2, map_mul] at hp ⊢; rw [hp]
    fin_cases i <;> simp [swapPoly]

private lemma eval2_pderiv1_swapPoly (P : P2) (x y : ℝ) :
    eval2 (MvPolynomial.pderiv 1 (swapPoly P)) x y = eval2 (MvPolynomial.pderiv 0 P) y x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : swapPoly (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes swapPoly a
    simp [hC, eval2]
  | add p q hp hq =>
    simp only [map_add, eval2] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz]
    have hsw : eval2 (swapPoly p) x y = eval2 p y x := eval2_swapPoly p x y
    simp only [smul_eq_mul, map_add, map_mul, eval2] at hp hsw ⊢
    rw [hp, hsw]
    fin_cases i <;> simp [swapPoly, MvPolynomial.pderiv_X]

/-- If `H(x₀, y₀) = 0` and `(∂H/∂Y)(x₀, y₀) > 0`, there is an injective continuous open arc in `{H = 0}`. -/
private lemma arc_of_pderiv1_pos {H : P2} {x₀ y₀ : ℝ}
    (h0 : eval2 H x₀ y₀ = 0) (hpos : 0 < eval2 (MvPolynomial.pderiv 1 H) x₀ y₀) :
    ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
      ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a b, eval2 H (γ t).1 (γ t).2 = 0 := by
  -- Pick a small box `[x₀ - η, x₀ + η] × [y₀ - η, y₀ + η]` where `∂H/∂Y > 0`!
  have hcont_dy : Continuous (fun z : ℝ × ℝ => eval2 (MvPolynomial.pderiv 1 H) z.1 z.2) :=
    continuous_eval2 _
  have hmem_nhds : {z : ℝ × ℝ | 0 < eval2 (MvPolynomial.pderiv 1 H) z.1 z.2} ∈ nhds (x₀, y₀) :=
    (hcont_dy.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hmem_nhds
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₂
  let η : ℝ := min δ₁ δ₂ / 2
  have hη_pos : 0 < η := half_pos (lt_min hδ₁ hδ₂)
  have hdy_pos : ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η), ∀ y ∈ Set.Icc (y₀ - η) (y₀ + η),
      0 < eval2 (MvPolynomial.pderiv 1 H) x y := by
    intro x hx y hy
    have hη1 : η < δ₁ := by
      have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
      linarith
    have hη2 : η < δ₂ := by
      have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      linarith
    have hxU : x ∈ U₁ := hB₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hyU : y ∈ U₂ := hB₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    exact hU_sub ⟨hxU, hyU⟩
  -- Strict monotonicity of `y ↦ eval2 H x y` on `[y₀ - η, y₀ + η]` for `x ∈ [x₀ - η, x₀ + η]`!
  have hmono : ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η),
      StrictMonoOn (fun y => eval2 H x y) (Set.Icc (y₀ - η) (y₀ + η)) := by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_eval2 H).comp (continuous_const.prodMk continuous_id)).continuousOn ?_
    intro y hy
    have hderiv := (hasDerivAt_eval2_snd H x y).deriv
    rw [hderiv]
    exact hdy_pos x hx y (interior_subset hy)
  have hx₀_mem : x₀ ∈ Set.Icc (x₀ - η) (x₀ + η) := ⟨by linarith, by linarith⟩
  have hneg0 : eval2 H x₀ (y₀ - η) < 0 := by
    rw [← h0]
    exact hmono x₀ hx₀_mem ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hpos0 : 0 < eval2 H x₀ (y₀ + η) := by
    rw [← h0]
    exact hmono x₀ hx₀_mem ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- Pick `0 < ε ≤ η` so that for all `x ∈ (x₀ - ε, x₀ + ε)`, `H(x, y₀ - η) < 0 < H(x, y₀ + η)`!
  have hcont_lo : Continuous (fun x => eval2 H x (y₀ - η)) :=
    (continuous_eval2 H).comp (continuous_id.prodMk continuous_const)
  have hcont_hi : Continuous (fun x => eval2 H x (y₀ + η)) :=
    (continuous_eval2 H).comp (continuous_id.prodMk continuous_const)
  have hnhds_x : {x : ℝ | eval2 H x (y₀ - η) < 0 ∧ 0 < eval2 H x (y₀ + η)} ∈ nhds x₀ :=
    Filter.inter_mem
      ((hcont_lo.isOpen_preimage _ isOpen_Iio).mem_nhds hneg0)
      ((hcont_hi.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos0)
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds_x
  let ε : ℝ := min η ε₀
  have hε_pos : 0 < ε := lt_min hη_pos hε₀_pos
  -- For each `x ∈ (x₀ - ε, x₀ + ε)`, IVT gives a unique root `φ x ∈ (y₀ - η, y₀ + η)`!
  have hex_root : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε),
      ∃ y ∈ Set.Ioo (y₀ - η) (y₀ + η), eval2 H x y = 0 := by
    intro x hx
    have hx_ball : x ∈ Metric.ball x₀ ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : ε ≤ ε₀ := min_le_right _ _
      constructor <;> linarith [hx.1, hx.2]
    have ⟨hlo, hhi⟩ := hε₀_ball hx_ball
    have hcont_y : ContinuousOn (fun y => eval2 H x y) (Set.Icc (y₀ - η) (y₀ + η)) :=
      ((continuous_eval2 H).comp (continuous_const.prodMk continuous_id)).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (eval2 H x (y₀ - η)) (eval2 H x (y₀ + η)) := ⟨hlo, hhi⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo (by linarith : y₀ - η ≤ y₀ + η) hcont_y h0_mem
    exact ⟨y, hy_mem, hy_eq⟩
  classical
  let φ : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Ioo (x₀ - ε) (x₀ + ε) then Classical.choose (hex_root x hx) else y₀
  have hφ_mem : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), φ x ∈ Set.Ioo (y₀ - η) (y₀ + η) := by
    intro x hx; simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hex_root x hx)).1
  have hφ_zero : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), eval2 H x (φ x) = 0 := by
    intro x hx; simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hex_root x hx)).2
  -- Prove `ContinuousOn φ (Ioo (x₀ - ε) (x₀ + ε))` directly via strict monotonicity!
  have hφ_cont : ContinuousOn φ (Set.Ioo (x₀ - ε) (x₀ + ε)) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro r hr_pos
    have hy := hφ_mem x hx
    let r' : ℝ := min (r / 2) (min (φ x - (y₀ - η)) ((y₀ + η) - φ x))
    have hr'_pos : 0 < r' := lt_min (half_pos hr_pos) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
    have hx_Icc : x ∈ Set.Icc (x₀ - η) (x₀ + η) := by
      have hle : ε ≤ η := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlo_y : φ x - r' ∈ Set.Icc (y₀ - η) (y₀ + η) := by
      have h1 : r' ≤ φ x - (y₀ - η) := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith [hy.2]⟩
    have hhi_y : φ x + r' ∈ Set.Icc (y₀ - η) (y₀ + η) := by
      have h1 : r' ≤ (y₀ + η) - φ x := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith⟩
    have hneg_x : eval2 H x (φ x - r') < 0 := by
      rw [← hφ_zero x hx]
      exact hmono x hx_Icc hlo_y ⟨le_of_lt hy.1, le_of_lt hy.2⟩ (by linarith)
    have hpos_x : 0 < eval2 H x (φ x + r') := by
      rw [← hφ_zero x hx]
      exact hmono x hx_Icc ⟨le_of_lt hy.1, le_of_lt hy.2⟩ hhi_y (by linarith)
    have hcont1 : Continuous (fun t => eval2 H t (φ x - r')) :=
      (continuous_eval2 H).comp (continuous_id.prodMk continuous_const)
    have hcont2 : Continuous (fun t => eval2 H t (φ x + r')) :=
      (continuous_eval2 H).comp (continuous_id.prodMk continuous_const)
    have hnhds : {t : ℝ | eval2 H t (φ x - r') < 0 ∧ 0 < eval2 H t (φ x + r')} ∈ nhds x :=
      Filter.inter_mem
        ((hcont1.isOpen_preimage _ isOpen_Iio).mem_nhds hneg_x)
        ((hcont2.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos_x)
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ρ, hρ_pos, fun x' hx' hdist => ?_⟩
    have ⟨hlo', hhi'⟩ := hρ_ball hdist
    have hx'_Icc : x' ∈ Set.Icc (x₀ - η) (x₀ + η) := by
      have hle : ε ≤ η := min_le_left _ _
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hy' := hφ_mem x' hx'
    have hlt1 : φ x - r' < φ x' := by
      by_contra hle; push Not at hle
      have := (hmono x' hx'_Icc).monotoneOn ⟨le_of_lt hy'.1, le_of_lt hy'.2⟩ hlo_y hle
      rw [hφ_zero x' hx'] at this; linarith
    have hlt2 : φ x' < φ x + r' := by
      by_contra hle; push Not at hle
      have := (hmono x' hx'_Icc).monotoneOn hhi_y ⟨le_of_lt hy'.1, le_of_lt hy'.2⟩ hle
      rw [hφ_zero x' hx'] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have hr'_le : r' ≤ r / 2 := min_le_left _ _
    constructor <;> linarith
  refine ⟨x₀ - ε, x₀ + ε, by linarith, fun t => (t, φ t),
    continuousOn_id.prodMk hφ_cont, fun t₁ _ t₂ _ heq => congrArg Prod.fst heq,
    fun t ht => hφ_zero t ht⟩

/-- Any real zero `(x₀, y₀)` of `H` where at least one partial derivative is nonzero yields a
continuous injective open arc in `{H = 0}`. -/
private lemma arc_of_regular_zero {H : P2} {x₀ y₀ : ℝ}
    (h0 : eval2 H x₀ y₀ = 0)
    (hreg : eval2 (MvPolynomial.pderiv 0 H) x₀ y₀ ≠ 0 ∨
      eval2 (MvPolynomial.pderiv 1 H) x₀ y₀ ≠ 0) :
    ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
      ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a b, eval2 H (γ t).1 (γ t).2 = 0 := by
  rcases hreg with hdx | hdy
  · -- Swap coordinates so `∂(swapPoly H)/∂Y ≠ 0`!
    let H' : P2 := swapPoly H
    have h0' : eval2 H' y₀ x₀ = 0 := by rw [eval2_swapPoly, h0]
    have hdy' : eval2 (MvPolynomial.pderiv 1 H') y₀ x₀ ≠ 0 := by
      rwa [eval2_pderiv1_swapPoly]
    have hcase : ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
        ∀ t ∈ Set.Ioo a b, eval2 H' (γ t).1 (γ t).2 = 0 := by
      rcases lt_or_gt_of_ne hdy' with hneg | hpos
      · obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ :=
          arc_of_pderiv1_pos (H := -H') (x₀ := y₀) (y₀ := x₀)
            (by dsimp [eval2] at h0' ⊢; simp [h0'])
            (by dsimp [eval2] at hneg ⊢; simp [hneg])
        exact ⟨a, b, hab, γ, hcont, hinj, fun t ht => by
          have := hmap t ht; dsimp [eval2] at this ⊢; simpa using this⟩
      · exact arc_of_pderiv1_pos h0' hpos
    obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ := hcase
    refine ⟨a, b, hab, fun t => ((γ t).2, (γ t).1),
      (continuous_snd.prodMk continuous_fst).comp_continuousOn hcont,
      fun t₁ ht₁ t₂ ht₂ heq => hinj ht₁ ht₂ (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)),
      fun t ht => by have := hmap t ht; rwa [eval2_swapPoly] at this⟩
  · rcases lt_or_gt_of_ne hdy with hneg | hpos
    · obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ :=
        arc_of_pderiv1_pos (H := -H) (x₀ := x₀) (y₀ := y₀)
          (by dsimp [eval2] at h0 ⊢; simp [h0])
          (by dsimp [eval2] at hneg ⊢; simp [hneg])
      exact ⟨a, b, hab, γ, hcont, hinj, fun t ht => by
        have := hmap t ht; dsimp [eval2] at this ⊢; simpa using this⟩
    · exact arc_of_pderiv1_pos h0 hpos

/-! ### Section 4: Strong induction on `m + n` and proof of `mo-416273` -/

/-- A nonconstant polynomial in `MvPolynomial (Fin 2) ℝ` has a nonzero partial derivative of strictly
smaller total degree. -/
private lemma exists_pderiv_ne_zero {H : P2} (hpos : 0 < H.totalDegree) :
    ∃ i : Fin 2, MvPolynomial.pderiv i H ≠ 0 ∧
      (MvPolynomial.pderiv i H).totalDegree ≤ H.totalDegree - 1 := by
  have hne : H ≠ 0 := fun h0 => by simp [h0] at hpos
  have hsup : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨d, hd, hd_deg⟩ : ∃ d ∈ H.support, d 0 + d 1 = H.totalDegree := by
    obtain ⟨d, hd, hmax⟩ := H.support.exists_max_image (fun d => d 0 + d 1) hsup
    refine ⟨d, hd, le_antisymm ?_ ?_⟩
    · simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hd
    · rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun e he => ?_
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hmax e he
  have hpos_i : ∃ i : Fin 2, 0 < d i := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; omega
  obtain ⟨i, hi_pos⟩ := hpos_i
  refine ⟨i, ?_, ?_⟩
  · intro h0
    let e : Fin 2 →₀ ℕ := d - Finsupp.single i 1
    have hc := congrArg (fun p : P2 => p.coeff e) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hc
    have hadd : e + Finsupp.single i 1 = d := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [e]; omega
      · simp [e, hj]
    rw [hadd] at hc
    have hd_ne : H.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have he_val : e i + 1 = d i := by simp [e]; omega
    have hnat_ne : ((e i : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).elim hd_ne hnat_ne
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have hne' : (MvPolynomial.pderiv i H).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hne'
    have hmem : e + Finsupp.single i 1 ∈ H.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0; exact hne' (by simp [h0])
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle ⊢
    simp only [Finsupp.coe_add, Pi.add_apply] at hle
    fin_cases i <;> simp at hle ⊢ <;> omega

/-- General real Bézout dichotomy by strong induction on `m + n`: if nonzero `P, Q ∈ ℝ[X, Y]` of
total degrees `≤ m, n` have more than `m * n` common real zeros, then `{P = 0 ∧ Q = 0}` contains an
injective continuous image of an open interval. -/
private lemma exists_arc_of_gt_mul :
    ∀ (K : ℕ) (m n : ℕ) (P Q : P2),
      m + n ≤ K → P ≠ 0 → Q ≠ 0 → P.totalDegree ≤ m → Q.totalDegree ≤ n →
      ∀ S : Finset (ℝ × ℝ),
        (∀ z ∈ S, eval2 P z.1 z.2 = 0 ∧ eval2 Q z.1 z.2 = 0) →
        m * n < S.card →
        ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
          ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
          ∀ t ∈ Set.Ioo a b, eval2 P (γ t).1 (γ t).2 = 0 ∧ eval2 Q (γ t).1 (γ t).2 = 0 := by
  intro K
  induction K with
  | zero =>
    intro m n P Q hK hP0 hQ0 hPm hQn S hS hcard
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hm0; subst hn0
    have hbez := bezout_coprime hP0 hQ0 hPm hQn
      (fun H hHP _ => by
        have hH0 : H ≠ 0 := fun h0 => hP0 (zero_dvd_iff.mp (h0 ▸ hHP))
        rcases hHP with ⟨R, rfl⟩
        have hR0 : R ≠ 0 := fun h0 => hP0 (by simp [h0])
        have := totalDegree_mul_eq hH0 hR0
        omega) S hS
    omega
  | succ K ih =>
    intro m n P Q hK hP0 hQ0 hPm hQn S hS hcard
    by_cases hcop : ∀ H : P2, H ∣ P → H ∣ Q → H.totalDegree = 0
    · exfalso
      have hbez := bezout_coprime hP0 hQ0 hPm hQn hcop S hS
      omega
    · -- Pick a common divisor `H` of `P, Q` with minimal positive `totalDegree`!
      push Not at hcop
      have hex_d : ∃ d : ℕ, 0 < d ∧ ∃ H : P2, H ∣ P ∧ H ∣ Q ∧ H.totalDegree = d := by
        obtain ⟨H, hHP, hHQ, hHne⟩ := hcop
        exact ⟨H.totalDegree, Nat.pos_of_ne_zero hHne, H, hHP, hHQ, rfl⟩
      classical
      let d : ℕ := Nat.find hex_d
      obtain ⟨hd_pos, H, hHP, hHQ, hH_deg⟩ := Nat.find_spec hex_d
      have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ H' : P2, H' ∣ P ∧ H' ∣ Q ∧ H'.totalDegree = d') :=
        fun d' hd' => Nat.find_min hex_d hd'
      have hH0 : H ≠ 0 := fun h0 => hP0 (zero_dvd_iff.mp (h0 ▸ hHP))
      rcases hHP with ⟨P', hPeq⟩
      rcases hHQ with ⟨Q', hQeq⟩
      have hP'0 : P' ≠ 0 := fun h0 => hP0 (by rw [hPeq, h0, mul_zero])
      have hQ'0 : Q' ≠ 0 := fun h0 => hQ0 (by rw [hQeq, h0, mul_zero])
      have hdegP : P.totalDegree = d + P'.totalDegree := by
        rw [hPeq, totalDegree_mul_eq hH0 hP'0, hH_deg]
      have hdegQ : Q.totalDegree = d + Q'.totalDegree := by
        rw [hQeq, totalDegree_mul_eq hH0 hQ'0, hH_deg]
      have hdm : d ≤ m := by omega
      have hdn : d ≤ n := by omega
      -- Check if `H` has a regular real zero in `S`!
      by_cases hreg : ∃ z ∈ S, eval2 H z.1 z.2 = 0 ∧
          (eval2 (MvPolynomial.pderiv 0 H) z.1 z.2 ≠ 0 ∨
            eval2 (MvPolynomial.pderiv 1 H) z.1 z.2 ≠ 0)
      · obtain ⟨z, _, hzH, hzreg⟩ := hreg
        obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ := arc_of_regular_zero hzH hzreg
        refine ⟨a, b, hab, γ, hcont, hinj, fun t ht => ?_⟩
        have hHt := hmap t ht
        constructor
        · rw [hPeq]; dsimp only [eval2]; rw [map_mul]; dsimp only [eval2] at hHt; rw [hHt, zero_mul]
        · rw [hQeq]; dsimp only [eval2]; rw [map_mul]; dsimp only [eval2] at hHt; rw [hHt, zero_mul]
      · -- No regular real zero of `H` in `S`: bound `S_H` by `d * (d - 1)` via Bézout on `(H, H')`!
        push Not at hreg
        obtain ⟨i, hHi_ne, hHi_deg⟩ := exists_pderiv_ne_zero (hH_deg.symm ▸ hd_pos)
        let H' : P2 := MvPolynomial.pderiv i H
        have hH'0 : H' ≠ 0 := hHi_ne
        have hH'_deg : H'.totalDegree ≤ d - 1 := by simpa [H', hH_deg] using hHi_deg
        have hcop_HH' : ∀ D : P2, D ∣ H → D ∣ H' → D.totalDegree = 0 := by
          intro D hDH hDH'
          by_contra hDne
          have hD0 : D ≠ 0 := fun h0 => hH0 (zero_dvd_iff.mp (h0 ▸ hDH))
          rcases hDH' with ⟨R, hReq⟩
          have hR0 : R ≠ 0 := fun h0 => hH'0 (by rw [hReq, h0, mul_zero])
          have hDle : D.totalDegree ≤ H'.totalDegree := by
            rw [hReq, totalDegree_mul_eq hD0 hR0]; omega
          have hDlt : D.totalDegree < d := by omega
          exact hd_min D.totalDegree hDlt
            ⟨Nat.pos_of_ne_zero hDne, D, dvd_trans hDH ⟨P', hPeq⟩, dvd_trans hDH ⟨Q', hQeq⟩, rfl⟩
        let S_H : Finset (ℝ × ℝ) := S.filter (fun z => eval2 H z.1 z.2 = 0)
        let S' : Finset (ℝ × ℝ) := S.filter (fun z => eval2 H z.1 z.2 ≠ 0)
        have hS_H_zeros : ∀ z ∈ S_H, eval2 H z.1 z.2 = 0 ∧ eval2 H' z.1 z.2 = 0 := by
          intro z hz
          have ⟨hzS, hzH⟩ := Finset.mem_filter.mp hz
          refine ⟨hzH, ?_⟩
          have ⟨h0, h1⟩ := hreg z hzS hzH
          fin_cases i
          · exact h0
          · exact h1
        have hS_H_card : S_H.card ≤ d * (d - 1) :=
          bezout_coprime hH0 hH'0 (le_of_eq hH_deg) hH'_deg hcop_HH' S_H hS_H_zeros
        have hS'_zeros : ∀ z ∈ S', eval2 P' z.1 z.2 = 0 ∧ eval2 Q' z.1 z.2 = 0 := by
          intro z hz
          have ⟨hzS, hzH⟩ := Finset.mem_filter.mp hz
          have ⟨hzP, hzQ⟩ := hS z hzS
          rw [hPeq] at hzP; rw [hQeq] at hzQ
          simp only [eval2, map_mul] at hzP hzQ
          exact ⟨(mul_eq_zero.mp hzP).resolve_left hzH, (mul_eq_zero.mp hzQ).resolve_left hzH⟩
        have hsplit : S_H.card + S'.card = S.card :=
          Finset.card_filter_add_card_filter_not (s := S) (fun z => eval2 H z.1 z.2 = 0)
        -- Key arithmetic: `(m - d) * (n - d) + d * (d - 1) ≤ m * n` for `1 ≤ d ≤ min m n`!
        have harith : (m - d) * (n - d) + d * (d - 1) ≤ m * n := by
          have hd1 : 1 ≤ d := hd_pos
          zify [hdm, hdn, hd1]
          nlinarith
        have hS'_card : (m - d) * (n - d) < S'.card := by omega
        obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ :=
          ih (m - d) (n - d) P' Q' (by omega) hP'0 hQ'0 (by omega) (by omega) S' hS'_zeros hS'_card
        refine ⟨a, b, hab, γ, hcont, hinj, fun t ht => ?_⟩
        have ⟨hP't, hQ't⟩ := hmap t ht
        constructor
        · rw [hPeq]; dsimp only [eval2]; rw [map_mul]; dsimp only [eval2] at hP't; rw [hP't, mul_zero]
        · rw [hQeq]; dsimp only [eval2]; rw [map_mul]; dsimp only [eval2] at hQ't; rw [hQ't, mul_zero]

private lemma equation_ne_zero_and_deg {F : P2} (hF : F.totalDegree = 6) :
    OMA.S_mo_416273.equation F ≠ 0 ∧ (OMA.S_mo_416273.equation F).totalDegree ≤ 8 := by
  let d8 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![4, 4]
  have hd8_eval : MvPolynomial.X (0 : Fin 2) ^ 4 * MvPolynomial.X (1 : Fin 2) ^ 4 =
      MvPolynomial.monomial d8 (1 : ℝ) := by
    rw [monomial_eq_mul]
    simp [d8]
  have hFd8 : F.coeff d8 = 0 := by
    by_contra hne
    have hmem : d8 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    simp [d8, Finsupp.sum_fintype, Fin.sum_univ_two, hF] at hle
  constructor
  · intro h0
    have hc := congrArg (fun p : P2 => p.coeff d8) h0
    rw [OMA.S_mo_416273.equation, hd8_eval, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_pos rfl, hFd8, add_zero, MvPolynomial.coeff_zero] at hc
    exact one_ne_zero hc
  · rw [OMA.S_mo_416273.equation, hd8_eval]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by omega))
    refine (MvPolynomial.totalDegree_monomial_le d8 (1 : ℝ)).trans ?_
    simp [d8, Finsupp.sum_fintype, Fin.sum_univ_two]

end OMA.P_mo_416273

theorem OMA.solution : type_of% @OMA.S_mo_416273.main := by
  intro F₁ F₂ hF₁ hF₂ S hS hcard
  have ⟨hP₁0, hP₁deg⟩ := OMA.P_mo_416273.equation_ne_zero_and_deg hF₁
  have ⟨hP₂0, hP₂deg⟩ := OMA.P_mo_416273.equation_ne_zero_and_deg hF₂
  obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ :=
    OMA.P_mo_416273.exists_arc_of_gt_mul 16 8 8
      (OMA.S_mo_416273.equation F₁) (OMA.S_mo_416273.equation F₂)
      (by omega) hP₁0 hP₂0 hP₁deg hP₂deg S hS hcard
  exact ⟨a, b, hab, γ, hcont, hinj, hmap⟩


