import OMAStatements.S_mo_481569

namespace OMA.P_mo_481569

open OMA.S_mo_481569

/-! ### Part 1: Explicit properties of Andrianov's genus-2 Hecke operator T_k(p) -/

private lemma isHalfIntSym2_of_scale {p : ℕ} (hp : 2 ≤ p) {a b c : ℤ}
    (h : IsHalfIntSym2 ((p : ℤ) * a, (p : ℤ) * b, (p : ℤ) * c)) :
    IsHalfIntSym2 (a, b, c) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hp2 : (0 : ℤ) < (p : ℤ) * (p : ℤ) := by nlinarith
    have hmul : (p : ℤ) * (p : ℤ) * (b * b) ≤ (p : ℤ) * (p : ℤ) * (4 * a * c) := by
      nlinarith
    nlinarith

private lemma isHalfIntSym2_of_inf {p : ℕ} (hp : 2 ≤ p) {a b c : ℤ}
    (hdvd : (p : ℤ) ∣ c)
    (h : IsHalfIntSym2 ((p : ℤ) * a, b, c / (p : ℤ))) :
    IsHalfIntSym2 (a, b, c) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : (p : ℤ) * q / (p : ℤ) = q := Int.mul_ediv_cancel_left q (by omega)
  rw [hdiv] at h
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

private lemma isHalfIntSym2_of_j {p : ℕ} (hp : 2 ≤ p) {a b c jz : ℤ}
    (hdvd : (p : ℤ) ∣ (a + b * jz + c * jz * jz))
    (h : IsHalfIntSym2 ((a + b * jz + c * jz * jz) / (p : ℤ), b + 2 * c * jz, (p : ℤ) * c)) :
    IsHalfIntSym2 (a, b, c) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  rcases hdvd with ⟨q, hq⟩
  have hdiv : (a + b * jz + c * jz * jz) / (p : ℤ) = q := by
    rw [hq]
    exact Int.mul_ediv_cancel_left q (by omega)
  rw [hdiv] at h
  rcases h with ⟨h1, h2, h3⟩
  have hc : 0 ≤ c := by nlinarith
  have hdisc : b * b ≤ 4 * a * c := by
    have h4 : 4 * q * ((p : ℤ) * c) = 4 * (a + b * jz + c * jz * jz) * c := by
      rw [hq]
      ring
    linarith
  have ha : 0 ≤ a := by
    by_cases hc0 : c = 0
    · subst hc0
      have hb0 : b = 0 := by nlinarith
      subst hb0
      nlinarith
    · have hcpos : 0 < c := by omega
      nlinarith
  exact ⟨ha, hc, hdisc⟩

private lemma isHalfIntSym2_of_div {p : ℕ} (hp : 2 ≤ p) {a b c : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : (p : ℤ) ∣ c)
    (h : IsHalfIntSym2 (a / (p : ℤ), b / (p : ℤ), c / (p : ℤ))) :
    IsHalfIntSym2 (a, b, c) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  rcases ha with ⟨qa, rfl⟩
  rcases hb with ⟨qb, rfl⟩
  rcases hc with ⟨qc, rfl⟩
  rw [Int.mul_ediv_cancel_left qa (by omega),
      Int.mul_ediv_cancel_left qb (by omega),
      Int.mul_ediv_cancel_left qc (by omega)] at h
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hp2 : (0 : ℤ) ≤ (p : ℤ) * (p : ℤ) := by nlinarith
    nlinarith

private lemma siegelHeckeP_supported (k p : ℕ) (hp : 2 ≤ p)
    (R : Type) [CommRing R] (f : SiegelQExp R) (hf : SupportedOnHalfInt f) :
    SupportedOnHalfInt (siegelHeckeP k p f) := by
  intro T hT
  rcases T with ⟨a, b, c⟩
  unfold siegelHeckeP
  dsimp only
  have hScale : f ((p : ℤ) * a, (p : ℤ) * b, (p : ℤ) * c) = 0 :=
    hf _ (fun h => hT (isHalfIntSym2_of_scale hp h))
  have hInf : (if (p : ℤ) ∣ c then f ((p : ℤ) * a, b, c / (p : ℤ)) else 0) = 0 := by
    split_ifs with hd
    · exact hf _ (fun h => hT (isHalfIntSym2_of_inf hp hd h))
    · rfl
  have hJ : (∑ j : Fin p,
      if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
        f ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
           b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hd
    · exact hf _ (fun h => hT (isHalfIntSym2_of_j hp hd h))
    · rfl
  have hDiv : (if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c then
      f (a / (p : ℤ), b / (p : ℤ), c / (p : ℤ)) else 0) = 0 := by
    split_ifs with hd
    · exact hf _ (fun h => hT (isHalfIntSym2_of_div hp hd.1 hd.2.1 hd.2.2 h))
    · rfl
  rw [hScale, hInf, hJ, hDiv]
  simp

private lemma siegelHeckeP_mapQExp (k p : ℕ)
    (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (f : SiegelQExp R) :
    siegelHeckeP k p (mapQExp φ f) = mapQExp φ (siegelHeckeP k p f) := by
  funext T
  rcases T with ⟨a, b, c⟩
  unfold siegelHeckeP mapQExp
  dsimp only
  simp only [map_add, map_mul, map_pow, map_natCast, map_sum, apply_ite φ, map_zero]

private lemma siegelHeckeP_isCLinearOp (k p : ℕ) :
    IsCLinearOp (siegelHeckeP (R := ℂ) k p) := by
  constructor
  · intro f g
    funext T
    rcases T with ⟨a, b, c⟩
    unfold siegelHeckeP
    dsimp only [Pi.add_apply]
    have hsum :
        (∑ j : Fin p,
          if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
            f ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
               b + 2 * c * (j.val : ℤ), (p : ℤ) * c) +
            g ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
               b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
          else 0) =
        (∑ j : Fin p,
          if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
            f ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
               b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
          else 0) +
        (∑ j : Fin p,
          if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
            g ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
               b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [hsum]
    split_ifs <;> ring
  · intro α f
    funext T
    rcases T with ⟨a, b, c⟩
    unfold siegelHeckeP
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have hsum :
        (∑ j : Fin p,
          if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
            α * f ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
               b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
          else 0) =
        α * (∑ j : Fin p,
          if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
            f ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ)) / (p : ℤ),
               b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [hsum]
    split_ifs <;> ring

private lemma siegelHeckeP_two_identity (k : ℕ) (f : SiegelQExp ℂ) :
    siegelHeckeP k 2 f (1, 0, 1) = f (2, 0, 2) + (2 : ℂ) ^ (k - 2) * f (1, 2, 2) := by
  unfold siegelHeckeP
  dsimp only
  rw [Fin.sum_univ_two]
  have h1 : ¬ ((2 : ℤ) ∣ 1) := by decide
  simp [h1]

/-! ### Part 2 & 3: Linear algebra over Q and Z, rational coordinates, and Cayley-Hamilton -/

/-- Gaussian elimination over Q: if a C-linear combination of C-linearly independent
    Q-valued functions has Q-valued output everywhere, then all coefficients lie in Q. -/
private lemma rat_coords_of_rat_linComb :
    ∀ (d : ℕ) {α : Type} (basis : Fin d → α → ℚ),
      (∀ c : Fin d → ℂ, (∀ x, ∑ i : Fin d, c i * (basis i x : ℂ) = 0) → ∀ i, c i = 0) →
      ∀ (c : Fin d → ℂ) (g : α → ℚ),
        (∀ x, ∑ i : Fin d, c i * (basis i x : ℂ) = (g x : ℂ)) →
        ∃ q : Fin d → ℚ, ∀ i, c i = (q i : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro α basis _ c g _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro α basis hIndep c g hEq
    have h0ne : ∃ x0 : α, basis 0 x0 ≠ 0 := by
      by_contra hAll
      push Not at hAll
      have hZero : ∀ x, ∑ i : Fin (d + 1),
          (if i = 0 then (1 : ℂ) else 0) * (basis i x : ℂ) = 0 := by
        intro x
        rw [Fin.sum_univ_succ]
        simp [hAll x]
      have h10 := hIndep (fun i => if i = 0 then (1 : ℂ) else 0) hZero 0
      simp at h10
    rcases h0ne with ⟨x0, hx0⟩
    have hx0C : (basis 0 x0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hx0
    let basis' : Fin d → α → ℚ :=
      fun j x => basis j.succ x - (basis j.succ x0 / basis 0 x0) * basis 0 x
    let g' : α → ℚ :=
      fun x => g x - (g x0 / basis 0 x0) * basis 0 x
    have hIndep' : ∀ c' : Fin d → ℂ,
        (∀ x, ∑ j : Fin d, c' j * (basis' j x : ℂ) = 0) → ∀ j, c' j = 0 := by
      intro c' hZero'
      let c0 : ℂ := - ∑ j : Fin d, c' j * ((basis j.succ x0 / basis 0 x0 : ℚ) : ℂ)
      let cFull : Fin (d + 1) → ℂ := Fin.cons c0 c'
      have hFullZero : ∀ x, ∑ i : Fin (d + 1), cFull i * (basis i x : ℂ) = 0 := by
        intro x
        rw [Fin.sum_univ_succ]
        simp only [cFull, Fin.cons_zero, Fin.cons_succ]
        have hstep :
            ∑ j : Fin d, c' j * (basis' j x : ℂ) =
              ∑ j : Fin d, c' j * (basis j.succ x : ℂ) -
                (∑ j : Fin d, c' j * ((basis j.succ x0 / basis 0 x0 : ℚ) : ℂ)) *
                  (basis 0 x : ℂ) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [basis', Rat.cast_sub, Rat.cast_mul]
          ring
        have hz := hZero' x
        rw [hstep] at hz
        dsimp only [c0]
        linear_combination hz
      intro j
      have hj := hIndep cFull hFullZero j.succ
      simpa [cFull] using hj
    have hEq' : ∀ x, ∑ j : Fin d, c j.succ * (basis' j x : ℂ) = (g' x : ℂ) := by
      intro x
      have hx0Eq := hEq x0
      rw [Fin.sum_univ_succ] at hx0Eq
      have hxEq := hEq x
      rw [Fin.sum_univ_succ] at hxEq
      have hmul : (∑ j : Fin d, c j.succ * (basis' j x : ℂ)) * (basis 0 x0 : ℂ) =
          (g' x : ℂ) * (basis 0 x0 : ℂ) := by
        have hL : (∑ j : Fin d, c j.succ * (basis' j x : ℂ)) * (basis 0 x0 : ℂ) =
            (∑ j : Fin d, c j.succ * (basis j.succ x : ℂ)) * (basis 0 x0 : ℂ) -
            (∑ j : Fin d, c j.succ * (basis j.succ x0 : ℂ)) * (basis 0 x : ℂ) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [basis', Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
          field_simp [hx0C]
        have hR : (g' x : ℂ) * (basis 0 x0 : ℂ) =
            (g x : ℂ) * (basis 0 x0 : ℂ) - (g x0 : ℂ) * (basis 0 x : ℂ) := by
          simp only [g', Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
          field_simp [hx0C]
        rw [hL, hR]
        linear_combination (basis 0 x0 : ℂ) * hxEq - (basis 0 x : ℂ) * hx0Eq
      exact mul_right_cancel₀ hx0C hmul
    rcases ih basis' hIndep' (fun j => c j.succ) g' hEq' with ⟨q', hq'⟩
    let q0 : ℚ := (g x0 - ∑ j : Fin d, q' j * basis j.succ x0) / basis 0 x0
    refine ⟨Fin.cons q0 q', ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      have hx0Eq := hEq x0
      rw [Fin.sum_univ_succ] at hx0Eq
      have hsumQ : ∑ j : Fin d, c j.succ * (basis j.succ x0 : ℂ) =
          ((∑ j : Fin d, q' j * basis j.succ x0 : ℚ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro j _
        rw [hq' j]
      rw [hsumQ] at hx0Eq
      have hmul : c 0 * (basis 0 x0 : ℂ) = (q0 : ℂ) * (basis 0 x0 : ℂ) := by
        simp only [q0, Rat.cast_div, Rat.cast_sub]
        field_simp [hx0C]
        linear_combination hx0Eq
      exact mul_right_cancel₀ hx0C hmul
    · intro j
      simpa using hq' j

private lemma isCLinearOp_map_zero {T : SiegelQExp ℂ → SiegelQExp ℂ} (hT : IsCLinearOp T) :
    T 0 = 0 := by
  have h := hT.2 0 0
  simpa using h

private lemma isCLinearOp_finset_sum {ι : Type} {T : SiegelQExp ℂ → SiegelQExp ℂ}
    (hT : IsCLinearOp T) (s : Finset ι) (c : ι → ℂ) (f : ι → SiegelQExp ℂ) :
    T (fun x => ∑ i ∈ s, c i * f i x) = fun x => ∑ i ∈ s, c i * T (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCLinearOp_map_zero hT
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, c i * f i x) =
        c a • f a + (fun x => ∑ i ∈ s, c i * f i x) := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [hfun, hT.1, hT.2, ih]
    funext x
    rw [Finset.sum_insert ha]
    rfl

private lemma isCLinearOp_linCombC {d : ℕ} {T : SiegelQExp ℂ → SiegelQExp ℂ}
    (hT : IsCLinearOp T) (basis : Fin d → SiegelQExp ℂ) (c : Fin d → ℂ) :
    T (linCombC basis c) = linCombC (fun i => T (basis i)) c :=
  isCLinearOp_finset_sum hT Finset.univ c basis

private lemma matrix_map_pow {d : ℕ} {R : Type} [CommRing R] (φ : R →+* ℂ)
    (A : Matrix (Fin d) (Fin d) R) :
    ∀ n : ℕ, (A ^ n).map φ = (A.map φ) ^ n := by
  intro n
  induction n with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_pow_mulVec_eigenvector {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) (lam : ℂ) (hv : B.mulVec v = lam • v) :
    ∀ n : ℕ, (B ^ n).mulVec v = (lam ^ n) • v := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ, mul_comm]

private lemma aeval_matrix_map_mulVec {d : ℕ} {R : Type} [CommRing R] (φ : R →+* ℂ)
    (A : Matrix (Fin d) (Fin d) R) (v : Fin d → ℂ) (lam : ℂ)
    (hv : (A.map φ).mulVec v = lam • v) (P : Polynomial R) :
    ((Polynomial.aeval A P).map φ).mulVec v = (Polynomial.eval₂ φ lam P) • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval₂_add, add_smul]
    have hmap : (Polynomial.aeval A p + Polynomial.aeval A q).map φ =
        (Polynomial.aeval A p).map φ + (Polynomial.aeval A q).map φ := by
      ext i j
      simp
    rw [hmap, Matrix.add_mulVec, hp, hq]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial]
    have hmap : ((algebraMap R (Matrix (Fin d) (Fin d) R)) r * A ^ n).map φ =
        (φ r) • (A.map φ) ^ n := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      ext i j
      simp [← matrix_map_pow φ A n]
    rw [hmap, Matrix.smul_mulVec, matrix_pow_mulVec_eigenvector (A.map φ) v lam hv n, smul_smul]

/-- Cayley-Hamilton eigenvalue theorem over any nontrivial commutative ring R mapped to C. -/
private lemma charpoly_eval_eigenvalue {d : ℕ} {R : Type} [CommRing R] [Nontrivial R]
    (φ : R →+* ℂ) (A : Matrix (Fin d) (Fin d) R) (v : Fin d → ℂ) (lam : ℂ)
    (hv0 : v ≠ 0) (hv : (A.map φ).mulVec v = lam • v) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
      Polynomial.eval₂ φ lam A.charpoly = 0 := by
  refine ⟨Matrix.charpoly_monic A, ?_, ?_⟩
  · simp [Matrix.charpoly_natDegree_eq_dim A]
  · have hCH := aeval_matrix_map_mulVec φ A v lam hv A.charpoly
    rw [Matrix.aeval_self_charpoly A] at hCH
    have hzero : ((0 : Matrix (Fin d) (Fin d) R).map φ).mulVec v = 0 := by
      have hm : (0 : Matrix (Fin d) (Fin d) R).map φ = 0 := by
        ext i j
        simp
      rw [hm, Matrix.zero_mulVec]
    rw [hzero] at hCH
    exact (smul_eq_zero.mp hCH.symm).resolve_right hv0

/-- Matrix representation of an operator T on a C-linearly independent basis yields
    the eigenvalue equation (A.map φ) *ᵥ v = lam • v for every eigenform. -/
private lemma eigen_matrix_charpoly {d : ℕ} {R : Type} [CommRing R] [Nontrivial R]
    (φ : R →+* ℂ) (basisC : Fin d → SiegelQExp ℂ)
    (hIndep : ∀ c : Fin d → ℂ, linCombC basisC c = 0 → ∀ i, c i = 0)
    (T : SiegelQExp ℂ → SiegelQExp ℂ) (hT : IsCLinearOp T)
    (A : Matrix (Fin d) (Fin d) R)
    (hMat : ∀ i, T (basisC i) = linCombC basisC (fun j => φ (A j i)))
    (F : SiegelQExp ℂ) (v : Fin d → ℂ) (hFv : F = linCombC basisC v)
    (hFne : F ≠ 0) (lam : ℂ) (hEig : T F = lam • F) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
      Polynomial.eval₂ φ lam A.charpoly = 0 := by
  have hv0 : v ≠ 0 := by
    intro hv
    apply hFne
    rw [hFv, hv]
    funext x
    simp [linCombC]
  have hTF : T F = linCombC basisC ((A.map φ).mulVec v) := by
    rw [hFv, isCLinearOp_linCombC hT]
    funext x
    simp only [linCombC, hMat]
    have h1 : ∑ i : Fin d, v i * ∑ j : Fin d, φ (A j i) * basisC j x =
        ∑ i : Fin d, ∑ j : Fin d, (φ (A j i) * v i) * basisC j x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    simp [Matrix.mulVec, dotProduct]
  have hlamF : lam • F = linCombC basisC (lam • v) := by
    rw [hFv]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, linCombC, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiff : linCombC basisC ((A.map φ).mulVec v - lam • v) = 0 := by
    funext x
    have hEqx : T F x = (lam • F) x := congrFun hEig x
    rw [hTF, hlamF] at hEqx
    simp only [linCombC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr hEqx
  have hMulVec : (A.map φ).mulVec v = lam • v := by
    funext i
    exact sub_eq_zero.mp (hIndep _ hdiff i)
  exact charpoly_eval_eigenvalue φ A v lam hv0 hMulVec

private lemma part2_general {d : ℕ} (basis : Fin d → SiegelQExp ℚ) (V : SiegelQExp ℂ → Prop)
    (hBasis : HasRatBasis d basis V)
    (T : SiegelQExp ℂ → SiegelQExp ℂ)
    (hT : IsCLinearOp T)
    (hPresV : ∀ f, V f → V (T f))
    (hPresQ : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (T f)) :
    ∃ A : Matrix (Fin d) (Fin d) ℚ,
      (∀ i, T (mapQExp (Rat.castHom ℂ) (basis i)) =
        linCombC (fun j => mapQExp (Rat.castHom ℂ) (basis j)) (fun j => (A j i : ℂ))) ∧
      (∀ (F : SiegelQExp ℂ) (lam : ℂ),
        V F → F ≠ 0 → T F = lam • F →
        A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
        Polynomial.eval₂ (Rat.castHom ℂ) lam A.charpoly = 0) := by
  let basisC : Fin d → SiegelQExp ℂ := fun i => mapQExp (Rat.castHom ℂ) (basis i)
  have hIndepFn : ∀ c : Fin d → ℂ,
      (∀ x, ∑ i : Fin d, c i * (basis i x : ℂ) = 0) → ∀ i, c i = 0 := by
    intro c hc
    apply hBasis.2 c
    funext x
    simpa [linCombC, mapQExp] using hc x
  have hCols : ∀ i : Fin d, ∃ q : Fin d → ℚ,
      T (basisC i) = linCombC basisC (fun j => (q j : ℂ)) := by
    intro i
    have hbiV : V (basisC i) := by
      rw [hBasis.1]
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      funext x
      simp [linCombC, basisC]
    have hbiQ : HasRatCoeffs (basisC i) := ⟨basis i, rfl⟩
    have hTbiV : V (T (basisC i)) := hPresV _ hbiV
    have hTbiQ : HasRatCoeffs (T (basisC i)) := hPresQ _ hbiV hbiQ
    rcases (hBasis.1 _).mp hTbiV with ⟨c, hc⟩
    rcases hTbiQ with ⟨g, hg⟩
    have hEq : ∀ x, ∑ j : Fin d, c j * (basis j x : ℂ) = (g x : ℂ) := by
      intro x
      have hx := congrFun (hc.symm.trans hg) x
      simpa [linCombC, basisC, mapQExp] using hx
    rcases rat_coords_of_rat_linComb d basis hIndepFn c g hEq with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hc]
    funext x
    simp [linCombC, basisC, hq]
  choose cols hcols using hCols
  let A : Matrix (Fin d) (Fin d) ℚ := fun j i => cols i j
  refine ⟨A, ?_, ?_⟩
  · intro i
    exact hcols i
  · intro F lam hFV hFne hEig
    rcases (hBasis.1 F).mp hFV with ⟨v, hFv⟩
    exact eigen_matrix_charpoly (Rat.castHom ℂ) basisC hBasis.2 T hT A
      (fun i => by simpa [A] using hcols i) F v hFv hFne lam hEig

/-! ### Part 4: Self-adjointness implies real eigenvalues -/

private lemma self_adjoint_eigenvalue_real {V : SiegelQExp ℂ → Prop}
    (H : HermitianInnerProd V) (T : SiegelQExp ℂ → SiegelQExp ℂ)
    (F : SiegelQExp ℂ) (lam : ℂ)
    (hFV : V F) (hFne : F ≠ 0) (hTFV : V (T F))
    (hSA : H.ip (T F) F = H.ip F (T F))
    (hEig : T F = lam • F) :
    lam.im = 0 := by
  have h1 : H.ip (T F) F = lam * H.ip F F := by
    rw [hEig, H.map_smul_left lam F F hFV hFV]
  have h2 : H.ip (T F) F = starRingEnd ℂ (H.ip (T F) F) :=
    hSA.trans (H.conj_symm (T F) F hTFV hFV)
  have hSelfConj : starRingEnd ℂ (H.ip F F) = H.ip F F :=
    (H.conj_symm F F hFV hFV).symm
  have h3 : lam * H.ip F F = starRingEnd ℂ lam * H.ip F F := by
    calc
      lam * H.ip F F = H.ip (T F) F := h1.symm
      _ = starRingEnd ℂ (H.ip (T F) F) := h2
      _ = starRingEnd ℂ (lam * H.ip F F) := by rw [h1]
      _ = starRingEnd ℂ lam * starRingEnd ℂ (H.ip F F) := map_mul (starRingEnd ℂ) _ _
      _ = starRingEnd ℂ lam * H.ip F F := by rw [hSelfConj]
  have hConj : starRingEnd ℂ lam = lam :=
    (mul_right_cancel₀ (H.pos_def F hFV hFne) h3).symm
  exact Complex.conj_eq_iff_im.mp hConj

end OMA.P_mo_481569

theorem OMA.solution : type_of% @OMA.S_mo_481569.main := by
  open OMA.S_mo_481569 OMA.P_mo_481569 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a, 1b, 1c
    intro k p hp
    exact ⟨siegelHeckeP_supported k p hp, siegelHeckeP_mapQExp k p, siegelHeckeP_isCLinearOp k p⟩
  · -- Part 1d
    exact siegelHeckeP_two_identity
  · -- Part 2
    intro d basis V hBasis
    refine ⟨?_, ?_⟩
    · intro T hT hPresV hPresQ
      exact part2_general basis V hBasis T hT hPresV hPresQ
    · intro k p hp hPresV F lam hFV hFne hEig
      have hPresQ : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (siegelHeckeP k p f) := by
        intro f _ ⟨g, hg⟩
        refine ⟨siegelHeckeP k p g, ?_⟩
        rw [hg, siegelHeckeP_mapQExp]
      rcases part2_general basis V hBasis (siegelHeckeP k p) (siegelHeckeP_isCLinearOp k p)
          hPresV hPresQ with ⟨A, _, hAlg⟩
      exact ⟨A.charpoly, hAlg F lam hFV hFne hEig⟩
  · -- Part 3
    intro d basis V hBasis T hT hIntCols F lam hFV hFne hEig
    choose cols hcols using hIntCols
    let A : Matrix (Fin d) (Fin d) ℤ := fun j i => cols i j
    rcases (hBasis.1 F).mp hFV with ⟨v, hFv⟩
    exact ⟨A.charpoly, eigen_matrix_charpoly (Int.castRingHom ℂ)
      (fun i => mapQExp (Int.castRingHom ℂ) (basis i)) hBasis.2 T hT A
      (fun i => by simpa [A] using hcols i) F v hFv hFne lam hEig⟩
  · -- Part 4
    intro d basis V H Ts F lams hBasis hFV hFne hLin hPresV hPresQ hSA hEig n
    refine ⟨?_, ?_⟩
    · exact self_adjoint_eigenvalue_real H (Ts n) F (lams n) hFV hFne (hPresV n F hFV)
        (hSA n F F hFV hFV) (hEig n)
    · rcases part2_general basis V hBasis (Ts n) (hLin n) (hPresV n) (hPresQ n) with
        ⟨A, _, hAlg⟩
      exact ⟨A.charpoly, hAlg F (lams n) hFV hFne (hEig n)⟩
