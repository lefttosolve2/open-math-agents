import OMAStatements.S_mo_283088

namespace OMA.S_mo_283088.Proof

open OMA.S_mo_283088 Polynomial

private theorem kodaira_monodromy_and_invariants (F : KodairaFiber) :
    matDet (monodromyMatrix F) = 1 ∧
    (match F with
      | .I _ => ∀ v : ℤ × ℤ, matMulVec (monodromyMatrix F) v = v ↔ v.2 = 0
      | _ => ∀ v : ℤ × ℤ, matMulVec (monodromyMatrix F) v = v ↔ v = (0, 0)) ∧
    (eulerNum F : ℤ) - (numComponents F : ℤ) + (invariantRank F : ℤ) = 1 ∧
    eval 1 (chiY_fiber F) = (eulerNum F : ℤ) := by
  cases F with
  | I mPred =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [matDet, monodromyMatrix]
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq, one_mul, zero_mul, zero_add]
      constructor
      · rintro ⟨h1, _⟩
        have hmul : ((mPred : ℤ) + 1) * b = 0 := by omega
        have hne : ((mPred : ℤ) + 1) ≠ 0 := by omega
        exact (mul_eq_zero.mp hmul).resolve_left hne
      · intro hb
        subst hb
        simp
    · simp [eulerNum, numComponents, invariantRank]
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum]
      ring
  | II =>
    refine ⟨by simp [matDet, monodromyMatrix], ?_, by simp [eulerNum, numComponents, invariantRank], ?_⟩
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]
  | III =>
    refine ⟨by simp [matDet, monodromyMatrix], ?_, by simp [eulerNum, numComponents, invariantRank], ?_⟩
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]
  | IV =>
    refine ⟨by simp [matDet, monodromyMatrix], ?_, by simp [eulerNum, numComponents, invariantRank], ?_⟩
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]
  | IStar m =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [matDet, monodromyMatrix]
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = 0 := by omega
        subst hb
        simp at h1
        omega
      · rintro ⟨rfl, rfl⟩
        simp
    · simp [eulerNum, numComponents, invariantRank]
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]
      ring
  | IVStar =>
    refine ⟨by simp [matDet, monodromyMatrix], ?_, by simp [eulerNum, numComponents, invariantRank], ?_⟩
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]
  | IIIStar =>
    refine ⟨by simp [matDet, monodromyMatrix], ?_, by simp [eulerNum, numComponents, invariantRank], ?_⟩
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]
  | IIStar =>
    refine ⟨by simp [matDet, monodromyMatrix], ?_, by simp [eulerNum, numComponents, invariantRank], ?_⟩
    · intro ⟨a, b⟩
      simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · simp [chiY_fiber, chiY_P1, chiY_pt, eulerNum, numComponents]

private theorem invariantRank_le_one (F : KodairaFiber) : invariantRank F ≤ 1 := by
  cases F <;> simp [invariantRank]

private theorem numComponents_pos (F : KodairaFiber) : 1 ≤ numComponents F := by
  cases F <;> simp [numComponents]

private theorem additive_plus_inv (fibers : List KodairaFiber) :
    additiveCount fibers + fibers.foldr (fun F acc => invariantRank F + acc) 0 = fibers.length := by
  induction fibers with
  | nil => rfl
  | cons F rest ih =>
    simp only [additiveCount, List.foldr_cons, List.length_cons] at ih ⊢
    have hle := invariantRank_le_one F
    omega

private theorem extraVert_relation (fibers : List KodairaFiber) :
    ((fibers.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ) =
      (totalFiberEuler fibers : ℤ) - 2 * (fibers.length : ℤ) +
        ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) := by
  induction fibers with
  | nil => simp [totalFiberEuler]
  | cons F rest ih =>
    simp only [totalFiberEuler, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    have hpos := numComponents_pos F
    have hrel := (kodaira_monodromy_and_invariants F).2.2.1
    have hsub : ((numComponents F - 1 : ℕ) : ℤ) = (numComponents F : ℤ) - 1 := by omega
    omega

private theorem chiY_fiber_closed (F : KodairaFiber) :
    chiY_fiber F =
      C ((1 - invariantRank F : ℕ) : ℤ) +
        C ((eulerNum F : ℤ) - ((1 - invariantRank F : ℕ) : ℤ)) * X := by
  cases F with
  | I mPred =>
    simp only [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, Nat.sub_self, Nat.cast_zero,
      sub_zero, map_zero, zero_add]
    ring
  | II =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents]
  | III =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents]
    ring
  | IV =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents]
    ring
  | IStar m =>
    simp only [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents, Nat.sub_zero,
      Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
    have hm : ((m + 5 - 1 : ℕ) : ℤ) = (m : ℤ) + 4 := by omega
    rw [hm]
    simp only [map_add, map_sub, map_one, map_ofNat]
    ring
  | IVStar =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents]
    ring
  | IIIStar =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents]
    ring
  | IIStar =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents]
    ring

private theorem chiY_naive_closed (fibers : List KodairaFiber) :
    chiY_naive fibers =
      C (additiveCount fibers : ℤ) +
        C ((totalFiberEuler fibers : ℤ) - (additiveCount fibers : ℤ)) * X := by
  unfold chiY_naive chiY_ellipticCurve
  rw [mul_zero, zero_add]
  induction fibers with
  | nil => simp [additiveCount, totalFiberEuler]
  | cons F rest ih =>
    simp only [additiveCount, totalFiberEuler, List.foldr_cons, Nat.cast_add] at ih ⊢
    rw [ih, chiY_fiber_closed F]
    simp only [map_add, map_sub]
    ring

private theorem chiY_leray_closed (n : ℕ) (fibers : List KodairaFiber)
    (hE : totalFiberEuler fibers = 12 * n) :
    chiY_leray n fibers = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
  unfold chiY_leray chiY_IC_VHS chiO_P1 chiY_P1
  dsimp only
  rw [extraVert_relation fibers, hE]
  simp only [Nat.cast_mul, Nat.cast_ofNat, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

private theorem coeff_add' (p q : Polynomial ℤ) (k : ℕ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  cases p; cases q; rfl

private theorem coeff_quad_0 (a b c : ℤ) :
    (C a + C b * X + C c * X ^ 2).coeff 0 = a := by
  rw [coeff_add', coeff_add', coeff_C, C_mul_X_pow_eq_monomial, coeff_monomial,
    ← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]
  simp

private theorem coeff_quad_2 (a b c : ℤ) :
    (C a + C b * X + C c * X ^ 2).coeff 2 = c := by
  rw [coeff_add', coeff_add', coeff_C, C_mul_X_pow_eq_monomial, coeff_monomial,
    ← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]
  simp

private theorem coeff_linear_2 (a b : ℤ) :
    (C a + C b * X).coeff 2 = 0 := by
  rw [coeff_add', coeff_C, ← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]
  simp

private theorem leray_props (n : ℕ) (fibers : List KodairaFiber)
    (hE : totalFiberEuler fibers = 12 * n) :
    chiY_leray n fibers = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 ∧
    eval 0 (chiY_leray n fibers) = (n : ℤ) ∧
    eval 1 (chiY_leray n fibers) = 12 * (n : ℤ) ∧
    eval (-1) (chiY_leray n fibers) = -8 * (n : ℤ) ∧
    (∀ k : ℕ, k ≤ 2 → (chiY_leray n fibers).coeff k = (chiY_leray n fibers).coeff (2 - k)) := by
  have hL := chiY_leray_closed n fibers hE
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · rw [hL]; simp
  · rw [hL]; simp; ring
  · rw [hL]; simp; ring
  · intro k hk
    rw [hL]
    rcases k with _ | _ | _ | k
    · rw [coeff_quad_0, coeff_quad_2]
    · rfl
    · rw [coeff_quad_2, coeff_quad_0]
    · omega

private theorem chiYc_smoothLocus_closed (n : ℕ) (fibers : List KodairaFiber) :
    chiYc_smoothLocus n fibers =
      (1 - X) * (C (n : ℤ) * (1 - X) - C (additiveCount fibers : ℤ)) := by
  unfold chiYc_smoothLocus chiYc_VHS chiY_IC_VHS chiYc_puncturedP1 chiY_P1 chiY_pt chiO_P1
  dsimp only
  have hlen : (fibers.length : ℤ) =
      (additiveCount fibers : ℤ) +
        ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) := by
    have h := additive_plus_inv fibers
    omega
  rw [hlen]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

private theorem stratification_props (n : ℕ) (fibers : List KodairaFiber)
    (hE : totalFiberEuler fibers = 12 * n) :
    let A := additiveCount fibers
    chiYc_smoothLocus n fibers = (1 - X) * (C (n : ℤ) * (1 - X) - C (A : ℤ)) ∧
    eval 1 (chiYc_smoothLocus n fibers) = 0 ∧
    chiY_leray n fibers = chiYc_smoothLocus n fibers + chiY_naive fibers ∧
    (n ≥ 1 → chiY_naive fibers ≠ chiY_leray n fibers) := by
  dsimp only
  have hS := chiYc_smoothLocus_closed n fibers
  have hL := chiY_leray_closed n fibers hE
  have hN := chiY_naive_closed fibers
  refine ⟨hS, ?_, ?_, ?_⟩
  · rw [hS]; simp
  · rw [hL, hS, hN, hE]
    simp only [Nat.cast_mul, Nat.cast_ofNat, map_sub, map_mul, map_ofNat]
    ring
  · intro hn heq
    have hc := congrArg (fun P : Polynomial ℤ => P.coeff 2) heq
    rw [hN, hL, coeff_linear_2, coeff_quad_2] at hc
    omega

private theorem k3_and_half_k3_props :
    let fK3 := List.replicate 24 (KodairaFiber.I 0)
    let fHalf := List.replicate 12 (KodairaFiber.I 0)
    totalFiberEuler fK3 = 24 ∧
    chiY_naive fK3 = C 24 * X ∧
    chiYc_smoothLocus 2 fK3 = C 2 * (1 - X) ^ 2 ∧
    chiY_leray 2 fK3 = C 2 + C 20 * X + C 2 * X ^ 2 ∧
    totalFiberEuler fHalf = 12 ∧
    chiY_leray 1 fHalf = chiY_blowup chiY_P2 9 ∧
    chiY_leray 2 fK3 = C 2 * chiY_leray 1 fHalf := by
  dsimp only
  have hE24 : totalFiberEuler (List.replicate 24 (KodairaFiber.I 0)) = 24 := by decide
  have hA24 : additiveCount (List.replicate 24 (KodairaFiber.I 0)) = 0 := by decide
  have hE12 : totalFiberEuler (List.replicate 12 (KodairaFiber.I 0)) = 12 := by decide
  have hL2 := chiY_leray_closed 2 (List.replicate 24 (KodairaFiber.I 0)) hE24
  have hL1 := chiY_leray_closed 1 (List.replicate 12 (KodairaFiber.I 0)) hE12
  refine ⟨hE24, ?_, ?_, ?_, hE12, ?_, ?_⟩
  · rw [chiY_naive_closed, hE24, hA24]
    simp
  · rw [chiYc_smoothLocus_closed, hA24]
    simp only [Nat.cast_zero, map_zero, sub_zero, Nat.cast_ofNat]
    ring
  · rw [hL2]
    have h20 : (10 * ((2 : ℕ) : ℤ)) = 20 := rfl
    rw [h20]
    simp only [Nat.cast_ofNat]
  · rw [hL1]
    unfold chiY_blowup chiY_P2 chiY_P1 chiY_pt
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat, map_one, map_ofNat]
    ring
  · rw [hL2, hL1]
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat, map_mul, map_one, map_ofNat]
    ring

private theorem blowup_props (n k : ℕ) (fibers : List KodairaFiber)
    (hE : totalFiberEuler fibers = 12 * n) (hn : n ≥ 1) :
    chiY_blowup (chiY_leray n fibers) k =
      C (n : ℤ) + C (10 * (n : ℤ) + (k : ℤ)) * X + C (n : ℤ) * X ^ 2 ∧
    chiY_naive fibers ≠ chiY_blowup (chiY_leray n fibers) k := by
  have hL := chiY_leray_closed n fibers hE
  have hB : chiY_blowup (chiY_leray n fibers) k =
      C (n : ℤ) + C (10 * (n : ℤ) + (k : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
    unfold chiY_blowup chiY_P1 chiY_pt
    rw [hL]
    simp only [map_add, map_mul, map_ofNat]
    ring
  refine ⟨hB, ?_⟩
  intro heq
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff 2) heq
  rw [chiY_naive_closed, hB, coeff_linear_2, coeff_quad_2] at hc
  omega

end OMA.S_mo_283088.Proof

theorem OMA.solution : type_of% @OMA.S_mo_283088.main :=
  ⟨OMA.S_mo_283088.Proof.kodaira_monodromy_and_invariants,
   OMA.S_mo_283088.Proof.leray_props,
   OMA.S_mo_283088.Proof.stratification_props,
   OMA.S_mo_283088.Proof.k3_and_half_k3_props,
   OMA.S_mo_283088.Proof.blowup_props⟩
