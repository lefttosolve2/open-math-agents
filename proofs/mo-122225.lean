import OMAStatements.S_mo_122225
import Mathlib

/-!
Every `CommRingData` becomes a Mathlib `CommRing` (`CommRing.ofMinimalAxioms`), and coefficient
sequences become power series through `PowerSeries.mk`, which turns `polyMul` into the product.
Part 1 is integer arithmetic. Part 2 consists of ring identities, using the inverses supplied by
the hypotheses. In part 3, for `k = 1` explicit invertible gauge matrices are given; for
`k ≥ 2` the coefficient equations force the first row of `P₀` to vanish, so `P₀` is not
invertible. In part 4 the matching equations force `w` constant, `u = v = 0` and `w₀ ^ k = 0`.
The truncated ring is the image of `PowerSeries.mk` on sequences of length `m`: its
coefficients below `m` only depend on coefficients below `m`. In it, `ε ^ k` has coefficient
`1` in degree `k` because `w₀ = X * Q` with `Q` of constant coefficient `1`.
-/

open OMA.S_mo_122225 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_122225.main := by
  have TK : ∀ (R : Type) (r : CommRingData R), ∃ _ : CommRing R,
      (∀ a b : R, r.add a b = a + b) ∧ (∀ a b : R, r.mul a b = a * b) ∧ (∀ a : R, r.neg a = -a) ∧
      r.zero = 0 ∧ r.one = 1 ∧ (∀ (x : R) (n : ℕ), r.pow x n = x ^ n) ∧
      (∀ (n : ℕ) (f : ℕ → R), natSum r n f = ∑ i ∈ Finset.range n, f i) ∧
      (∀ f g : ℕ → R, mk (polyMul r f g) = mk f * mk g) ∧
      (∀ f g : ℕ → R, mk (polyAdd r f g) = mk f + mk g) ∧
      (∀ f g : ℕ → R, mk f = mk g → f = g) ∧
      mk (polyOne r) = 1 ∧ mk (polyZero r) = 0 ∧
      (∀ c : R, mk (constPoly r c) = C c) ∧
      (∀ (f : ℕ → R) (n : ℕ), mk (polyPow r f n) = mk f ^ n) := by
    intro R r
    let _ : Add R := ⟨r.add⟩
    let _ : Mul R := ⟨r.mul⟩
    let _ : Neg R := ⟨r.neg⟩
    let _ : Zero R := ⟨r.zero⟩
    let _ : One R := ⟨r.one⟩
    let iR : CommRing R := CommRing.ofMinimalAxioms r.add_assoc r.zero_add r.add_left_neg
      r.mul_assoc r.mul_comm r.one_mul r.left_distrib
    have hp : ∀ (x : R) (n : ℕ), r.pow x n = x ^ n := by
      intro x n
      induction n with
      | zero =>
        rw [pow_zero]
        rfl
      | succ n ih =>
        rw [pow_succ, mul_comm, ← ih]
        rfl
    have hNS : ∀ (n : ℕ) (f : ℕ → R), natSum r n f = ∑ i ∈ Finset.range n, f i := by
      intro n f
      induction n with
      | zero =>
        rw [Finset.sum_range_zero]
        rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        rfl
    have hM : ∀ f g : ℕ → R, mk (polyMul r f g) = mk f * mk g := by
      intro f g
      ext n
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]
      simp only [coeff_mk]
      exact hNS (n + 1) _
    have hA : ∀ f g : ℕ → R, mk (polyAdd r f g) = mk f + mk g := by
      intro f g
      ext n
      rw [map_add, coeff_mk, coeff_mk, coeff_mk]
      rfl
    have hinj : ∀ f g : ℕ → R, mk f = mk g → f = g := by
      intro f g h
      funext n
      have e := congrArg (coeff n) h
      rwa [coeff_mk, coeff_mk] at e
    have hO : mk (polyOne r) = 1 := by
      ext n
      rw [coeff_mk, coeff_one]
      cases n with
      | zero =>
        rw [if_pos rfl]
        rfl
      | succ n =>
        rw [if_neg (show n + 1 ≠ 0 by omega)]
        rfl
    have hZ : mk (polyZero r) = 0 := by
      ext n
      rw [coeff_mk, map_zero]
      rfl
    have hC : ∀ c : R, mk (constPoly r c) = C c := by
      intro c
      ext n
      rw [coeff_mk, coeff_C]
      cases n with
      | zero =>
        rw [if_pos rfl]
        rfl
      | succ n =>
        rw [if_neg (show n + 1 ≠ 0 by omega)]
        rfl
    have hPP : ∀ (f : ℕ → R) (n : ℕ), mk (polyPow r f n) = mk f ^ n := by
      intro f n
      induction n with
      | zero =>
        rw [pow_zero]
        exact hO
      | succ n ih =>
        show mk (polyMul r f (polyPow r f n)) = _
        rw [hM, ih, pow_succ, mul_comm]
    exact ⟨iR, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, hp, hNS, hM, hA, hinj, hO,
      hZ, hC, hPP⟩
  have hnil : ∀ (S : Type) (s : CommRingData S) (x : S) (n : ℕ),
      s.mul x x = s.zero → s.pow x (n + 2) = s.zero := by
    intro S s x n hx
    obtain ⟨_, -, hm, -, h0, -, hp, -⟩ := TK S s
    have hx' : x * x = 0 := by rw [← hm, hx, h0]
    rw [hp, h0, pow_add, pow_two, hx', mul_zero]
  have H4 : ∀ (R : Type) (r : CommRingData R) (k : ℕ), k ≥ 1 →
      (∀ sec : PagodaSection r k, sec.u = polyZero r ∧ sec.v = polyZero r ∧
        sec.w = constPoly r (sec.w 0) ∧ sec.wTilde = constPoly r (sec.w 0) ∧
        r.pow (sec.w 0) k = r.zero) ∧
      (∀ w0 : R, r.pow w0 k = r.zero → ∃ sec : PagodaSection r k, sec.w 0 = w0) := by
    intro R r k _
    obtain ⟨_, ha, -, -, h0, -, hp, -, -, -, -, -, -, hC, hPP⟩ := TK R r
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, w, wt, hw, hv⟩
      show u = polyZero r ∧ v = polyZero r ∧ w = constPoly r (w 0) ∧ wt = constPoly r (w 0) ∧
        r.pow (w 0) k = r.zero
      have hw1 : ∀ n : ℕ, w (n + 1) = 0 := by
        intro n
        have e := hw ((n : ℤ) + 1)
        unfold coeffPos coeffNeg at e
        rw [if_pos (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega), if_neg (show ¬ ((n : ℤ) + 1 ≤ 0) by omega),
          show ((n : ℤ) + 1).toNat = n + 1 by omega, h0] at e
        exact e
      have hwt1 : ∀ n : ℕ, wt (n + 1) = 0 := by
        intro n
        have e := hw (-((n : ℤ) + 1))
        unfold coeffPos coeffNeg at e
        rw [if_neg (show ¬ ((0 : ℤ) ≤ -((n : ℤ) + 1)) by omega),
          if_pos (show -((n : ℤ) + 1) ≤ 0 by omega), neg_neg,
          show ((n : ℤ) + 1).toNat = n + 1 by omega, h0] at e
        exact e.symm
      have hw00 : w 0 = wt 0 := by
        have e := hw 0
        unfold coeffPos coeffNeg at e
        rw [if_pos (le_refl (0 : ℤ)), if_pos (le_refl (0 : ℤ))] at e
        exact e
      have hmkw : mk w = C (w 0) := by
        ext n
        rw [coeff_mk, coeff_C]
        cases n with
        | zero => rw [if_pos rfl]
        | succ n => rw [if_neg (show n + 1 ≠ 0 by omega), hw1 n]
      have hpw : mk (polyPow r w k) = C (w 0 ^ k) := by
        rw [hPP, hmkw, map_pow]
      have hpc : ∀ n, polyPow r w k n = if n = 0 then w 0 ^ k else 0 := by
        intro n
        have e := congrArg (coeff n) hpw
        rwa [coeff_mk, coeff_C] at e
      have hvz : ∀ n : ℕ, v n = 0 := by
        intro n
        have e := hv (-(n : ℤ))
        unfold coeffPos coeffNeg at e
        rw [if_pos (show -(n : ℤ) ≤ 0 by omega), if_neg (show ¬ (0 : ℤ) ≤ -(n : ℤ) - 2 by omega),
          if_neg (show ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 by omega), neg_neg, Int.toNat_natCast, ha, h0,
          add_zero] at e
        exact e
      have hk' : w 0 ^ k = 0 := by
        have e := hv 1
        unfold coeffPos coeffNeg at e
        rw [if_neg (show ¬ (1 : ℤ) ≤ 0 by omega), if_neg (show ¬ (0 : ℤ) ≤ 1 - 2 by omega),
          if_pos (show (0 : ℤ) ≤ 1 - 1 by omega), show ((1 : ℤ) - 1).toNat = 0 by omega, hpc,
          if_pos rfl, ha, h0, zero_add] at e
        exact e.symm
      have hu : ∀ n : ℕ, u n = 0 := by
        intro n
        have e := hv ((n : ℤ) + 2)
        unfold coeffPos coeffNeg at e
        rw [if_neg (show ¬ ((n : ℤ) + 2 ≤ 0) by omega),
          if_pos (show (0 : ℤ) ≤ (n : ℤ) + 2 - 2 by omega),
          if_pos (show (0 : ℤ) ≤ (n : ℤ) + 2 - 1 by omega),
          show ((n : ℤ) + 2 - 2).toNat = n by omega, show ((n : ℤ) + 2 - 1).toNat = n + 1 by omega,
          hpc, if_neg (show n + 1 ≠ 0 by omega), ha, h0, add_zero] at e
        exact e.symm
      refine ⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_, funext fun n => ?_, ?_⟩
      · rw [hu n]
        exact h0.symm
      · rw [hvz n]
        exact h0.symm
      · cases n with
        | zero => rfl
        | succ n =>
          rw [hw1 n]
          exact h0.symm
      · cases n with
        | zero => exact hw00.symm
        | succ n =>
          rw [hwt1 n]
          exact h0.symm
      · rw [hp, h0]
        exact hk'
    · intro w0 hw0
      have hw0' : w0 ^ k = 0 := by rw [← hp, hw0, h0]
      have hq : ∀ n, polyPow r (constPoly r w0) k n = 0 := by
        intro n
        have e := congrArg (coeff n)
          (show mk (polyPow r (constPoly r w0) k) = 0 by rw [hPP, hC, ← map_pow, hw0', map_zero])
        rwa [coeff_mk, map_zero] at e
      refine ⟨⟨polyZero r, polyZero r, constPoly r w0, constPoly r w0, fun m => ?_, fun m => ?_⟩, rfl⟩
      · unfold coeffPos coeffNeg
        rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
        · rw [if_neg (show ¬ (0 : ℤ) ≤ m by omega), if_pos (show m ≤ 0 by omega)]
          obtain ⟨j, hj⟩ : ∃ j : ℕ, (-m).toNat = j + 1 := ⟨(-m).toNat - 1, by omega⟩
          rw [hj]
          rfl
        · subst hm0
          rfl
        · rw [if_pos (show (0 : ℤ) ≤ m by omega), if_neg (show ¬ m ≤ 0 by omega)]
          obtain ⟨j, hj⟩ : ∃ j : ℕ, m.toNat = j + 1 := ⟨m.toNat - 1, by omega⟩
          rw [hj]
          rfl
      · have z1 : ∀ m, coeffNeg r (polyZero r) m = 0 := fun m => by
          unfold coeffNeg
          split_ifs <;> exact h0
        have z2 : ∀ m, coeffPos r (polyZero r) m = 0 := fun m => by
          unfold coeffPos
          split_ifs <;> exact h0
        have z3 : ∀ m, coeffPos r (polyPow r (constPoly r w0) k) m = 0 := fun m => by
          unfold coeffPos
          split_ifs
          exacts [hq _, h0]
        rw [z1, z2, z3, ha, add_zero]
  refine ⟨fun d => ?_, fun g => ?_, fun a b hab => ?_, ⟨by decide, by decide, by decide, by decide⟩,
    fun R r k hk => ?_, fun R r => ?_,
    fun R r k hk => ⟨(H4 R r k hk).1, (H4 R r k hk).2, fun hred sec => ?_⟩, fun R r => ?_⟩
  -- Part 1
  · simp only [h1Line, h0Line]
    split_ifs <;> omega
  · simp only [cy3NormalDeg]
    exact ⟨⟨fun h => by omega, fun h => by omega⟩, fun h => by omega⟩
  · simp only [h0Split, h1Split, h0Line, h1Line]
    refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> split_ifs at * <;> omega
  -- Part 2
  · obtain ⟨_, ha, hm, hn, h0, h1, hp, -⟩ := TK R r
    have hk0 : k ≠ 0 := by omega
    have eP1 : ∀ a b c a' : R, a = a' → ChartPoint.mk a b c = ChartPoint.mk a' b c := by
      intro a b c a' h
      rw [h]
    have eP2 : ∀ a b c b' : R, b = b' → ChartPoint.mk a b c = ChartPoint.mk a b' c := by
      intro a b c b' h
      rw [h]
    have eQ13 : ∀ a b c d a' c' : R, a = a' → c = c' → (a, b, c, d) = (a', b, c', d) := by
      intro a b c d a' c' h h'
      rw [h, h']
    have eQ23 : ∀ a b c d b' c' : R, b = b' → c = c' → (a, b, c, d) = (a, b', c', d) := by
      intro a b c d b' c' h h'
      rw [h, h']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      simp only [piPlus0, OnPagodaHypersurface, ha, hm, hp]
      ring
    · intro p
      simp only [piPlusInf, OnPagodaHypersurface, CommRingData.sub, ha, hm, hn, hp]
      ring
    · intro p
      simp only [piMinus0, OnPagodaHypersurface, CommRingData.sub, ha, hm, hn, hp]
      ring
    · intro p
      simp only [piMinusInf, OnPagodaHypersurface, ha, hm, hp]
      ring
    · rintro ⟨s, u, w⟩ t hst
      simp only [hm, h1] at hst
      refine ⟨eP2 _ _ _ _ ?_, eQ13 _ _ _ _ _ _ ?_ ?_, eP2 _ _ _ _ ?_, eQ13 _ _ _ _ _ _ ?_ ?_⟩
      all_goals simp only [transPlus0ToInf, transMinus0ToInf, CommRingData.sub, ha, hm, hn, hp]
      · linear_combination (u * (s * t + 1) + t * w ^ k) * hst
      · linear_combination (u * (s * t + 1) + t * w ^ k) * hst
      · linear_combination (s * u + w ^ k) * hst
      · linear_combination (u * (s * t + 1) - t * w ^ k) * hst
      · linear_combination (u * (s * t + 1) - t * w ^ k) * hst
      · linear_combination (s * u - w ^ k) * hst
    · rintro ⟨t, v, w⟩ s hst
      simp only [hm, h1] at hst
      refine ⟨eP2 _ _ _ _ ?_, eP2 _ _ _ _ ?_⟩
      all_goals simp only [transPlusInfTo0, transMinusInfTo0, CommRingData.sub, ha, hm, hn, hp]
      · linear_combination (v * (s * t + 1) - s * w ^ k) * hst
      · linear_combination (v * (s * t + 1) + s * w ^ k) * hst
    · rintro ⟨s, u, w⟩
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩
      · simp only [piPlus0, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.2.2⟩
      · obtain ⟨e1, e2⟩ := h
        change u = r.zero at e1
        change w = r.zero at e2
        subst e1 e2
        refine eQ23 _ _ _ _ _ _ ?_ ?_ <;>
          simp only [ha, hm, hp, h0, zero_pow hk0, mul_zero, add_zero]
      · simp only [piPlusInf, Prod.mk.injEq] at h
        exact ⟨h.2.1, h.2.2.2⟩
      · obtain ⟨e1, e2⟩ := h
        change u = r.zero at e1
        change w = r.zero at e2
        subst e1 e2
        refine eQ13 _ _ _ _ _ _ ?_ ?_ <;>
          simp only [CommRingData.sub, ha, hm, hn, hp, h0, zero_pow hk0, mul_zero, neg_zero, add_zero]
      · simp only [piMinus0, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.2.2⟩
      · obtain ⟨e1, e2⟩ := h
        change u = r.zero at e1
        change w = r.zero at e2
        subst e1 e2
        refine eQ23 _ _ _ _ _ _ ?_ ?_ <;>
          simp only [CommRingData.sub, ha, hm, hn, hp, h0, zero_pow hk0, mul_zero, neg_zero, add_zero]
      · simp only [piMinusInf, Prod.mk.injEq] at h
        exact ⟨h.2.1, h.2.2.2⟩
      · obtain ⟨e1, e2⟩ := h
        change u = r.zero at e1
        change w = r.zero at e2
        subst e1 e2
        refine eQ13 _ _ _ _ _ _ ?_ ?_ <;>
          simp only [ha, hm, hp, h0, zero_pow hk0, mul_zero, add_zero]
    · intro u v z w uInv hY huI
      simp only [OnPagodaHypersurface, ha, hm, hp] at hY
      simp only [hm, h1] at huI
      refine ⟨⟨⟨z * uInv, u, w⟩, eQ23 _ _ _ _ _ _ ?_ ?_, ?_⟩,
        ⟨⟨(z + w ^ k) * uInv, u, w⟩, eQ23 _ _ _ _ _ _ ?_ ?_, ?_⟩⟩
      · simp only [ha, hm, hp]
        linear_combination z ^ 2 * uInv * huI - uInv * hY + v * huI
      · simp only [hm]
        linear_combination z * huI
      · rintro ⟨s', u', w'⟩ h
        simp only [piPlus0, ha, hm, hp, Prod.mk.injEq] at h
        obtain ⟨rfl, -, h3, rfl⟩ := h
        refine eP1 _ _ _ _ ?_
        linear_combination -s' * huI + uInv * h3
      · simp only [CommRingData.sub, ha, hm, hn, hp]
        linear_combination (z + w ^ k) ^ 2 * uInv * huI - uInv * hY + v * huI
      · simp only [CommRingData.sub, ha, hm, hn, hp]
        linear_combination (z + w ^ k) * huI
      · rintro ⟨s', u', w'⟩ h
        simp only [piMinus0, CommRingData.sub, ha, hm, hn, hp, Prod.mk.injEq] at h
        obtain ⟨rfl, -, h3, rfl⟩ := h
        refine eP1 _ _ _ _ ?_
        linear_combination -s' * huI + uInv * h3
    · intro u v z w vInv hY hvI
      simp only [OnPagodaHypersurface, ha, hm, hp] at hY
      simp only [hm, h1] at hvI
      refine ⟨⟨(z + w ^ k) * vInv, v, w⟩, eQ13 _ _ _ _ _ _ ?_ ?_, ?_⟩
      · simp only [CommRingData.sub, ha, hm, hn, hp]
        linear_combination (z + w ^ k) ^ 2 * vInv * hvI - vInv * hY + u * hvI
      · simp only [CommRingData.sub, ha, hm, hn, hp]
        linear_combination (z + w ^ k) * hvI
      · rintro ⟨t', v', w'⟩ h
        simp only [piPlusInf, CommRingData.sub, ha, hm, hn, hp, Prod.mk.injEq] at h
        obtain ⟨-, rfl, h3, rfl⟩ := h
        refine eP1 _ _ _ _ ?_
        linear_combination -t' * hvI + vInv * h3
    · rintro ⟨s, u, w⟩ uInv huI
      simp only [hm, h1] at huI
      refine ⟨eQ23 _ _ _ _ _ _ ?_ ?_, eP1 _ _ _ _ ?_, eP1 _ _ _ _ ?_⟩
      all_goals simp only [flopMap0, flopMap0Inv, CommRingData.sub, ha, hm, hn, hp]
      · linear_combination (s * w ^ k + (s + w ^ k * uInv) * w ^ k) * huI
      · linear_combination w ^ k * huI
      · ring
      · ring
  -- Part 3
  · obtain ⟨_, ha, hm, -, h0, h1, -, hNS, hM, hA, hinj, hO, hZ, -⟩ := TK R r
    refine ⟨?_, ?_⟩
    · have hmono : ∀ (c : R) (j : ℕ), mk (fun n => if n = j then c else 0) = C c * X ^ j := by
        intro c j
        ext n
        rw [coeff_mk, coeff_C_mul, coeff_X_pow]
        split_ifs <;> simp
      have hC1 : C (1 : R) = 1 := map_one _
      have hCn : C (-1 : R) = -1 := by rw [map_neg, map_one]
      have eM : ∀ a b c d a' b' c' d' : ℕ → R, mk a = mk a' → mk b = mk b' → mk c = mk c' →
          mk d = mk d' → Mat2.mk a b c d = Mat2.mk a' b' c' d' := by
        intro a b c d a' b' c' d' e1 e2 e3 e4
        rw [hinj _ _ e1, hinj _ _ e2, hinj _ _ e3, hinj _ _ e4]
      have hcP : ∀ (c : R) (j : ℕ) (m : ℤ),
          coeffPos r (fun n => if n = j then c else 0) m = if m = (j : ℤ) then c else 0 := by
        intro c j m
        simp only [coeffPos]
        split_ifs <;> first | rfl | omega
      have hcN : ∀ (c : R) (j : ℕ) (m : ℤ),
          coeffNeg r (fun n => if n = j then c else 0) m = if m = -(j : ℤ) then c else 0 := by
        intro c j m
        simp only [coeffNeg]
        split_ifs <;> first | rfl | omega
      have hcPz : ∀ m, coeffPos r (polyZero r) m = 0 := fun m => by
        unfold coeffPos
        split_ifs <;> exact h0
      have hcNz : ∀ m, coeffNeg r (polyZero r) m = 0 := fun m => by
        unfold coeffNeg
        split_ifs <;> exact h0
      refine ⟨⟨polyZero r, fun n => if n = 0 then (-1 : R) else 0, fun n => if n = 0 then (1 : R) else 0,
          fun n => if n = 1 then (1 : R) else 0⟩,
        ⟨fun n => if n = 0 then (1 : R) else 0, polyZero r, fun n => if n = 1 then (1 : R) else 0,
          fun n => if n = 0 then (1 : R) else 0⟩,
        ⟨⟨fun n => if n = 1 then (1 : R) else 0, fun n => if n = 0 then (1 : R) else 0,
          fun n => if n = 0 then (-1 : R) else 0, polyZero r⟩, ?_, ?_⟩,
        ⟨⟨fun n => if n = 0 then (1 : R) else 0, polyZero r, fun n => if n = 1 then (-1 : R) else 0,
          fun n => if n = 0 then (1 : R) else 0⟩, ?_, ?_⟩, ?_⟩
      · refine eM _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [hA, hM, hmono, hO, hZ, hC1, hCn] <;> ring
      · refine eM _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [hA, hM, hmono, hO, hZ, hC1, hCn] <;> ring
      · refine eM _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [hA, hM, hmono, hO, hZ, hC1, hCn] <;> ring
      · refine eM _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [hA, hM, hmono, hO, hZ, hC1, hCn] <;> ring
      · intro m
        rw [if_pos rfl, if_pos rfl]
        simp only [hcP, hcN, hcPz, hcNz, ha]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · intro hne k hk
      rintro ⟨P0, Q, ⟨B, hPB, -⟩, -, h⟩
      have hk1 : k ≠ 1 := by omega
      have hz : ∀ n : ℕ, P0.a11 n = 0 ∧ P0.a12 n = 0 := by
        intro n
        obtain ⟨e1, e2, -, -⟩ := h ((n : ℤ) + 2)
        rw [if_neg hk1] at e1 e2
        unfold coeffPos coeffNeg at e1 e2
        rw [if_pos (show (0 : ℤ) ≤ (n : ℤ) + 2 - 2 by omega),
          if_neg (show ¬ ((n : ℤ) + 2 - 1 ≤ 0) by omega), show ((n : ℤ) + 2 - 2).toNat = n by omega,
          h0] at e1 e2
        exact ⟨e1, e2⟩
      have e := congrArg (fun M => M.a11 0) hPB
      simp only [mat2PolyMul, mat2PolyOne, polyAdd, polyMul, polyOne, hNS, Finset.sum_const_zero, hm,
        (hz _).1, (hz _).2, zero_mul, ha, add_zero, h1] at e
      exact hne (by rw [h1, h0]; exact e.symm)
  -- Part 4b
  · obtain ⟨e1, e2, e3, e4, e5⟩ := (H4 R r k hk).1 sec
    have e6 := hred _ k hk e5
    refine ⟨e1, e2, ?_, ?_⟩
    · rw [e3, e6]
      funext n
      cases n <;> rfl
    · rw [e4, e6]
      funext n
      cases n <;> rfl
  -- Part 4c
  · obtain ⟨_, ha, hm, -, h0, h1, -, hNS, -⟩ := TK R r
    obtain ⟨E, hEdef⟩ : ∃ E : ∀ m : ℕ, (Fin m → R) → PowerSeries R, ∀ m f,
        E m f = mk (fun j => if h : j < m then f ⟨j, h⟩ else 0) := ⟨_, fun _ _ => rfl⟩
    have hEv : ∀ (m : ℕ) (f : Fin m → R) (j : ℕ) (hj : j < m), coeff j (E m f) = f ⟨j, hj⟩ := by
      intro m f j hj
      rw [hEdef, coeff_mk, dif_pos hj]
    have hTM : ∀ (m : ℕ) (f g : Fin m → R) (i : Fin m),
        truncMul r m f g i = coeff (i : ℕ) (E m f * E m g) := by
      intro m f g i
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      unfold truncMul
      rw [hNS]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hi := i.2
      have hjm : j < m := by omega
      have hjm2 : (i : ℕ) - j < m := by omega
      simp only [hEdef, coeff_mk, dif_pos hjm, dif_pos hjm2, hm]
    have hcongr : ∀ (A B D : PowerSeries R) (n : ℕ),
        (∀ j, j ≤ n → coeff j A = coeff j B) → coeff n (A * D) = coeff n (B * D) := by
      intro A B D n h
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
    have hE' : ∀ (m : ℕ) (f g : Fin m → R) (j : ℕ), j < m →
        coeff j (E m (truncMul r m f g)) = coeff j (E m f * E m g) := by
      intro m f g j hj
      rw [hEv m _ j hj]
      exact hTM m f g ⟨j, hj⟩
    have hEadd : ∀ (m : ℕ) (b c : Fin m → R) (j : ℕ), j < m →
        coeff j (E m (truncAdd r m b c)) = coeff j (E m b + E m c) := by
      intro m b c j hj
      rw [map_add, hEv m _ j hj, hEv m _ j hj, hEv m _ j hj]
      exact ha _ _
    have hEone : ∀ (m j : ℕ), j < m → coeff j (E m (truncOne r m)) = coeff j (1 : PowerSeries R) := by
      intro m j hj
      rw [hEv m _ j hj, coeff_one]
      show (if j = 0 then r.one else r.zero) = _
      rw [h1, h0]
    have hEeps : ∀ (m j : ℕ), j < m → coeff j (E m (truncEps r m)) = coeff j (X : PowerSeries R) := by
      intro m j hj
      rw [hEv m _ j hj, coeff_X]
      show (if j = 1 then r.one else r.zero) = _
      rw [h1, h0]
    refine ⟨fun m => ⟨⟨truncZero r m, truncOne r m, truncAdd r m, truncNeg r m, truncMul r m,
        fun a b c => funext fun i => r.add_assoc (a i) (b i) (c i),
        fun a b => funext fun i => r.add_comm (a i) (b i),
        fun a => funext fun i => r.zero_add (a i),
        fun a => funext fun i => r.add_left_neg (a i),
        fun a b c => funext fun i => ?_,
        fun a b => funext fun i => ?_,
        fun a => funext fun i => ?_,
        fun a b c => funext fun i => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩, fun hne => ?_⟩
    · rw [hTM, hTM, hcongr _ (E m a * E m b) _ _ (fun j hj => hE' m a b j (lt_of_le_of_lt hj i.2)),
        mul_comm (E m a) (E m (truncMul r m b c)),
        hcongr _ (E m b * E m c) _ _ (fun j hj => hE' m b c j (lt_of_le_of_lt hj i.2)),
        mul_comm (E m b * E m c) (E m a), mul_assoc]
    · rw [hTM, hTM, mul_comm (E m a)]
    · rw [hTM, hcongr _ 1 _ _ (fun j hj => hEone m j (lt_of_le_of_lt hj i.2)), one_mul]
      exact hEv m a i i.2
    · show _ = r.add (truncMul r m a b i) (truncMul r m a c i)
      rw [hTM, hTM, hTM, ha, ← map_add (coeff (R := R) (i : ℕ)), ← mul_add,
        mul_comm (E m a) (E m (truncAdd r m b c)),
        hcongr _ (E m b + E m c) _ _ (fun j hj => hEadd m b c j (lt_of_le_of_lt hj i.2)),
        mul_comm (E m b + E m c)]
    refine ⟨?_, fun k hk => ⟨fun tr2 htr => ?_, fun trk htr => ?_⟩⟩
    · intro tr2 _ sec
      have e := ((H4 _ tr2 1 le_rfl).1 sec).2.2.2.2
      have e' : tr2.pow (sec.w 0) 1 = sec.w 0 := (tr2.mul_comm _ _).trans (tr2.one_mul _)
      rw [e'] at e
      exact e
    · obtain ⟨hz, -, -, -, hmul⟩ := htr
      have hee : tr2.mul (truncEps r 2) (truncEps r 2) = tr2.zero := by
        rw [hmul, hz]
        funext i
        rw [hTM, hcongr _ X _ (i : ℕ) (fun j hj => hEeps 2 j (lt_of_le_of_lt hj i.2)), mul_comm,
          hcongr _ X _ (i : ℕ) (fun j hj => hEeps 2 j (lt_of_le_of_lt hj i.2)), ← pow_two,
          coeff_X_pow, if_neg (Nat.ne_of_lt i.2)]
        exact h0.symm
      have hp2 := hnil _ tr2 (truncEps r 2) (k - 2) hee
      rw [show k - 2 + 2 = k by omega] at hp2
      obtain ⟨sec, hsec⟩ := (H4 _ tr2 k (by omega)).2 _ hp2
      refine ⟨sec, hsec, ?_⟩
      rw [hsec, hz]
      intro h
      exact hne (congrFun h ⟨1, by norm_num⟩)
    · obtain ⟨hz, ho, -, -, hmul⟩ := htr
      rintro ⟨sec, hs0, hs1⟩
      have hpk := ((H4 _ trk k (by omega)).1 sec).2.2.2.2
      have hpw : ∀ (n j : ℕ), j < k + 1 →
          coeff j (E (k + 1) (trk.pow (sec.w 0) n)) = coeff j (E (k + 1) (sec.w 0) ^ n) := by
        intro n
        induction n with
        | zero =>
          intro j hj
          rw [pow_zero]
          show coeff j (E (k + 1) trk.one) = _
          rw [ho]
          exact hEone _ j hj
        | succ n ih =>
          intro j hj
          show coeff j (E (k + 1) (trk.mul (sec.w 0) (trk.pow (sec.w 0) n))) = _
          rw [hmul, hE' _ _ _ j hj, mul_comm, hcongr _ _ _ j (fun l hl => ih l (by omega)), pow_succ]
      have hc0 : constantCoeff (E (k + 1) (sec.w 0)) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, hEv (k + 1) (sec.w 0) 0 (by omega), ← h0]
        exact hs0
      obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hc0
      have hQ0 : constantCoeff Q = 1 := by
        have e := coeff_succ_X_mul 0 Q
        rw [Nat.zero_add, ← hQ, hEv (k + 1) (sec.w 0) 1 (by omega),
          coeff_zero_eq_constantCoeff_apply] at e
        rw [← e, ← h1]
        exact hs1
      have key := hpw k k (by omega)
      rw [hpk, hz, hEv (k + 1) (truncZero r (k + 1)) k (by omega), hQ, mul_pow, coeff_X_pow_mul',
        if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, hQ0, one_pow] at key
      have key' : r.zero = 1 := key
      exact hne (by rw [h1]; exact key'.symm)
