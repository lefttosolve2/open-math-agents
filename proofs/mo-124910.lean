import OMAStatements.S_mo_124910

/-
Crux:
∀ (l d : ℕ) (xs : Fin d → ℕ → ℤ),
  (∀ i : Fin d, ∀ n : ℕ, ((l : ℤ) ^ n) ∣ (xs i (n + 1) - xs i n)) →
  ∀ n : ℕ, ((l : ℤ) ^ n) ∣
    (finSumZ d (fun i => xs i (n + 1)) - finSumZ d (fun i => xs i n))
-/

open OMA.S_mo_124910

private theorem finSumZ_sub_eq_mul (d : ℕ) (k : ℤ) (u v w : Fin d → ℤ)
    (h : ∀ i, u i - v i = k * w i) :
    finSumZ d u - finSumZ d v = k * finSumZ d w := by
  induction d with
  | zero => simp [finSumZ]
  | succ d ih =>
    simp only [finSumZ]
    calc
      _ = (u 0 - v 0) + (finSumZ d (fun i => u i.succ) -
          finSumZ d (fun i => v i.succ)) := by ring
      _ = _ := by rw [h 0, ih _ _ _ (fun i => h i.succ), mul_add]

private theorem finSumZ_const (d : ℕ) (k : ℤ) :
    finSumZ d (fun _ => k) = (d : ℤ) * k := by
  induction d with
  | zero => simp [finSumZ]
  | succ d ih =>
    simp only [finSumZ, ih, Nat.cast_succ]
    ring

private theorem pairing_left_injective {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ} (hP : isBilinearNondegen P)
    {u v : Fin n → ℚ} (huv : ∀ w, P u w = P v w) : u = v := by
  have hzero : (fun i => u i + (-1 : ℚ) * v i) = fun _ => 0 := by
    apply hP.2.2.2.2.1
    intro w
    rw [hP.1 u (fun i => (-1 : ℚ) * v i) w, hP.2.2.1 (-1) v w, huv w]
    ring
  funext i
  apply sub_eq_zero.mp
  calc
    u i - v i = u i + (-1 : ℚ) * v i := by ring
    _ = 0 := congrFun hzero i

theorem OMA.solution : type_of% @OMA.S_mo_124910.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b PX PY fPull gPull fPush hPush deg hPX hPY hDual
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hOther x
      apply pairing_left_injective hPY
      intro y
      exact (hDual x y).trans (hOther x y).symm
    · intro _
      constructor
      · intro u v
        apply pairing_left_injective hPY
        intro y
        rw [hDual (fun i => u i + v i) y, hPX.1 u v (gPull y),
          hPY.1 (fPush u) (fPush v) y, hDual u y, hDual v y]
      · intro c u
        apply pairing_left_injective hPY
        intro y
        rw [hDual (fun i => c * u i) y, hPX.2.2.1 c u (gPull y),
          hPY.2.2.1 c (fPush u) y, hDual u y]
    · intro hDeg u
      apply pairing_left_injective hPY
      intro v
      rw [hDual (fPull u) v, hDeg u v, hPY.2.2.1 deg u v]
    · intro hZero x
      apply hPY.2.2.2.2.1
      intro y
      rw [hDual x y, hZero y]
      simpa only [zero_mul] using hPX.2.2.2.1 (0 : ℚ) x (fun _ => 0)
  · intro M
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp only [weilPairing, mat2Apply, mat2Det]
      ring
    · intro u v
      simp only [weilPairing, mat2Apply, mat2Dual]
      ring
    · intro N hN
      apply Prod.ext <;> apply Prod.ext
      · simpa [weilPairing, mat2Apply, mat2Dual] using hN (1, 0) (0, 1)
      · simpa [weilPairing, mat2Apply, mat2Dual] using hN (0, 1) (0, 1)
      · have h : -N.2.1 = M.2.1 := by
          simpa [weilPairing, mat2Apply] using hN (1, 0) (1, 0)
        simpa only [mat2Dual, neg_neg] using congrArg (fun q : ℚ => -q) h
      · simpa [weilPairing, mat2Apply, mat2Dual] using hN (0, 1) (1, 0)
    · intro u
      apply Prod.ext <;> simp only [mat2Apply, mat2Dual, mat2Det] <;> ring
    · intro u
      apply Prod.ext <;> simp only [mat2Apply, mat2Dual, mat2Det] <;> ring
  · intro d
    induction d with
    | zero => simp [finProdQ, finSumN, finSumZ]
    | succ d ih =>
      obtain ⟨hmul, hpow, hroot, hconst, hexp, _⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, finSumZ_const (d + 1)⟩
      · intro u v
        simp only [finProdQ, hmul (fun i => u i.succ) (fun i => v i.succ)]
        ac_rfl
      · intro u m
        simp only [finProdQ, hpow (fun i => u i.succ) m, mul_pow]
      · intro u m hu
        rw [finProdQ, mul_pow, hu 0, hroot (fun i => u i.succ) m (fun i => hu i.succ),
          one_mul]
      · intro c
        simp only [finProdQ, hconst c, pow_succ']
      · intro q v
        simp only [finProdQ, finSumN, hexp q (fun i => v i.succ), pow_add]
  · intro l d xs
    constructor
    · intro hxs n
      let w (i : Fin d) := Classical.choose (hxs i n)
      exact ⟨finSumZ d w, finSumZ_sub_eq_mul d _ _ _ w
        (fun i => Classical.choose_spec (hxs i n))⟩
    · intro y hy
      refine ⟨?_, fun n => finSumZ_const d (y n)⟩
      intro n
      obtain ⟨w, hw⟩ := hy n
      refine ⟨(d : ℤ) * w, ?_⟩
      calc
        (d : ℤ) * y (n + 1) - (d : ℤ) * y n = (d : ℤ) * (y (n + 1) - y n) := by ring
        _ = ((l : ℤ) ^ n) * ((d : ℤ) * w) := by rw [hw]; ring
