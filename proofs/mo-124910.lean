import OMAStatements.S_mo_124910
import Mathlib

/-!
Part 1 follows from nondegeneracy of the target pairing: two vectors with the same
pairing against everything are equal. Part 2 is explicit 2 x 2 algebra. Parts 3 and 4
are inductions on the number of sheets.
-/

open OMA.S_mo_124910 in
theorem OMA.solution : type_of% @OMA.S_mo_124910.main := by
  have hmul : ∀ (d : ℕ) (u v : Fin d → ℚ),
      finProdQ d (fun i => u i * v i) = finProdQ d u * finProdQ d v := by
    intro d
    induction d with
    | zero =>
      intro u v
      exact (one_mul (1 : ℚ)).symm
    | succ d ih =>
      intro u v
      show u 0 * v 0 * finProdQ d (fun i => u i.succ * v i.succ)
        = (u 0 * finProdQ d (fun i => u i.succ)) * (v 0 * finProdQ d (fun i => v i.succ))
      rw [ih]
      ring
  have hpow : ∀ (d : ℕ) (u : Fin d → ℚ) (m : ℕ),
      finProdQ d (fun i => (u i) ^ m) = (finProdQ d u) ^ m := by
    intro d
    induction d with
    | zero =>
      intro u m
      exact (one_pow m).symm
    | succ d ih =>
      intro u m
      show u 0 ^ m * finProdQ d (fun i => u i.succ ^ m)
        = (u 0 * finProdQ d (fun i => u i.succ)) ^ m
      rw [ih, mul_pow]
  have hconst : ∀ (d : ℕ) (c : ℚ), finProdQ d (fun _ => c) = c ^ d := by
    intro d c
    induction d with
    | zero => exact (pow_zero c).symm
    | succ d ih =>
      show c * finProdQ d (fun _ => c) = c ^ (d + 1)
      rw [ih, pow_succ, mul_comm]
  have hq : ∀ (d : ℕ) (q : ℚ) (v : Fin d → ℕ),
      finProdQ d (fun i => q ^ (v i)) = q ^ (finSumN d v) := by
    intro d q
    induction d with
    | zero =>
      intro v
      exact (pow_zero q).symm
    | succ d ih =>
      intro v
      show q ^ v 0 * finProdQ d (fun i => q ^ v i.succ)
        = q ^ (v 0 + finSumN d (fun i => v i.succ))
      rw [ih, pow_add]
  have hz : ∀ (d : ℕ) (k : ℤ), finSumZ d (fun _ => k) = (d : ℤ) * k := by
    intro d k
    induction d with
    | zero =>
      show (0 : ℤ) = ((0 : ℕ) : ℤ) * k
      rw [Nat.cast_zero, zero_mul]
    | succ d ih =>
      show k + finSumZ d (fun _ => k) = ((d + 1 : ℕ) : ℤ) * k
      rw [ih]
      push_cast
      ring
  have hT : ∀ (d : ℕ) (xs : Fin d → ℕ → ℤ) (n : ℕ) (c : ℤ),
      (∀ i, c ∣ xs i (n + 1) - xs i n) →
      c ∣ finSumZ d (fun i => xs i (n + 1)) - finSumZ d (fun i => xs i n) := by
    intro d
    induction d with
    | zero =>
      intro xs n c _
      show c ∣ (0 : ℤ) - 0
      rw [sub_zero]
      exact dvd_zero c
    | succ d ih =>
      intro xs n c h
      show c ∣ (xs 0 (n + 1) + finSumZ d (fun i => xs i.succ (n + 1)))
        - (xs 0 n + finSumZ d (fun i => xs i.succ n))
      have h1 := h 0
      have h2 := ih (fun i => xs i.succ) n c (fun i => h i.succ)
      have e : (xs 0 (n + 1) + finSumZ d (fun i => xs i.succ (n + 1)))
          - (xs 0 n + finSumZ d (fun i => xs i.succ n))
          = (xs 0 (n + 1) - xs 0 n)
            + (finSumZ d (fun i => xs i.succ (n + 1)) - finSumZ d (fun i => xs i.succ n)) := by
        ring
      rw [e]
      exact dvd_add h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b PX PY fPull gPull fPush hPush deg hX hY hdual
    obtain ⟨xal, _, xsl, xsr, _, _⟩ := hX
    obtain ⟨yal, _, ysl, _, ynl, _⟩ := hY
    have hext : ∀ u u' : Fin b → ℚ, (∀ y, PY u y = PY u' y) → u = u' := by
      intro u u' h
      have h0 : (fun i => u i + (-1) * u' i) = fun _ => 0 := by
        apply ynl
        intro y
        rw [yal u (fun i => (-1) * u' i) y, ysl (-1) u' y, h y]
        ring
      funext i
      have h1 : u i + (-1) * u' i = 0 := congrFun h0 i
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hh x
      exact hext _ _ (fun y => by rw [hdual x y, hh x y])
    · intro _
      constructor
      · intro u v
        apply hext
        intro y
        rw [hdual, yal (fPush u) (fPush v) y, hdual u y, hdual v y]
        exact xal u v _
      · intro c u
        apply hext
        intro y
        rw [hdual, ysl c (fPush u) y, hdual u y]
        exact xsl c u _
    · intro hproj u
      apply hext
      intro y
      rw [hdual, hproj, ysl deg u y]
    · intro hz0 x
      apply hext
      intro y
      have hx0 : PX x (fun _ => 0) = 0 := by simpa using xsr 0 x (fun _ => 0)
      have hy0 : PY (fun _ => 0) y = 0 := by simpa using ysl 0 (fun _ => 0) y
      rw [hdual, hz0 y, hx0, hy0]
  · intro M
    obtain ⟨⟨m11, m12⟩, ⟨m21, m22⟩⟩ := M
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u1, u2⟩ ⟨v1, v2⟩
      show (m11 * u1 + m12 * u2) * (m21 * v1 + m22 * v2)
          - (m21 * u1 + m22 * u2) * (m11 * v1 + m12 * v2)
        = (m11 * m22 - m12 * m21) * (u1 * v2 - u2 * v1)
      ring
    · rintro ⟨u1, u2⟩ ⟨v1, v2⟩
      show (m22 * u1 + -m12 * u2) * v2 - (-m21 * u1 + m11 * u2) * v1
        = u1 * (m21 * v1 + m22 * v2) - u2 * (m11 * v1 + m12 * v2)
      ring
    · intro N hN
      obtain ⟨⟨n11, n12⟩, ⟨n21, n22⟩⟩ := N
      have h1 : (n11 * 1 + n12 * 0) * 0 - (n21 * 1 + n22 * 0) * 1
          = 1 * (m21 * 1 + m22 * 0) - 0 * (m11 * 1 + m12 * 0) := hN (1, 0) (1, 0)
      have h2 : (n11 * 1 + n12 * 0) * 1 - (n21 * 1 + n22 * 0) * 0
          = 1 * (m21 * 0 + m22 * 1) - 0 * (m11 * 0 + m12 * 1) := hN (1, 0) (0, 1)
      have h3 : (n11 * 0 + n12 * 1) * 0 - (n21 * 0 + n22 * 1) * 1
          = 0 * (m21 * 1 + m22 * 0) - 1 * (m11 * 1 + m12 * 0) := hN (0, 1) (1, 0)
      have h4 : (n11 * 0 + n12 * 1) * 1 - (n21 * 0 + n22 * 1) * 0
          = 0 * (m21 * 0 + m22 * 1) - 1 * (m11 * 0 + m12 * 1) := hN (0, 1) (0, 1)
      have e11 : n11 = m22 := by linarith
      have e12 : n12 = -m12 := by linarith
      have e21 : n21 = -m21 := by linarith
      have e22 : n22 = m11 := by linarith
      show ((n11, n12), (n21, n22)) = ((m22, -m12), (-m21, m11))
      rw [e11, e12, e21, e22]
    · rintro ⟨u1, u2⟩
      show (m22 * (m11 * u1 + m12 * u2) + -m12 * (m21 * u1 + m22 * u2),
          -m21 * (m11 * u1 + m12 * u2) + m11 * (m21 * u1 + m22 * u2))
        = ((m11 * m22 - m12 * m21) * u1, (m11 * m22 - m12 * m21) * u2)
      congr 1 <;> ring
    · rintro ⟨u1, u2⟩
      show (m11 * (m22 * u1 + -m12 * u2) + m12 * (-m21 * u1 + m11 * u2),
          m21 * (m22 * u1 + -m12 * u2) + m22 * (-m21 * u1 + m11 * u2))
        = ((m11 * m22 - m12 * m21) * u1, (m11 * m22 - m12 * m21) * u2)
      congr 1 <;> ring
  · intro d
    refine ⟨hmul d, hpow d, ?_, hconst d, hq d, hz d⟩
    intro u m h
    have e : (fun i => (u i) ^ m) = fun _ => (1 : ℚ) := funext h
    rw [← hpow, e, hconst, one_pow]
  · intro l d xs
    constructor
    · intro h n
      exact hT d xs n _ (fun i => h i n)
    · intro y hy
      refine ⟨fun n => ?_, fun n => hz d (y n)⟩
      show (l : ℤ) ^ n ∣ (d : ℤ) * y (n + 1) - (d : ℤ) * y n
      have e : (d : ℤ) * y (n + 1) - (d : ℤ) * y n = (d : ℤ) * (y (n + 1) - y n) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (hy n) _
