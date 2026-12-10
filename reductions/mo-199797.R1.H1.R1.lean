import OMAReductions.R_mo_199797_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Bits

/-!
The randomized machine only has to estimate a fixed-length word count and
return a dyadic. The deterministic postprocessor rounds its positive real
root down using an integer nth root. Its rounding error is at most one unit
in the last place. The two hypotheses separate counting from compiling this
postprocessor to the required bit-machine model.
-/

namespace OMA.R_mo_199797_R1_H1_R1

open OMA.S_mo_199797

private noncomputable def cyclicCore (A : InputNFA) : InputNFA := by
  classical
  let useful := fun p : Fin A.stateCount =>
    (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
    (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
  exact {
    stateCount := A.stateCount
    alphabetSize := A.alphabetSize
    initial := fun p => decide (useful p)
    final := fun p => decide (useful p)
    transition := fun p a q => decide (A.transition p a q = true ∧
      ∃ w, Nonempty (A.toNFA.Path q p w)) }

private def sampleLength (A : InputNFA) (k : ℕ) : ℕ :=
  2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))

private def exponent (bits : List Bool) : ℕ := (bits.takeWhile id).length

private def numerator (bits : List Bool) : ℕ := decodeNat (bits.drop (exponent bits + 1))

private def roundedNumerator (m : ℕ) (bits : List Bool) : ℕ :=
  Nat.nthRoot m (numerator bits * (2 ^ m) ^ m / (2 ^ exponent bits))

private def roundedOutput (m : ℕ) (bits : List Bool) : List Bool :=
  unary m ++ (roundedNumerator m bits).bits

/-- Randomized fixed-length counting with integer comparisons on the output.
The zero branch can be decided by testing whether the cyclic core accepts a letter. -/
def H1 : Prop := by
  classical
  exact ∃ (run : List Bool → List Bool) (randomBits : Polynomial ℕ),
    bitPolynomialTime run ∧
    ∀ (A : InputNFA) (k s : ℕ), 0 < A.alphabetSize → 2 ≤ k → 1 ≤ s →
      let useful := fun p : Fin A.stateCount =>
        (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
        (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
      let B : InputNFA := {
        stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (useful p)
        final := fun p => decide (useful p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
      let m := 2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))
      let r := randomBits.eval (encodeInstance A k s).length
      ∃ G : Finset (Fin r → Bool), (2 ^ s - 1) * 2 ^ r ≤ 2 ^ s * G.card ∧
        ∀ t ∈ G,
          let bits := run (encodeInstance A k s ++ List.ofFn t)
          let e := (bits.takeWhile id).length
          let a := decodeNat (bits.drop (e + 1))
          if wordCount B 1 = 0 then a = 0 else
            3 * wordCount B m * 2 ^ e ≤ 4 * a ∧ 4 * a ≤ 5 * wordCount B m * 2 ^ e

/-- Compile the fixed integer postprocessor of a polynomial-time machine.
Its behavior is specified on every tape, with no success-probability premise. -/
def H2 : Prop :=
  ∀ run : List Bool → List Bool, bitPolynomialTime run →
    ∃ rounded : List Bool → List Bool, bitPolynomialTime rounded ∧
      ∀ (A : InputNFA) (k s : ℕ) (tape : List Bool),
        let m := 2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))
        let bits := run (encodeInstance A k s ++ tape)
        let e := (bits.takeWhile id).length
        let a := decodeNat (bits.drop (e + 1))
        rounded (encodeInstance A k s ++ tape) =
          unary m ++ (Nat.nthRoot m (a * (2 ^ m) ^ m / 2 ^ e)).bits

private theorem decodeNat_lt_pow (bits : List Bool) : decodeNat bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
      simp only [decodeNat, List.length_cons, pow_succ]
      have hbit : (if bit = true then 1 else 0) ≤ 1 := by split <;> decide
      omega

/-- The integer whose root is taken fits in at most `bits.length + m * m` binary digits. -/
theorem scaled_radicand_lt (m : ℕ) (bits : List Bool) :
    numerator bits * (2 ^ m) ^ m / 2 ^ exponent bits < 2 ^ (bits.length + m * m) := by
  have hlen : (bits.drop (exponent bits + 1)).length ≤ bits.length := by simp
  have ha : numerator bits < 2 ^ bits.length :=
    (decodeNat_lt_pow _).trans_le (Nat.pow_le_pow_right (by decide) hlen)
  calc
    _ ≤ numerator bits * (2 ^ m) ^ m := Nat.div_le_self _ _
    _ < 2 ^ bits.length * (2 ^ m) ^ m := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = 2 ^ (bits.length + m * m) := by rw [← pow_mul, ← pow_add]

private theorem decode_bits (a : ℕ) : decodeNat a.bits = a := by
  induction a using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      rfl
    · rw [Nat.bits_append_bit n b (by
        intro hn
        cases b <;> simp_all), decodeNat, ih, Nat.bit_val]
      cases b <;> simp [Bool.toNat, Nat.add_comm]

private theorem unary_header (p : ℕ) (xs : List Bool) :
    exponent (unary p ++ xs) = p ∧ (unary p ++ xs).drop (p + 1) = xs := by
  induction p with
  | zero => simp [unary, exponent]
  | succ p ih =>
    have h : unary (p + 1) ++ xs = true :: (unary p ++ xs) := by
      simp [unary, List.replicate_succ]
    rw [h]
    constructor
    · simpa [exponent] using congrArg Nat.succ ih.1
    · simpa using ih.2

theorem decode_roundedOutput (m : ℕ) (bits : List Bool) :
    decodeOutput (roundedOutput m bits) = (roundedNumerator m bits : ℝ) / 2 ^ m := by
  unfold roundedOutput decodeOutput
  have h := unary_header m (roundedNumerator m bits).bits
  unfold exponent at h
  rw [h.1]
  dsimp only
  rw [h.2, decode_bits]

private theorem sampleLength_ge (A : InputNFA) (k : ℕ) : 2 * k ≤ sampleLength A k := by
  unfold sampleLength
  exact Nat.le_mul_of_pos_right _ (by omega)

private theorem decode_nonneg (bits : List Bool) : 0 ≤ decodeOutput bits := by
  change 0 ≤ (numerator bits : ℝ) / 2 ^ exponent bits
  positivity

private theorem decode_bounds (bits : List Bool) (N : ℕ)
    (hl : 3 * N * 2 ^ exponent bits ≤ 4 * numerator bits)
    (hu : 4 * numerator bits ≤ 5 * N * 2 ^ exponent bits) :
    (3 / 4 : ℝ) * N ≤ decodeOutput bits ∧ decodeOutput bits ≤ (5 / 4 : ℝ) * N := by
  change (3 / 4 : ℝ) * N ≤ (numerator bits : ℝ) / 2 ^ exponent bits ∧
    (numerator bits : ℝ) / 2 ^ exponent bits ≤ (5 / 4 : ℝ) * N
  have hd : (0 : ℝ) < 2 ^ exponent bits := by positivity
  constructor
  · apply (le_div_iff₀ hd).2
    have h : (3 : ℝ) * N * 2 ^ exponent bits ≤ 4 * numerator bits := by exact_mod_cast hl
    linarith only [h]
  · apply (div_le_iff₀ hd).2
    have h : (4 : ℝ) * numerator bits ≤ 5 * N * 2 ^ exponent bits := by exact_mod_cast hu
    linarith only [h]

/-- The integer nth root is the floor of the scaled real root of the dyadic. -/
theorem rounding_bounds {m : ℕ} (hm : m ≠ 0) (bits : List Bool) :
    let root : ℝ := decodeOutput bits ^ (1 / (m : ℝ))
    decodeOutput (roundedOutput m bits) ≤ root ∧
      root < decodeOutput (roundedOutput m bits) + 1 / (2 : ℝ) ^ m := by
  let root : ℝ := decodeOutput bits ^ (1 / (m : ℝ))
  let scale : ℕ := 2 ^ m
  let inputScale : ℕ := 2 ^ exponent bits
  let X : ℕ := numerator bits * scale ^ m
  let a : ℕ := roundedNumerator m bits
  have ha : a = Nat.nthRoot m (X / inputScale) := rfl
  have hd : 0 < inputScale := by dsimp [inputScale]; positivity
  have hD : (0 : ℝ) < scale := by dsimp [scale]; positivity
  have hscale : (scale : ℝ) = (2 : ℝ) ^ m := by simp [scale]
  have hr : 0 ≤ root := Real.rpow_nonneg (decode_nonneg bits) _
  have hp : root ^ m = decodeOutput bits := by
    change (decodeOutput bits ^ (1 / (m : ℝ))) ^ m = decodeOutput bits
    simpa only [one_div] using Real.rpow_inv_natCast_pow (decode_nonneg bits) hm
  have hA : a ^ m * inputScale ≤ X := by
    apply (Nat.le_div_iff_mul_le hd).1
    rw [ha]
    exact Nat.pow_nthRoot_le_iff.mpr (Or.inl hm)
  have hB : X < (a + 1) ^ m * inputScale := by
    apply (Nat.div_lt_iff_lt_mul hd).1
    rw [ha]
    exact Nat.lt_pow_nthRoot_add_one hm _
  have hdR : (0 : ℝ) < inputScale := by exact_mod_cast hd
  have hdecode : decodeOutput bits = (numerator bits : ℝ) / inputScale := by
    change (numerator bits : ℝ) / (2 : ℝ) ^ exponent bits = _
    simp [inputScale]
  have hs : ((scale : ℝ) * root) ^ m = (X : ℝ) / inputScale := by
    rw [mul_pow, hp, hdecode]
    push_cast [X]
    ring
  have hle : (a : ℝ) ≤ (scale : ℝ) * root := by
    apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hD.le hr) hm).1
    rw [hs]
    exact (le_div_iff₀ hdR).2 (by exact_mod_cast hA)
  have hlt : (scale : ℝ) * root < (a : ℝ) + 1 := by
    apply (pow_lt_pow_iff_left₀ (mul_nonneg hD.le hr) (by positivity) hm).1
    rw [hs]
    exact (div_lt_iff₀ hdR).2 (by exact_mod_cast hB)
  change decodeOutput (roundedOutput m bits) ≤ root ∧
    root < decodeOutput (roundedOutput m bits) + 1 / (2 : ℝ) ^ m
  rw [decode_roundedOutput, ← hscale]
  change (a : ℝ) / scale ≤ root ∧ root < (a : ℝ) / scale + 1 / (scale : ℝ)
  constructor
  · exact (div_le_iff₀ hD).2 (by simpa [mul_comm] using hle)
  · rw [← add_div]
    exact (lt_div_iff₀ hD).2 (by simpa [mul_comm] using hlt)

private theorem rounding_error (A : InputNFA) {k : ℕ} (hk : 2 ≤ k) (bits : List Bool) :
    let m := sampleLength A k
    |decodeOutput (roundedOutput m bits) - decodeOutput bits ^ (1 / (m : ℝ))| ≤
      1 / (2 * (k : ℝ)) := by
  let m := sampleLength A k
  have hmk : 2 * k ≤ m := sampleLength_ge A k
  have hm : m ≠ 0 := by omega
  obtain ⟨hle, hlt⟩ := rounding_bounds hm bits
  change |decodeOutput (roundedOutput m bits) - decodeOutput bits ^ (1 / (m : ℝ))| ≤
    1 / (2 * (k : ℝ))
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have hsize : (2 : ℝ) * k ≤ 2 ^ m := by
    exact_mod_cast hmk.trans (Nat.lt_two_pow_self (n := m)).le
  calc
    -(decodeOutput (roundedOutput m bits) - decodeOutput bits ^ (1 / (m : ℝ))) ≤
        1 / (2 : ℝ) ^ m := by linarith only [hlt]
    _ ≤ 1 / (2 * (k : ℝ)) := one_div_le_one_div_of_le (by positivity) hsize

private theorem rounding_zero (m : ℕ) (hm : m ≠ 0) (bits : List Bool)
    (h : numerator bits = 0) : decodeOutput (roundedOutput m bits) = 0 := by
  rw [decode_roundedOutput]
  simp [roundedNumerator, h, Nat.nthRoot_zero_right hm]

theorem main : H1 → H2 → OMA.R_mo_199797_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨run, randomBits, htime, hcount⟩ := h1
  obtain ⟨rounded, hrounded, heval⟩ := h2 run htime
  refine ⟨rounded, randomBits, hrounded, ?_⟩
  intro A k s ha hk hs
  obtain ⟨G, hG, hgood⟩ := hcount A k s ha hk hs
  refine ⟨G, fun t => decodeOutput (run (encodeInstance A k s ++ List.ofFn t)), hG, ?_⟩
  intro t ht
  let bits := run (encodeInstance A k s ++ List.ofFn t)
  let B := cyclicCore A
  let m := sampleLength A k
  change if wordCount B 1 = 0 then
      decodeOutput (rounded (encodeInstance A k s ++ List.ofFn t)) = 0 else
    (3 / 4 : ℝ) * wordCount B m ≤ decodeOutput bits ∧
      decodeOutput bits ≤ (5 / 4 : ℝ) * wordCount B m ∧
      |decodeOutput (rounded (encodeInstance A k s ++ List.ofFn t)) -
        decodeOutput bits ^ (1 / (m : ℝ))| ≤ 1 / (2 * (k : ℝ))
  rw [heval]
  have h := hgood t ht
  change (if wordCount B 1 = 0 then numerator bits = 0 else
    3 * wordCount B m * 2 ^ exponent bits ≤ 4 * numerator bits ∧
    4 * numerator bits ≤ 5 * wordCount B m * 2 ^ exponent bits) at h
  by_cases hzero : wordCount B 1 = 0
  · rw [if_pos hzero] at h ⊢
    have hm : m ≠ 0 := by have := sampleLength_ge A k; dsimp [m]; omega
    exact rounding_zero m hm bits h
  · rw [if_neg hzero] at h ⊢
    obtain ⟨hl, hu⟩ := decode_bounds bits (wordCount B m) h.1 h.2
    exact ⟨hl, hu, rounding_error A hk bits⟩

end OMA.R_mo_199797_R1_H1_R1
