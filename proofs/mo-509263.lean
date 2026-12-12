import OMAStatements.S_mo_509263
import Mathlib

namespace OMA.P_mo_509263

open OMA.S_mo_509263

def nsm (R : CommRingData) : ℕ → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | n + 1, x => R.add (nsm R n x) x

def zsm (R : CommRingData) : ℤ → R.Carrier → R.Carrier
  | Int.ofNat n, x => nsm R n x
  | Int.negSucc n, x => R.neg (nsm R (n + 1) x)

def toCR (R : CommRingData) : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  sub a b := R.add a (R.neg b)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsm R
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsm R
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib a b c := by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul a := by
    show R.mul R.zero a = R.zero
    have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
      rw [R.add_zero, R.mul_comm, ← R.left_distrib, R.zero_add]
    have := congrArg (R.add (R.neg (R.mul R.zero a))) h
    rwa [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at this
  mul_zero a := by
    show R.mul a R.zero = R.zero
    have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
      rw [R.add_zero, ← R.left_distrib, R.zero_add]
    have := congrArg (R.add (R.neg (R.mul a R.zero))) h
    rwa [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at this

section
variable (R : CommRingData)
theorem e_add (a b : R.Carrier) : R.add a b = (toCR R).add a b := rfl
end

theorem intSumAux_eq {n : ℕ} (f : Fin n → ℤ) :
    ∀ (k : ℕ) (hk : k ≤ n), intSumAux f k hk = ∑ j : Fin k, f ⟨j, lt_of_lt_of_le j.2 hk⟩
  | 0, _ => by simp [intSumAux]
  | k + 1, hk => by
    rw [intSumAux, intSumAux_eq f k, Fin.sum_univ_castSucc]
    rfl

end OMA.P_mo_509263

open OMA.P_mo_509263 in
/-- Counting and parity facts for part 1; parts 2-3 are ring identities after viewing
`CommRingData` as a `CommRing`; part 4 compares evaluations at `x + e_j` and `x`. -/
theorem OMA.solution : type_of% @OMA.S_mo_509263.main := by
  open OMA.S_mo_509263 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have hlen : ∀ m, 2 * (upperPairsAux m).length = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp [upperPairsAux]
      | succ k ih =>
        rw [upperPairsAux, List.length_append, List.length_map, List.length_range, mul_add, ih]
        cases k with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
    have hs : 2 * skewDim m = m * (m - 1) := by
      unfold skewDim; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hM : 2 * maxSymDim m = m * (m + 1) := by
      unfold maxSymDim; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hmm : m * (m + 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    refine ⟨?_, ?_, ?_, hM, ?_⟩
    · have := hlen m; omega
    · intro p hp
      have hmem : ∀ m (p : ℕ × ℕ), p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m := by
        intro m
        induction m with
        | zero => simp [upperPairsAux]
        | succ k ih =>
          intro p hp
          rw [upperPairsAux, List.mem_append, List.mem_map] at hp
          rcases hp with hp | ⟨i, hi, rfl⟩
          · have := ih p hp; omega
          · simp at hi; simp; omega
      exact hmem m p hp
    · omega
    · intro h2
      nlinarith
  · intro R Idx K i j k
    letI := toCR R
    have ea : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have en : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have ez : R.zero = 0 := rfl
    have hs := K.killing_skew
    have hr := K.ricci_comm
    have hb := K.bianchi1
    simp only [ea, en, ez] at hs hr hb ⊢
    have main : K.T i j k + K.T i j k = K.C k j i + K.C k j i := by
      linear_combination hb i j k + hs i j k - hs k j i + hs j k i + 2 * hr k j i + hr i j k +
        hr j k i + hr k i j
    exact ⟨main, fun h2 => h2 _ _ main⟩
  · intro R Idx g hg k0 i j k l
    letI := toCR R
    have ea : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have em : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have en : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have ez : R.zero = 0 := rfl
    unfold constCurvRiem
    simp only [ea, em, en, ez]
    refine ⟨by ring, by ring, ?_, ?_, ?_⟩
    · rw [hg k i, hg l j, hg k j, hg l i]; ring
    · rw [hg k j, hg l k, hg l j]; ring
    · rw [hg j i]
  · intro m
    have key : ∀ (K : AffineKilling m) (x v : Fin m → ℤ) (i : Fin m),
        evalAffineKilling K (fun j => x j + v j) i =
          evalAffineKilling K x i + ∑ j, K.rot i j * v j := by
      intro K x v i
      unfold evalAffineKilling
      rw [intSumAux_eq, intSumAux_eq]
      simp [mul_add, Finset.sum_add_distrib]
      ring
    have iff : ∀ K : AffineKilling m, IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0 := by
      intro K
      constructor
      · intro h i j
        have := h 0 (fun l => if l = j then 1 else 0) i
        rw [key] at this
        simpa using this
      · intro h x v i
        rw [key]
        simp [h]
    refine ⟨iff, fun hm => ?_⟩
    let a : Fin m → ℤ := fun l => if l.val = 0 then 1 else 0
    let b : Fin m → ℤ := fun l => if l.val = 1 then 1 else 0
    refine ⟨⟨0, fun i j => a i * b j - a j * b i, fun i j => by ring⟩, fun hP => ?_⟩
    have := (iff _).1 hP ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [a, b] at this
