import OMAStatements.S_mo_457109
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_457109.Pf

/-- the explicit extension -/
noncomputable def dExt (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => k * f p * (n / p))

lemma dExt_aux (f : ℕ → ℕ) (a b : ℕ) (_ha : a ≠ 0) (_hb : b ≠ 0) :
    a.factorization.sum (fun p k => k * f p * (a * b / p)) =
      a.factorization.sum (fun p k => k * f p * (a / p)) * b := by
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors (by simpa using hp)
  dsimp only
  rw [← Nat.div_mul_right_comm hpd]
  ring

lemma dExt_aux' (f : ℕ → ℕ) (a b : ℕ) (_ha : a ≠ 0) (_hb : b ≠ 0) :
    b.factorization.sum (fun p k => k * f p * (a * b / p)) =
      a * b.factorization.sum (fun p k => k * f p * (b / p)) := by
  rw [mul_comm a b, dExt_aux f b a _hb _ha, mul_comm]

lemma dExt_leib (f : ℕ → ℕ) : IsArithDeriv (dExt f) := by
  intro a b
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [dExt]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [dExt]
  unfold dExt
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.sum_add_index']
  · rw [dExt_aux f a b ha.ne' hb.ne', dExt_aux' f a b ha.ne' hb.ne']
    ring
  · intro p; simp
  · intro p k1 k2; ring

lemma dExt_prime (f : ℕ → ℕ) (p : ℕ) (hp : p.Prime) : dExt f p = f p := by
  unfold dExt
  rw [hp.factorization, Finsupp.sum_single_index]
  · rw [Nat.div_self hp.pos]; ring
  · simp

lemma d01 (d : ℕ → ℕ) (h : IsArithDeriv d) : d 0 = 0 ∧ d 1 = 0 := by
  constructor
  · have := h 0 0; simpa using this
  · have := h 1 1; simp at this; omega

lemma uniq (d e : ℕ → ℕ) (hd : IsArithDeriv d) (he : IsArithDeriv e)
    (hde : ∀ p : ℕ, p.Prime → d p = e p) : ∀ n, d n = e n := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(d01 d hd).1, (d01 e he).1]
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    clear hn
    induction k with
    | zero => simp at hk
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simpa using hde p hp
      · rw [pow_succ, hd, he, ih hk', hde p hp]
  | zero => simp at hn
  | one => rw [(d01 d hd).2, (d01 e he).2]
  | coprime a b ha hb _ iha ihb =>
    rw [hd, he, iha (by omega), ihb (by omega)]

end OMA.S_mo_457109.Pf

open OMA.S_mo_457109 OMA.S_mo_457109.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_457109.main := by
  refine ⟨d01, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨dExt f, ⟨dExt_leib f, dExt_prime f⟩, ?_⟩
    rintro e ⟨he, hep⟩
    funext n
    exact uniq e (dExt f) he (dExt_leib f) (fun p hp => by rw [hep p hp, dExt_prime f p hp]) n
  · intro d hd hadd n
    have h1 := (d01 d hd).2
    have h0 := (d01 d hd).1
    induction n with
    | zero => exact h0
    | succ n ih => rw [hadd, ih, h1]
  · intro R _ D
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · have := h 1 1; simp at this; exact this
    · have := h 0 0; simpa using this
    · have := h 1 1; simp at this; exact this
    · have := h 0 0; simpa using this
    · have := h 1 1; simp at this; exact this
    · have := h 0 0; simpa using this
  · intro R _ D
    refine ⟨⟨fun h a b => ?_, fun h a b => ?_⟩, ⟨fun h a b => ?_, fun h a b => ?_⟩⟩
    · rw [h, mul_comm (D a) b]
    · rw [h, mul_comm b (D a)]
    · rw [h, mul_comm a (D b), add_comm]
    · rw [h, mul_comm (D b) a, add_comm]
  · refine ⟨fun x => ⟨1, 0, 0, 0⟩ * x - x * ⟨1, 0, 0, 0⟩, ?_, ?_, ?_, ?_⟩
    · intro a b
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    · intro x y
      simp only [mul_add, add_mul]
      abel
    · intro h
      have := congrArg Mat2Z.a11 (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
      revert this
      decide
    · intro h
      have := congrArg Mat2Z.a11 (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
      revert this
      decide
  · intro N D hD
    have hone : D N.one = N.zero := by
      have h := hD N.one N.one
      simp only [N.one_mul, N.mul_one] at h
      have := congrArg (N.add (N.neg (D N.one))) h
      rw [← N.add_assoc, N.neg_add_cancel, N.zero_add] at this
      exact this.symm
    have hzero : D N.zero = N.zero := by
      have h := hD N.zero N.zero
      rw [N.mul_zero, N.zero_mul, N.mul_zero, N.zero_add] at h
      exact h
    refine ⟨hone, hzero, fun hadd n => ?_⟩
    induction n with
    | zero => exact hzero
    | succ n ih =>
      show D (N.add (nearNatCast N n) N.one) = N.zero
      rw [hadd, ih, hone, N.zero_add]
