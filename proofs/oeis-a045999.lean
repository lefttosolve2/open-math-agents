import OMAStatements.S_oeis_a045999

-- Problem: A045999, the length of each binary Gleichniszahlen-Reihe word.
-- Credit: @sambabob
-- The run-parity recurrence follows the analysis by @perturbedmuffin (1 Dec 2026, 05:23 UTC).
-- The scout supplied the equivalent recurrence in the reversed variable.

open OMA.S_oeis_a045999

namespace OMA.A045999
/-- Encode the description of a word from right to left. The run symbols alternate,
and each bit records whether the corresponding run has even length. -/
def encode (d : Bool) : List Bool → List Bool
  | [] => []
  | h :: hs => d :: (!h) :: encode (!d) hs

/-- Apply the adjacent XOR rule and append an even-length indicator for any new run.
A newly created run has length one, so its indicator is false. -/
def update (d prev : Bool) : List Bool → List Bool
  | [] => []
  | [h] => (prev ^^ h) :: (if d == h then [false] else [])
  | h :: k :: hs => (prev ^^ h) :: update (!d) h (k :: hs)

def bits : ℕ → List Bool
  | 0 => [false]
  | t + 1 => update true true (bits t)

theorem scan_pair (d p h : Bool) (cs : List Bool) :
    scanRuns d (!(d ^^ p)) ((!h) :: (!d) :: cs) =
      d :: (!(p ^^ h)) :: scanRuns (!d) (!((!d) ^^ h)) cs := by
  cases d <;> cases p <;> cases h <;> rfl

theorem scan_update (hs : List Bool) (d p h : Bool) :
    scanRuns d (!(d ^^ p)) ((!h) :: encode (!d) hs) =
      encode d (update d p (h :: hs)) := by
  induction hs generalizing d p h with
  | nil => cases d <;> cases p <;> cases h <;> rfl
  | cons k ks ih =>
    change scanRuns d (!(d ^^ p)) ((!h) :: (!d) :: (!k) :: encode (!(!d)) ks) =
      d :: (!(p ^^ h)) :: encode (!d) (update (!d) h (k :: ks))
    rw [scan_pair, ih]

theorem update_ne_nil (d p : Bool) {bs : List Bool} (hn : bs ≠ []) : update d p bs ≠ [] := by
  rcases bs with _ | ⟨h, _ | ⟨k, ks⟩⟩ <;> simp_all [update]

theorem bits_ne_nil (t : ℕ) : bits t ≠ [] := by
  induction t with
  | zero => decide
  | succ t ih => exact update_ne_nil _ _ ih

theorem word_eq_encode (t : ℕ) : (word (t + 1)).reverse = encode true (bits t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h, hs, he⟩ := List.exists_cons_of_ne_nil (bits_ne_nil t)
    rw [he] at ih
    change (describe (word (t + 1))).reverse = encode true (update true true (bits t))
    simp only [describe, ih, he, encode, List.reverse_reverse]
    exact scan_update hs true true h

theorem length_encode (d : Bool) (bs : List Bool) :
    (encode d bs).length = 2 * bs.length := by
  induction bs generalizing d with
  | nil => rfl
  | cons b bs ih => simp [encode, ih]; omega

theorem length_word (t : ℕ) : (word (t + 1)).length = 2 * (bits t).length := by
  rw [← List.length_reverse, word_eq_encode, length_encode]

def lastSym (d : Bool) (n : ℕ) : Bool := if n % 2 = 1 then d else !d

theorem lastSym_succ (d : Bool) (n : ℕ) : lastSym d (n + 1) = lastSym (!d) n := by
  unfold lastSym
  by_cases h : n % 2 = 1
  · rw [if_pos h, if_neg (by omega : (n + 1) % 2 ≠ 1)]
  · rw [if_neg h, if_pos (by omega : (n + 1) % 2 = 1), Bool.not_not]

theorem last_cons_cons (b c : Bool) (cs : List Bool) (d : Bool) :
    (b :: c :: cs).getLastD d = (c :: cs).getLastD d := rfl

theorem last_single (b d : Bool) : [b].getLastD d = b := rfl

theorem last_default (bs : List Bool) (hn : bs ≠ []) (d e : Bool) :
    bs.getLastD d = bs.getLastD e := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rcases bs with _ | ⟨b, bs⟩
    · rfl
    · exact ih (by simp)

theorem length_update (d p : Bool) (bs : List Bool) (h : bs ≠ []) :
    (update d p bs).length = bs.length +
      (if lastSym d bs.length = bs.getLastD false then 1 else 0) := by
  induction bs generalizing d p with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => cases d <;> cases b <;> rfl
    | cons c cs =>
      simp only [update, List.length_cons, last_cons_cons, lastSym_succ]
      have hrec := ih (!d) b (by simp)
      simp only [List.length_cons, lastSym_succ] at hrec
      omega

abbrev F := Polynomial (ZMod 2)

open Polynomial

def val (b : Bool) : ZMod 2 := if b then 1 else 0

noncomputable def bit (b : Bool) : F := C (val b)

theorem two_zero : (2 : F) = 0 := by
  simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero F 2)
@[simp] theorem bit_false : bit false = 0 := by simp [bit, val]

theorem self_cancel (x : F) : x + x = 0 := by
  have ht : (2 : F) = 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero F 2)
  rw [← two_mul, ht, zero_mul]

@[simp] theorem bit_true : bit true = 1 := by simp [bit, val]

theorem bit_xor (b c : Bool) : bit (b ^^ c) = bit b + bit c := by
  cases b <;> cases c <;> simp [bit, val, self_cancel]

noncomputable def poly : List Bool → F
  | [] => 0
  | h :: hs => bit h + X * poly hs

theorem poly_update (d p : Bool) (bs : List Bool) :
    poly (update d p bs) + bit (bs.getLastD p) * X ^ bs.length =
      (1 + X) * poly bs + bit p := by
  induction bs generalizing d p with
  | nil => simp [update, poly]
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hp : poly (if d == b then [false] else []) = 0 := by
        split <;> simp [poly]
      simp only [update, poly, hp, mul_zero, add_zero, bit_xor, List.length_cons,
        List.length_nil, zero_add, pow_one, last_single]
      ring
    | cons c cs =>
      have hrec := ih (!d) b
      rw [last_cons_cons, last_default _ (by simp : (c :: cs) ≠ []) p b]
      have hlen : (b :: c :: cs).length = (c :: cs).length + 1 := rfl
      simp only [update, poly, bit_xor, hlen, pow_succ]
      simp only [poly] at hrec
      linear_combination X * hrec

/-- Put a constant one before the run indicators, starting with the rightmost run. -/
noncomputable def statePoly (bs : List Bool) : F := 1 + X * poly bs

theorem statePoly_step (bs : List Bool) :
    statePoly (update true true bs) + bit (bs.getLastD true) * X ^ (bs.length + 1) =
      (1 + X) * statePoly bs := by
  simp only [statePoly, pow_succ]
  have h := poly_update true true bs
  rw [bit_true] at h
  linear_combination X * h

theorem poly_degree (bs : List Bool) : (poly bs).natDegree ≤ bs.length - 1 := by
  induction bs with
  | nil => simp [poly]
  | cons b bs ih =>
    cases bs with
    | nil => cases b <;> simp [poly, bit]
    | cons c cs =>
      change (bit b + X * poly (c :: cs)).natDegree ≤ cs.length + 1
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp [bit]
      · exact natDegree_mul_le.trans (by simp only [natDegree_X, List.length_cons] at *; omega)

theorem poly_last (bs : List Bool) (hn : bs ≠ []) (d : Bool) :
    (poly bs).coeff (bs.length - 1) = val (bs.getLastD d) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => cases b <;> simp [poly, bit, val]
    | cons c cs =>
      have hh := ih (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at hh ⊢
      rw [poly, coeff_add, coeff_X_mul, last_cons_cons, hh]
      rw [bit, coeff_C, if_neg (by omega), zero_add]

theorem state_degree_le (bs : List Bool) : (statePoly bs).natDegree ≤ bs.length := by
  cases bs with
  | nil => simp [statePoly, poly]
  | cons b bs =>
    unfold statePoly
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · have h := poly_degree (b :: bs)
      exact (natDegree_mul_le).trans (by simp only [natDegree_X, List.length_cons] at *; omega)

theorem state_last (bs : List Bool) (hn : bs ≠ []) (d : Bool) :
    (statePoly bs).coeff bs.length = val (bs.getLastD d) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    unfold statePoly
    rw [List.length_cons, coeff_add, coeff_X_mul]
    simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add]
    simpa using poly_last (b :: bs) hn d

theorem state_nonzero (bs : List Bool) : statePoly bs ≠ 0 := by
  intro h
  have he := congrArg (fun p : F => p.coeff 0) h
  simp [statePoly] at he

theorem last_of_degree (bs : List Bool) (hn : bs ≠ []) (d : Bool) :
    bs.getLastD d = true ↔ (statePoly bs).natDegree = bs.length := by
  have h := state_last bs hn d
  constructor
  · intro he
    rw [he] at h
    apply le_antisymm (state_degree_le bs)
    by_contra! hnlt
    rw [coeff_eq_zero_of_natDegree_lt hnlt] at h
    simp [val] at h
  · intro he
    rw [← he, coeff_natDegree] at h
    by_cases hl : bs.getLastD d = true
    · exact hl
    · rw [Bool.eq_false_iff.mpr hl] at h
      change (statePoly bs).leadingCoeff = 0 at h
      exact False.elim (state_nonzero bs (leadingCoeff_eq_zero.mp h))

theorem len_bits_step (t : ℕ) :
    (bits (t + 1)).length = (bits t).length +
      (if lastSym true (bits t).length = (bits t).getLastD true then 1 else 0) := by
  rw [bits, length_update true true _ (bits_ne_nil _), last_default _ (bits_ne_nil t) false true]

theorem len_bits_mono : Monotone (fun t => (bits t).length) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [len_bits_step]
  omega

noncomputable def Y : F := 1 + X

theorem degree_Y : Y.natDegree = 1 := by
  simpa [Y, add_comm] using (natDegree_X_add_C (1 : ZMod 2))

theorem Y_nonzero : Y ≠ 0 := by
  intro h
  simpa [h] using degree_Y

theorem bits_polynomial_step (t : ℕ) :
    statePoly (bits (t + 1)) + bit ((bits t).getLastD true) * X ^ ((bits t).length + 1) =
      Y * statePoly (bits t) := statePoly_step _

theorem step_last_false (t : ℕ) (h : (bits t).getLastD true = false) :
    statePoly (bits (t + 1)) = Y * statePoly (bits t) := by
  simpa only [h, bit_false, zero_mul, add_zero] using bits_polynomial_step t

theorem step_odd_hold (t m : ℕ) (hl : (bits t).length = 2 * m + 1)
    (hd : (statePoly (bits t)).natDegree < 2 * m + 1) :
    (bits (t + 1)).length = 2 * m + 1 ∧ statePoly (bits (t + 1)) = Y * statePoly (bits t) := by
  have h : (bits t).getLastD true = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := (last_of_degree _ (bits_ne_nil t) true).mp he
    omega
  refine ⟨?_, step_last_false t h⟩
  rw [len_bits_step, hl, h]
  simp [lastSym, show (2 * m + 1) % 2 = 1 by omega]

theorem step_odd_exit (t m : ℕ) (hl : (bits t).length = 2 * m + 1)
    (hd : (statePoly (bits t)).natDegree = 2 * m + 1) :
    (bits (t + 1)).length = 2 * m + 2 ∧ (bits (t + 2)).length = 2 * m + 3 ∧
      statePoly (bits (t + 2)) = Y ^ 2 * statePoly (bits t) + Y * X ^ (2 * m + 2) := by
  have h := (last_of_degree _ (bits_ne_nil _) true).mpr (hd.trans hl.symm)
  have hn : (bits (t + 1)).length = 2 * m + 2 := by
    rw [len_bits_step, hl, h]
    simp [lastSym, show (2 * m + 1) % 2 = 1 by omega]
  have he : statePoly (bits (t + 1)) = Y * statePoly (bits t) + X ^ (2 * m + 2) := by
    have he := bits_polynomial_step t
    rw [h, hl] at he
    simp only [bit_true, one_mul] at he
    rw [← he, add_assoc, self_cancel, add_zero]
  have hz : (bits (t + 1)).getLastD true = false := by
    have hcoeff := state_last _ (bits_ne_nil (t + 1)) true
    have htop := state_last _ (bits_ne_nil t) true
    rw [h, hl] at htop
    rw [hn, he, coeff_add, coeff_X_pow, if_pos rfl] at hcoeff
    have hc : (Y * statePoly (bits t)).coeff (2 * m + 2) = 1 := by
      rw [Y, add_mul, one_mul, coeff_add, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (by omega : (statePoly (bits t)).natDegree < 2 * m + 2),
        zero_add, htop]
      rfl
    rw [hc] at hcoeff
    cases hb : (bits (t + 1)).getLastD true with
    | false => rfl
    | true =>
      rw [hb] at hcoeff
      change (1 : ZMod 2) + 1 = 1 at hcoeff
      exact False.elim ((by decide : ¬ ((1 : ZMod 2) + 1 = 1)) hcoeff)
  refine ⟨hn, ?_, ?_⟩
  · change (bits ((t + 1) + 1)).length = _
    rw [len_bits_step, hn, hz]
    simp [lastSym, show (2 * m + 2) % 2 = 0 by omega]
  · change statePoly (bits ((t + 1) + 1)) = _
    rw [step_last_false _ hz, he]
    ring

-- In the terminal invariant, X is the variable later replaced by (1 + X)².
noncomputable def Q : F := X ^ 2 + Y

theorem degree_Q : Q.natDegree = 2 := by
  unfold Q
  rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [degree_Y, natDegree_pow]

theorem Q_ne_zero : Q ≠ 0 := by
  intro h
  simpa [h] using degree_Q

theorem degree_Q_mul {B : F} (h : 0 < (Q * B).natDegree) :
    (Q * B).natDegree = 2 + B.natDegree := by
  have hb : B ≠ 0 := by
    intro he
    simp [he] at h
  rw [natDegree_mul Q_ne_zero hb, degree_Q]

theorem cube_sum : (X : F) ^ 3 + Y ^ 3 = Q := by
  unfold Q Y
  linear_combination (X ^ 3 + X ^ 2 + X) * two_zero

theorem cube_reset : X * Q + Y ^ 3 = 1 := by
  unfold Q Y
  linear_combination (X ^ 3 + 2 * X ^ 2 + 2 * X) * two_zero

def cut (a : ℕ) : ℕ := 3 * 2 ^ a

theorem cut_succ (a : ℕ) : cut (a + 1) = 2 * cut a := by
  simp [cut, pow_succ]
  omega

theorem cut_pos (a : ℕ) : 0 < cut a := by
  unfold cut
  positivity

theorem cut_strict : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [cut_succ]
  have := cut_pos a
  omega

theorem reset_pow (a : ℕ) : (X : F) ^ cut a + Y ^ cut a = Q ^ (2 ^ a) := by
  rw [cut, pow_mul, pow_mul, ← add_pow_char_pow _ _ 2 a, cube_sum]

theorem reset_invariant (a : ℕ) :
    (X : F) ^ (2 ^ a + 1) * Q ^ (2 ^ a) + X * Y ^ cut a = X := by
  rw [pow_succ, cut, pow_mul]
  calc
    _ = X * ((X * Q) ^ (2 ^ a) + (Y ^ 3) ^ (2 ^ a)) := by rw [mul_pow]; ring
    _ = X := by rw [← add_pow_char_pow _ _ 2 a, cube_reset, one_pow, mul_one]

def gap (j a : ℕ) : ℕ := if j + 1 = cut a then 2 ^ a + 1 else 1

theorem gap_pos (j a : ℕ) : 0 < gap j a := by
  unfold gap
  split <;> positivity

noncomputable def birthPoly (j : ℕ) (A : F) : F := X * A + Y ^ j

/-- The degree of the next odd block's starting polynomial determines how many
multiplications are needed to reach its terminal degree. The quadratic identity
is preserved, with a new cutoff when the index reaches three times a power of two. -/
theorem algebra_step (j a : ℕ) (A : F)
    (hj : j < cut a) (hj' : cut a ≤ 2 * j + 1)
    (hA : Q * A + X * Y ^ j = X ^ (2 * j + 1 - cut a)) :
    (birthPoly j A).natDegree + gap j a = j ∧
      ∃ a' : ℕ, j + 1 < cut a' ∧ cut a' ≤ 2 * (j + 1) + 1 ∧
        Q * (X ^ gap j a * birthPoly j A) + X * Y ^ (j + 1) =
          X ^ (2 * (j + 1) + 1 - cut a') := by
  let B := birthPoly j A
  have hB : Q * B = X ^ (2 * j + 2 - cut a) + Y ^ (j + 1) := by
    calc
      Q * B = X * (Q * A + X * Y ^ j) + Y ^ (j + 1) := by
        dsimp [B, birthPoly]
        rw [pow_succ]
        unfold Q
        ring
      _ = _ := by rw [hA, ← pow_succ']; congr 2; omega
  by_cases hreset : j + 1 = cut a
  · have he : 2 * j + 2 - cut a = cut a := by omega
    rw [he, hreset, reset_pow] at hB
    have hd : (Q * B).natDegree = 2 ^ a * 2 := by rw [hB, natDegree_pow, degree_Q]
    have hp : 0 < (2:ℕ) ^ a := by positivity
    have hd' := degree_Q_mul (show 0 < (Q * B).natDegree by omega)
    have hjpow : j + 1 = 3 * 2 ^ a := hreset
    refine ⟨?_, a + 1, ?_, ?_, ?_⟩
    · simp only [gap, hreset, if_true]
      change B.natDegree + (2 ^ a + 1) = j
      omega
    · rw [cut_succ]; omega
    · rw [cut_succ]; omega
    · have he' : 2 * cut a + 1 - cut (a + 1) = 1 := by rw [cut_succ]; omega
      simp only [gap, hreset, if_true, he', pow_one]
      change Q * (X ^ (2 ^ a + 1) * B) + X * Y ^ cut a = X
      rw [show Q * (X ^ (2 ^ a + 1) * B) = X ^ (2 ^ a + 1) * (Q * B) by ring, hB]
      exact reset_invariant a
  · have hlt : 2 * j + 2 - cut a < j + 1 := by omega
    have hd : (Q * B).natDegree = j + 1 := by
      rw [hB, natDegree_add_eq_right_of_natDegree_lt]
      · simp [natDegree_pow, degree_Y]
      · simpa [natDegree_pow, degree_Y] using hlt
    have hd' := degree_Q_mul (show 0 < (Q * B).natDegree by omega)
    refine ⟨?_, a, by omega, by omega, ?_⟩
    · simp only [gap, hreset, if_false]
      change B.natDegree + 1 = j
      omega
    · simp only [gap, hreset, if_false, pow_one]
      change Q * (X * B) + X * Y ^ (j + 1) = _
      rw [show Q * (X * B) = X * (Q * B) by ring, hB, mul_add, add_assoc]
      have hcancel : X * Y ^ (j + 1) + X * Y ^ (j + 1) = 0 := by rw [← two_mul, two_zero, zero_mul]
      rw [hcancel, add_zero, ← pow_succ']
      congr 1
      omega

theorem exceptional_iff (n : ℕ) :
    (3 ∣ 2 * n ∧ ∃ a : ℕ, 2 * n / 3 = 2 ^ a) ↔ ∃ a, n = cut a := by
  constructor
  · rintro ⟨hdiv, a, ha⟩
    have hh := Nat.div_mul_cancel hdiv
    rw [ha] at hh
    cases a with
    | zero => simp at hh; omega
    | succ a =>
      rw [pow_succ] at hh
      exact ⟨a, by unfold cut; omega⟩
  · rintro ⟨a, rfl⟩
    refine ⟨⟨2 * 2 ^ a, by unfold cut; omega⟩, a + 1, ?_⟩
    rw [pow_succ]
    unfold cut
    omega

theorem duration_odd_succ (j a : ℕ) (hj : 0 < j) (hlo : cut a ≤ 2 * j + 1)
    (hhi : j < cut a) : duration (2 * j + 1) = 1 + 2 * gap j a := by
  have hodd : ¬ Even (2 * j + 1) := by rintro ⟨k, hk⟩; omega
  have hone : 2 * j + 1 ≠ 1 := by omega
  unfold duration
  rw [if_neg hone, if_neg hodd, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
  by_cases hreset : j + 1 = cut a
  · rw [if_pos ((exceptional_iff (j + 1)).mpr ⟨a, hreset⟩)]
    simp only [gap, hreset, if_true]
    unfold cut
    omega
  · have hno : ¬ ∃ b, j + 1 = cut b := by
      rintro ⟨b, hb⟩
      have hlt : b < a := cut_strict.lt_iff_lt.mp (by omega)
      have hle : cut (b + 1) ≤ cut a := cut_strict.monotone (by omega)
      rw [cut_succ] at hle
      omega
    simp [gap, hreset, (exceptional_iff (j + 1)).not.mpr hno]

theorem duration_even_succ (j : ℕ) : duration (2 * j + 2) = 1 := by
  have h : Even (2 * j + 2) := ⟨j + 1, by omega⟩
  simp [duration, show 2 * j + 2 ≠ 1 by omega, h]

noncomputable def shape (A : F) : F := Y * A.comp (Y ^ 2)

theorem Y_comp_Y_sq : Y.comp (Y ^ 2) = (X : F) ^ 2 := by
  simp only [Y, add_comp, one_comp, X_comp]
  linear_combination (1 + X) * two_zero

theorem shape_birth (k : ℕ) (A : F) :
    shape (birthPoly (k + 1) A) = Y ^ 2 * shape A + Y * X ^ (2 * k + 2) := by
  simp only [shape, birthPoly, add_comp, mul_comp, X_comp, pow_comp, Y_comp_Y_sq, ← pow_mul]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  ring

theorem shape_shift (v : ℕ) (B : F) :
    shape (X ^ v * B) = Y ^ (2 * v) * shape B := by
  simp only [shape, mul_comp, pow_comp, X_comp, ← pow_mul]
  ring

theorem shape_degree {B : F} (h : shape B ≠ 0) :
    (shape B).natDegree = 2 * B.natDegree + 1 := by
  have hb : B.comp (Y ^ 2) ≠ 0 := by
    intro he
    exact h (by simp [shape, he])
  rw [shape, natDegree_mul Y_nonzero hb, natDegree_comp, natDegree_pow, degree_Y]
  omega

theorem odd_until (t m k : ℕ) (hm : (bits t).length = 2 * m + 1)
    (hk : (statePoly (bits t)).natDegree + k = 2 * m + 1) :
    ∀ i ≤ k, (bits (t + i)).length = 2 * m + 1 ∧
      statePoly (bits (t + i)) = Y ^ i * statePoly (bits t) := by
  intro i
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    intro hi
    obtain ⟨hlen, hpoly⟩ := ih (by omega)
    have hd : (statePoly (bits (t + i))).natDegree < 2 * m + 1 := by
      rw [hpoly, natDegree_mul (pow_ne_zero _ Y_nonzero) (state_nonzero _),
        natDegree_pow, degree_Y]
      omega
    obtain ⟨hn, hp⟩ := step_odd_hold (t + i) m hlen hd
    rw [Nat.add_succ]
    refine ⟨hn, ?_⟩
    rw [hp, hpoly, pow_succ', mul_assoc]

theorem interval_of_edges (m b d : ℕ)
    (hl : b = 0 ∨ ∃ t, b = t + 1 ∧ (bits t).length < m)
    (h : ∀ i < d, (bits (b + i)).length = m)
    (hr : m < (bits (b + d)).length) :
    ∀ t : ℕ, (bits t).length = m ↔ b ≤ t ∧ t < b + d := by
  intro t
  constructor
  · intro ht
    constructor
    · rcases hl with hzero | ⟨s, hs, hp⟩
      · omega
      · by_contra! hn
        have hc : (bits t).length ≤ (bits s).length := len_bits_mono (show t ≤ s by omega)
        omega
    · by_contra! hn
      have hc : (bits (b + d)).length ≤ (bits t).length := len_bits_mono hn
      omega
  · rintro ⟨hb, ht⟩
    have he := h (t - b) (by omega)
    rwa [show b + (t - b) = t by omega] at he

def Good (m : ℕ) : Prop :=
  ∃ b : ℕ, ∀ t : ℕ, (bits t).length = m ↔ b ≤ t ∧ t < b + duration m

theorem first_good : Good 1 := by
  have h0 : (bits 0).length = 1 := by decide
  have h1 : (bits 1).length = 1 := by decide
  have h2 : (bits 2).length = 2 := by decide
  refine ⟨0, ?_⟩
  have hd : duration 1 = 2 := by simp [duration]
  rw [hd]
  apply interval_of_edges 1 0 2 (Or.inl rfl) _ (show 1 < (bits (0 + 2)).length by decide)
  intro i hi
  interval_cases i <;> assumption

/-- At the last time with 2k + 1 runs, the state has the polynomial form needed for
the next two blocks. By then all block intervals through 2k + 1 are determined. -/
theorem terminal (k : ℕ) :
    ∃ (t : ℕ) (A : F) (a : ℕ),
      (bits t).length = 2 * k + 1 ∧ (statePoly (bits t)).natDegree = 2 * k + 1 ∧
      statePoly (bits t) = shape A ∧ k + 1 < cut a ∧ cut a ≤ 2 * (k + 1) + 1 ∧
      Q * A + X * Y ^ (k + 1) = X ^ (2 * (k + 1) + 1 - cut a) ∧
      ∀ m : ℕ, 0 < m → m ≤ 2 * k + 1 → Good m := by
  induction k with
  | zero =>
    have hs : statePoly (bits 1) = Y := by
      change statePoly [true] = Y
      simp [statePoly, poly, Y]
    have hA : Q * (1:F) + X * Y = 1 := by
      unfold Q Y
      linear_combination (X + X ^ 2) * two_zero
    refine ⟨1, 1, 0, by decide, by simp [hs, degree_Y], ?_, by decide, by decide, ?_, ?_⟩
    · simp [hs, shape]
    · simpa [cut] using hA
    · intro m hp hm
      have he : m = 1 := by omega
      simpa [he] using first_good
  | succ k ih =>
    obtain ⟨t, A, a, hlen, hdeg, hpoly, hlo, hhi, hA, hprev⟩ := ih
    obtain ⟨heven, hodd, hbirth⟩ := step_odd_exit t k hlen hdeg
    obtain ⟨hB, a', ha', ha'', hA'⟩ := algebra_step (k + 1) a A hlo hhi hA
    let B := birthPoly (k + 1) A
    let v := gap (k + 1) a
    let b := t + 2
    let u := b + 2 * v
    have hb : statePoly (bits b) = shape B := by
      simpa only [b, B, shape_birth, ← hpoly] using hbirth
    have hen : (statePoly (bits b)).natDegree + 2 * v = 2 * (k + 1) + 1 := by
      rw [hb, shape_degree (by rw [← hb]; exact state_nonzero _)]
      change B.natDegree + v = k + 1 at hB
      omega
    have hrun := odd_until b (k + 1) (2 * v) (by simpa [b, Nat.mul_add] using hodd) hen
    obtain ⟨hu, hup⟩ := hrun (2 * v) le_rfl
    have hud : (statePoly (bits u)).natDegree = 2 * (k + 1) + 1 := by
      change (statePoly (bits (b + 2 * v))).natDegree = _
      rw [hup, natDegree_mul (pow_ne_zero _ Y_nonzero) (state_nonzero _),
        natDegree_pow, degree_Y]
      omega
    refine ⟨u, X ^ v * B, a', hu, hud, ?_, ha', ha'', hA', ?_⟩
    · rw [shape_shift, ← hb]
      exact hup
    · intro m hm hmax
      by_cases hlow : m ≤ 2 * k + 1
      · exact hprev _ hm hlow
      by_cases he : m = 2 * k + 2
      · subst m
        refine ⟨t + 1, ?_⟩
        rw [duration_even_succ]
        apply interval_of_edges (2 * k + 2) (t + 1) 1 (Or.inr ⟨t, rfl, by omega⟩)
        · intro i hi
          have hz : i = 0 := by omega
          simpa [hz] using heven
        · change 2 * k + 2 < (bits (t + 2)).length
          omega
      · have he' : m = 2 * (k + 1) + 1 := by omega
        subst m
        refine ⟨b, ?_⟩
        rw [duration_odd_succ (k + 1) a (by omega) hhi hlo]
        change ∀ t : ℕ, (bits t).length = 2 * (k + 1) + 1 ↔ b ≤ t ∧ t < b + (1 + 2 * v)
        apply interval_of_edges (2 * (k + 1) + 1) b (1 + 2 * v) (Or.inr ⟨t + 1, rfl, by omega⟩)
        · intro i hi
          exact (hrun i (by omega)).1
        · have hnext := (step_odd_exit u (k + 1) hu hud).1
          have hindex : b + (1 + 2 * v) = u + 1 := by
            change b + (1 + 2 * v) = b + 2 * v + 1
            omega
          have hbound : 2 * (k + 1) + 1 < 2 * (k + 1) + 2 := by omega
          simpa only [hindex, hnext] using hbound
end OMA.A045999

open OMA.A045999 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045999.main := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro s t hst
    simp only [length_word]
    exact Nat.mul_le_mul_left 2 (len_bits_mono hst)
  · intro t
    exact ⟨(bits t).length, List.length_pos_iff.mpr (bits_ne_nil t), length_word t⟩
  · intro m hm
    obtain ⟨_, _, _, _, _, _, _, _, _, hall⟩ := terminal m
    obtain ⟨b, hb⟩ := hall m hm (by omega)
    refine ⟨b, fun t => ?_⟩
    rw [length_word, Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0), hb]


