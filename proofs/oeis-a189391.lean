import OMAStatements.S_oeis_a189391
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Rev

namespace OMA.S_oeis_a189391

open Finset

private def step (b : Bool) : ℤ := if b then 1 else -1

private def peak : List Bool → ℤ
  | [] => 0
  | b :: w => max 0 (step b + peak w)

private def q0 : List Bool → ℤ
  | [] => 0
  | b :: w => min 0 (step b + q0 w)

private def q1 : List Bool → ℤ
  | [] => 0
  | b :: w => step b + q1 w

private theorem q2 (w : List Bool) : 0 ≤ peak w := by
  cases w <;> simp [peak]

private theorem q3 (w : List Bool) : q0 w ≤ 0 := by
  cases w <;> simp [q0]

private theorem q4 (b : Bool) (w : List Bool) :
    peak (b :: w) = peak (keepRepeats b w) + (if b then 1 else 0) ∧
    q0 (b :: w) = q0 (keepRepeats b w) - (if b then 0 else 1) := by
  induction w generalizing b with
  | nil => cases b <;> decide
  | cons c w ih =>
    have hi := ih c
    have hp := q2 (keepRepeats c w)
    have hl := q3 (keepRepeats c w)
    cases b <;> cases c <;>
      simp [keepRepeats, peak, q0, step] at hi ⊢ <;> omega

private theorem q5 (b : Bool) (w : List Bool) :
    (keepRepeats b w).length ≤ w.length := by
  induction w generalizing b with
  | nil => simp [keepRepeats]
  | cons c w ih =>
    have h := ih c
    simp only [keepRepeats]
    split <;> simp only [List.length_cons] <;> omega

private theorem q6 (n : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    steps n w = (peak w - q0 w).toNat := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp_all [steps, peak, q0]
  | succ n ih =>
    cases w with
    | nil => simp [steps, peak, q0]
    | cons b w =>
      have hn := q5 b w
      have he := q4 b w
      have hp := q2 (keepRepeats b w)
      have hl := q3 (keepRepeats b w)
      simp only [List.length_cons] at hw
      rw [steps, raboter, ih _ (by omega)]
      cases b <;> simp at he <;>
        omega

private theorem q7 (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [show (fun w => f (true :: w) + g (true :: w) + (f (false :: w) + g (false :: w))) =
        (fun w => (f (true :: w) + f (false :: w)) +
          (g (true :: w) + g (false :: w))) by funext w; omega]
    exact ih _ _

private theorem q8 (n : ℕ) (f : List Bool → ℕ) :
    wordSum n (fun w => f (w.map Bool.not)) = wordSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum, List.map_cons]
    change wordSum n (fun w => f (false :: w.map Bool.not) + f (true :: w.map Bool.not)) = _
    simp only [add_comm (f (false :: _))]
    exact ih (fun w => f (true :: w) + f (false :: w))

private theorem q9 (w : List Bool) :
    peak (w.map Bool.not) = -q0 w := by
  induction w with
  | nil => simp [peak, q0]
  | cons b w ih =>
    cases b <;> simp [peak, q0, step, ih] <;> omega

private theorem qa (w : List Bool) :
    q1 (w.map Bool.not) = -q1 w := by
  induction w with
  | nil => simp [q1]
  | cons b w ih =>
    cases b <;> simp [q1, step, ih] <;> omega

private theorem qb (n : ℕ) :
    wordSum n resistance = 2 * wordSum n (fun w => (peak w).toNat) := by
  rw [show resistance = (fun w => (peak w).toNat + (peak (w.map Bool.not)).toNat) by
    funext w
    rw [resistance, q6 _ _ le_rfl, q9]
    have hp := q2 w
    have ht := q3 w
    omega]
  rw [q7, q8 n (fun w => (peak w).toNat), two_mul]

private def qc (n : ℕ) (z : ℤ) : ℕ :=
  wordSum n (fun w => (peak w - z).toNat)

private def qd (n : ℕ) (z : ℤ) : ℕ :=
  wordSum n (fun w => (q1 w - z).toNat + (q1 w - z - 1).toNat)

private theorem qe (n : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    qc (n + 1) z = qc n (z - 1) + qc n (z + 1) := by
  unfold qc
  rw [wordSum, ← q7]
  congr 1
  funext w
  simp [peak, step]
  omega

private theorem qf (n : ℕ) (z : ℤ) :
    qd (n + 1) z = qd n (z - 1) + qd n (z + 1) := by
  unfold qd
  rw [wordSum, ← q7]
  congr 1
  funext w
  simp [q1, step]
  congr 2 <;> omega

private theorem qg (n : ℕ) :
    qc n (-1) = qc n 0 + wordSum n (fun _ => 1) := by
  unfold qc
  rw [← q7]
  congr 1
  funext w
  have hp := q2 w
  omega

private theorem qh (n : ℕ) :
    qd n (-1) = qd n 0 + wordSum n (fun _ => 1) := by
  let f (w : List Bool) := (q1 w + 1).toNat + (q1 w).toNat
  let g (w : List Bool) := (q1 w).toNat + (q1 w - 1).toNat
  unfold qd
  have hf' : (fun w => (q1 w - (-1)).toNat + (q1 w - (-1) - 1).toNat) = f := by
    funext w
    dsimp [f]
    omega
  simp only [hf', sub_zero]
  change wordSum n f = wordSum n g + wordSum n (fun _ => 1)
  have hf : wordSum n (fun w => f w + f (w.map Bool.not)) =
      wordSum n f + wordSum n f := by rw [q7, q8]
  have hg : wordSum n (fun w => g w + g (w.map Bool.not)) =
      wordSum n g + wordSum n g := by rw [q7, q8]
  have he : (fun w => f w + f (w.map Bool.not)) =
      (fun w => (g w + g (w.map Bool.not)) + (1 + 1)) := by
    funext w
    dsimp [f, g]
    rw [qa]
    omega
  rw [he, q7, q7 n (fun _ => 1) (fun _ => 1), hg] at hf
  omega

private theorem qi (n : ℕ) (z : ℤ) (hz : -1 ≤ z) :
    qc n z = qd n z := by
  induction n generalizing z with
  | zero =>
    simp [qc, qd, wordSum, peak, q1]
    omega
  | succ n ih =>
    have hn (x : ℤ) (hx : 0 ≤ x) : qc (n + 1) x = qd (n + 1) x := by
      rw [qe n x hx, qf, ih _ (by omega), ih _ (by omega)]
    by_cases h : 0 ≤ z
    · exact hn _ h
    · have hz' : z = -1 := by omega
      rw [hz', qg, qh, hn 0 (by decide)]

private def heads : List Bool → ℕ
  | [] => 0
  | b :: w => heads w + (if b then 1 else 0)

private theorem qj (w : List Bool) :
    q1 w = 2 * (heads w : ℤ) - (w.length : ℤ) := by
  induction w with
  | nil => simp [q1, heads]
  | cons b w ih =>
    cases b <;> simp [q1, heads, step, ih] <;> omega

private theorem qk (n : ℕ) (f g : List Bool → ℕ)
    (h : ∀ w, w.length = n → f w = g w) :
    wordSum n f = wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [wordSum]
    apply ih
    intro w hw
    rw [h (true :: w) (by simp [hw]), h (false :: w) (by simp [hw])]

private theorem ql (n : ℕ) (f : ℕ → ℕ) :
    apex n f = wordSum n (fun w => f (heads w)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [apex, ih, wordSum]
    congr 1
    funext w
    simp [heads, add_comm]

private theorem qm (n : ℕ) (f : ℕ → ℕ) :
    apex n f = ∑ i ∈ range (n+1), n.choose i * f i := by
  induction n generalizing f with
  | zero => simp [apex]
  | succ n ih =>
    rw [apex, ih]
    simp only [Nat.mul_add, sum_add_distrib]
    have hfirst :
        (∑ i ∈ range (n+1), n.choose i * f i) =
          f 0 + ∑ i ∈ range (n+1), n.choose (i+1) * f (i+1) := by
      rw [sum_range_succ', sum_range_succ]
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), add_comm]
    rw [hfirst, add_assoc, ← sum_add_distrib]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, ← Nat.add_mul]
    rw [add_comm (f 0)]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.choose_succ_succ, add_comm]

private theorem qn (n : ℕ) (f : ℕ → ℕ) :
    apex n f = ∑ i : Fin (n+1), n.choose i.val * f i.val := by
  rw [qm, Fin.sum_univ_eq_sum_range (fun i => n.choose i * f i)]

private def rank (n i : ℕ) : ℕ :=
  if 2 * i ≤ n then n - 2 * i else 2 * i - n - 1

private def qo (n : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨rank n i.val, by have hi := i.isLt; unfold rank; split <;> omega⟩

private theorem qp (n : ℕ) : Function.Injective (qo n) := by
  intro i j hij
  have h := congrArg Fin.val hij
  apply Fin.ext
  change rank n i.val = rank n j.val at h
  unfold rank at h
  split at h <;> split at h <;> omega

private noncomputable def qq (n : ℕ) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (qo n)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨qp n, rfl⟩)

private theorem qr (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases h : a = b + 1
    · simp [h]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem qs (n : ℕ) (i : Fin (n+1)) :
    n.choose i.val = n.choose (min i.val (n - i.val)) := by
  have hi := i.isLt
  by_cases h : i.val ≤ n - i.val
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

private theorem qt (n : ℕ) :
    Antivary (fun i : Fin (n+1) => n.choose i.val) (fun i => (qq n i).val) := by
  intro i j h
  change rank n i.val < rank n j.val at h
  have hi := i.isLt
  have hj := j.isLt
  have hh : min j.val (n-j.val) ≤ min i.val (n-i.val) := by
    unfold rank at h
    split at h <;> split at h <;> omega
  change n.choose j.val ≤ n.choose i.val
  rw [qs n i, qs n j]
  exact qr _ _ _ hh (by omega)

private def qu (n i : ℕ) : ℕ :=
  (2 * (i : ℤ) - n).toNat + (2 * (i : ℤ) - n - 1).toNat

private theorem qv (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    score n σ = ∑ i : Fin (n+1), n.choose i.val * (σ i).val := by
  unfold score
  rw [qn]
  apply sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]

private theorem qw (n : ℕ) :
    qd n 0 = ∑ i : Fin (n+1), n.choose i.val * qu n i.val := by
  rw [← qn, ql]
  unfold qd
  apply qk
  intro w hw
  simp [qj, qu, hw]

private theorem qx (n : ℕ) (i : Fin (n+1)) :
    i.rev.val = n - i.val := by
  change n+1 - (i.val+1) = n - i.val
  omega

private theorem qy (n : ℕ) (f : Fin (n+1) → ℕ) :
    (∑ i : Fin (n+1), n.choose i.val * f i.rev) =
      ∑ i : Fin (n+1), n.choose i.val * f i := by
  calc
    _ = ∑ i : Fin (n+1), n.choose i.rev.val * f i.rev := by
      apply sum_congr rfl
      intro i _
      rw [qx, Nat.choose_symm (by have hi := i.isLt; omega)]
    _ = _ := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1))) (fun i => n.choose i.val * f i)

private theorem qz (n : ℕ) (i : Fin (n+1)) :
    rank n i.val + rank n i.rev.val =
      qu n i.val + qu n i.rev.val := by
  have hi := i.isLt
  rw [qx]
  unfold rank qu
  split <;> split <;> omega

private theorem qA (n : ℕ) :
    score n (qq n) = qd n 0 := by
  rw [qv, qw]
  change (∑ i : Fin (n+1), n.choose i.val * rank n i.val) =
    ∑ i : Fin (n+1), n.choose i.val * qu n i.val
  have hpair :
      (∑ i : Fin (n+1), n.choose i.val * (rank n i.val + rank n i.rev.val)) =
        ∑ i : Fin (n+1), n.choose i.val * (qu n i.val + qu n i.rev.val) := by
    apply sum_congr rfl
    intro i _
    rw [qz]
  simp only [Nat.mul_add, sum_add_distrib] at hpair
  rw [qy n (fun i => rank n i.val),
    qy n (fun i => qu n i.val)] at hpair
  omega

private theorem qB (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    score n (qq n) ≤ score n σ := by
  simp only [qv]
  have h := (qt n).sum_mul_le_sum_mul_comp_perm (σ := σ.trans (qq n).symm)
  simpa using h

end OMA.S_oeis_a189391

open OMA.S_oeis_a189391 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189391.main := by
  intro n
  have hvalue : wordSum n resistance = 2 * score n (qq n) := by
    rw [qb, qA, ← qi n 0 (by decide)]
    simp [qc]
  rw [hvalue]
  refine ⟨⟨qq n, rfl⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact Nat.mul_le_mul_left _ (qB n σ)
