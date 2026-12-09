import OMAReductions.R_oeis_a386885_R1_H4_R1
import Mathlib

/-!
For each residue r, follow the integer affine form a*t+b, initially 8192*t+r.
As long as a is even, b determines the parity for every integer t. A bound on
the slope and strict inequalities at t = 0 and t = -1 certify descent on the
two half-lines. The finite computation tests iterate counts from 0 through 21.
-/

namespace AffineDescent

open OMA.S_oeis_a386885

private def next (a b : ℤ) : Option (ℤ × ℤ) :=
  if a % 2 = 0 then
    if b % 2 = 0 then some (-(a/2), -(b/2)) else some (3*a, 3*b+1)
  else none

private theorem next_spec {a b c d : ℤ} (h : next a b = some (c,d)) (t : ℤ) :
    step (a*t+b) = c*t+d := by
  unfold next at h
  split at h
  · rename_i ha
    obtain ⟨A,hA⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero ha
    subst a
    split at h
    · rename_i hb
      obtain ⟨B,hB⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
      subst b
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      rw [show 2*A*t + 2*B = 2*(A*t+B) by ring]
      simp [step, neg_mul, add_comm]
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have hpar : (2*A*t+b)%2 ≠ 0 := by
        rwa [show 2*A*t+b=b+(A*t)*2 by ring,Int.add_mul_emod_self_right]
      simp [step,hpar]
      ring
  · simp at h

private def coeff : ℕ → ℤ → ℤ → Option (ℤ × ℤ)
  | 0, a, b => some (a,b)
  | k+1, a, b => (next a b).bind fun p => coeff k p.1 p.2

private theorem coeff_spec (k : ℕ) {a b c d : ℤ} (h : coeff k a b = some (c,d)) (t : ℤ) :
    step^[k] (a*t+b) = c*t+d := by
  induction k generalizing a b with
  | zero =>
    simp [coeff] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ k ih =>
    cases he : next a b with
    | none => simp [coeff,he] at h
    | some p =>
      obtain ⟨u,v⟩ := p
      simp [coeff,he] at h
      rw [Function.iterate_succ_apply, next_spec he t, ih h]

private theorem contracts {m r a b : ℤ} (ha : |a| ≤ m) (hb : |b| < r)
    (hc : |b-a| < m-r) (t : ℤ) : |a*t+b| < |m*t+r| := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_lt.mp hb
  obtain ⟨cl,cu⟩ := abs_lt.mp hc
  by_cases ht : 0 ≤ t
  · have hright : 0 ≤ m*t+r := by nlinarith [mul_nonneg (by omega : 0 ≤ m) ht]
    rw [abs_of_nonneg hright, abs_lt]
    constructor <;> nlinarith [mul_nonneg (by omega : 0 ≤ m-a) ht, mul_nonneg (by omega : 0 ≤ m+a) ht]
  · have hs : 0 ≤ -t-1 := by omega
    have hright : m*t+r ≤ 0 := by nlinarith [mul_nonneg (by omega : 0 ≤ m) hs]
    rw [abs_of_nonpos hright, abs_lt]
    constructor <;> nlinarith [mul_nonneg (by omega : 0 ≤ m-a) hs, mul_nonneg (by omega : 0 ≤ m+a) hs]
private def residues : List ℤ := 
  [51, 83, 115, 275, 339, 403, 467, 595, 659, 851, 979, 1107, 1139, 1171, 1235, 1299, 1363,
   1395, 1491, 1523, 1619, 1651, 1811, 1875, 2003, 2131, 2163, 2291, 2323, 2387, 2547, 2579,
   2643, 2707, 2899, 2995, 3027, 3059, 3155, 3187, 3283, 3347, 3411, 3539, 3603, 3667, 3699,
   3763, 3923, 4019, 4051, 4115, 4179, 4211, 4371, 4435, 4467, 4531, 4595, 4691, 4755, 4883,
   4947, 5075, 5203, 5235, 5395, 5459, 5491, 5587, 5651, 5715, 5907, 5971, 6003, 6067, 6099,
   6227, 6259, 6355, 6419, 6483, 6643, 6739, 6771, 6995, 7123, 7251, 7283, 7379, 7443, 7507,
   7539, 7699, 7763, 7795, 7827, 7891, 7955, 8019, 8115, 8147]

private def test (r : ℤ) (k : ℕ) : Bool :=
  match coeff k 8192 r with
  | none => false
  | some (a,b) => decide (|a| ≤ 8192 ∧ |b| < r ∧ |b-a| < 8192-r)

private theorem checked : residues.all (fun r => (List.range 22).any (test r)) = true := by
  decide +kernel

theorem descent (x : ℤ) (h : x%8192 ∈ residues) :
    ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs := by
  let r := x%8192
  obtain ⟨k, _, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked r h)
  cases he : coeff k 8192 r with
  | none => simp [test,he] at hw
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [test,he] at hw
    let t := x/8192
    have hx : 8192*t+r = x := by dsimp [t,r]; omega
    have hi := coeff_spec k he t
    rw [hx] at hi
    have hlt := contracts hw.1 hw.2.1 hw.2.2 t
    rw [hx,←hi] at hlt
    refine ⟨k, ?_⟩
    exact_mod_cast (show (((step^[k] x).natAbs : ℕ) : ℤ) < (x.natAbs : ℤ) from by
      simpa only [Int.natCast_natAbs] using hlt)

end AffineDescent

theorem OMA.solution : OMA.R_oeis_a386885_R1_H4_R1.H1 := by
  intro x _ hx
  exact AffineDescent.descent x hx
