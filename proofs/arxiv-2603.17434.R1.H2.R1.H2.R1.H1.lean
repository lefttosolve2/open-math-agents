import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R1

/-!
Odd-parameter square obstructions for the collision reduction of Cherukupally's
conjecture. Write D_j(x) = S_j(x) − S_{j−1}(x). A dyadic trace v gives
D_{j+2b} = −D_j modulo v. Reducing the index to one of −2, −1, 0, 1
therefore gives −1 or −(x−1), both with Jacobi symbol −1.
The trace identity C_{2m+1}(x) = x D_m(x²−2) gives the other obstruction.
-/

-- Step arxiv-2603.17434.R1.H2.R1.H2.R1.H1
-- Credit: @vincentkoc

namespace OMA

open Polynomial.Chebyshev

private def Stride (u : ℤ → ℤ) (b v : ℤ) : Prop :=
  ∀ j, u (j + 2 * b) + u j = v * u (j + b)

private theorem double_stride {u : ℤ → ℤ} {b v : ℤ} (h : Stride u b v) :
    Stride u (2 * b) (v ^ 2 - 2) := by
  intro j
  have h₁ := h j
  have h₂ := h (j + b)
  have h₃ := h (j + 2 * b)
  ring_nf at h₁ h₂ h₃ ⊢
  linear_combination h₃ + v * h₂ + h₁

private theorem next_trace {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) :
    3 ≤ n ^ 2 - 2 ∧ (n ^ 2 - 2) % 8 = 7 ∧ n - 1 ∣ (n ^ 2 - 2) + 1 := by
  have hl : 5 ≤ n ^ 2 := by nlinarith
  have hs : n ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases h with h | h | h | h <;> rw [h]
  refine ⟨by omega, by omega, n + 1, ?_⟩
  have h₁ : n - 1 + 1 = n := by omega
  nlinarith only [h₁, congrArg (· * n) h₁, Nat.sub_add_cancel (by omega : 2 ≤ n ^ 2)]

/-- At stride twice a power of two, the trace is 7 modulo 8 and −1 modulo x−1. -/
private theorem dyadic_stride {x : ℕ} (hx : 3 ≤ x) (ho : x % 2 = 1)
    {u : ℤ → ℤ} (h : Stride u 1 x) (a : ℕ) :
    ∃ v : ℕ, v % 8 = 7 ∧ x - 1 ∣ v + 1 ∧
      Stride u (2 * (2 : ℤ) ^ a) v := by
  induction a with
  | zero =>
    obtain ⟨_, hv, hd⟩ := next_trace hx ho
    refine ⟨x ^ 2 - 2, hv, hd, ?_⟩
    have hx₂ : 2 ≤ x ^ 2 := by nlinarith
    simpa [Nat.cast_sub hx₂] using double_stride h
  | succ a ih =>
    obtain ⟨v, hv, hd, hh⟩ := ih
    have hv3 : 3 ≤ v := by omega
    obtain ⟨_, hw, _⟩ := next_trace hv3 (by omega)
    have hv₂ : 2 ≤ v ^ 2 := by nlinarith
    refine ⟨v ^ 2 - 2, hw, ?_, ?_⟩
    · apply hd.trans
      refine ⟨v - 1, ?_⟩
      have h₁ : v - 1 + 1 = v := by omega
      nlinarith only [h₁, congrArg (· * v) h₁, Nat.sub_add_cancel hv₂]
    · convert double_stride hh using 1 <;> push_cast [Nat.cast_sub hv₂] <;> ring

/-- Every positive divisor of v+1 has Jacobi symbol +1 when v is 7 modulo 8. -/
private theorem jacobi_positive {v a : ℕ} (hv : v % 8 = 7) (ha : a ≠ 0)
    (hd : a ∣ v + 1) : jacobiSym a v = 1 := by
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hto := Nat.odd_iff.mp ht
  have hvo : Odd v := Nat.odd_iff.mpr (by omega)
  have htd : t ∣ v + 1 := (he ▸ dvd_mul_left t (2 ^ k)).trans hd
  have hmod : (v : ℤ) ≡ -1 [ZMOD (t : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := htd
    refine ⟨-(c : ℤ), ?_⟩
    linarith [show (v : ℤ) + 1 = (t : ℤ) * c by exact_mod_cast hc]
  have swap : jacobiSym v t = ZMod.χ₄ t :=
    (jacobiSym.mod_left' hmod).trans (jacobiSym.at_neg_one ht)
  have oddPart : jacobiSym t v = 1 := by
    rcases Nat.odd_mod_four_iff.mp hto with h | h
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hvo, swap, ZMod.χ₄_nat_one_mod_four h]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h (by omega), swap,
          ZMod.χ₄_nat_three_mod_four h]
      norm_num
  have two : jacobiSym 2 v = 1 := by
    rw [jacobiSym.at_two hvo, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hv, show v % 2 = 1 by omega]
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
      jacobiSym.pow_left, two, oddPart, one_pow, mul_one]

private noncomputable def delta (x j : ℤ) : ℤ :=
  (S ℤ j).eval x - (S ℤ (j - 1)).eval x

private theorem delta_stride (x : ℤ) : Stride (delta x) 1 x := by
  intro j
  have step (i : ℤ) : (S ℤ (i+2)).eval x =
      x * (S ℤ (i+1)).eval x - (S ℤ i).eval x := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      using congrArg (Polynomial.eval x) (S_add_two ℤ i)
  have h := step (j-1)
  simp only [delta]
  ring_nf at h ⊢
  have h' := step j
  ring_nf at h'
  linear_combination h' - h

private theorem odd_shift {R : Type*} [AddCommGroup R] {f : ℤ → R} {L : ℤ}
    (h : ∀ i, f (i + L) = -f i) (j : ℤ) (t : ℕ) :
    f (j + L * (2 * (t : ℤ) + 1)) = -f j := by
  induction t with
  | zero => simpa using h j
  | succ t ih =>
    rw [show j + L * (2 * ((t+1 : ℕ) : ℤ) + 1) =
      j + L * (2 * (t : ℤ) + 1) + L + L by push_cast; ring, h, h, neg_neg, ih]

private theorem small_delta (x r : ℤ) (hl : -2 ≤ r) (hu : r ≤ 1) :
    delta x r = 1 ∨ delta x r = x - 1 := by
  have h₃ : S ℤ (-3) = -Polynomial.X := by
    simpa using S_neg_sub_two ℤ 1
  interval_cases r <;> norm_num [delta, h₃]
  omega

private theorem delta_nonsquare {x m : ℕ} (hx : 3 ≤ x) (ho : x % 2 = 1)
    (hm : 2 ≤ m) (z : ℤ) : delta x m ≠ z ^ 2 := by
  -- Choose r in [−2, 1] so that m−r is a positive multiple of four.
  let r : ℤ := ((m+2) % 4 : ℕ) - (2 : ℤ)
  let d := (m+2) / 4
  have hde : (m : ℤ) = r + 4 * (d : ℤ) := by dsimp [r, d]; omega
  have hd : d ≠ 0 := by dsimp [d]; omega
  obtain ⟨a, w, ⟨t, hwt⟩, hda⟩ := Nat.exists_eq_two_pow_mul_odd hd
  obtain ⟨v, hv, hxv, hs⟩ := dyadic_stride hx ho (delta_stride x) a
  let L : ℤ := 2 * (2 * (2 : ℤ)^a)
  have shift (i : ℤ) : (delta x (i + L) : ZMod v) = -(delta x i : ZMod v) := by
    have h := congrArg (fun y : ℤ => (y : ZMod v)) (hs i)
    push_cast at h
    simpa [L, eq_neg_iff_add_eq_zero] using h
  have hi : (m : ℤ) = r + L * (2 * (t : ℤ) + 1) := by
    rw [hde, hda, hwt]
    dsimp [L]
    ring
  have sign := odd_shift (f := fun i => (delta x i : ZMod v)) shift r t
  rw [← hi] at sign
  obtain ⟨A, hA, hpos, hdiv⟩ :
      ∃ A : ℕ, delta x r = A ∧ A ≠ 0 ∧ A ∣ v+1 := by
    rcases small_delta x r (by dsimp [r]; omega) (by dsimp [r]; omega) with h | h
    · exact ⟨1, by simpa using h, by decide, one_dvd _⟩
    · exact ⟨x-1, by simpa [Nat.cast_sub (by omega : 1 ≤ x)] using h, by omega, hxv⟩
  intro he
  rw [he, hA] at sign
  have jneg : jacobiSym (-(A : ℤ)) v = -1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_three_mod_four (by omega), jacobi_positive hv hpos hdiv, mul_one]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one jneg
  exact ⟨(z : ZMod v), by simpa [pow_two] using sign.symm⟩

private theorem odd_trace (x : ℤ) (m : ℕ) :
    (C ℤ (2 * (m : ℤ) + 1)).eval x = x * delta (x ^ 2 - 2) m := by
  let c : ℤ → ℤ := fun j => (C ℤ j).eval x
  have single : Stride c 1 x := by
    intro j
    have h := congrArg (Polynomial.eval x) (C_add_two ℤ j)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h
    dsimp [c]
    linear_combination h
  have double := double_stride single
  have hd := delta_stride (x^2-2)
  suffices (c (2*(m:ℤ)+1) = x * delta (x^2-2) m ∧
      c (2*(m:ℤ)-1) = x * delta (x^2-2) ((m:ℤ)-1)) from this.1
  induction m with
  | zero => norm_num [delta, c]
  | succ m ih =>
    obtain ⟨ha, hb⟩ := ih
    have ht := double (2*(m:ℤ)-1)
    have hs := hd ((m:ℤ)-1)
    push_cast
    ring_nf at ha hb ht hs ⊢
    constructor
    · linear_combination ht - x * hs + (x^2-2) * ha - hb
    · exact ha

private theorem odd_trace_nonsquare {x m : ℕ} (hx : 3 ≤ x) (ho : x % 2 = 1)
    (hm : 2 ≤ m) (z : ℤ) :
    (C ℤ (2 * (m : ℤ) + 1)).eval (x : ℤ) ≠ x * z ^ 2 := by
  let y := x ^ 2 - 2
  obtain ⟨hy, hy8, _⟩ := next_trace hx ho
  have hcast : (y : ℤ) = (x : ℤ)^2 - 2 := by
    dsimp [y]
    rw [Nat.cast_sub (by nlinarith : 2 ≤ x ^ 2)]
    push_cast
    rfl
  rw [odd_trace, ← hcast]
  intro he
  exact delta_nonsquare hy (by omega) hm z (mul_left_cancel₀ (by positivity : (x:ℤ) ≠ 0) he)

end OMA

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro x m hx ho hm z
    exact OMA.delta_nonsquare hx ho (by omega : 2 ≤ m) z
  · intro x m hx ho hm z
    exact OMA.odd_trace_nonsquare hx ho hm z
