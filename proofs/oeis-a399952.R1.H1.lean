import OMAReductions.R_oeis_a399952_R1

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A399952
-- A polynomial loss estimate for every possible word of signs. Reverse
-- induction on linear combinations handles columns without an assumption
-- about their orientation. No growth hypothesis on the word is used.

namespace VisCoordinate

inductive Pair : ℕ → ℕ → ℕ → Prop where
  | ten (k) : Pair k 1 0
  | one (k) : Pair k 0 1
  | left {k x y} : Pair k x y → Pair (k+1) (x+y) y
  | right {k x y} : Pair k x y → Pair (k+1) x (x+y)

variable {k x y : ℕ}

theorem Pair.swap (p : Pair k x y) : Pair k y x := by
  induction p with
  | ten => exact .one _
  | one => exact .ten _
  | left _ ih => simpa only [Nat.add_comm] using ih.right
  | right _ ih => simpa only [Nat.add_comm] using ih.left

theorem Pair.later (p : Pair k x y) : Pair (k+1) x y := by
  induction p with
  | ten => exact .ten _
  | one => exact .one _
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right

theorem Pair.bound (p : Pair k x y) : x ≤ (k+1)*y+1 := by
  induction p with
  | ten => simp
  | one => simp
  | @left k x y _ ih => rw [Nat.succ_mul]; omega
  | @right k x y _ ih => rw [Nat.succ_mul]; omega

theorem Pair.step {a b c : ℤ} (p : Pair k a.natAbs b.natAbs)
    (hc : c = b+a ∨ c = b-a) : Pair (k+1) b.natAbs c.natAbs := by
  have t : c.natAbs = a.natAbs + b.natAbs ∨
           c.natAbs = a.natAbs - b.natAbs + (b.natAbs - a.natAbs) := by
    rcases hc with h|h <;> omega
  rcases t with h|h
  · rw [h]; exact p.left.swap
  · rw [h]
    clear h
    generalize a.natAbs = x, b.natAbs = y at *
    cases p with
    | ten => exact .one _
    | one => exact (Pair.one _).left.swap
    | @left k x y h =>
      rw [show x+y-y+(y-(x+y))=x by omega]
      exact h.later.later.swap
    | @right k x y h =>
      rw [show x-(x+y)+(x+y-x)=y by omega]
      exact h.left.later

theorem row (g s : ℕ → ℤ) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hg : ∀ i, g (i+2) = g (i+1) + s i * g i) (n : ℕ) :
    Pair n (g n).natAbs (g (n+1)).natAbs := by
  induction n with
  | zero => rw [g0, g1]; exact .one _
  | succ n ih =>
    apply ih.step
    rcases hs n with h|h <;> rw [hg, h] <;> simp [sub_eq_add_neg]

theorem col (f g s : ℕ → ℤ)
    (f0 : f 0 = 1) (f1 : f 1 = 0) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (i+2) = f (i+1) + s i * f i)
    (hg : ∀ i, g (i+2) = g (i+1) + s i * g i) (n k : ℕ)
    (u v : ℤ) (p : Pair k u.natAbs v.natAbs) :
    Pair (n+k) (u*f n+v*f (n+1)).natAbs (u*g n+v*g (n+1)).natAbs := by
  induction n generalizing k u v with
  | zero => simpa [f0,f1,g0,g1] using p
  | succ n ih =>
    have h : Pair (k+1) (v*s n).natAbs (u+v).natAbs := by
      have h' : Pair (k+1) v.natAbs (u+v).natAbs := p.step (Or.inl (add_comm _ _))
      rcases hs n with h|h <;> simpa [h] using h'
    rw [hf,hg,show n.succ+k=n+(k+1) by omega,
        show u * f (n+1) + v * (f (n+1) + s n * f n) =
          v*s n*f n + (u+v)*f (n+1) by ring,
        show u * g (n+1) + v * (g (n+1) + s n * g n) =
          v*s n*g n + (u+v)*g (n+1) by ring]
    exact ih (k+1) (v*s n) (u+v) h

end VisCoordinate

open VisCoordinate

theorem OMA.solution : OMA.R_oeis_a399952_R1.H1 := by
  intro f g s f0 f1 g0 g1 hs hf hg n
  have h := col f g s f0 f1 g0 g1 hs hf hg n 0
  have h₁ : Pair n (f n).natAbs (g n).natAbs := by simpa using h 1 0 (.ten _)
  have h₂ : Pair n (f (n+1)).natAbs (g (n+1)).natAbs := by simpa using h 0 1 (.one _)
  have h₃ := (row g s g0 g1 hs hg n).swap
  let t := max 1 (g n).natAbs
  have ht : 1 ≤ t := le_max_left _ _
  have ha : (g n).natAbs ≤ t := le_max_right _ _
  have hb : (f n).natAbs ≤ (n+2)*t := by
    have z := Nat.mul_le_mul_left (n+1) ha
    have := h₁.bound
    rw [Nat.succ_mul]; omega
  have hc : (g (n+1)).natAbs ≤ (n+2)*t := by
    have z := Nat.mul_le_mul_left (n+1) ha
    have := h₃.bound
    rw [Nat.succ_mul]; omega
  have hd : (f (n+1)).natAbs ≤ (n+2)*((n+2)*t) := by
    have z := Nat.mul_le_mul_left (n+1) hc
    have := h₂.bound
    have h' : 1 ≤ (n+2)*t := Nat.mul_pos (by omega) ht
    rw [Nat.succ_mul]; omega
  have all : (f n).natAbs + (f (n+1)).natAbs + (g n).natAbs + (g (n+1)).natAbs ≤
      (n+3)^2 * t := by
    rw [show (n+3)^2*t=(n+2)*t+(n+2)*((n+2)*t)+t+(n+2)*t by ring]
    omega
  have he := Nat.cast_le (α := ℝ) |>.mpr all
  have aux (z : ℤ) : (z.natAbs : ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simpa [t,aux] using he
