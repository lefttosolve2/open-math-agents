import OMAStatements.S_oeis_a125644

namespace OMA.P125644

open OMA.S_oeis_a125644

private theorem low_even (n : ℕ) : leastOne (2*n) = 2*leastOne n := by
  by_cases hn : n=0
  · subst n; rw [leastOne]; simp
  · rw [leastOne,if_neg (by omega),if_neg (by omega),show 2*n/2=n by omega]

private theorem low_odd (n : ℕ) : leastOne (2*n+1) = 1 := by
  rw [leastOne,if_neg (by omega),if_pos (by omega)]

private theorem odd (n : ℕ) : b (2*n+1) = b n := by
  rw [b,if_neg (by omega),if_pos (by omega),show (2*n+1)/2=n by omega]

private theorem even (n : ℕ) (hn : 0<n) :
    b (2*n) = b n + b (n-leastOne n) := by
  rw [b,if_neg (by omega),if_neg (by omega),show 2*n/2=n by omega]

private def mark : List Bool → List Bool
  | [] => []
  | false::w => true::w
  | true::w => true::mark w

private theorem mark_length (w : List Bool) : (mark w).length = w.length := by
  induction w with
  | nil => rfl
  | cons v w ih => cases v <;> simp [mark,ih]

private theorem mark_value (w : List Bool) : inverted (mark w) = inverted w - leastOne (inverted w) := by
  induction w with
  | nil => simp [mark,inverted]
  | cons v w ih =>
    cases v with
    | false => change 2*inverted w = 2*inverted w+1 - leastOne (2*inverted w+1); rw [low_odd]; omega
    | true => change 2*inverted (mark w) = 2*inverted w - leastOne (2*inverted w); rw [ih,low_even]; omega

private theorem walk_add (w : List Bool) (f g : ℕ → ℕ) :
    walks w (fun h => f h + g h) = walks w f + walks w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons v w ih =>
    cases v with
    | false => exact ih (fun h => f (h+1)) (fun h => g (h+1))
    | true =>
      simp only [walks,Finset.sum_add_distrib]
      apply ih

private def tails : ℕ → ℕ → ℕ
  | 0,_ => 1
  | t+1,h => ∑ j ∈ Finset.range (h+1), tails t j

private theorem at_ground (t : ℕ) : tails t 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [tails] using ih

private def W (w : List Bool) (t : ℕ) := walks w (tails t)

private theorem boundary (w : List Bool) (t : ℕ) : W (true::w) t = W w (t+1) := rfl

private theorem constant (w : List Bool) (h : inverted w=0) (t : ℕ) : W w t=1 := by
  induction w generalizing t with
  | nil => exact at_ground t
  | cons v w ih =>
    cases v with
    | false => simp [inverted] at h
    | true =>
      rw [boundary]
      apply ih
      change 2*inverted w=0 at h
      omega

private theorem difference (w : List Bool) (t : ℕ) (hv : 0 < inverted w) :
    W w (t+1) = W w t + W (mark w) t := by
  induction w generalizing t with
  | nil => simp [inverted] at hv
  | cons v w ih =>
    cases v with
    | false =>
      change walks w (fun h => tails (t+1) (h+1)) =
        walks w (fun h => tails t (h+1)) + walks w (fun h => tails (t+1) h)
      rw [← walk_add]
      apply congrArg (walks w)
      funext h
      change (∑ j ∈ Finset.range (h+1+1), tails t j) = tails t (h+1) + ∑ j ∈ Finset.range (h+1), tails t j
      rw [Finset.sum_range_succ]
      omega
    | true =>
      change W w ((t+1)+1) = W w (t+1) + W (mark w) (t+1)
      apply ih
      change 0<2*inverted w at hv
      omega

private theorem identity (n : ℕ) : ∀ w : List Bool, w.length=n → W w 0 = b (inverted w) := by
  induction n with
  | zero =>
    intro w hw
    have : w=[] := List.length_eq_zero_iff.mp hw
    subst w
    change 1=b 0
    rw [b]; simp
  | succ n ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons v w =>
      have hl : w.length=n := by simpa using hw
      cases v with
      | false =>
        change W w 0=b (2*inverted w+1)
        rw [odd]
        exact ih w hl
      | true =>
        change W w 1=b (2*inverted w)
        by_cases hz : inverted w=0
        · rw [constant w hz,hz]; simp [b]
        · have hpos : 0 < inverted w := by omega
          rw [difference w 0 hpos,even _ hpos,ih w hl,ih (mark w) ((mark_length w).trans hl),mark_value]

private def bitsWithFuel : ℕ → ℕ → List Bool
  | 0,_ => []
  | fuel+1,n => if n<2 then [] else decide (n%2=1)::bitsWithFuel fuel (n/2)

private theorem digits_eval (n fuel : ℕ) (h : n≤fuel) : digits n = bitsWithFuel fuel n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n=0 := by omega
    subst n
    rw [digits]
    rfl
  | succ fuel ih =>
    rw [digits]
    simp only [bitsWithFuel]
    by_cases hn : n<2
    · simp [hn]
    · simp only [if_neg hn]
      rw [ih (n/2) (by omega)]

private theorem controls :
    [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15,a 16,a 17] =
    [1,1,1,1,1,2,1,1,1,3,2,3,1,2,1,1,1,4] := by
  simp only [a]
  repeat rw [digits_eval _ 17 (by decide)]
  decide

theorem solution : type_of% @OMA.S_oeis_a125644.main := by
  intro n
  by_cases hn : n=0
  · subst n
    change 1=b 1
    rw [odd 0,b]; simp
  · simp only [a,complementIndex,if_neg hn]
    exact identity (digits n).length (digits n) rfl

end OMA.P125644

theorem OMA.solution : type_of% @OMA.S_oeis_a125644.main := OMA.P125644.solution
