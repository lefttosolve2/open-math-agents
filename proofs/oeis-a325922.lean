import OMAStatements.S_oeis_a325922

namespace OMA.P325922

open OMA.S_oeis_a325922

private theorem excursion_controls :
    [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7] = [1,1,1,1,2,4,11,31] ∧
    [oddHumps 0,oddHumps 1,oddHumps 2,oddHumps 3,oddHumps 4,oddHumps 5,
      oddHumps 6,oddHumps 7] = [0,0,0,1,3,7,15,34] := by
  decide

private theorem meander_controls :
    [meander 0 0,meander 1 0,meander 2 0,meander 3 0,meander 4 0,
      meander 5 0,meander 6 0,meander 7 0] = [1,2,4,9,20,47,110,264] := by
  decide

-- A307576 counts excursions with an even number of peaks. Its counter
-- does not inspect humps at any point.
private def evenPeaks : ℕ → ℕ → Bool → ℕ → ℕ
  | 0,h,_,p => if h=0 ∧ p%2=0 then 1 else 0
  | n+1,h,u,p => evenPeaks n (h+1) true p + evenPeaks n h false p +
      match h with
      | 0 => 0
      | j+1 => evenPeaks n j false (if u then p+1 else p)

private theorem partition (n h : ℕ) (u last : Bool) (p q : ℕ) :
    exc 0 n h u last p q + exc 1 n h u last p q = evenPeaks n h u p := by
  induction n generalizing h u last p q with
  | zero =>
    have hq : q%2=0 ∨ q%2=1 := by omega
    rcases hq with g | g <;> by_cases h₀ : h=0 <;> by_cases hp : p%2=0 <;> simp [exc,evenPeaks,g,h₀,hp]
  | succ n ih =>
    cases h with
    | zero =>
      change (_ + _ + 0) + (_ + _ + 0) = _ + _ + 0
      have e₁ := ih (0+1) true true p q
      have e₂ := ih 0 false last p q
      omega
    | succ h =>
      simp only [exc,evenPeaks]
      have e₁ := ih (h+1+1) true true p q
      have e₂ := ih (h+1) false last p q
      have e₃ := ih h false false (if u then p+1 else p) (if last then q+1 else q)
      omega

private theorem corrected (n : ℕ) : a n + oddHumps n = evenPeaks n 0 false 0 :=
  partition n 0 false false 0 0

-- At length one, the level step is the only excursion. Both the level
-- step and the upstep are meanders with level steps only at even height.
theorem counterexample : a 1 = 1 ∧ oddHumps 1 = 0 ∧ meander 1 0 = 2 := by decide

theorem disproof : ¬ (type_of% @OMA.S_oeis_a325922.main) := by
  intro h
  have e := h 1
  obtain ⟨h₀,h₁,h₂⟩ := counterexample
  omega

end OMA.P325922

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325922.main) := OMA.P325922.disproof
