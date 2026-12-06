import OMAStatements.S_mo_290373

 theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro n f g δ hδ h
  have hpoint : ∀ i, |f i| + |g i| ≤ |f i + g i| + 2 * min |f i| |g i| := by
    intro i
    have h1 := abs_sub (f i + g i) (g i)
    have h2 := abs_sub (f i + g i) (f i)
    have h1' : |f i| ≤ |f i + g i| + |g i| := by convert h1 using 1 <;> congr 1 <;> ring
    have h2' : |g i| ≤ |f i + g i| + |f i| := by convert h2 using 1 <;> congr 1 <;> ring
    rcases le_total |f i| |g i| with hfg | hgf
    · rw [min_eq_left hfg]; linarith
    · rw [min_eq_right hgf]; linarith
  have hs : (∑ i, (|f i| + |g i|)) ≤
      (∑ i, |f i + g i|) + 2 * (∑ i, min |f i| |g i|) := by
    calc
      _ ≤ ∑ i, (|f i + g i| + 2 * min |f i| |g i|) := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  constructor <;> nlinarith