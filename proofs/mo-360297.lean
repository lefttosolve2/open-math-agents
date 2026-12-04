import OMAStatements.S_mo_360297

open OMA.S_mo_360297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  rintro ⟨c, hc, improve⟩
  let f : Fin (2 ^ 2) → Bool := fun _ => false
  have hnum : walshNumerator f = 4 := by decide
  have hf : walshNorm f = 1 := by
    norm_num [walshNorm, hnum]
  have hs : Real.sqrt (↑(2 ^ (2 : ℕ) : ℕ) : ℝ) = 2 := by
    norm_num
  have hd : walshNorm f = (1 / 2 : ℝ) * Real.sqrt (↑(2 ^ (2 : ℕ) : ℕ) : ℝ) := by
    rw [hf, hs]
    norm_num
  obtain ⟨g, hdist, hgain⟩ := improve 2 f (1 / 2) (1 / 8) hd (by norm_num) (by norm_num)
  -- The budget is half a coordinate, so the distance is zero.
  have hzero : hamming f g = 0 := by
    by_contra h
    have hnat : 1 ≤ hamming f g := by omega
    have hreal : (1 : ℝ) ≤ ↑(hamming f g) := by exact_mod_cast hnat
    norm_num at hdist
    linarith
  have hg : f = g := by
    have hempty := Finset.card_eq_zero.mp hzero
    funext x
    by_contra hx
    have hmem : x ∈ Finset.univ.filter (fun x => f x ≠ g x) := by simp [hx]
    rw [hempty] at hmem
    exact Finset.notMem_empty x hmem
  rw [← hg, hs] at hgain
  linarith
