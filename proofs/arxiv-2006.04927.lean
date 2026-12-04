import OMAStatements.S_arxiv_2006_04927

open OMA.S_arxiv_2006_04927

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927.main := by
  classical
  intro a ha ha'
  have hgap : 0 < 1-a := sub_pos.mpr ha'
  refine ⟨((1-a)/4)^2, 4, by positivity, by norm_num, ?_⟩
  intro g hg
  let q := ⌈(1-a)*(g : ℝ)/4⌉₊
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hq : q ≤ g := by
    apply Nat.ceil_le.mpr
    nlinarith [mul_nonneg ha (show 0 ≤ (g:ℝ) by positivity)]
  have hreal : (1-a)*(g:ℝ)/4 ≤ q := Nat.le_ceil _
  have hb : q*q ≤ latticeCount a g := by
    let s := Finset.range q ×ˢ Finset.range q
    let t := (Finset.range (g+1) ×ˢ Finset.range (g+1)).filter
      (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a*g)
    have hs : s.card ≤ t.card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (g - p.1, p.2))
      · rintro ⟨i,j⟩ h
        obtain ⟨hi,hj⟩ : i < q ∧ j < q := by simpa [s] using h
        have hi' : (i:ℝ) < (1-a)*(g:ℝ)/4 := Nat.lt_ceil.mp hi
        have hj' : (j:ℝ) < (1-a)*(g:ℝ)/4 := Nat.lt_ceil.mp hj
        have hil : i ≤ g := by omega
        simp only [t, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub hil]
        nlinarith [show (0:ℝ) ≤ i by positivity]
      · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' he
        obtain ⟨hi,hj⟩ : i < q ∧ j < q := by simpa [s] using h
        obtain ⟨hi',hj'⟩ : i' < q ∧ j' < q := by simpa [s] using h'
        change (g-i,j) = (g-i',j') at he
        simp only [Prod.mk.injEq] at he ⊢
        omega
    simpa [s, t, latticeCount] using hs
  have ht : latticeCount a g ≤ (g+1)*(g+1) := by
    unfold latticeCount
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  constructor
  · have hh : ((1-a)*(g:ℝ)/4)^2 ≤ (q:ℝ)^2 := by gcongr
    have hh' : (q:ℝ)*(q:ℝ) ≤ (latticeCount a g:ℝ) := by exact_mod_cast hb
    nlinarith only [hh, hh']
  · have ht' : (latticeCount a g:ℝ) ≤ (g+1:ℝ)*(g+1) := by exact_mod_cast ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') (show 0 ≤ (g:ℝ) by positivity)]
