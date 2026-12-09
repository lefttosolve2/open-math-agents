import OMAStatements.S_oeis_a368609

open Finset OMA.S_oeis_a368609

theorem OMA.solution : type_of% @OMA.S_oeis_a368609.main := by
  intro r
  obtain ⟨p,hpge,hp⟩ := Nat.exists_infinite_primes (2*r+3)
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  let d := a-r
  have hd : 0 < d := by dsimp [d]; omega
  have hpEq : p = 2*d+2*r+1 := by dsimp [d]; omega
  have hpd : 2*d < p := by omega
  let n := d*p
  have hn : n = d*p := rfl
  have hn' : 0 < n := Nat.mul_pos hd hp.pos
  have splitDiv (e : ℕ) (he : e ∣ n) : e ≤ d ∨ p ≤ e := by
    rw [hn] at he
    by_cases hpe : p ∣ e
    · exact Or.inr (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos he (by positivity)) hpe)
    · have hcop : p.Coprime e := hp.coprime_iff_not_dvd.mpr hpe
      exact Or.inl (Nat.le_of_dvd hd
        (hcop.symm.dvd_of_dvd_mul_right (by simpa [mul_comm] using he)))
  have nomid : NoMiddle n := by
    refine ⟨hn', ?_⟩
    intro e eDiv ⟨hl, hh⟩
    rcases splitDiv e eDiv with h | h
    · have ha := Nat.mul_le_mul h h
      have hb := Nat.mul_lt_mul_of_pos_left hpd hd
      rw [hn] at hl
      nlinarith
    · have ha := Nat.mul_le_mul h h
      have hb := Nat.mul_lt_mul_of_pos_right hpd hp.pos
      rw [hn] at hh
      nlinarith
  have row2d : InRow n (2*d) := by
    refine ⟨by omega, ?_⟩
    have h := Nat.mul_le_mul_left (2*d) (show 2*d+1 ≤ p by omega)
    rw [hn]
    nlinarith
  have rowDense (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2*d) : InRow n k :=
    ⟨hk,(Nat.mul_le_mul hk' (by omega : k+1 ≤ 2*d+1)).trans row2d.2⟩
  have rowSmall (k : ℕ) (hk : InRow n k) : k < p := by
    rcases hk with ⟨hk0,hk1⟩
    by_contra! h
    have hm := Nat.mul_le_mul h (show p+1 ≤ k+1 by omega)
    have hm' := Nat.mul_lt_mul_of_pos_left (show 2*d < p+1 by omega) hp.pos
    rw [hn] at hk1
    nlinarith
  have widthZero (k : ℕ) (hk : InRow n k) (hk' : 2*d ≤ k) : width n k = 0 := by
    unfold width
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he ⟨hke,ed⟩
    rcases splitDiv e ed with h | h
    · omega
    · have ht := rowSmall k hk
      have hed := (mem_Icc.mp he).2
      omega
  let s := 2*d-1
  have sRow : InRow n s := rowDense s (by dsimp [s]; omega) (by dsimp [s]; omega)
  have widthS : width n s = 1 := by
    unfold width
    have ht := rowSmall s sRow
    have hdvd : d ∣ n := ⟨p, hn⟩
    have hs : s = 2*d-1 := rfl
    have hfilter : ((Icc 1 s).filter fun e => s < 2*e ∧ e ∣ n) = {d} := by
      ext e
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨he1,hes⟩,hse,hed⟩
        rcases splitDiv e hed with h | h <;> omega
      · rintro rfl
        exact ⟨⟨by omega,by omega⟩,by omega,hdvd⟩
    rw [hfilter, card_singleton]
  have hsGreat : IsGreatest {k | InRow n k ∧ width n k = 1} s := by
    refine ⟨⟨sRow,widthS⟩, ?_⟩
    rintro k ⟨hk,hkw⟩
    change k ≤ s
    by_contra! h
    have hh := widthZero k hk (by dsimp [s] at h; omega)
    omega
  let candidates := (Ico 1 p).filter fun k => k*(k+1) ≤ 2*n
  have hin (k : ℕ) : k ∈ candidates ↔ InRow n k := by
    simp only [candidates, mem_filter, mem_Ico, InRow]
    constructor
    · rintro ⟨⟨h1,hp'⟩,h2⟩
      exact ⟨by omega,h2⟩
    · intro h
      exact ⟨⟨by have := h.1; omega,rowSmall k h⟩,h.2⟩
  have hne : candidates.Nonempty := ⟨2*d, (hin _).mpr row2d⟩
  let t := candidates.max' hne
  have ht : IsGreatest {k | InRow n k} t := by
    refine ⟨(hin _).mp (max'_mem _ _), ?_⟩
    intro k h
    exact le_max' _ _ ((hin _).mpr h)
  have hz := widthZero t ht.1 (ht.2 row2d)
  refine ⟨n,nomid,t,s,ht,hz,hsGreat,?_⟩
  have hsreal : (s : ℝ)+1 = 2*(d : ℝ) := by
    have hs' : s+1 = 2*d := by dsimp [s]; omega
    exact_mod_cast hs'
  have hnReal : (n : ℝ)+1 = (d : ℝ)*(2*(d : ℝ)+2*(r : ℝ)+1)+1 := by
    exact_mod_cast (by rw [hn,hpEq] : n + 1 = d*(2*d+2*r+1)+1)
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hceil : ⌈((n : ℝ)+1)/((s : ℝ)+1) - ((s : ℝ)+1)/2⌉ = (r : ℤ)+1 := by
    rw [Int.ceil_eq_iff, hsreal, hnReal]
    push_cast
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith
  rw [hceil]
  ring
