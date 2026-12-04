import OMAStatements.S_mo_42981

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ htor r hrefl hanti htrans hleft a b hab
  let g : G := a⁻¹ * b
  have hg : r 1 g := by
    simpa [g] using hleft a⁻¹ a b hab
  have hpow : ∀ k : ℕ, r 1 (g ^ k) := by
    intro k
    induction k with
    | zero => simpa using hrefl 1
    | succ k ih =>
      have hstep : r (g ^ k) (g ^ k * g) := by
        simpa using hleft (g ^ k) 1 g hg
      exact htrans 1 (g ^ k) (g ^ (k + 1)) ih (by simpa [pow_succ] using hstep)
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have hm : r 1 (g ^ m) := hpow m
    have hmul : r g (g * g ^ m) := by
      simpa using hleft g 1 (g ^ m) hm
    rw [← pow_succ', hgn] at hmul
    have hg1 : 1 = g := hanti 1 g hg hmul
    have hba : a = b := by
      calc a = a * 1 := (mul_one a).symm
        _ = a * (a⁻¹ * b) := by rw [hg1]
        _ = b := by simp
    exact hba
