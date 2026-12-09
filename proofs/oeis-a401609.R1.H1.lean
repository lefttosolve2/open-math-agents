import OMAReductions.R_oeis_a401609_R1

-- Credit: @longvvy

open OMA.S_oeis_a401609

private def firstPrimes : Array ℕ :=
  #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private theorem nth_first (i : Fin 32) :
    Nat.nth Nat.Prime i.val = firstPrimes[i.val]! := by
  have table : ∀ j : Fin 32, Nat.count Nat.Prime firstPrimes[j.val]! = j.val ∧
      Nat.Prime firstPrimes[j.val]! := by decide +kernel
  calc
    _ = Nat.nth Nat.Prime (Nat.count Nat.Prime firstPrimes[i.val]!) :=
      congrArg (Nat.nth Nat.Prime) (table i).1.symm
    _ = _ := Nat.nth_count (table i).2

private theorem primorial32 : P 32 = 525896479052627740771371797072411912900610967452630 := by
  unfold P
  calc
    _ = ∏ i ∈ Finset.range 32, firstPrimes[i]! := by
      apply Finset.prod_congr rfl
      intro i hi
      exact nth_first ⟨i, Finset.mem_range.mp hi⟩
    _ = _ := by decide +kernel

/-- Fermat compositeness test using repeated squaring at the fixed certificate size. -/
private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, e => a ^ e % m
  | f + 1, a, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPower m f (a * a % m) (e / 2)
    else a * modPower m f (a * a % m) (e / 2) % m

private theorem modPower_eq (m f a e : ℕ) : modPower m f a e = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    rw [modPower]
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem composite32 (d : ℕ) (hd : d < 131) (hdvd : d ∣ 525896479052627740771371797072411912900610967452630) :
    ¬ (525896479052627740771371797072411912900610967452630 / d - d).Prime := by
  have checked : ∀ i : Fin 131, i.val ∣ 525896479052627740771371797072411912900610967452630 →
      let m := 525896479052627740771371797072411912900610967452630 / i.val - i.val
      2 < m ∧ modPower m 170 2 (m - 1) ≠ 1 := by decide +kernel
  intro hp
  let m := 525896479052627740771371797072411912900610967452630 / d - d
  letI : Fact (Nat.Prime m) := ⟨hp⟩
  obtain ⟨ham, hres⟩ : 2 < m ∧ modPower m 170 2 (m - 1) ≠ 1 :=
    checked ⟨d, hd⟩ hdvd
  have hne : ((2 : ℕ) : ZMod m) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt ham] at hv
    omega
  have hpow := ZMod.pow_card_sub_one_eq_one hne
  have hv := congrArg ZMod.val hpow
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' hp.ne_one] at hv
  exact hres ((modPower_eq m 170 2 (m - 1)).trans hv)

theorem OMA.solution : OMA.R_oeis_a401609_R1.H1 := by
  intro n _ hpos
  have hset : 0 < {r : ℕ | r.Prime ∧ ∃ d : ℕ, d ∣ P n ∧ d < prime n ∧
      (r : ℤ) = ((P n / d : ℕ) : ℤ) - (d : ℤ)}.ncard := hpos
  obtain ⟨r, hr, d, hdvd, hd, heq⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt hset)
  constructor
  · intro h
    subst n
    have hp : prime 1 = 2 := nth_first ⟨0, by decide⟩
    have hP : P 1 = 2 := by
      simp [P, Finset.prod_range_succ, (hp : Nat.nth Nat.Prime 0 = 2)]
    rw [hp] at hd
    rw [hP] at hdvd heq
    have hd1 : d = 1 := by
      have hd0 : d ≠ 0 := by rintro rfl; simp at hdvd
      omega
    subst d
    norm_num at heq
    have := hr.two_le
    omega
  · intro h
    subst n
    have hp : prime 32 = 131 := nth_first ⟨31, by decide⟩
    rw [hp] at hd
    rw [primorial32] at hdvd heq
    have hsub : 525896479052627740771371797072411912900610967452630 / d - d = r := by omega
    exact composite32 d hd hdvd (hsub ▸ hr)
