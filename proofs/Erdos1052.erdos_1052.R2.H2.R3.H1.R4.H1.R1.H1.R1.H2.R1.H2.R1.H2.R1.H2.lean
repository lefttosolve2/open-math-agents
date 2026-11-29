import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! A spacing bound for primes of common order whose shifts by three are powers of two. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  refine ⟨13, ?_⟩
  intro P d m hmd hP
  by_contra! hc
  let p (i : Fin P.card) := P.orderEmbOfFin rfl i
  have dataP (i : Fin P.card) := hP (p i) (P.orderEmbOfFin_mem rfl i)
  have form (i : Fin P.card) : ∃ k : ℕ, p i + 3 = 2 ^ k := by
    obtain ⟨_, _, _, _, q, he, _, hq⟩ := dataP i
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [hq, mul_one] at h
    refine ⟨(1+q).factorization 2 + 1, ?_⟩
    rw [pow_succ]
    change 2 ^ _ = _ at h
    omega
  have dvdP (i : Fin P.card) : d ∣ p i - 1 := by
    obtain ⟨hp, _, _, ho, q, he, hmod, _⟩ := dataP i
    let : Fact (p i).Prime := ⟨hp⟩
    rw [← ho]
    apply ZMod.orderOf_dvd_card_sub_one
    have hn : ¬ p i ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    exact_mod_cast (mt (CharP.cast_eq_zero_iff (ZMod (p i)) (p i) 2).mp hn)
  have gap (i j : Fin P.card) (hij : i < j) :
      ∃ r : ℕ, 2 ≤ r ∧ d ≤ 4*r ∧ p j + 3 = (p i + 3)*r := by
    have hlt : p i < p j := (P.orderEmbOfFin rfl).strictMono hij
    obtain ⟨a, ha⟩ := form i
    obtain ⟨b, hb⟩ := form j
    have hab : a < b := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    let r := 2 ^ (b-a)
    have he : p j + 3 = (p i + 3)*r := by
      rw [ha, hb, ← pow_add]
      congr 1
      omega
    have hr : 2 ≤ r := by
      change 2 ^ 1 ≤ 2 ^ (b-a)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpos := (dataP i).1.pos
    have hj := (dataP j).1.pos
    have hdv := Nat.dvd_sub (dvdP j) (dvd_mul_of_dvd_left (dvdP i) r)
    have hi : p i - 1 + 1 = p i := by omega
    have he' : p j - 1 = (p i - 1)*r + (4*r-4) := by
      nlinarith [congrArg (fun x : ℕ => x*r) hi, Nat.sub_add_cancel (show 4 ≤ 4*r by omega), Nat.sub_add_cancel hj]
    rw [he', Nat.add_sub_cancel_left] at hdv
    exact ⟨r, hr, (Nat.le_of_dvd (by omega) hdv).trans (by omega), he⟩
  let cond := fun r : ℕ => 2 ≤ r ∧ d ≤ 4*r
  have ex : ∃ r, cond r := ⟨d+2, by dsimp [cond]; omega⟩
  let r := Nat.find ex
  obtain ⟨hr, hd⟩ : cond r := Nat.find_spec ex
  have growth (n : ℕ) (hn : n < P.card) : r ^ n ≤ p ⟨n, hn⟩ + 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < P.card := by omega
      obtain ⟨s, hs, hds, he⟩ := gap ⟨n, hn'⟩ ⟨n+1, hn⟩ (by exact Nat.lt_succ_self n)
      rw [he, pow_succ]
      exact Nat.mul_le_mul (ih hn') (Nat.find_min' ex ⟨hs, hds⟩)
  have hpow : 4*r ≤ r^3 := by nlinarith [Nat.mul_le_mul hr hr, Nat.mul_le_mul_right r (Nat.mul_le_mul hr hr)]
  have upper := (dataP ⟨13,hc⟩).2.2.1
  have hm : m^2 ≤ r^12 := calc
    m^2 ≤ (d^2)^2 := Nat.pow_le_pow_left hmd _
    _ ≤ ((r^3)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (hd.trans hpow) _) _
    _ = r^12 := by ring
  have hg := growth 13 hc
  have hlarge : 4 ≤ r^12 := (by decide : 4 ≤ 2^12).trans (Nat.pow_le_pow_left hr _)
  rw [pow_succ r 12] at hg
  nlinarith [Nat.mul_le_mul_left (r^12) hr]
