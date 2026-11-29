import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

/-! An exponent reaching minus one modulo an odd prime square. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2.H1 := by
  intro q r e hq hodd hdiv hperiod
  have hlarge : 2 < q := by have := hq.two_le; omega
  let x : ZMod (q ^ 2) := r
  have hp : x ^ (q - 1) = 1 := by
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hperiod
  have hxq : x ^ q = x := by
    calc
      x ^ q = x ^ ((q - 1) + 1) := by congr 1; omega
      _ = x := by simp [pow_succ, hp]
  obtain ⟨t, ht⟩ := hdiv
  let u : ZMod (q ^ 2) := (q : ZMod (q ^ 2)) * t
  have hu : u = 1 + x ^ e := by
    dsimp [u, x]
    simpa using congrArg (fun a : ℕ => (a : ZMod (q ^ 2))) ht.symm
  have hqq : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (q^2) (q^2)).2 dvd_rfl
  have hs : u ^ 2 = 0 := by simp [u, mul_pow, hqq]
  have hlin (n : ℕ) : (1 - u) ^ n = 1 - (n : ZMod (q^2)) * u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1 - u) n, ih, Nat.cast_succ]
      linear_combination (n : ZMod (q^2)) * hs
  have hqu : (q : ZMod (q^2)) * u = 0 := by
    simpa [u, ← mul_assoc, ← sq] using congrArg (fun z : ZMod (q^2) => z * t) hqq
  have hminus : x ^ e = -1 := by
    have h := hlin q
    rw [hqu, sub_zero, hu, show 1 - (1 + x ^ e) = -(x ^ e) by ring,
      (hq.odd_of_ne_two hodd).neg_pow, ← pow_mul, Nat.mul_comm e q, pow_mul, hxq] at h
    linear_combination -h
  let m := orderOf x
  have hm : m ∣ q - 1 := orderOf_dvd_of_pow_eq_one hp
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
  have hdouble : m ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hminus]
    norm_num
  let d := e % m
  have hdlt : d < m := Nat.mod_lt _ hmpos
  have hdneg : x ^ d = -1 := (pow_mod_orderOf x e).trans hminus
  have hdpos : d ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hdneg
    have hz' : (2 : ZMod (q^2)) = 0 := by linear_combination hdneg
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 _).1 (by simpa using hz'))
    nlinarith
  have he := Nat.mod_add_div e m
  change d + m * (e / m) = e at he
  have hmd : m ∣ 2 * d := by
    apply (Nat.dvd_add_iff_left (show m ∣ m * (2 * (e / m)) from dvd_mul_right ..)).mpr
    convert hdouble using 1 <;> nlinarith [he]
  obtain ⟨j, hj⟩ := hmd
  have hjone : j = 1 := by
    by_contra hn
    rcases Nat.eq_zero_or_pos j with hz | hz
    · simp [hz] at hj
      omega
    · have : 2 ≤ j := by omega
      nlinarith [Nat.mul_le_mul_left m this]
  have hmd' : 2 * d = m := by simpa [hjone] using hj
  refine ⟨d, e / m, ?_, hmd' ▸ hm, ?_⟩
  · nlinarith [he, congrArg (fun z => z * (e / m)) hmd']
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    change 1 + x ^ d = 0
    simp [hdneg]
