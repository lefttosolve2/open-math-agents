import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2

private lemma linear_pow {R : Type*} [CommRing R] (u : R) (hu : u*u = 0) (n : ℕ) :
    (1+u)^n = 1 + n*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R) * hu

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro p q e hp ht hf he
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hlarge : 1 < p^2 := by nlinarith
  have hf' : (q : ZMod (p^2))^(p-1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (q^(p-1)) 1 (p^2)).2
      (by simpa [Nat.mod_eq_of_lt hlarge] using hf)
    simpa using this
  have hit (j : ℕ) (h : p ∣ 1+q^j) : (q : ZMod p)^j = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at this
    linear_combination this
  let x := (q : ZMod p)
  have horder : orderOf (x^e) = 2 := by
    rw [show x^e = -1 from hit e he, orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg ht]
  have hperiod : x^(p-1) = 1 := by
    have h := congrArg (ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self _ (by decide)) (ZMod p)) hf'
    simpa [x] using h
  have hdvd := orderOf_dvd_of_pow_eq_one hperiod
  have hn : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have en : e ≠ 0 := by
    rintro rfl
    simp at horder
  let d := (orderOf x).gcd e
  have hlen : 2*d = orderOf x := by
    rw [orderOf_pow' _ en] at horder
    rw [← horder]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have dp : 0 < d := by omega
  have square : (x^d)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, hlen, pow_orderOf_eq_one]
  have neg : x^d = -1 := by
    rcases sq_eq_one_iff.mp square with h | h
    · have := Nat.le_of_dvd dp (orderOf_dvd_of_pow_eq_one h)
      omega
    · exact h
  have hdiv : p ∣ 1+q^d := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa [x] using (show 1+x^d = 0 by rw [neg]; simp)
  obtain ⟨k, hk⟩ := hdiv
  let y := (q : ZMod (p^2))^d
  let u := -(1+y)
  have hu : u = -(p : ZMod (p^2))*k := by
    have h := congrArg (fun n : ℕ => (n : ZMod (p^2))) hk
    push_cast at h
    dsimp [u,y]
    linear_combination -h
  have pp : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have pu : (p : ZMod (p^2))*u = 0 := by rw [hu]; linear_combination -(k : ZMod (p^2))*pp
  have uu : u*u = 0 := by rw [hu]; linear_combination (k : ZMod (p^2))^2*pp
  have yp : y^(p-1) = 1 := by
    dsimp [y]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hf', one_pow]
  have evenp : Even (p-1) := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two ht
    exact ⟨a, by omega⟩
  have hyp : (1+u)^(p-1) = 1 := by
    rw [show 1+u = -y by dsimp [u]; ring, evenp.neg_pow, yp]
  rw [linear_pow u uu, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hyp
  have uz : u = 0 := by linear_combination pu - hyp
  refine ⟨d, dp, Nat.gcd_dvd_right _ _, hlen ▸ hdvd, ?_, ?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    exact neg_eq_zero.mp uz
  · intro j hj hlt h
    have hpow : x^(2*j) = 1 := by
      rw [Nat.mul_comm, pow_mul, show x^j = -1 from hit j h]
      norm_num
    have := Nat.le_of_dvd (by omega : 0 < 2*j) (orderOf_dvd_of_pow_eq_one hpow)
    omega
