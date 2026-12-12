import OMAReductions.R_oeis_a254631_R1_H1_R1

-- Credit: @billylubanski

/-- A nontrivial cube root of unity gives a square root of −3. -/
private theorem root_neg_three {p : ℕ} [Fact p.Prime] (h : p % 3 = 1) :
    ∃ t : ZMod p, t^2 = -3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  let x : ZMod p := u.val
  have hne : x ≠ 1 := by
    intro he
    have hu1 : u = 1 := Units.ext he
    have := orderOf_eq_one_iff.mpr hu1
    omega
  have he : x^3 = 1 := by
    have hs : u^3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    change (u.val)^3 = 1
    exact congrArg (fun a : (ZMod p)ˣ => a.val) hs
  have hc : x^2+x+1=0 := by
    apply (mul_eq_zero.mp (show (x-1)*(x^2+x+1) = 0 by linear_combination he)).resolve_left
    exact sub_ne_zero.mpr hne
  exact ⟨2*x+1, by linear_combination 4*hc⟩

/-- Pigeonhole in a square of side floor(√p)+1. The resulting nonzero
norm is less than 4p, so only multiples p, 2p and 3p need to be considered. -/
private theorem prime_norm (p : ℕ) (hp : p.Prime) (hr : p % 3 = 1) :
    ∃ r s : ℕ, p = r^2 + 3*s^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := root_neg_three hr
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p :=
    fun i => i.1.val + t * i.2.val
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p)
  let u : ℤ := (a.1.val : ℤ) - b.1.val
  let v : ℤ := (a.2.val : ℤ) - b.2.val
  let x := u.natAbs
  let y := v.natAbs
  have hu : (u : ZMod p) = -t * (v : ZMod p) := by
    unfold u v
    push_cast
    unfold f at he
    linear_combination he
  have hd : p ∣ x^2+3*y^2 := by
    have heq : (u : ZMod p)^2+3*(v : ZMod p)^2 = 0 := by
      rw [hu, mul_pow, neg_sq, ht]
      ring
    have hh : (p : ℤ) ∣ u^2+3*v^2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact heq)
    have hcast : (p : ℤ) ∣ (x : ℤ)^2+3*(y : ℤ)^2 := by
      unfold x y
      rw [Int.natAbs_sq, Int.natAbs_sq]
      exact hh
    exact_mod_cast hcast
  have hpos : 0 < x^2+3*y^2 := by
    by_contra! hh
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    unfold x u at hx
    unfold y v at hy
    apply hab
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hx : x ≤ p.sqrt := by unfold x u; omega
  have hy : y ≤ p.sqrt := by unfold y v; omega
  have hsq : p.sqrt^2 < p := by
    have hs := Nat.sqrt_le p
    rw [← sq] at hs
    refine lt_of_le_of_ne hs ?_
    intro heq
    have hdv : p.sqrt ∣ p := (dvd_pow_self p.sqrt (by decide : (2:ℕ) ≠ 0)).trans (dvd_of_eq heq)
    have hp2 := hp.two_le
    have hn : p.sqrt ≠ 1 := by intro h1; rw [h1] at heq; norm_num at heq; omega
    have := (hp.dvd_iff_eq hn).mp hdv
    nlinarith
  have hlt : x^2+3*y^2 < 4*p := by
    nlinarith [Nat.pow_le_pow_left hx 2, Nat.pow_le_pow_left hy 2]
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    rw [this, mul_zero] at hk
    exact hpos.ne' hk
  have hk4 : k < 4 := Nat.lt_of_mul_lt_mul_left (a := p) (by nlinarith)
  have hmod : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases x%3 <;> decide
  interval_cases k
  · exact ⟨x,y, by simpa using hk.symm⟩
  · omega
  · have hx3 : 3 ∣ x^2 := by omega
    obtain ⟨z,hz⟩ := Nat.prime_three.dvd_of_dvd_pow hx3
    exact ⟨y,z,by rw [hz] at hk; nlinarith⟩

private theorem ternary_norm_mul (a b : ℕ) (ha : ∃ r s : ℕ, a = r^2+3*s^2)
    (hb : ∃ r s : ℕ, b = r^2+3*s^2) : ∃ r s : ℕ, a*b = r^2+3*s^2 := by
  obtain ⟨u,v,rfl⟩ := ha
  obtain ⟨r,s,rfl⟩ := hb
  refine ⟨((u:ℤ)*r-3*v*s).natAbs,u*s+v*r,?_⟩
  zify
  rw [sq_abs]
  ring

theorem OMA.solution : OMA.R_oeis_a254631_R1_H1_R1.H2 := by
  intro m hm
  by_cases h0 : m = 0
  · exact ⟨0,0,by subst m; decide⟩
  have hn : ∀ p ∈ m.primeFactors, ∃ r s : ℕ, p^(m.factorization p) = r^2+3*s^2 := by
    intro p hp
    by_cases hi : p%3 = 2
    · obtain ⟨t,ht⟩ := hm p hp hi
      exact ⟨p^t,0,by rw [ht, pow_add]; ring⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have base : ∃ r s : ℕ, p = r^2+3*s^2 := by
      by_cases h3 : 3 ∣ p
      · have := (hpr.dvd_iff_eq (by decide : (3:ℕ) ≠ 1)).mp h3
        exact ⟨0,1,by omega⟩
      exact prime_norm p hpr (by omega)
    generalize m.factorization p = e
    induction e with
    | zero => exact ⟨1,0,by simp⟩
    | succ e ih => rw [pow_succ]; exact ternary_norm_mul _ _ ih base
  rw [Nat.prod_primeFactors_pow_factorization h0]
  exact Finset.prod_induction _ (fun z : ℕ => ∃ r s : ℕ, z = r^2+3*s^2)
    ternary_norm_mul ⟨1,0,by decide⟩ hn


