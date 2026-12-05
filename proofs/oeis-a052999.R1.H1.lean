import OMAReductions.R_oeis_a052999_R1

namespace OMA.Pock

def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powMod fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

theorem powMod_eq : ∀ fuel b e m, e < 2 ^ fuel → powMod fuel b e m = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e m he
    have : e = 0 := by omega
    subst this; simp [powMod]
  | succ f ih =>
    intro b e m he
    unfold powMod
    by_cases he0 : e == 0
    · rw [if_pos he0]; have : e = 0 := beq_iff_eq.mp he0; subst this; simp
    · rw [if_neg he0]; dsimp only
      have hhalf : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 ^ f * 2 := by rw [pow_succ]
        omega
      rw [ih b (e / 2) m hhalf]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases hodd : e % 2 == 1
      · rw [if_pos hodd, hsq]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        congr 2; omega
      · rw [if_neg hodd, hsq]
        have heven : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        congr 2; omega

def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodPow rest

theorem prodPow_pos : ∀ qs : List (ℕ × ℕ), (∀ x ∈ qs, 0 < x.1) → 0 < prodPow qs := by
  intro qs
  induction qs with
  | nil => intro _; simp [prodPow]
  | cons a rest ih =>
    intro h
    simp only [prodPow]
    exact Nat.mul_pos (Nat.pow_pos (h a (List.mem_cons_self ..)))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem prime_dvd_prodPow {r : ℕ} (hr : r.Prime) :
    ∀ qs : List (ℕ × ℕ), (∀ x ∈ qs, x.1.Prime) → r ∣ prodPow qs → ∃ x ∈ qs, r = x.1 := by
  intro qs
  induction qs with
  | nil => intro _ hd; exact absurd (Nat.dvd_one.mp hd) hr.ne_one
  | cons a rest ih =>
    intro hps hd
    simp only [prodPow] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · have hq : a.1.Prime := hps a (List.mem_cons_self ..)
      have hrd : r ∣ a.1 := hr.dvd_of_dvd_pow h1
      rcases hq.eq_one_or_self_of_dvd r hrd with h | h
      · exact absurd h hr.ne_one
      · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, rfl⟩ := ih (fun y hy => hps y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem pocklington_list (p a fuel : ℕ) (qs : List (ℕ × ℕ))
    (hp2 : 2 ≤ p) (hfuel : p - 1 < 2 ^ fuel)
    (hF2 : p < prodPow qs * prodPow qs)
    (hFdvd : (p - 1) % prodPow qs = 0)
    (ha : powMod fuel a (p - 1) p = 1)
    (hqs : ∀ x ∈ qs, x.1.Prime ∧ Nat.gcd (powMod fuel a ((p - 1) / x.1) p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrsq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr⟩
  rw [powMod_eq fuel a (p - 1) p hfuel] at ha
  have ha_mod_r : a ^ (p - 1) % r = 1 := by
    have hd1 : p ∣ a ^ (p - 1) - 1 := by
      have hpos : 1 ≤ a ^ (p - 1) := by
        by_contra h0; push_neg at h0
        have : a ^ (p - 1) = 0 := by omega
        rw [this, Nat.zero_mod] at ha; omega
      have hdiv := Nat.div_add_mod (a ^ (p - 1)) p
      rw [ha] at hdiv
      have heq : a ^ (p - 1) - 1 = p * (a ^ (p - 1) / p) := by omega
      exact ⟨a ^ (p - 1) / p, heq⟩
    have hd2 : r ∣ a ^ (p - 1) - 1 := dvd_trans hrp hd1
    have hpos : 1 ≤ a ^ (p - 1) := by
      by_contra h0; push_neg at h0
      have : a ^ (p - 1) = 0 := by omega
      rw [this, Nat.zero_mod] at ha; omega
    obtain ⟨t, ht⟩ := hd2
    have heq : a ^ (p - 1) = 1 + r * t := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.one_lt]
  set u : ZMod r := (a : ZMod r)
  have hu_pow : u ^ (p - 1) = 1 := by
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      rw [← ZMod.natCast_mod, ha_mod_r]
    simpa [u] using hcast
  have hunz : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_pow (by omega : p - 1 ≠ 0)] at hu_pow
    exact zero_ne_one hu_pow
  have hord_dvd_p : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_dvd_r : orderOf u ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hunz)
  have hord_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hord_dvd_r (Nat.sub_pos_of_lt hr.one_lt)
  have hF_pos : 0 < prodPow qs := prodPow_pos qs (fun x hx => (hqs x hx).1.pos)
  have hFdvd' : prodPow qs ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFdvd
  have hF_dvd_ord : prodPow qs ∣ orderOf u := by
    rw [← Nat.factorization_le_iff_dvd hF_pos.ne' hord_pos.ne']
    intro q
    by_cases hqp : q.Prime
    · by_cases hqF : q ∣ prodPow qs
      · obtain ⟨x, hx, rfl⟩ := prime_dvd_prodPow hqp qs (fun y hy => (hqs y hy).1) hqF
        have hgcd := (hqs x hx).2
        have hlt_f : (p - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
        rw [powMod_eq fuel a ((p - 1) / x.1) p hlt_f] at hgcd
        have hnotdvd : ¬ x.1 ∣ (p - 1) / orderOf u := by
          intro hdq
          have hord_dvd_div : orderOf u ∣ (p - 1) / x.1 := by
            obtain ⟨t, ht⟩ := hord_dvd_p
            obtain ⟨s, hs⟩ := hdq
            have ht' : (p - 1) / orderOf u = t := by
              rw [ht, Nat.mul_div_cancel_left t hord_pos]
            rw [ht'] at hs
            have hp1 : p - 1 = (orderOf u * s) * x.1 := by rw [ht, hs]; ring
            rw [hp1, Nat.mul_div_cancel _ hqp.pos]
            exact dvd_mul_right _ _
          have hu_sub : u ^ ((p - 1) / x.1) = 1 := by
            obtain ⟨t, ht⟩ := hord_dvd_div
            rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
          have hval : a ^ ((p - 1) / x.1) % r = 1 := by
            have hc : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
              simpa [u] using hu_sub
            have hv := congrArg ZMod.val hc
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr.one_lt] at hv
            exact hv
          have hmpos : 1 ≤ a ^ ((p - 1) / x.1) % p := by
            by_contra h0; push_neg at h0
            have hz : a ^ ((p - 1) / x.1) % p = 0 := by omega
            have hd0 : r ∣ a ^ ((p - 1) / x.1) := dvd_trans hrp (Nat.dvd_of_mod_eq_zero hz)
            rw [Nat.mod_eq_zero_of_dvd hd0] at hval; omega
          have hrd1 : r ∣ a ^ ((p - 1) / x.1) % p - 1 := by
            have hmod_r : (a ^ ((p - 1) / x.1) % p) % r = 1 := by
              rw [Nat.mod_mod_of_dvd _ hrp, hval]
            have hdiv := Nat.div_add_mod (a ^ ((p - 1) / x.1) % p) r
            rw [hmod_r] at hdiv
            exact ⟨(a ^ ((p - 1) / x.1) % p) / r, by omega⟩
          have hrdg : r ∣ Nat.gcd (a ^ ((p - 1) / x.1) % p - 1) p := Nat.dvd_gcd hrd1 hrp
          rw [hgcd] at hrdg
          exact hr.ne_one (Nat.dvd_one.mp hrdg)
        have hfp : (p - 1).factorization x.1 ≤ (orderOf u).factorization x.1 := by
          have hmul : orderOf u * ((p - 1) / orderOf u) = p - 1 := Nat.mul_div_cancel' hord_dvd_p
          have hqpos : (p - 1) / orderOf u ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hmul; omega
          have hadd : (p - 1).factorization x.1 =
              (orderOf u).factorization x.1 + ((p - 1) / orderOf u).factorization x.1 := by
            have hfac := congrArg (fun m => m.factorization x.1) hmul.symm
            rw [Nat.factorization_mul hord_pos.ne' hqpos, Finsupp.add_apply] at hfac
            exact hfac
          have h0 : ((p - 1) / orderOf u).factorization x.1 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hnotdvd
          omega
        have hFf : (prodPow qs).factorization x.1 ≤ (p - 1).factorization x.1 :=
          (Nat.factorization_le_iff_dvd hF_pos.ne' (by omega : p - 1 ≠ 0)).mpr hFdvd' x.1
        exact le_trans hFf hfp
      · rw [Nat.factorization_eq_zero_of_not_dvd hqF]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hqp]; exact Nat.zero_le _
  have hFle : prodPow qs ≤ r - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) (dvd_trans hF_dvd_ord hord_dvd_r)
  have hFlt : prodPow qs < r := by omega
  have hsq : prodPow qs * prodPow qs < r * r := Nat.mul_lt_mul'' hFlt hFlt
  omega

end OMA.Pock

namespace OMA.A052999H1
private theorem p_5 : Nat.Prime 5 := by decide +kernel

private theorem p_101 : Nat.Prime 101 :=
  OMA.Pock.pocklington_list 101 2 8 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_31 : Nat.Prime 31 := by decide +kernel

private theorem p_71 : Nat.Prime 71 := by decide +kernel

private theorem p_3 : Nat.Prime 3 := by decide +kernel

private theorem p_109 : Nat.Prime 109 :=
  OMA.Pock.pocklington_list 109 3 8 [(3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_13 : Nat.Prime 13 := by decide +kernel

private theorem p_11 : Nat.Prime 11 := by decide +kernel

private theorem p_2003 : Nat.Prime 2003 :=
  OMA.Pock.pocklington_list 2003 2 12 [(13, 1), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_13, by decide +kernel⟩
  · exact ⟨p_11, by decide +kernel⟩)

private theorem p_181 : Nat.Prime 181 :=
  OMA.Pock.pocklington_list 181 2 9 [(3, 2), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_5, by decide +kernel⟩)

private theorem p_1087 : Nat.Prime 1087 :=
  OMA.Pock.pocklington_list 1087 2 12 [(181, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_181, by decide +kernel⟩)

private theorem p_200009 : Nat.Prime 200009 :=
  OMA.Pock.pocklington_list 200009 2 19 [(1087, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1087, by decide +kernel⟩)

private theorem p_73 : Nat.Prime 73 := by decide +kernel

private theorem p_401 : Nat.Prime 401 :=
  OMA.Pock.pocklington_list 401 2 10 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_29 : Nat.Prime 29 := by decide +kernel

private theorem p_23 : Nat.Prime 23 := by decide +kernel

private theorem p_4003 : Nat.Prime 4003 :=
  OMA.Pock.pocklington_list 4003 2 13 [(29, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_29, by decide +kernel⟩
  · exact ⟨p_23, by decide +kernel⟩)

private theorem p_4007 : Nat.Prime 4007 :=
  OMA.Pock.pocklington_list 4007 2 13 [(2003, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2003, by decide +kernel⟩)

private theorem p_251 : Nat.Prime 251 :=
  OMA.Pock.pocklington_list 251 3 9 [(5, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_503 : Nat.Prime 503 :=
  OMA.Pock.pocklington_list 503 2 10 [(251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_251, by decide +kernel⟩)

private theorem p_7 : Nat.Prime 7 := by decide +kernel

private theorem p_127 : Nat.Prime 127 :=
  OMA.Pock.pocklington_list 127 3 8 [(3, 2), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_7, by decide +kernel⟩)

private theorem p_509 : Nat.Prime 509 :=
  OMA.Pock.pocklington_list 509 2 10 [(127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_127, by decide +kernel⟩)

private theorem p_601 : Nat.Prime 601 :=
  OMA.Pock.pocklington_list 601 2 11 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_607 : Nat.Prime 607 :=
  OMA.Pock.pocklington_list 607 2 11 [(101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_101, by decide +kernel⟩)

private theorem p_17 : Nat.Prime 17 := by decide +kernel

private theorem p_37 : Nat.Prime 37 := by decide +kernel

private theorem p_97 : Nat.Prime 97 := by decide +kernel
theorem prime_eq (n p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    OMA.S_oeis_a052999.prime n = p := by
  unfold OMA.S_oeis_a052999.prime
  rw [← hc, Nat.nth_count hp]
end OMA.A052999H1

theorem OMA.solution : OMA.R_oeis_a052999_R1.H1 := by
  intro n h4 h22
  interval_cases n
  · have hp : OMA.S_oeis_a052999.prime 5 = 11 := OMA.A052999H1.prime_eq 5 11 (by decide) (by decide)
    rw [hp]
    refine ⟨101, OMA.A052999H1.p_101, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 11).filter (fun d => d ≠ 0) = [1, 1] by decide,
        show (Nat.digits 10 101).filter (fun d => d ≠ 0) = [1, 1] by decide]
  · have hp : OMA.S_oeis_a052999.prime 6 = 13 := OMA.A052999H1.prime_eq 6 13 (by decide) (by decide)
    rw [hp]
    refine ⟨31, OMA.A052999H1.p_31, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 13).filter (fun d => d ≠ 0) = [3, 1] by decide,
        show (Nat.digits 10 31).filter (fun d => d ≠ 0) = [1, 3] by decide]
    exact List.Perm.swap _ _ _
  · have hp : OMA.S_oeis_a052999.prime 7 = 17 := OMA.A052999H1.prime_eq 7 17 (by decide) (by decide)
    rw [hp]
    refine ⟨71, OMA.A052999H1.p_71, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 17).filter (fun d => d ≠ 0) = [7, 1] by decide,
        show (Nat.digits 10 71).filter (fun d => d ≠ 0) = [1, 7] by decide]
    exact List.Perm.swap _ _ _
  · have hp : OMA.S_oeis_a052999.prime 8 = 19 := OMA.A052999H1.prime_eq 8 19 (by decide) (by decide)
    rw [hp]
    refine ⟨109, OMA.A052999H1.p_109, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 19).filter (fun d => d ≠ 0) = [9, 1] by decide,
        show (Nat.digits 10 109).filter (fun d => d ≠ 0) = [9, 1] by decide]
  · have hp : OMA.S_oeis_a052999.prime 9 = 23 := OMA.A052999H1.prime_eq 9 23 (by decide) (by decide)
    rw [hp]
    refine ⟨2003, OMA.A052999H1.p_2003, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 23).filter (fun d => d ≠ 0) = [3, 2] by decide,
        show (Nat.digits 10 2003).filter (fun d => d ≠ 0) = [3, 2] by decide]
  · have hp : OMA.S_oeis_a052999.prime 10 = 29 := OMA.A052999H1.prime_eq 10 29 (by decide) (by decide)
    rw [hp]
    refine ⟨200009, OMA.A052999H1.p_200009, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 29).filter (fun d => d ≠ 0) = [9, 2] by decide,
        show (Nat.digits 10 200009).filter (fun d => d ≠ 0) = [9, 2] by decide]
  · have hp : OMA.S_oeis_a052999.prime 11 = 31 := OMA.A052999H1.prime_eq 11 31 (by decide) (by decide)
    rw [hp]
    refine ⟨13, OMA.A052999H1.p_13, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 31).filter (fun d => d ≠ 0) = [1, 3] by decide,
        show (Nat.digits 10 13).filter (fun d => d ≠ 0) = [3, 1] by decide]
    exact List.Perm.swap _ _ _
  · have hp : OMA.S_oeis_a052999.prime 12 = 37 := OMA.A052999H1.prime_eq 12 37 (by decide) (by decide)
    rw [hp]
    refine ⟨73, OMA.A052999H1.p_73, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 37).filter (fun d => d ≠ 0) = [7, 3] by decide,
        show (Nat.digits 10 73).filter (fun d => d ≠ 0) = [3, 7] by decide]
    exact List.Perm.swap _ _ _
  · have hp : OMA.S_oeis_a052999.prime 13 = 41 := OMA.A052999H1.prime_eq 13 41 (by decide) (by decide)
    rw [hp]
    refine ⟨401, OMA.A052999H1.p_401, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 41).filter (fun d => d ≠ 0) = [1, 4] by decide,
        show (Nat.digits 10 401).filter (fun d => d ≠ 0) = [1, 4] by decide]
  · have hp : OMA.S_oeis_a052999.prime 14 = 43 := OMA.A052999H1.prime_eq 14 43 (by decide) (by decide)
    rw [hp]
    refine ⟨4003, OMA.A052999H1.p_4003, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 43).filter (fun d => d ≠ 0) = [3, 4] by decide,
        show (Nat.digits 10 4003).filter (fun d => d ≠ 0) = [3, 4] by decide]
  · have hp : OMA.S_oeis_a052999.prime 15 = 47 := OMA.A052999H1.prime_eq 15 47 (by decide) (by decide)
    rw [hp]
    refine ⟨4007, OMA.A052999H1.p_4007, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 47).filter (fun d => d ≠ 0) = [7, 4] by decide,
        show (Nat.digits 10 4007).filter (fun d => d ≠ 0) = [7, 4] by decide]
  · have hp : OMA.S_oeis_a052999.prime 16 = 53 := OMA.A052999H1.prime_eq 16 53 (by decide) (by decide)
    rw [hp]
    refine ⟨503, OMA.A052999H1.p_503, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 53).filter (fun d => d ≠ 0) = [3, 5] by decide,
        show (Nat.digits 10 503).filter (fun d => d ≠ 0) = [3, 5] by decide]
  · have hp : OMA.S_oeis_a052999.prime 17 = 59 := OMA.A052999H1.prime_eq 17 59 (by decide) (by decide)
    rw [hp]
    refine ⟨509, OMA.A052999H1.p_509, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 59).filter (fun d => d ≠ 0) = [9, 5] by decide,
        show (Nat.digits 10 509).filter (fun d => d ≠ 0) = [9, 5] by decide]
  · have hp : OMA.S_oeis_a052999.prime 18 = 61 := OMA.A052999H1.prime_eq 18 61 (by decide) (by decide)
    rw [hp]
    refine ⟨601, OMA.A052999H1.p_601, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 61).filter (fun d => d ≠ 0) = [1, 6] by decide,
        show (Nat.digits 10 601).filter (fun d => d ≠ 0) = [1, 6] by decide]
  · have hp : OMA.S_oeis_a052999.prime 19 = 67 := OMA.A052999H1.prime_eq 19 67 (by decide) (by decide)
    rw [hp]
    refine ⟨607, OMA.A052999H1.p_607, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 67).filter (fun d => d ≠ 0) = [7, 6] by decide,
        show (Nat.digits 10 607).filter (fun d => d ≠ 0) = [7, 6] by decide]
  · have hp : OMA.S_oeis_a052999.prime 20 = 71 := OMA.A052999H1.prime_eq 20 71 (by decide) (by decide)
    rw [hp]
    refine ⟨17, OMA.A052999H1.p_17, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 71).filter (fun d => d ≠ 0) = [1, 7] by decide,
        show (Nat.digits 10 17).filter (fun d => d ≠ 0) = [7, 1] by decide]
    exact List.Perm.swap _ _ _
  · have hp : OMA.S_oeis_a052999.prime 21 = 73 := OMA.A052999H1.prime_eq 21 73 (by decide) (by decide)
    rw [hp]
    refine ⟨37, OMA.A052999H1.p_37, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 73).filter (fun d => d ≠ 0) = [3, 7] by decide,
        show (Nat.digits 10 37).filter (fun d => d ≠ 0) = [7, 3] by decide]
    exact List.Perm.swap _ _ _
  · have hp : OMA.S_oeis_a052999.prime 22 = 79 := OMA.A052999H1.prime_eq 22 79 (by decide) (by decide)
    rw [hp]
    refine ⟨97, OMA.A052999H1.p_97, by decide, ?_⟩
    unfold OMA.S_oeis_a052999.sameNonzeroDigits OMA.S_oeis_a052999.nonzeroDigits
    rw [show (Nat.digits 10 79).filter (fun d => d ≠ 0) = [9, 7] by decide,
        show (Nat.digits 10 97).filter (fun d => d ≠ 0) = [7, 9] by decide]
    exact List.Perm.swap _ _ _
