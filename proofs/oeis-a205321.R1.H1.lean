import OMAReductions.R_oeis_a205321_R1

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

namespace OMA.A205321H1
private theorem p_3 : Nat.Prime 3 := by decide +kernel

private theorem p_5 : Nat.Prime 5 := by decide +kernel

private theorem p_59 : Nat.Prime 59 := by decide +kernel

private theorem p_61 : Nat.Prime 61 := by decide +kernel

private theorem p_71 : Nat.Prime 71 := by decide +kernel

private theorem p_73 : Nat.Prime 73 := by decide +kernel

private theorem p_43 : Nat.Prime 43 := by decide +kernel

private theorem p_431 : Nat.Prime 431 :=
  OMA.Pock.pocklington_list 431 2 10 [(43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_43, by decide +kernel⟩)

private theorem p_433 : Nat.Prime 433 :=
  OMA.Pock.pocklington_list 433 3 10 [(3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_23 : Nat.Prime 23 := by decide +kernel

private theorem p_1151 : Nat.Prime 1151 :=
  OMA.Pock.pocklington_list 1151 2 12 [(5, 2), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_5, by decide +kernel⟩
  · exact ⟨p_23, by decide +kernel⟩)

private theorem p_2 : Nat.Prime 2 := by decide +kernel

private theorem p_1153 : Nat.Prime 1153 :=
  OMA.Pock.pocklington_list 1153 5 12 [(2, 7)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_109 : Nat.Prime 109 :=
  OMA.Pock.pocklington_list 109 3 8 [(3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_2399 : Nat.Prime 2399 :=
  OMA.Pock.pocklington_list 2399 2 13 [(109, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_109, by decide +kernel⟩)

private theorem p_4799 : Nat.Prime 4799 :=
  OMA.Pock.pocklington_list 4799 2 14 [(2399, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2399, by decide +kernel⟩)

private theorem p_4801 : Nat.Prime 4801 :=
  OMA.Pock.pocklington_list 4801 7 14 [(2, 6), (5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_5, by decide +kernel⟩)

private theorem p_1289 : Nat.Prime 1289 :=
  OMA.Pock.pocklington_list 1289 3 12 [(23, 1), (2, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_23, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_18047 : Nat.Prime 18047 :=
  OMA.Pock.pocklington_list 18047 2 16 [(1289, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1289, by decide +kernel⟩)

private theorem p_47 : Nat.Prime 47 := by decide +kernel

private theorem p_18049 : Nat.Prime 18049 :=
  OMA.Pock.pocklington_list 18049 7 16 [(2, 7), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_47, by decide +kernel⟩)

private theorem p_53 : Nat.Prime 53 := by decide +kernel

private theorem p_107 : Nat.Prime 107 :=
  OMA.Pock.pocklington_list 107 2 8 [(53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53, by decide +kernel⟩)

private theorem p_89 : Nat.Prime 89 := by decide +kernel

private theorem p_95231 : Nat.Prime 95231 :=
  OMA.Pock.pocklington_list 95231 3 18 [(107, 1), (89, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_107, by decide +kernel⟩
  · exact ⟨p_89, by decide +kernel⟩)

private theorem p_95233 : Nat.Prime 95233 :=
  OMA.Pock.pocklington_list 95233 5 18 [(2, 10)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_13 : Nat.Prime 13 := by decide +kernel

private theorem p_5591 : Nat.Prime 5591 :=
  OMA.Pock.pocklington_list 5591 2 14 [(43, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_43, by decide +kernel⟩
  · exact ⟨p_13, by decide +kernel⟩)

private theorem p_279551 : Nat.Prime 279551 :=
  OMA.Pock.pocklington_list 279551 2 20 [(5591, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5591, by decide +kernel⟩)

private theorem p_279553 : Nat.Prime 279553 :=
  OMA.Pock.pocklington_list 279553 5 20 [(2, 10)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_1181 : Nat.Prime 1181 :=
  OMA.Pock.pocklington_list 1181 2 12 [(59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_59, by decide +kernel⟩)

private theorem p_106291 : Nat.Prime 106291 :=
  OMA.Pock.pocklington_list 106291 2 18 [(1181, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1181, by decide +kernel⟩)

private theorem p_1062911 : Nat.Prime 1062911 :=
  OMA.Pock.pocklington_list 1062911 2 22 [(106291, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_106291, by decide +kernel⟩)

private theorem p_1062913 : Nat.Prime 1062913 :=
  OMA.Pock.pocklington_list 1062913 5 22 [(2, 11)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_2243 : Nat.Prime 2243 :=
  OMA.Pock.pocklington_list 2243 2 13 [(59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_59, by decide +kernel⟩)

private theorem p_4687871 : Nat.Prime 4687871 :=
  OMA.Pock.pocklington_list 4687871 2 24 [(2243, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2243, by decide +kernel⟩)

private theorem p_4687873 : Nat.Prime 4687873 :=
  OMA.Pock.pocklington_list 4687873 5 24 [(2, 11), (109, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_109, by decide +kernel⟩)

private theorem p_151 : Nat.Prime 151 :=
  OMA.Pock.pocklington_list 151 3 9 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_907 : Nat.Prime 907 :=
  OMA.Pock.pocklington_list 907 2 11 [(151, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_151, by decide +kernel⟩)

private theorem p_103399 : Nat.Prime 103399 :=
  OMA.Pock.pocklington_list 103399 2 18 [(907, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_907, by decide +kernel⟩)

private theorem p_8478719 : Nat.Prime 8478719 :=
  OMA.Pock.pocklington_list 8478719 2 25 [(103399, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_103399, by decide +kernel⟩)

private theorem p_16957439 : Nat.Prime 16957439 :=
  OMA.Pock.pocklington_list 16957439 2 26 [(8478719, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_8478719, by decide +kernel⟩)

private theorem p_16957441 : Nat.Prime 16957441 :=
  OMA.Pock.pocklington_list 16957441 11 26 [(2, 14)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)
end OMA.A205321H1

theorem OMA.solution : OMA.R_oeis_a205321_R1.H1 := by
  intro n hle hge
  open OMA.A205321H1 in
  interval_cases n
  · exact ⟨0, by rw [show (2 ^ 1 + 0) * 2 ^ 1 - 1 = 3 by decide]; exact p_3, by rw [show (2 ^ 1 + 0) * 2 ^ 1 + 1 = 5 by decide]; exact p_5⟩
  · exact ⟨11, by rw [show (2 ^ 2 + 11) * 2 ^ 2 - 1 = 59 by decide]; exact p_59, by rw [show (2 ^ 2 + 11) * 2 ^ 2 + 1 = 61 by decide]; exact p_61⟩
  · exact ⟨1, by rw [show (2 ^ 3 + 1) * 2 ^ 3 - 1 = 71 by decide]; exact p_71, by rw [show (2 ^ 3 + 1) * 2 ^ 3 + 1 = 73 by decide]; exact p_73⟩
  · exact ⟨11, by rw [show (2 ^ 4 + 11) * 2 ^ 4 - 1 = 431 by decide]; exact p_431, by rw [show (2 ^ 4 + 11) * 2 ^ 4 + 1 = 433 by decide]; exact p_433⟩
  · exact ⟨4, by rw [show (2 ^ 5 + 4) * 2 ^ 5 - 1 = 1151 by decide]; exact p_1151, by rw [show (2 ^ 5 + 4) * 2 ^ 5 + 1 = 1153 by decide]; exact p_1153⟩
  · exact ⟨11, by rw [show (2 ^ 6 + 11) * 2 ^ 6 - 1 = 4799 by decide]; exact p_4799, by rw [show (2 ^ 6 + 11) * 2 ^ 6 + 1 = 4801 by decide]; exact p_4801⟩
  · exact ⟨13, by rw [show (2 ^ 7 + 13) * 2 ^ 7 - 1 = 18047 by decide]; exact p_18047, by rw [show (2 ^ 7 + 13) * 2 ^ 7 + 1 = 18049 by decide]; exact p_18049⟩
  · exact ⟨116, by rw [show (2 ^ 8 + 116) * 2 ^ 8 - 1 = 95231 by decide]; exact p_95231, by rw [show (2 ^ 8 + 116) * 2 ^ 8 + 1 = 95233 by decide]; exact p_95233⟩
  · exact ⟨34, by rw [show (2 ^ 9 + 34) * 2 ^ 9 - 1 = 279551 by decide]; exact p_279551, by rw [show (2 ^ 9 + 34) * 2 ^ 9 + 1 = 279553 by decide]; exact p_279553⟩
  · exact ⟨14, by rw [show (2 ^ 10 + 14) * 2 ^ 10 - 1 = 1062911 by decide]; exact p_1062911, by rw [show (2 ^ 10 + 14) * 2 ^ 10 + 1 = 1062913 by decide]; exact p_1062913⟩
  · exact ⟨241, by rw [show (2 ^ 11 + 241) * 2 ^ 11 - 1 = 4687871 by decide]; exact p_4687871, by rw [show (2 ^ 11 + 241) * 2 ^ 11 + 1 = 4687873 by decide]; exact p_4687873⟩
  · exact ⟨44, by rw [show (2 ^ 12 + 44) * 2 ^ 12 - 1 = 16957439 by decide]; exact p_16957439, by rw [show (2 ^ 12 + 44) * 2 ^ 12 + 1 = 16957441 by decide]; exact p_16957441⟩
