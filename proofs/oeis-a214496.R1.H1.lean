import OMAReductions.R_oeis_a214496_R1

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

namespace OMA.A214496H1
private theorem p_11 : Nat.Prime 11 := by decide +kernel

private theorem p_13 : Nat.Prime 13 := by decide +kernel

private theorem p_53 : Nat.Prime 53 := by decide +kernel

private theorem p_107 : Nat.Prime 107 :=
  OMA.Pock.pocklington_list 107 2 8 [(53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53, by decide +kernel⟩)

private theorem p_3 : Nat.Prime 3 := by decide +kernel

private theorem p_109 : Nat.Prime 109 :=
  OMA.Pock.pocklington_list 109 3 8 [(3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_5 : Nat.Prime 5 := by decide +kernel

private theorem p_101 : Nat.Prime 101 :=
  OMA.Pock.pocklington_list 101 2 8 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_809 : Nat.Prime 809 :=
  OMA.Pock.pocklington_list 809 2 11 [(101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_101, by decide +kernel⟩)

private theorem p_811 : Nat.Prime 811 :=
  OMA.Pock.pocklington_list 811 3 11 [(3, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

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

private theorem p_7127 : Nat.Prime 7127 :=
  OMA.Pock.pocklington_list 7127 2 14 [(509, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_509, by decide +kernel⟩)

private theorem p_7129 : Nat.Prime 7129 :=
  OMA.Pock.pocklington_list 7129 2 14 [(3, 4), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_11, by decide +kernel⟩)

private theorem p_2 : Nat.Prime 2 := by decide +kernel

private theorem p_641 : Nat.Prime 641 :=
  OMA.Pock.pocklington_list 641 3 11 [(2, 7)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_1283 : Nat.Prime 1283 :=
  OMA.Pock.pocklington_list 1283 2 12 [(641, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_641, by decide +kernel⟩)

private theorem p_64151 : Nat.Prime 64151 :=
  OMA.Pock.pocklington_list 64151 2 17 [(1283, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1283, by decide +kernel⟩)

private theorem p_64153 : Nat.Prime 64153 :=
  OMA.Pock.pocklington_list 64153 3 17 [(3, 6)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_29 : Nat.Prime 29 := by decide +kernel

private theorem p_17 : Nat.Prime 17 := by decide +kernel

private theorem p_1973 : Nat.Prime 1973 :=
  OMA.Pock.pocklington_list 1973 2 12 [(29, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_29, by decide +kernel⟩
  · exact ⟨p_17, by decide +kernel⟩)

private theorem p_3947 : Nat.Prime 3947 :=
  OMA.Pock.pocklington_list 3947 2 13 [(1973, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1973, by decide +kernel⟩)

private theorem p_552581 : Nat.Prime 552581 :=
  OMA.Pock.pocklington_list 552581 2 21 [(3947, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3947, by decide +kernel⟩)

private theorem p_379 : Nat.Prime 379 :=
  OMA.Pock.pocklington_list 379 2 10 [(3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_552583 : Nat.Prime 552583 :=
  OMA.Pock.pocklington_list 552583 7 21 [(3, 6), (379, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_379, by decide +kernel⟩)

private theorem p_61 : Nat.Prime 61 := by decide +kernel

private theorem p_31 : Nat.Prime 31 := by decide +kernel

private theorem p_132371 : Nat.Prime 132371 :=
  OMA.Pock.pocklington_list 132371 2 19 [(61, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_61, by decide +kernel⟩
  · exact ⟨p_31, by decide +kernel⟩)

private theorem p_5030099 : Nat.Prime 5030099 :=
  OMA.Pock.pocklington_list 5030099 2 24 [(132371, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_132371, by decide +kernel⟩)

private theorem p_5030101 : Nat.Prime 5030101 :=
  OMA.Pock.pocklington_list 5030101 3 24 [(3, 7), (5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_5, by decide +kernel⟩)

private theorem p_97 : Nat.Prime 97 := by decide +kernel

private theorem p_389 : Nat.Prime 389 :=
  OMA.Pock.pocklington_list 389 2 10 [(97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_97, by decide +kernel⟩)

private theorem p_39679 : Nat.Prime 39679 :=
  OMA.Pock.pocklington_list 39679 2 17 [(389, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_389, by decide +kernel⟩)

private theorem p_43250111 : Nat.Prime 43250111 :=
  OMA.Pock.pocklington_list 43250111 2 27 [(39679, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_39679, by decide +kernel⟩)

private theorem p_103 : Nat.Prime 103 :=
  OMA.Pock.pocklington_list 103 2 8 [(17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_17, by decide +kernel⟩)

private theorem p_43250113 : Nat.Prime 43250113 :=
  OMA.Pock.pocklington_list 43250113 5 27 [(3, 8), (103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_103, by decide +kernel⟩)
end OMA.A214496H1

theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n hle hge
  open OMA.A214496H1 in
  interval_cases n
  · exact ⟨1, by decide, by rw [show (3 ^ 1 + 1) * 3 ^ 1 - 1 = 11 by decide]; exact p_11, by rw [show (3 ^ 1 + 1) * 3 ^ 1 + 1 = 13 by decide]; exact p_13⟩
  · exact ⟨3, by decide, by rw [show (3 ^ 2 + 3) * 3 ^ 2 - 1 = 107 by decide]; exact p_107, by rw [show (3 ^ 2 + 3) * 3 ^ 2 + 1 = 109 by decide]; exact p_109⟩
  · exact ⟨3, by decide, by rw [show (3 ^ 3 + 3) * 3 ^ 3 - 1 = 809 by decide]; exact p_809, by rw [show (3 ^ 3 + 3) * 3 ^ 3 + 1 = 811 by decide]; exact p_811⟩
  · exact ⟨7, by decide, by rw [show (3 ^ 4 + 7) * 3 ^ 4 - 1 = 7127 by decide]; exact p_7127, by rw [show (3 ^ 4 + 7) * 3 ^ 4 + 1 = 7129 by decide]; exact p_7129⟩
  · exact ⟨21, by decide, by rw [show (3 ^ 5 + 21) * 3 ^ 5 - 1 = 64151 by decide]; exact p_64151, by rw [show (3 ^ 5 + 21) * 3 ^ 5 + 1 = 64153 by decide]; exact p_64153⟩
  · exact ⟨29, by decide, by rw [show (3 ^ 6 + 29) * 3 ^ 6 - 1 = 552581 by decide]; exact p_552581, by rw [show (3 ^ 6 + 29) * 3 ^ 6 + 1 = 552583 by decide]; exact p_552583⟩
  · exact ⟨113, by decide, by rw [show (3 ^ 7 + 113) * 3 ^ 7 - 1 = 5030099 by decide]; exact p_5030099, by rw [show (3 ^ 7 + 113) * 3 ^ 7 + 1 = 5030101 by decide]; exact p_5030101⟩
  · exact ⟨31, by decide, by rw [show (3 ^ 8 + 31) * 3 ^ 8 - 1 = 43250111 by decide]; exact p_43250111, by rw [show (3 ^ 8 + 31) * 3 ^ 8 + 1 = 43250113 by decide]; exact p_43250113⟩
