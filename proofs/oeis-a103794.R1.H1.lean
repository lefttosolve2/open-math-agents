import OMAReductions.R_oeis_a103794_R1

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

namespace OMA.A103794H1
private theorem p_3 : Nat.Prime 3 := by decide +kernel

private theorem p_7 : Nat.Prime 7 := by decide +kernel

private theorem p_31 : Nat.Prime 31 := by decide +kernel

private theorem p_127 : Nat.Prime 127 :=
  OMA.Pock.pocklington_list 127 3 8 [(3, 2), (7, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_7, by decide +kernel⟩)

private theorem p_163 : Nat.Prime 163 :=
  OMA.Pock.pocklington_list 163 2 9 [(3, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_653 : Nat.Prime 653 :=
  OMA.Pock.pocklington_list 653 2 11 [(163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_163, by decide +kernel⟩)

private theorem p_47 : Nat.Prime 47 := by decide +kernel

private theorem p_313968931 : Nat.Prime 313968931 :=
  OMA.Pock.pocklington_list 313968931 2 30 [(653, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_653, by decide +kernel⟩
  · exact ⟨p_47, by decide +kernel⟩)

private theorem p_13 : Nat.Prime 13 := by decide +kernel

private theorem p_8191 : Nat.Prime 8191 :=
  OMA.Pock.pocklington_list 8191 7 14 [(13, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_13, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_2 : Nat.Prime 2 := by decide +kernel

private theorem p_257 : Nat.Prime 257 :=
  OMA.Pock.pocklington_list 257 3 10 [(2, 8)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_17 : Nat.Prime 17 := by decide +kernel

private theorem p_131071 : Nat.Prime 131071 :=
  OMA.Pock.pocklington_list 131071 3 18 [(257, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_257, by decide +kernel⟩
  · exact ⟨p_17, by decide +kernel⟩)

private theorem p_73 : Nat.Prime 73 := by decide +kernel

private theorem p_524287 : Nat.Prime 524287 :=
  OMA.Pock.pocklington_list 524287 3 20 [(73, 1), (3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_73, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_409 : Nat.Prime 409 :=
  OMA.Pock.pocklington_list 409 11 10 [(17, 1), (2, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_17, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_320657 : Nat.Prime 320657 :=
  OMA.Pock.pocklington_list 320657 2 20 [(409, 1), (7, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_409, by decide +kernel⟩
  · exact ⟨p_7, by decide +kernel⟩)

private theorem p_2565257 : Nat.Prime 2565257 :=
  OMA.Pock.pocklington_list 2565257 2 23 [(320657, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_320657, by decide +kernel⟩)

private theorem p_686098506707 : Nat.Prime 686098506707 :=
  OMA.Pock.pocklington_list 686098506707 2 41 [(2565257, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2565257, by decide +kernel⟩)

private theorem p_777809294098524691 : Nat.Prime 777809294098524691 :=
  OMA.Pock.pocklington_list 777809294098524691 2 61 [(686098506707, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_686098506707, by decide +kernel⟩)

private theorem p_1307 : Nat.Prime 1307 :=
  OMA.Pock.pocklington_list 1307 2 12 [(653, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_653, by decide +kernel⟩)

private theorem p_71 : Nat.Prime 71 := by decide +kernel

private theorem p_234776411 : Nat.Prime 234776411 :=
  OMA.Pock.pocklington_list 234776411 2 29 [(1307, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_1307, by decide +kernel⟩
  · exact ⟨p_71, by decide +kernel⟩)

private theorem p_2817316933 : Nat.Prime 2817316933 :=
  OMA.Pock.pocklington_list 2817316933 2 33 [(234776411, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_234776411, by decide +kernel⟩)

private theorem p_11269267733 : Nat.Prime 11269267733 :=
  OMA.Pock.pocklington_list 11269267733 2 35 [(2817316933, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2817316933, by decide +kernel⟩)

private theorem p_68629840493971 : Nat.Prime 68629840493971 :=
  OMA.Pock.pocklington_list 68629840493971 2 47 [(11269267733, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_11269267733, by decide +kernel⟩)

private theorem p_11 : Nat.Prime 11 := by decide +kernel

private theorem p_5 : Nat.Prime 5 := by decide +kernel

private theorem p_331 : Nat.Prime 331 :=
  OMA.Pock.pocklington_list 331 3 10 [(11, 1), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_11, by decide +kernel⟩
  · exact ⟨p_5, by decide +kernel⟩)

private theorem p_151 : Nat.Prime 151 :=
  OMA.Pock.pocklington_list 151 3 9 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_2147483647 : Nat.Prime 2147483647 :=
  OMA.Pock.pocklington_list 2147483647 3 32 [(331, 1), (151, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_331, by decide +kernel⟩
  · exact ⟨p_151, by decide +kernel⟩)

private theorem p_2521 : Nat.Prime 2521 :=
  OMA.Pock.pocklington_list 2521 17 13 [(3, 2), (2, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_109 : Nat.Prime 109 :=
  OMA.Pock.pocklington_list 109 3 8 [(3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3, by decide +kernel⟩)

private theorem p_101 : Nat.Prime 101 :=
  OMA.Pock.pocklington_list 101 2 8 [(5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_17751259484401 : Nat.Prime 17751259484401 :=
  OMA.Pock.pocklington_list 17751259484401 2 46 [(2521, 1), (109, 1), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨p_2521, by decide +kernel⟩
  · exact ⟨p_109, by decide +kernel⟩
  · exact ⟨p_101, by decide +kernel⟩)

private theorem p_818960405232022039484761 : Nat.Prime 818960405232022039484761 :=
  OMA.Pock.pocklington_list 818960405232022039484761 2 81 [(17751259484401, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_17751259484401, by decide +kernel⟩)

private theorem p_400685247139061777065746508942224797 : Nat.Prime 400685247139061777065746508942224797 :=
  OMA.Pock.pocklington_list 400685247139061777065746508942224797 2 120 [(818960405232022039484761, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_818960405232022039484761, by decide +kernel⟩)

private theorem p_114867606414015793728780533209145917205659365404867510184121 : Nat.Prime 114867606414015793728780533209145917205659365404867510184121 :=
  OMA.Pock.pocklington_list 114867606414015793728780533209145917205659365404867510184121 2 198 [(400685247139061777065746508942224797, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_400685247139061777065746508942224797, by decide +kernel⟩)

private theorem p_577 : Nat.Prime 577 :=
  OMA.Pock.pocklington_list 577 5 11 [(2, 6)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_2309 : Nat.Prime 2309 :=
  OMA.Pock.pocklington_list 2309 2 13 [(577, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_577, by decide +kernel⟩)

private theorem p_193957 : Nat.Prime 193957 :=
  OMA.Pock.pocklington_list 193957 2 19 [(2309, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2309, by decide +kernel⟩)

private theorem p_1939571 : Nat.Prime 1939571 :=
  OMA.Pock.pocklington_list 1939571 2 22 [(193957, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_193957, by decide +kernel⟩)

private theorem p_8254814177 : Nat.Prime 8254814177 :=
  OMA.Pock.pocklington_list 8254814177 2 34 [(1939571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1939571, by decide +kernel⟩)

private theorem p_157 : Nat.Prime 157 :=
  OMA.Pock.pocklington_list 157 2 9 [(13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_13, by decide +kernel⟩)

private theorem p_94201 : Nat.Prime 94201 :=
  OMA.Pock.pocklington_list 94201 2 18 [(157, 1), (5, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_157, by decide +kernel⟩
  · exact ⟨p_5, by decide +kernel⟩)

private theorem p_1130413 : Nat.Prime 1130413 :=
  OMA.Pock.pocklington_list 1130413 2 22 [(94201, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_94201, by decide +kernel⟩)

private theorem p_37029774028471231409836573 : Nat.Prime 37029774028471231409836573 :=
  OMA.Pock.pocklington_list 37029774028471231409836573 2 86 [(8254814177, 1), (1130413, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_8254814177, by decide +kernel⟩
  · exact ⟨p_1130413, by decide +kernel⟩)

private theorem p_44487435359130133495783012898708551 : Nat.Prime 44487435359130133495783012898708551 :=
  OMA.Pock.pocklington_list 44487435359130133495783012898708551 2 117 [(37029774028471231409836573, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_37029774028471231409836573, by decide +kernel⟩)

private theorem p_53 : Nat.Prime 53 := by decide +kernel

private theorem p_107 : Nat.Prime 107 :=
  OMA.Pock.pocklington_list 107 2 8 [(53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53, by decide +kernel⟩)

private theorem p_29 : Nat.Prime 29 := by decide +kernel

private theorem p_12413 : Nat.Prime 12413 :=
  OMA.Pock.pocklington_list 12413 2 15 [(107, 1), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_107, by decide +kernel⟩
  · exact ⟨p_29, by decide +kernel⟩)

private theorem p_79 : Nat.Prime 79 := by decide +kernel

private theorem p_317 : Nat.Prime 317 :=
  OMA.Pock.pocklington_list 317 2 10 [(79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_79, by decide +kernel⟩)

private theorem p_62966605843 : Nat.Prime 62966605843 :=
  OMA.Pock.pocklington_list 62966605843 2 37 [(12413, 1), (317, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_12413, by decide +kernel⟩
  · exact ⟨p_317, by decide +kernel⟩)

private theorem p_3919 : Nat.Prime 3919 :=
  OMA.Pock.pocklington_list 3919 2 13 [(653, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_653, by decide +kernel⟩)

private theorem p_94057 : Nat.Prime 94057 :=
  OMA.Pock.pocklington_list 94057 2 18 [(3919, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3919, by decide +kernel⟩)

private theorem p_1136791005963704961126617632861 : Nat.Prime 1136791005963704961126617632861 :=
  OMA.Pock.pocklington_list 1136791005963704961126617632861 2 101 [(62966605843, 1), (94057, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_62966605843, by decide +kernel⟩
  · exact ⟨p_94057, by decide +kernel⟩)

private theorem p_5869 : Nat.Prime 5869 :=
  OMA.Pock.pocklington_list 5869 2 14 [(163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_163, by decide +kernel⟩)

private theorem p_1171 : Nat.Prime 1171 :=
  OMA.Pock.pocklington_list 1171 2 12 [(13, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_13, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_77715349493 : Nat.Prime 77715349493 :=
  OMA.Pock.pocklington_list 77715349493 2 38 [(5869, 1), (1171, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_5869, by decide +kernel⟩
  · exact ⟨p_1171, by decide +kernel⟩)

private theorem p_42924518985468691 : Nat.Prime 42924518985468691 :=
  OMA.Pock.pocklington_list 42924518985468691 2 57 [(77715349493, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_77715349493, by decide +kernel⟩)

private theorem p_22091 : Nat.Prime 22091 :=
  OMA.Pock.pocklington_list 22091 2 16 [(47, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_47, by decide +kernel⟩)

private theorem p_265093 : Nat.Prime 265093 :=
  OMA.Pock.pocklington_list 265093 2 20 [(22091, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_22091, by decide +kernel⟩)

private theorem p_400820617 : Nat.Prime 400820617 :=
  OMA.Pock.pocklington_list 400820617 2 30 [(265093, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_265093, by decide +kernel⟩)

private theorem p_121849467569 : Nat.Prime 121849467569 :=
  OMA.Pock.pocklington_list 121849467569 2 38 [(400820617, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_400820617, by decide +kernel⟩)

private theorem p_6177963932593648366115128222457462285109601507 : Nat.Prime 6177963932593648366115128222457462285109601507 :=
  OMA.Pock.pocklington_list 6177963932593648366115128222457462285109601507 2 154 [(42924518985468691, 1), (121849467569, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_42924518985468691, by decide +kernel⟩
  · exact ⟨p_121849467569, by decide +kernel⟩)

private theorem p_12682952207995208914842194642242487878819194660171539 : Nat.Prime 12682952207995208914842194642242487878819194660171539 :=
  OMA.Pock.pocklington_list 12682952207995208914842194642242487878819194660171539 2 175 [(6177963932593648366115128222457462285109601507, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_6177963932593648366115128222457462285109601507, by decide +kernel⟩)

private theorem p_16900100273993060288470916344901254394977926399922181650029695509032536148370016724031 : Nat.Prime 16900100273993060288470916344901254394977926399922181650029695509032536148370016724031 :=
  OMA.Pock.pocklington_list 16900100273993060288470916344901254394977926399922181650029695509032536148370016724031 2 285 [(12682952207995208914842194642242487878819194660171539, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_12682952207995208914842194642242487878819194660171539, by decide +kernel⟩)
theorem nthPrime_eq (n p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    OMA.S_oeis_a103794.nthPrime n = p := by
  unfold OMA.S_oeis_a103794.nthPrime
  rw [← hc, Nat.nth_count hp]
end OMA.A103794H1

theorem OMA.solution : OMA.R_oeis_a103794_R1.H1 := by
  intro n h1 h15
  interval_cases n
  · have hp : OMA.S_oeis_a103794.nthPrime 1 = 2 := OMA.A103794H1.nthPrime_eq 1 2 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 2 - (2 - 1) ^ 2 = 3 by decide +kernel]
    exact OMA.A103794H1.p_3
  · have hp : OMA.S_oeis_a103794.nthPrime 2 = 3 := OMA.A103794H1.nthPrime_eq 2 3 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 3 - (2 - 1) ^ 3 = 7 by decide +kernel]
    exact OMA.A103794H1.p_7
  · have hp : OMA.S_oeis_a103794.nthPrime 3 = 5 := OMA.A103794H1.nthPrime_eq 3 5 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 5 - (2 - 1) ^ 5 = 31 by decide +kernel]
    exact OMA.A103794H1.p_31
  · have hp : OMA.S_oeis_a103794.nthPrime 4 = 7 := OMA.A103794H1.nthPrime_eq 4 7 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 7 - (2 - 1) ^ 7 = 127 by decide +kernel]
    exact OMA.A103794H1.p_127
  · have hp : OMA.S_oeis_a103794.nthPrime 5 = 11 := OMA.A103794H1.nthPrime_eq 5 11 (by decide) (by decide)
    rw [hp]
    refine ⟨6, by decide, ?_⟩
    rw [show 6 ^ 11 - (6 - 1) ^ 11 = 313968931 by decide +kernel]
    exact OMA.A103794H1.p_313968931
  · have hp : OMA.S_oeis_a103794.nthPrime 6 = 13 := OMA.A103794H1.nthPrime_eq 6 13 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 13 - (2 - 1) ^ 13 = 8191 by decide +kernel]
    exact OMA.A103794H1.p_8191
  · have hp : OMA.S_oeis_a103794.nthPrime 7 = 17 := OMA.A103794H1.nthPrime_eq 7 17 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 17 - (2 - 1) ^ 17 = 131071 by decide +kernel]
    exact OMA.A103794H1.p_131071
  · have hp : OMA.S_oeis_a103794.nthPrime 8 = 19 := OMA.A103794H1.nthPrime_eq 8 19 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 19 - (2 - 1) ^ 19 = 524287 by decide +kernel]
    exact OMA.A103794H1.p_524287
  · have hp : OMA.S_oeis_a103794.nthPrime 9 = 23 := OMA.A103794H1.nthPrime_eq 9 23 (by decide) (by decide)
    rw [hp]
    refine ⟨6, by decide, ?_⟩
    rw [show 6 ^ 23 - (6 - 1) ^ 23 = 777809294098524691 by decide +kernel]
    exact OMA.A103794H1.p_777809294098524691
  · have hp : OMA.S_oeis_a103794.nthPrime 10 = 29 := OMA.A103794H1.nthPrime_eq 10 29 (by decide) (by decide)
    rw [hp]
    refine ⟨3, by decide, ?_⟩
    rw [show 3 ^ 29 - (3 - 1) ^ 29 = 68629840493971 by decide +kernel]
    exact OMA.A103794H1.p_68629840493971
  · have hp : OMA.S_oeis_a103794.nthPrime 11 = 31 := OMA.A103794H1.nthPrime_eq 11 31 (by decide) (by decide)
    rw [hp]
    refine ⟨2, by decide, ?_⟩
    rw [show 2 ^ 31 - (2 - 1) ^ 31 = 2147483647 by decide +kernel]
    exact OMA.A103794H1.p_2147483647
  · have hp : OMA.S_oeis_a103794.nthPrime 12 = 37 := OMA.A103794H1.nthPrime_eq 12 37 (by decide) (by decide)
    rw [hp]
    refine ⟨40, by decide, ?_⟩
    rw [show 40 ^ 37 - (40 - 1) ^ 37 = 114867606414015793728780533209145917205659365404867510184121 by decide +kernel]
    exact OMA.A103794H1.p_114867606414015793728780533209145917205659365404867510184121
  · have hp : OMA.S_oeis_a103794.nthPrime 13 = 41 := OMA.A103794H1.nthPrime_eq 13 41 (by decide) (by decide)
    rw [hp]
    refine ⟨7, by decide, ?_⟩
    rw [show 7 ^ 41 - (7 - 1) ^ 41 = 44487435359130133495783012898708551 by decide +kernel]
    exact OMA.A103794H1.p_44487435359130133495783012898708551
  · have hp : OMA.S_oeis_a103794.nthPrime 14 = 43 := OMA.A103794H1.nthPrime_eq 14 43 (by decide) (by decide)
    rw [hp]
    refine ⟨5, by decide, ?_⟩
    rw [show 5 ^ 43 - (5 - 1) ^ 43 = 1136791005963704961126617632861 by decide +kernel]
    exact OMA.A103794H1.p_1136791005963704961126617632861
  · have hp : OMA.S_oeis_a103794.nthPrime 15 = 47 := OMA.A103794H1.nthPrime_eq 15 47 (by decide) (by decide)
    rw [hp]
    refine ⟨66, by decide, ?_⟩
    rw [show 66 ^ 47 - (66 - 1) ^ 47 = 16900100273993060288470916344901254394977926399922181650029695509032536148370016724031 by decide +kernel]
    exact OMA.A103794H1.p_16900100273993060288470916344901254394977926399922181650029695509032536148370016724031
