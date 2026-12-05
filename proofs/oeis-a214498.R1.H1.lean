import OMAReductions.R_oeis_a214498_R1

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

namespace OMA.A214498H1
private theorem p_5 : Nat.Prime 5 := by decide +kernel

private theorem p_7 : Nat.Prime 7 := by decide +kernel

private theorem p_59 : Nat.Prime 59 := by decide +kernel

private theorem p_61 : Nat.Prime 61 := by decide +kernel

private theorem p_239 : Nat.Prime 239 := by decide +kernel

private theorem p_241 : Nat.Prime 241 := by decide +kernel

private theorem p_1487 : Nat.Prime 1487 := by decide +kernel

private theorem p_1489 : Nat.Prime 1489 := by decide +kernel

private theorem p_79 : Nat.Prime 79 := by decide +kernel

private theorem p_13 : Nat.Prime 13 := by decide +kernel

private theorem p_10271 : Nat.Prime 10271 :=
  OMA.Pock.pocklington_list 10271 2 15 [(79, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_79, by decide +kernel⟩
  · exact ⟨p_13, by decide +kernel⟩)

private theorem p_107 : Nat.Prime 107 := by decide +kernel

private theorem p_10273 : Nat.Prime 10273 :=
  OMA.Pock.pocklington_list 10273 2 15 [(107, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_107, by decide +kernel⟩)

private theorem p_53 : Nat.Prime 53 := by decide +kernel

private theorem p_41 : Nat.Prime 41 := by decide +kernel

private theorem p_47807 : Nat.Prime 47807 :=
  OMA.Pock.pocklington_list 47807 2 17 [(53, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_53, by decide +kernel⟩
  · exact ⟨p_41, by decide +kernel⟩)

private theorem p_83 : Nat.Prime 83 := by decide +kernel

private theorem p_2 : Nat.Prime 2 := by decide +kernel

private theorem p_47809 : Nat.Prime 47809 :=
  OMA.Pock.pocklington_list 47809 7 17 [(83, 1), (2, 6)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_83, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_1069 : Nat.Prime 1069 := by decide +kernel

private theorem p_12829 : Nat.Prime 12829 :=
  OMA.Pock.pocklington_list 12829 2 15 [(1069, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1069, by decide +kernel⟩)

private theorem p_282239 : Nat.Prime 282239 :=
  OMA.Pock.pocklington_list 282239 2 20 [(12829, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_12829, by decide +kernel⟩)

private theorem p_282241 : Nat.Prime 282241 :=
  OMA.Pock.pocklington_list 282241 13 20 [(2, 7), (7, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_7, by decide +kernel⟩)

private theorem p_43 : Nat.Prime 43 := by decide +kernel

private theorem p_19 : Nat.Prime 19 := by decide +kernel

private theorem p_171571 : Nat.Prime 171571 :=
  OMA.Pock.pocklington_list 171571 2 19 [(43, 1), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_43, by decide +kernel⟩
  · exact ⟨p_19, by decide +kernel⟩)

private theorem p_1715711 : Nat.Prime 1715711 :=
  OMA.Pock.pocklington_list 1715711 2 22 [(171571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_171571, by decide +kernel⟩)

private theorem p_1117 : Nat.Prime 1117 := by decide +kernel

private theorem p_1715713 : Nat.Prime 1715713 :=
  OMA.Pock.pocklington_list 1715713 5 22 [(1117, 1), (2, 9)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_1117, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_53089 : Nat.Prime 53089 :=
  OMA.Pock.pocklington_list 53089 19 17 [(79, 1), (2, 5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_79, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_10086911 : Nat.Prime 10086911 :=
  OMA.Pock.pocklington_list 10086911 2 25 [(53089, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53089, by decide +kernel⟩)

private theorem p_199 : Nat.Prime 199 := by decide +kernel

private theorem p_10086913 : Nat.Prime 10086913 :=
  OMA.Pock.pocklington_list 10086913 5 25 [(2, 9), (199, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_199, by decide +kernel⟩)

private theorem p_6052147 : Nat.Prime 6052147 :=
  OMA.Pock.pocklington_list 6052147 2 24 [(53089, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53089, by decide +kernel⟩)

private theorem p_60521471 : Nat.Prime 60521471 :=
  OMA.Pock.pocklington_list 60521471 2 27 [(6052147, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_6052147, by decide +kernel⟩)

private theorem p_60521473 : Nat.Prime 60521473 :=
  OMA.Pock.pocklington_list 60521473 5 27 [(2, 10), (199, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_199, by decide +kernel⟩)
end OMA.A214498H1

theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := by
  intro n hle hge
  open OMA.A214498H1 in
  interval_cases n
  · exact ⟨0, by rw [show (3 ^ 1 + 0) * 2 ^ 1 - 1 = 5 by decide]; exact p_5, by rw [show (3 ^ 1 + 0) * 2 ^ 1 + 1 = 7 by decide]; exact p_7⟩
  · exact ⟨6, by rw [show (3 ^ 2 + 6) * 2 ^ 2 - 1 = 59 by decide]; exact p_59, by rw [show (3 ^ 2 + 6) * 2 ^ 2 + 1 = 61 by decide]; exact p_61⟩
  · exact ⟨3, by rw [show (3 ^ 3 + 3) * 2 ^ 3 - 1 = 239 by decide]; exact p_239, by rw [show (3 ^ 3 + 3) * 2 ^ 3 + 1 = 241 by decide]; exact p_241⟩
  · exact ⟨12, by rw [show (3 ^ 4 + 12) * 2 ^ 4 - 1 = 1487 by decide]; exact p_1487, by rw [show (3 ^ 4 + 12) * 2 ^ 4 + 1 = 1489 by decide]; exact p_1489⟩
  · exact ⟨78, by rw [show (3 ^ 5 + 78) * 2 ^ 5 - 1 = 10271 by decide]; exact p_10271, by rw [show (3 ^ 5 + 78) * 2 ^ 5 + 1 = 10273 by decide]; exact p_10273⟩
  · exact ⟨18, by rw [show (3 ^ 6 + 18) * 2 ^ 6 - 1 = 47807 by decide]; exact p_47807, by rw [show (3 ^ 6 + 18) * 2 ^ 6 + 1 = 47809 by decide]; exact p_47809⟩
  · exact ⟨18, by rw [show (3 ^ 7 + 18) * 2 ^ 7 - 1 = 282239 by decide]; exact p_282239, by rw [show (3 ^ 7 + 18) * 2 ^ 7 + 1 = 282241 by decide]; exact p_282241⟩
  · exact ⟨141, by rw [show (3 ^ 8 + 141) * 2 ^ 8 - 1 = 1715711 by decide]; exact p_1715711, by rw [show (3 ^ 8 + 141) * 2 ^ 8 + 1 = 1715713 by decide]; exact p_1715713⟩
  · exact ⟨18, by rw [show (3 ^ 9 + 18) * 2 ^ 9 - 1 = 10086911 by decide]; exact p_10086911, by rw [show (3 ^ 9 + 18) * 2 ^ 9 + 1 = 10086913 by decide]; exact p_10086913⟩
  · exact ⟨54, by rw [show (3 ^ 10 + 54) * 2 ^ 10 - 1 = 60521471 by decide]; exact p_60521471, by rw [show (3 ^ 10 + 54) * 2 ^ 10 + 1 = 60521473 by decide]; exact p_60521473⟩
