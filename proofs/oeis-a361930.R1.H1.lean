import OMAReductions.R_oeis_a361930_R1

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

namespace OMA.A361930H1
private theorem p_2 : Nat.Prime 2 := by decide +kernel

private theorem p_3 : Nat.Prime 3 := by decide +kernel

private theorem p_5 : Nat.Prime 5 := by decide +kernel

private theorem p_7 : Nat.Prime 7 := by decide +kernel

private theorem p_13 : Nat.Prime 13 := by decide +kernel

private theorem p_23 : Nat.Prime 23 := by decide +kernel

private theorem p_43 : Nat.Prime 43 := by decide +kernel

private theorem p_47 : Nat.Prime 47 := by decide +kernel

private theorem p_17 : Nat.Prime 17 := by decide +kernel

private theorem p_613 : Nat.Prime 613 :=
  OMA.Pock.pocklington_list 613 2 11 [(17, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_17, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_11 : Nat.Prime 11 := by decide +kernel

private theorem p_199 : Nat.Prime 199 :=
  OMA.Pock.pocklington_list 199 2 9 [(11, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_11, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_2389 : Nat.Prime 2389 :=
  OMA.Pock.pocklington_list 2389 2 13 [(199, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_199, by decide +kernel⟩)

private theorem p_53 : Nat.Prime 53 := by decide +kernel

private theorem p_14629 : Nat.Prime 14629 :=
  OMA.Pock.pocklington_list 14629 2 15 [(53, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_53, by decide +kernel⟩
  · exact ⟨p_23, by decide +kernel⟩)

private theorem p_61 : Nat.Prime 61 := by decide +kernel

private theorem p_28549 : Nat.Prime 28549 :=
  OMA.Pock.pocklington_list 28549 2 16 [(61, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_61, by decide +kernel⟩
  · exact ⟨p_13, by decide +kernel⟩)

private theorem p_97 : Nat.Prime 97 := by decide +kernel

private theorem p_83227 : Nat.Prime 83227 :=
  OMA.Pock.pocklington_list 83227 2 18 [(97, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_97, by decide +kernel⟩
  · exact ⟨p_13, by decide +kernel⟩)

private theorem p_241 : Nat.Prime 241 :=
  OMA.Pock.pocklington_list 241 7 9 [(2, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_4339 : Nat.Prime 4339 :=
  OMA.Pock.pocklington_list 4339 2 14 [(241, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_241, by decide +kernel⟩)

private theorem p_130171 : Nat.Prime 130171 :=
  OMA.Pock.pocklington_list 130171 2 18 [(4339, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_4339, by decide +kernel⟩)

private theorem p_31 : Nat.Prime 31 := by decide +kernel

private theorem p_1427 : Nat.Prime 1427 :=
  OMA.Pock.pocklington_list 1427 2 12 [(31, 1), (23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_31, by decide +kernel⟩
  · exact ⟨p_23, by decide +kernel⟩)

private theorem p_19979 : Nat.Prime 19979 :=
  OMA.Pock.pocklington_list 19979 2 16 [(1427, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1427, by decide +kernel⟩)

private theorem p_279707 : Nat.Prime 279707 :=
  OMA.Pock.pocklington_list 279707 2 20 [(19979, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_19979, by decide +kernel⟩)

private theorem p_707131 : Nat.Prime 707131 :=
  OMA.Pock.pocklington_list 707131 5 21 [(3, 6), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_3, by decide +kernel⟩
  · exact ⟨p_97, by decide +kernel⟩)

private theorem p_251 : Nat.Prime 251 :=
  OMA.Pock.pocklington_list 251 3 9 [(5, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5, by decide +kernel⟩)

private theorem p_503 : Nat.Prime 503 :=
  OMA.Pock.pocklington_list 503 2 10 [(251, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_251, by decide +kernel⟩)

private theorem p_923509 : Nat.Prime 923509 :=
  OMA.Pock.pocklington_list 923509 2 21 [(503, 1), (3, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_503, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_173 : Nat.Prime 173 :=
  OMA.Pock.pocklington_list 173 2 9 [(43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_43, by decide +kernel⟩)

private theorem p_347 : Nat.Prime 347 :=
  OMA.Pock.pocklington_list 347 2 10 [(173, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_173, by decide +kernel⟩)

private theorem p_31231 : Nat.Prime 31231 :=
  OMA.Pock.pocklington_list 31231 2 16 [(347, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_347, by decide +kernel⟩)

private theorem p_312311 : Nat.Prime 312311 :=
  OMA.Pock.pocklington_list 312311 2 20 [(31231, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_31231, by decide +kernel⟩)

private theorem p_1873867 : Nat.Prime 1873867 :=
  OMA.Pock.pocklington_list 1873867 2 22 [(312311, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_312311, by decide +kernel⟩)

private theorem p_37 : Nat.Prime 37 := by decide +kernel

private theorem p_1481 : Nat.Prime 1481 :=
  OMA.Pock.pocklington_list 1481 3 12 [(37, 1), (2, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_37, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_2825749 : Nat.Prime 2825749 :=
  OMA.Pock.pocklington_list 2825749 2 23 [(1481, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_1481, by decide +kernel⟩
  · exact ⟨p_53, by decide +kernel⟩)

private theorem p_113 : Nat.Prime 113 :=
  OMA.Pock.pocklington_list 113 3 8 [(2, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_227 : Nat.Prime 227 :=
  OMA.Pock.pocklington_list 227 2 9 [(113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_113, by decide +kernel⟩)

private theorem p_569771 : Nat.Prime 569771 :=
  OMA.Pock.pocklington_list 569771 2 21 [(251, 1), (227, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_251, by decide +kernel⟩
  · exact ⟨p_227, by decide +kernel⟩)

private theorem p_3418627 : Nat.Prime 3418627 :=
  OMA.Pock.pocklington_list 3418627 2 23 [(569771, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_569771, by decide +kernel⟩)

private theorem p_19 : Nat.Prime 19 := by decide +kernel

private theorem p_2129 : Nat.Prime 2129 :=
  OMA.Pock.pocklington_list 2129 3 13 [(19, 1), (2, 4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_19, by decide +kernel⟩
  · exact ⟨p_2, by decide +kernel⟩)

private theorem p_191 : Nat.Prime 191 :=
  OMA.Pock.pocklington_list 191 2 9 [(19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_19, by decide +kernel⟩)

private theorem p_4879669 : Nat.Prime 4879669 :=
  OMA.Pock.pocklington_list 4879669 2 24 [(2129, 1), (191, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2129, by decide +kernel⟩
  · exact ⟨p_191, by decide +kernel⟩)

private theorem p_971 : Nat.Prime 971 :=
  OMA.Pock.pocklington_list 971 2 11 [(97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_97, by decide +kernel⟩)

private theorem p_239 : Nat.Prime 239 :=
  OMA.Pock.pocklington_list 239 2 9 [(17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_17, by decide +kernel⟩)

private theorem p_7890347 : Nat.Prime 7890347 :=
  OMA.Pock.pocklington_list 7890347 2 24 [(971, 1), (239, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_971, by decide +kernel⟩
  · exact ⟨p_239, by decide +kernel⟩)

private theorem p_829 : Nat.Prime 829 :=
  OMA.Pock.pocklington_list 829 2 11 [(23, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_23, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_288493 : Nat.Prime 288493 :=
  OMA.Pock.pocklington_list 288493 2 20 [(829, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_829, by decide +kernel⟩)

private theorem p_12116707 : Nat.Prime 12116707 :=
  OMA.Pock.pocklington_list 12116707 2 25 [(288493, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_288493, by decide +kernel⟩)

private theorem p_353 : Nat.Prime 353 :=
  OMA.Pock.pocklington_list 353 3 10 [(2, 5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2, by decide +kernel⟩)

private theorem p_53657 : Nat.Prime 53657 :=
  OMA.Pock.pocklington_list 53657 2 17 [(353, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_353, by decide +kernel⟩)

private theorem p_13843507 : Nat.Prime 13843507 :=
  OMA.Pock.pocklington_list 13843507 2 25 [(53657, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53657, by decide +kernel⟩)

private theorem p_571 : Nat.Prime 571 :=
  OMA.Pock.pocklington_list 571 3 11 [(19, 1), (5, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_19, by decide +kernel⟩
  · exact ⟨p_5, by decide +kernel⟩)

private theorem p_5711 : Nat.Prime 5711 :=
  OMA.Pock.pocklington_list 5711 2 14 [(571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_571, by decide +kernel⟩)

private theorem p_11423 : Nat.Prime 11423 :=
  OMA.Pock.pocklington_list 11423 2 15 [(5711, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5711, by decide +kernel⟩)

private theorem p_68539 : Nat.Prime 68539 :=
  OMA.Pock.pocklington_list 68539 2 18 [(11423, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_11423, by decide +kernel⟩)

private theorem p_20150467 : Nat.Prime 20150467 :=
  OMA.Pock.pocklington_list 20150467 2 26 [(68539, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_68539, by decide +kernel⟩)

private theorem p_4231 : Nat.Prime 4231 :=
  OMA.Pock.pocklington_list 4231 2 14 [(47, 1), (3, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_47, by decide +kernel⟩
  · exact ⟨p_3, by decide +kernel⟩)

private theorem p_25411387 : Nat.Prime 25411387 :=
  OMA.Pock.pocklington_list 25411387 2 26 [(4231, 1), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_4231, by decide +kernel⟩
  · exact ⟨p_13, by decide +kernel⟩)

private theorem p_1301 : Nat.Prime 1301 :=
  OMA.Pock.pocklington_list 1301 2 12 [(5, 2), (13, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_5, by decide +kernel⟩
  · exact ⟨p_13, by decide +kernel⟩)

private theorem p_107 : Nat.Prime 107 :=
  OMA.Pock.pocklington_list 107 2 8 [(53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_53, by decide +kernel⟩)

private theorem p_28398229 : Nat.Prime 28398229 :=
  OMA.Pock.pocklington_list 28398229 2 26 [(1301, 1), (107, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_1301, by decide +kernel⟩
  · exact ⟨p_107, by decide +kernel⟩)

private theorem p_3469 : Nat.Prime 3469 :=
  OMA.Pock.pocklington_list 3469 2 13 [(17, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_17, by decide +kernel⟩)

private theorem p_2782139 : Nat.Prime 2782139 :=
  OMA.Pock.pocklington_list 2782139 2 23 [(3469, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_3469, by decide +kernel⟩)

private theorem p_38949947 : Nat.Prime 38949947 :=
  OMA.Pock.pocklington_list 38949947 2 27 [(2782139, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_2782139, by decide +kernel⟩)

private theorem p_47458027 : Nat.Prime 47458027 :=
  OMA.Pock.pocklington_list 47458027 2 27 [(353, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_353, by decide +kernel⟩
  · exact ⟨p_97, by decide +kernel⟩)

private theorem p_5281 : Nat.Prime 5281 :=
  OMA.Pock.pocklington_list 5281 7 14 [(2, 5), (11, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p_2, by decide +kernel⟩
  · exact ⟨p_11, by decide +kernel⟩)

private theorem p_31687 : Nat.Prime 31687 :=
  OMA.Pock.pocklington_list 31687 2 16 [(5281, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_5281, by decide +kernel⟩)

private theorem p_10456711 : Nat.Prime 10456711 :=
  OMA.Pock.pocklington_list 10456711 2 25 [(31687, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_31687, by decide +kernel⟩)

private theorem p_62740267 : Nat.Prime 62740267 :=
  OMA.Pock.pocklington_list 62740267 2 27 [(10456711, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_10456711, by decide +kernel⟩)

private theorem p_139 : Nat.Prime 139 :=
  OMA.Pock.pocklington_list 139 2 9 [(23, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_23, by decide +kernel⟩)

private theorem p_1669 : Nat.Prime 1669 :=
  OMA.Pock.pocklington_list 1669 2 12 [(139, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_139, by decide +kernel⟩)

private theorem p_16691 : Nat.Prime 16691 :=
  OMA.Pock.pocklington_list 16691 2 16 [(1669, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_1669, by decide +kernel⟩)

private theorem p_433967 : Nat.Prime 433967 :=
  OMA.Pock.pocklington_list 433967 2 20 [(16691, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_16691, by decide +kernel⟩)

private theorem p_88529269 : Nat.Prime 88529269 :=
  OMA.Pock.pocklington_list 88529269 2 28 [(433967, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨p_433967, by decide +kernel⟩)
end OMA.A361930H1

theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  intro P hle hP h5
  open OMA.A361930H1 in
  interval_cases P
  · exact ⟨613, 2, 2, p_613, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨2389, 2, 2, p_2389, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨14629, 2, 2, p_14629, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨28549, 2, 2, p_28549, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨83227, 13, 5, p_83227, p_13, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨130171, 5, 5, p_130171, p_5, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨279707, 3, 5, p_279707, p_3, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨707131, 5, 5, p_707131, p_5, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨923509, 2, 2, p_923509, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨1873867, 13, 5, p_1873867, p_13, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨2825749, 2, 2, p_2825749, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨3418627, 7, 5, p_3418627, p_7, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨4879669, 2, 2, p_4879669, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨7890347, 3, 5, p_7890347, p_3, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨12116707, 23, 5, p_12116707, p_23, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨13843507, 47, 5, p_13843507, p_47, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨20150467, 23, 5, p_20150467, p_23, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨25411387, 13, 5, p_25411387, p_13, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact ⟨28398229, 2, 2, p_28398229, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨38949947, 3, 5, p_38949947, p_3, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨47458027, 13, 5, p_47458027, p_13, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨62740267, 43, 5, p_62740267, p_43, p_5, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact ⟨88529269, 2, 2, p_88529269, p_2, p_2, by decide⟩
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
  · exact absurd hP (by decide)
