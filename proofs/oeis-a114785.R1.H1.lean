import OMAReductions.R_oeis_a114785_R1

-- Step oeis-a114785.R1.H1: for each n up to 100 an explicit k such that k digits 3 followed by prime(n) is prime.
-- Credit: @vadimloginov
-- Primality by Pocklington certificates (entries (q, e, a)) checked by kernel evaluation of a modular
-- exponentiation proved correct below; prime(n) is identified through Nat.count.

namespace OMA.WA114785

/-- Modular exponentiation by repeated squaring, structurally recursive on a fuel argument. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, Nat.ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

lemma order_step {r : ℕ} [Fact r.Prime] (a : ZMod r) {n q k : ℕ} (hq : q.Prime)
    (h1 : a ^ n = 1) (h2 : a ^ (n / q) ≠ 1) (hk : q ^ k ∣ n) : q ^ k ∣ r - 1 := by
  have hd : orderOf a ∣ n := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨m, hm⟩ := hd
  have hqm : ¬ q ∣ m := by
    rintro ⟨m', rfl⟩
    apply h2
    have : n / q = orderOf a * m' := by
      rw [hm, ← mul_assoc, mul_comm (orderOf a) q, mul_assoc]
      exact Nat.mul_div_cancel_left _ hq.pos
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  have hco : Nat.Coprime (q ^ k) m := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  have hdo : q ^ k ∣ orderOf a := hco.dvd_of_dvd_mul_right (hm ▸ hk)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h2
    · rw [zero_pow (by omega)] at h1
      exact zero_ne_one h1
  exact hdo.trans (ZMod.orderOf_dvd_card_sub_one ha0)

/-- Pocklington criterion. -/
theorem pock (N F : ℕ) (hN : 1 < N) (hF : F ∣ N - 1) (hlt : N < F * F)
    (hw : ∀ q, q.Prime → q ∣ F → ∃ a y : ℕ, a ^ (N - 1) ≡ 1 [MOD N] ∧
      y ≡ a ^ ((N - 1) / q) [MOD N] ∧ Nat.gcd (y + (N - 1)) N = 1) : N.Prime := by
  by_contra hnp
  have hr : (N.minFac).Prime := Nat.minFac_prime (by omega)
  have hrN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  set r := N.minFac with hrdef
  have : Fact r.Prime := ⟨hr⟩
  have hFr : F ∣ r - 1 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp
    have hpF : p ∣ F := (dvd_pow_self p (by omega)).trans hpk
    obtain ⟨a, y, h1, h2, h3⟩ := hw p hp hpF
    have e1 : ((a : ZMod r)) ^ (N - 1) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h1.of_dvd hrN)
      simpa using this
    have e2 : ((a : ZMod r)) ^ ((N - 1) / p) ≠ 1 := by
      intro hc
      have hy : ((y : ℕ) : ZMod r) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h2.of_dvd hrN)
        simpa [hc] using this
      have hN0 : ((N : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hrN
      have hz : ((y + (N - 1) : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), hy, hN0]
        simp
      have hdv : r ∣ y + (N - 1) := (ZMod.natCast_eq_zero_iff _ _).1 hz
      have : r ∣ 1 := h3 ▸ Nat.dvd_gcd hdv hrN
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    exact order_step _ hp e1 e2 (hpk.trans hF)
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : F ≤ r - 1 := Nat.le_of_dvd hr1 hFr
  have : F * F < r * r := Nat.mul_lt_mul'' (by omega) (by omega)
  nlinarith [hsq]

/-- Certificate check: entries are `(q, e, a)`; the factored part is `F = ∏ q ^ e`. -/
def chk (N : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (1 < N) && decide (N < 2 ^ 400) &&
    ((N - 1) % (ws.map fun w => w.1 ^ w.2.1).prod == 0) &&
    decide (N < (ws.map fun w => w.1 ^ w.2.1).prod * (ws.map fun w => w.1 ^ w.2.1).prod) &&
    ws.all fun w => (pm N 400 w.2.2 (N - 1) 1 == 1) &&
      (Nat.gcd (pm N 400 w.2.2 ((N - 1) / w.1) 1 + (N - 1)) N == 1)

theorem chk_prime (N : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : chk N ws = true)
    (hp : ∀ w ∈ ws, w.1.Prime) : N.Prime := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hN, hb⟩, hF⟩, hlt⟩, hall⟩ := h
  refine pock N _ hN (Nat.dvd_of_mod_eq_zero hF) hlt ?_
  intro q hq hqF
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hqF
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  have hqw : q = w.1 := (Nat.prime_dvd_prime_iff_eq hq (hp w hw)).1 (hq.dvd_of_dvd_pow hqx)
  subst hqw
  obtain ⟨c1, c2⟩ := hall w hw
  have hlt1 : N - 1 < 2 ^ 400 := by omega
  have hlt2 : (N - 1) / w.1 < 2 ^ 400 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
  refine ⟨w.2.2, pm N 400 w.2.2 ((N - 1) / w.1) 1, ?_, ?_, ?_⟩
  · have := pm_spec N 400 w.2.2 (N - 1) 1 hlt1
    rw [c1, one_mul] at this
    exact this.symm
  · have := pm_spec N 400 w.2.2 ((N - 1) / w.1) 1 hlt2
    rw [one_mul] at this
    exact this
  · exact c2

/-- Decimal digits, structurally recursive on fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif n == 0 then [] else (n % 10) :: dg f (n / 10)

lemma dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by simpa using hn
            subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hn; exact hn
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ← ih _ hlt]
      have hb : (n == 0) = false := by simpa using h0
      show (bif n == 0 then [] else _) = _
      rw [hb]; rfl


lemma hp (n k p N : ℕ) (hk : 1 ≤ k) (hpr : p.Prime) (hc : Nat.count Nat.Prime p = n - 1)
    (hlt : p < 10 ^ 5) (hN : 3 * ((10 ^ k - 1) / 9) * 10 ^ (dg 5 p).length + p = N) (hNp : N.Prime) :
    OMA.S_oeis_a114785.HasPrime n := by
  refine ⟨k, hk, ?_⟩
  unfold OMA.S_oeis_a114785.prefixed OMA.S_oeis_a114785.prime
  rw [← hc, Nat.nth_count hpr, ← dg_eq 5 p hlt, hN]
  exact hNp

theorem pr0 : Nat.Prime 2 := Nat.prime_two
theorem pr1 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 5 := by norm_num
theorem pr3 : Nat.Prime 7 := by norm_num
theorem pr4 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 13 := by norm_num
theorem pr6 : Nat.Prime 17 := by norm_num
theorem pr7 : Nat.Prime 19 := by norm_num
theorem pr8 : Nat.Prime 23 := by norm_num
theorem pr9 : Nat.Prime 29 := by norm_num
theorem pr10 : Nat.Prime 31 := by norm_num
theorem pr11 : Nat.Prime 37 := by norm_num
theorem pr12 : Nat.Prime 41 := by norm_num
theorem pr13 : Nat.Prime 43 := by norm_num
theorem pr14 : Nat.Prime 47 := by norm_num
theorem pr15 : Nat.Prime 53 := by norm_num
theorem pr16 : Nat.Prime 59 := by norm_num
theorem pr17 : Nat.Prime 61 := by norm_num
theorem pr18 : Nat.Prime 67 := by norm_num
theorem pr19 : Nat.Prime 71 := by norm_num
theorem pr20 : Nat.Prime 73 := by norm_num
theorem pr21 : Nat.Prime 79 := by norm_num
theorem pr22 : Nat.Prime 83 := by norm_num
theorem pr23 : Nat.Prime 89 := by norm_num
theorem pr24 : Nat.Prime 97 := by norm_num
theorem pr25 : Nat.Prime 101 := by norm_num
theorem pr26 : Nat.Prime 103 := by norm_num
theorem pr27 : Nat.Prime 107 := by norm_num
theorem pr28 : Nat.Prime 109 := by norm_num
theorem pr29 : Nat.Prime 113 := by norm_num
theorem pr30 : Nat.Prime 127 := by norm_num
theorem pr31 : Nat.Prime 131 := by norm_num
theorem pr32 : Nat.Prime 137 := by norm_num
theorem pr33 : Nat.Prime 139 := by norm_num
theorem pr34 : Nat.Prime 149 := by norm_num
theorem pr35 : Nat.Prime 151 := by norm_num
theorem pr36 : Nat.Prime 157 := by norm_num
theorem pr37 : Nat.Prime 163 := by norm_num
theorem pr38 : Nat.Prime 167 := by norm_num
theorem pr39 : Nat.Prime 173 := by norm_num
theorem pr40 : Nat.Prime 179 := by norm_num
theorem pr41 : Nat.Prime 181 := by norm_num
theorem pr42 : Nat.Prime 191 := by norm_num
theorem pr43 : Nat.Prime 193 := by norm_num
theorem pr44 : Nat.Prime 197 := by norm_num
theorem pr45 : Nat.Prime 199 := by norm_num
theorem pr46 : Nat.Prime 211 := by norm_num
theorem pr47 : Nat.Prime 223 := by norm_num
theorem pr48 : Nat.Prime 227 := by norm_num
theorem pr49 : Nat.Prime 229 := by norm_num
theorem pr50 : Nat.Prime 233 := by norm_num
theorem pr51 : Nat.Prime 239 := by norm_num
theorem pr52 : Nat.Prime 241 := by norm_num
theorem pr53 : Nat.Prime 251 := by norm_num
theorem pr54 : Nat.Prime 257 := by norm_num
theorem pr55 : Nat.Prime 263 := by norm_num
theorem pr56 : Nat.Prime 269 := by norm_num
theorem pr57 : Nat.Prime 271 := by norm_num
theorem pr58 : Nat.Prime 277 := by norm_num
theorem pr59 : Nat.Prime 281 := by norm_num
theorem pr60 : Nat.Prime 283 := by norm_num
theorem pr61 : Nat.Prime 293 := by norm_num
theorem pr62 : Nat.Prime 307 := by norm_num
theorem pr63 : Nat.Prime 311 := by norm_num
theorem pr64 : Nat.Prime 313 := by norm_num
theorem pr65 : Nat.Prime 317 := by norm_num
theorem pr66 : Nat.Prime 331 := by norm_num
theorem pr67 : Nat.Prime 337 := by norm_num
theorem pr68 : Nat.Prime 347 := by norm_num
theorem pr69 : Nat.Prime 349 := by norm_num
theorem pr70 : Nat.Prime 353 := by norm_num
theorem pr71 : Nat.Prime 359 := by norm_num
theorem pr72 : Nat.Prime 367 := by norm_num
theorem pr73 : Nat.Prime 373 := by norm_num
theorem pr74 : Nat.Prime 379 := by norm_num
theorem pr75 : Nat.Prime 383 := by norm_num
theorem pr76 : Nat.Prime 389 := by norm_num
theorem pr77 : Nat.Prime 397 := by norm_num
theorem pr78 : Nat.Prime 401 :=
  chk_prime _ [(5, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr2])
theorem pr79 : Nat.Prime 409 :=
  chk_prime _ [(17, 1, 2), (2, 3, 7)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr0])
theorem pr80 : Nat.Prime 419 :=
  chk_prime _ [(19, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr7, pr4])
theorem pr81 : Nat.Prime 421 :=
  chk_prime _ [(7, 1, 2), (5, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr3, pr2])
theorem pr82 : Nat.Prime 431 :=
  chk_prime _ [(43, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr13])
theorem pr83 : Nat.Prime 433 :=
  chk_prime _ [(3, 3, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr1])
theorem pr84 : Nat.Prime 439 :=
  chk_prime _ [(73, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr20])
theorem pr85 : Nat.Prime 443 :=
  chk_prime _ [(17, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr5])
theorem pr86 : Nat.Prime 449 :=
  chk_prime _ [(2, 6, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr87 : Nat.Prime 457 :=
  chk_prime _ [(19, 1, 2), (2, 3, 5)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr7, pr0])
theorem pr88 : Nat.Prime 461 :=
  chk_prime _ [(23, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr8])
theorem pr89 : Nat.Prime 463 :=
  chk_prime _ [(11, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr4, pr3])
theorem pr90 : Nat.Prime 467 :=
  chk_prime _ [(233, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr50])
theorem pr91 : Nat.Prime 479 :=
  chk_prime _ [(239, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr51])
theorem pr92 : Nat.Prime 487 :=
  chk_prime _ [(3, 5, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr1])
theorem pr93 : Nat.Prime 491 :=
  chk_prime _ [(7, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr3])
theorem pr94 : Nat.Prime 499 :=
  chk_prime _ [(83, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr22])
theorem pr95 : Nat.Prime 503 :=
  chk_prime _ [(251, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr53])
theorem pr96 : Nat.Prime 509 :=
  chk_prime _ [(127, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr30])
theorem pr97 : Nat.Prime 521 :=
  chk_prime _ [(13, 1, 2), (2, 3, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr5, pr0])
theorem pr98 : Nat.Prime 523 :=
  chk_prime _ [(29, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr9])
theorem pr99 : Nat.Prime 541 :=
  chk_prime _ [(3, 3, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr1])
theorem pr100 : Nat.Prime 557 :=
  chk_prime _ [(139, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr33])
theorem pr101 : Nat.Prime 571 :=
  chk_prime _ [(19, 1, 2), (5, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr7, pr2])
theorem pr102 : Nat.Prime 577 :=
  chk_prime _ [(2, 6, 5)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr103 : Nat.Prime 631 :=
  chk_prime _ [(3, 2, 2), (7, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr1, pr3])
theorem pr104 : Nat.Prime 641 :=
  chk_prime _ [(2, 7, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr105 : Nat.Prime 643 :=
  chk_prime _ [(107, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr27])
theorem pr106 : Nat.Prime 653 :=
  chk_prime _ [(163, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr37])
theorem pr107 : Nat.Prime 877 :=
  chk_prime _ [(73, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr20])
theorem pr108 : Nat.Prime 881 :=
  chk_prime _ [(2, 4, 3), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr0, pr4])
theorem pr109 : Nat.Prime 1213 :=
  chk_prime _ [(101, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr25])
theorem pr110 : Nat.Prime 1381 :=
  chk_prime _ [(23, 1, 2), (5, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr2])
theorem pr111 : Nat.Prime 1409 :=
  chk_prime _ [(2, 7, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr112 : Nat.Prime 1583 :=
  chk_prime _ [(113, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr29])
theorem pr113 : Nat.Prime 1609 :=
  chk_prime _ [(67, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr18])
theorem pr114 : Nat.Prime 1733 :=
  chk_prime _ [(433, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr83])
theorem pr115 : Nat.Prime 1747 :=
  chk_prime _ [(97, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr24])
theorem pr116 : Nat.Prime 1811 :=
  chk_prime _ [(181, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr41])
theorem pr117 : Nat.Prime 2069 :=
  chk_prime _ [(47, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr14])
theorem pr118 : Nat.Prime 2381 :=
  chk_prime _ [(17, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr3])
theorem pr119 : Nat.Prime 2393 :=
  chk_prime _ [(23, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr5])
theorem pr120 : Nat.Prime 2819 :=
  chk_prime _ [(1409, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr111])
theorem pr121 : Nat.Prime 3109 :=
  chk_prime _ [(37, 1, 2), (7, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr3])
theorem pr122 : Nat.Prime 3137 :=
  chk_prime _ [(2, 6, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr123 : Nat.Prime 3163 :=
  chk_prime _ [(31, 1, 2), (17, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr10, pr6])
theorem pr124 : Nat.Prime 3167 :=
  chk_prime _ [(1583, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr112])
theorem pr125 : Nat.Prime 3181 :=
  chk_prime _ [(53, 1, 2), (5, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr15, pr2])
theorem pr126 : Nat.Prime 3191 :=
  chk_prime _ [(29, 1, 3), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr9, pr4])
theorem pr127 : Nat.Prime 3229 :=
  chk_prime _ [(269, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr56])
theorem pr128 : Nat.Prime 3251 :=
  chk_prime _ [(5, 3, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr2])
theorem pr129 : Nat.Prime 3257 :=
  chk_prime _ [(37, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr4])
theorem pr130 : Nat.Prime 3271 :=
  chk_prime _ [(109, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr28])
theorem pr131 : Nat.Prime 3299 :=
  chk_prime _ [(97, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr24])
theorem pr132 : Nat.Prime 3307 :=
  chk_prime _ [(29, 1, 2), (19, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr9, pr7])
theorem pr133 : Nat.Prime 3313 :=
  chk_prime _ [(23, 1, 2), (2, 4, 5)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr0])
theorem pr134 : Nat.Prime 3319 :=
  chk_prime _ [(79, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr21])
theorem pr135 : Nat.Prime 3323 :=
  chk_prime _ [(151, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr35])
theorem pr136 : Nat.Prime 3329 :=
  chk_prime _ [(2, 8, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr137 : Nat.Prime 3331 :=
  chk_prime _ [(37, 1, 2), (3, 2, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr11, pr1])
theorem pr138 : Nat.Prime 3343 :=
  chk_prime _ [(557, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr100])
theorem pr139 : Nat.Prime 3347 :=
  chk_prime _ [(239, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr51])
theorem pr140 : Nat.Prime 3359 :=
  chk_prime _ [(73, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr20])
theorem pr141 : Nat.Prime 3361 :=
  chk_prime _ [(2, 5, 11), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr0, pr3])
theorem pr142 : Nat.Prime 3371 :=
  chk_prime _ [(337, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr67])
theorem pr143 : Nat.Prime 3373 :=
  chk_prime _ [(281, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr59])
theorem pr144 : Nat.Prime 3389 :=
  chk_prime _ [(11, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr4])
theorem pr145 : Nat.Prime 3433 :=
  chk_prime _ [(13, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr5, pr4])
theorem pr146 : Nat.Prime 3449 :=
  chk_prime _ [(431, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr82])
theorem pr147 : Nat.Prime 3457 :=
  chk_prime _ [(2, 7, 5)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr148 : Nat.Prime 3461 :=
  chk_prime _ [(173, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr39])
theorem pr149 : Nat.Prime 3463 :=
  chk_prime _ [(577, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr102])
theorem pr150 : Nat.Prime 3467 :=
  chk_prime _ [(1733, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr114])
theorem pr151 : Nat.Prime 3491 :=
  chk_prime _ [(349, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr69])
theorem pr152 : Nat.Prime 3499 :=
  chk_prime _ [(53, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr15, pr4])
theorem pr153 : Nat.Prime 3541 :=
  chk_prime _ [(59, 1, 2), (5, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr16, pr2])
theorem pr154 : Nat.Prime 3547 :=
  chk_prime _ [(197, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr44])
theorem pr155 : Nat.Prime 3847 :=
  chk_prime _ [(641, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr104])
theorem pr156 : Nat.Prime 4139 :=
  chk_prime _ [(2069, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr117])
theorem pr157 : Nat.Prime 4229 :=
  chk_prime _ [(151, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr35])
theorem pr158 : Nat.Prime 4271 :=
  chk_prime _ [(61, 1, 2), (7, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr17, pr3])
theorem pr159 : Nat.Prime 4759 :=
  chk_prime _ [(61, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr17, pr5])
theorem pr160 : Nat.Prime 5051 :=
  chk_prime _ [(101, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr25])
theorem pr161 : Nat.Prime 5581 :=
  chk_prime _ [(31, 1, 2), (3, 2, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr10, pr1])
theorem pr162 : Nat.Prime 5953 :=
  chk_prime _ [(2, 6, 5), (31, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr0, pr10])
theorem pr163 : Nat.Prime 6337 :=
  chk_prime _ [(2, 6, 5), (11, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr0, pr4])
theorem pr164 : Nat.Prime 6599 :=
  chk_prime _ [(3299, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr131])
theorem pr165 : Nat.Prime 8287 :=
  chk_prime _ [(1381, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr110])
theorem pr166 : Nat.Prime 8329 :=
  chk_prime _ [(347, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr68])
theorem pr167 : Nat.Prime 8681 :=
  chk_prime _ [(31, 1, 2), (2, 3, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr10, pr0])
theorem pr168 : Nat.Prime 10753 :=
  chk_prime _ [(2, 9, 5)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr0])
theorem pr169 : Nat.Prime 11503 :=
  chk_prime _ [(3, 4, 2), (71, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr1, pr19])
theorem pr170 : Nat.Prime 13883 :=
  chk_prime _ [(631, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr103])
theorem pr171 : Nat.Prime 16553 :=
  chk_prime _ [(2069, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr117])
theorem pr172 : Nat.Prime 19891 :=
  chk_prime _ [(17, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr5])
theorem pr173 : Nat.Prime 23813 :=
  chk_prime _ [(5953, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr162])
theorem pr174 : Nat.Prime 27773 :=
  chk_prime _ [(131, 1, 2), (53, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr31, pr15])
theorem pr175 : Nat.Prime 33107 :=
  chk_prime _ [(16553, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr171])
theorem pr176 : Nat.Prime 33113 :=
  chk_prime _ [(4139, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr156])
theorem pr177 : Nat.Prime 33149 :=
  chk_prime _ [(8287, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr165])
theorem pr178 : Nat.Prime 33151 :=
  chk_prime _ [(5, 2, 2), (17, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr2, pr6])
theorem pr179 : Nat.Prime 33179 :=
  chk_prime _ [(313, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr64])
theorem pr180 : Nat.Prime 33199 :=
  chk_prime _ [(503, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr95])
theorem pr181 : Nat.Prime 33211 :=
  chk_prime _ [(3, 4, 2), (41, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr1, pr12])
theorem pr182 : Nat.Prime 33223 :=
  chk_prime _ [(113, 1, 2), (7, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr29, pr3])
theorem pr183 : Nat.Prime 33311 :=
  chk_prime _ [(3331, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr137])
theorem pr184 : Nat.Prime 33317 :=
  chk_prime _ [(8329, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr166])
theorem pr185 : Nat.Prime 33349 :=
  chk_prime _ [(397, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr77])
theorem pr186 : Nat.Prime 33353 :=
  chk_prime _ [(379, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr74])
theorem pr187 : Nat.Prime 33409 :=
  chk_prime _ [(2, 7, 7), (29, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr0, pr9])
theorem pr188 : Nat.Prime 33479 :=
  chk_prime _ [(881, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr108])
theorem pr189 : Nat.Prime 33487 :=
  chk_prime _ [(5581, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr161])
theorem pr190 : Nat.Prime 33503 :=
  chk_prime _ [(2393, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr119])
theorem pr191 : Nat.Prime 33521 :=
  chk_prime _ [(419, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr80])
theorem pr192 : Nat.Prime 40591 :=
  chk_prime _ [(41, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr12, pr4])
theorem pr193 : Nat.Prime 55547 :=
  chk_prime _ [(27773, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr174])
theorem pr194 : Nat.Prime 83299 :=
  chk_prime _ [(13883, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr170])
theorem pr195 : Nat.Prime 150151 :=
  chk_prime _ [(5, 2, 2), (13, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr2, pr5, pr4])
theorem pr196 : Nat.Prime 166613 :=
  chk_prime _ [(1811, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr116])
theorem pr197 : Nat.Prime 208333 :=
  chk_prime _ [(643, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr105])
theorem pr198 : Nat.Prime 333101 :=
  chk_prime _ [(3331, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr137])
theorem pr199 : Nat.Prime 333103 :=
  chk_prime _ [(103, 1, 2), (7, 2, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr26, pr3])
theorem pr200 : Nat.Prime 333131 :=
  chk_prime _ [(4759, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr159])
theorem pr201 : Nat.Prime 333139 :=
  chk_prime _ [(4271, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr158])
theorem pr202 : Nat.Prime 333197 :=
  chk_prime _ [(83299, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr194])
theorem pr203 : Nat.Prime 333227 :=
  chk_prime _ [(166613, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr196])
theorem pr204 : Nat.Prime 333233 :=
  chk_prime _ [(353, 1, 2), (59, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr70, pr16])
theorem pr205 : Nat.Prime 333269 :=
  chk_prime _ [(13, 2, 2), (29, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr5, pr9])
theorem pr206 : Nat.Prime 333283 :=
  chk_prime _ [(55547, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr193])
theorem pr207 : Nat.Prime 333337 :=
  chk_prime _ [(43, 1, 2), (19, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr13, pr7])
theorem pr208 : Nat.Prime 333341 :=
  chk_prime _ [(2381, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr118])
theorem pr209 : Nat.Prime 333367 :=
  chk_prime _ [(5051, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr160])
theorem pr210 : Nat.Prime 333383 :=
  chk_prime _ [(23813, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr173])
theorem pr211 : Nat.Prime 333397 :=
  chk_prime _ [(7, 3, 2), (3, 5, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr3, pr1])
theorem pr212 : Nat.Prime 333419 :=
  chk_prime _ [(3547, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr154])
theorem pr213 : Nat.Prime 333439 :=
  chk_prime _ [(467, 1, 2), (17, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr90, pr6])
theorem pr214 : Nat.Prime 381301 :=
  chk_prime _ [(41, 1, 2), (31, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr12, pr10])
theorem pr215 : Nat.Prime 833377 :=
  chk_prime _ [(8681, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr167])
theorem pr216 : Nat.Prime 923861 :=
  chk_prime _ [(6599, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr164])
theorem pr217 : Nat.Prime 3333263 :=
  chk_prime _ [(6337, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr163])
theorem pr218 : Nat.Prime 3333277 :=
  chk_prime _ [(1747, 1, 2), (53, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr115, pr15])
theorem pr219 : Nat.Prime 3333401 :=
  chk_prime _ [(2381, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr118])
theorem pr220 : Nat.Prime 3333431 :=
  chk_prime _ [(10753, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr168])
theorem pr221 : Nat.Prime 3333509 :=
  chk_prime _ [(833377, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr215])
theorem pr222 : Nat.Prime 33333193 :=
  chk_prime _ [(241, 1, 2), (113, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr52, pr29])
theorem pr223 : Nat.Prime 33333241 :=
  chk_prime _ [(1213, 1, 2), (229, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr109, pr49])
theorem pr224 : Nat.Prime 33333281 :=
  chk_prime _ [(208333, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr197])
theorem pr225 : Nat.Prime 33333523 :=
  chk_prime _ [(150151, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr195])
theorem pr226 : Nat.Prime 79452047 :=
  chk_prime _ [(923861, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr216])
theorem pr227 : Nat.Prime 333333293 :=
  chk_prime _ [(40591, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr192])
theorem pr228 : Nat.Prime 333333379 :=
  chk_prime _ [(19891, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr172])
theorem pr229 : Nat.Prime 456692107 :=
  chk_prime _ [(11503, 1, 2), (509, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr169, pr96])
theorem pr230 : Nat.Prime 555555521 :=
  chk_prime _ [(1609, 1, 2), (83, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr113, pr22])
theorem pr231 : Nat.Prime 3333333127 :=
  chk_prime _ [(555555521, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr230])
theorem pr232 : Nat.Prime 3333333173 :=
  chk_prime _ [(3847, 1, 2), (877, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr155, pr107])
theorem pr233 : Nat.Prime 16666666619 :=
  chk_prime _ [(4229, 1, 2), (571, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr157, pr101])
theorem pr234 : Nat.Prime 33333333157 :=
  chk_prime _ [(2819, 1, 2), (653, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr120, pr106])
theorem pr235 : Nat.Prime 33333333239 :=
  chk_prime _ [(16666666619, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr233])
theorem pr236 : Nat.Prime 33333333421 :=
  chk_prime _ [(381301, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr214])
theorem pr237 : Nat.Prime 42929058059 :=
  chk_prime _ [(456692107, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr229])
theorem pr238 : Nat.Prime 294922628865331 :=
  chk_prime _ [(42929058059, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr237])
theorem pr239 : Nat.Prime 541123261982431 :=
  chk_prime _ [(79452047, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr226])
theorem pr240 : Nat.Prime 3333333333333333333333333333333333443 :=
  chk_prime _ [(541123261982431, 1, 2), (294922628865331, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr239, pr238])
theorem hn4 : OMA.S_oeis_a114785.HasPrime 4 :=
  hp 4 1 7 37 (by norm_num) pr3 (by decide +kernel) (by norm_num) (by decide +kernel) pr11
theorem hn5 : OMA.S_oeis_a114785.HasPrime 5 :=
  hp 5 1 11 311 (by norm_num) pr4 (by decide +kernel) (by norm_num) (by decide +kernel) pr63
theorem hn6 : OMA.S_oeis_a114785.HasPrime 6 :=
  hp 6 1 13 313 (by norm_num) pr5 (by decide +kernel) (by norm_num) (by decide +kernel) pr64
theorem hn7 : OMA.S_oeis_a114785.HasPrime 7 :=
  hp 7 1 17 317 (by norm_num) pr6 (by decide +kernel) (by norm_num) (by decide +kernel) pr65
theorem hn8 : OMA.S_oeis_a114785.HasPrime 8 :=
  hp 8 2 19 3319 (by norm_num) pr7 (by decide +kernel) (by norm_num) (by decide +kernel) pr134
theorem hn9 : OMA.S_oeis_a114785.HasPrime 9 :=
  hp 9 2 23 3323 (by norm_num) pr8 (by decide +kernel) (by norm_num) (by decide +kernel) pr135
theorem hn10 : OMA.S_oeis_a114785.HasPrime 10 :=
  hp 10 2 29 3329 (by norm_num) pr9 (by decide +kernel) (by norm_num) (by decide +kernel) pr136
theorem hn11 : OMA.S_oeis_a114785.HasPrime 11 :=
  hp 11 1 31 331 (by norm_num) pr10 (by decide +kernel) (by norm_num) (by decide +kernel) pr66
theorem hn12 : OMA.S_oeis_a114785.HasPrime 12 :=
  hp 12 1 37 337 (by norm_num) pr11 (by decide +kernel) (by norm_num) (by decide +kernel) pr67
theorem hn13 : OMA.S_oeis_a114785.HasPrime 13 :=
  hp 13 4 41 333341 (by norm_num) pr12 (by decide +kernel) (by norm_num) (by decide +kernel) pr208
theorem hn14 : OMA.S_oeis_a114785.HasPrime 14 :=
  hp 14 2 43 3343 (by norm_num) pr13 (by decide +kernel) (by norm_num) (by decide +kernel) pr138
theorem hn15 : OMA.S_oeis_a114785.HasPrime 15 :=
  hp 15 1 47 347 (by norm_num) pr14 (by decide +kernel) (by norm_num) (by decide +kernel) pr68
theorem hn16 : OMA.S_oeis_a114785.HasPrime 16 :=
  hp 16 1 53 353 (by norm_num) pr15 (by decide +kernel) (by norm_num) (by decide +kernel) pr70
theorem hn17 : OMA.S_oeis_a114785.HasPrime 17 :=
  hp 17 1 59 359 (by norm_num) pr16 (by decide +kernel) (by norm_num) (by decide +kernel) pr71
theorem hn18 : OMA.S_oeis_a114785.HasPrime 18 :=
  hp 18 2 61 3361 (by norm_num) pr17 (by decide +kernel) (by norm_num) (by decide +kernel) pr141
theorem hn19 : OMA.S_oeis_a114785.HasPrime 19 :=
  hp 19 1 67 367 (by norm_num) pr18 (by decide +kernel) (by norm_num) (by decide +kernel) pr72
theorem hn20 : OMA.S_oeis_a114785.HasPrime 20 :=
  hp 20 2 71 3371 (by norm_num) pr19 (by decide +kernel) (by norm_num) (by decide +kernel) pr142
theorem hn21 : OMA.S_oeis_a114785.HasPrime 21 :=
  hp 21 1 73 373 (by norm_num) pr20 (by decide +kernel) (by norm_num) (by decide +kernel) pr73
theorem hn22 : OMA.S_oeis_a114785.HasPrime 22 :=
  hp 22 1 79 379 (by norm_num) pr21 (by decide +kernel) (by norm_num) (by decide +kernel) pr74
theorem hn23 : OMA.S_oeis_a114785.HasPrime 23 :=
  hp 23 1 83 383 (by norm_num) pr22 (by decide +kernel) (by norm_num) (by decide +kernel) pr75
theorem hn24 : OMA.S_oeis_a114785.HasPrime 24 :=
  hp 24 1 89 389 (by norm_num) pr23 (by decide +kernel) (by norm_num) (by decide +kernel) pr76
theorem hn25 : OMA.S_oeis_a114785.HasPrime 25 :=
  hp 25 1 97 397 (by norm_num) pr24 (by decide +kernel) (by norm_num) (by decide +kernel) pr77
theorem hn26 : OMA.S_oeis_a114785.HasPrime 26 :=
  hp 26 3 101 333101 (by norm_num) pr25 (by decide +kernel) (by norm_num) (by decide +kernel) pr198
theorem hn27 : OMA.S_oeis_a114785.HasPrime 27 :=
  hp 27 3 103 333103 (by norm_num) pr26 (by decide +kernel) (by norm_num) (by decide +kernel) pr199
theorem hn28 : OMA.S_oeis_a114785.HasPrime 28 :=
  hp 28 2 107 33107 (by norm_num) pr27 (by decide +kernel) (by norm_num) (by decide +kernel) pr175
theorem hn29 : OMA.S_oeis_a114785.HasPrime 29 :=
  hp 29 1 109 3109 (by norm_num) pr28 (by decide +kernel) (by norm_num) (by decide +kernel) pr121
theorem hn30 : OMA.S_oeis_a114785.HasPrime 30 :=
  hp 30 2 113 33113 (by norm_num) pr29 (by decide +kernel) (by norm_num) (by decide +kernel) pr176
theorem hn31 : OMA.S_oeis_a114785.HasPrime 31 :=
  hp 31 7 127 3333333127 (by norm_num) pr30 (by decide +kernel) (by norm_num) (by decide +kernel) pr231
theorem hn32 : OMA.S_oeis_a114785.HasPrime 32 :=
  hp 32 3 131 333131 (by norm_num) pr31 (by decide +kernel) (by norm_num) (by decide +kernel) pr200
theorem hn33 : OMA.S_oeis_a114785.HasPrime 33 :=
  hp 33 1 137 3137 (by norm_num) pr32 (by decide +kernel) (by norm_num) (by decide +kernel) pr122
theorem hn34 : OMA.S_oeis_a114785.HasPrime 34 :=
  hp 34 3 139 333139 (by norm_num) pr33 (by decide +kernel) (by norm_num) (by decide +kernel) pr201
theorem hn35 : OMA.S_oeis_a114785.HasPrime 35 :=
  hp 35 2 149 33149 (by norm_num) pr34 (by decide +kernel) (by norm_num) (by decide +kernel) pr177
theorem hn36 : OMA.S_oeis_a114785.HasPrime 36 :=
  hp 36 2 151 33151 (by norm_num) pr35 (by decide +kernel) (by norm_num) (by decide +kernel) pr178
theorem hn37 : OMA.S_oeis_a114785.HasPrime 37 :=
  hp 37 8 157 33333333157 (by norm_num) pr36 (by decide +kernel) (by norm_num) (by decide +kernel) pr234
theorem hn38 : OMA.S_oeis_a114785.HasPrime 38 :=
  hp 38 1 163 3163 (by norm_num) pr37 (by decide +kernel) (by norm_num) (by decide +kernel) pr123
theorem hn39 : OMA.S_oeis_a114785.HasPrime 39 :=
  hp 39 1 167 3167 (by norm_num) pr38 (by decide +kernel) (by norm_num) (by decide +kernel) pr124
theorem hn40 : OMA.S_oeis_a114785.HasPrime 40 :=
  hp 40 7 173 3333333173 (by norm_num) pr39 (by decide +kernel) (by norm_num) (by decide +kernel) pr232
theorem hn41 : OMA.S_oeis_a114785.HasPrime 41 :=
  hp 41 2 179 33179 (by norm_num) pr40 (by decide +kernel) (by norm_num) (by decide +kernel) pr179
theorem hn42 : OMA.S_oeis_a114785.HasPrime 42 :=
  hp 42 1 181 3181 (by norm_num) pr41 (by decide +kernel) (by norm_num) (by decide +kernel) pr125
theorem hn43 : OMA.S_oeis_a114785.HasPrime 43 :=
  hp 43 1 191 3191 (by norm_num) pr42 (by decide +kernel) (by norm_num) (by decide +kernel) pr126
theorem hn44 : OMA.S_oeis_a114785.HasPrime 44 :=
  hp 44 5 193 33333193 (by norm_num) pr43 (by decide +kernel) (by norm_num) (by decide +kernel) pr222
theorem hn45 : OMA.S_oeis_a114785.HasPrime 45 :=
  hp 45 3 197 333197 (by norm_num) pr44 (by decide +kernel) (by norm_num) (by decide +kernel) pr202
theorem hn46 : OMA.S_oeis_a114785.HasPrime 46 :=
  hp 46 2 199 33199 (by norm_num) pr45 (by decide +kernel) (by norm_num) (by decide +kernel) pr180
theorem hn47 : OMA.S_oeis_a114785.HasPrime 47 :=
  hp 47 2 211 33211 (by norm_num) pr46 (by decide +kernel) (by norm_num) (by decide +kernel) pr181
theorem hn48 : OMA.S_oeis_a114785.HasPrime 48 :=
  hp 48 2 223 33223 (by norm_num) pr47 (by decide +kernel) (by norm_num) (by decide +kernel) pr182
theorem hn49 : OMA.S_oeis_a114785.HasPrime 49 :=
  hp 49 3 227 333227 (by norm_num) pr48 (by decide +kernel) (by norm_num) (by decide +kernel) pr203
theorem hn50 : OMA.S_oeis_a114785.HasPrime 50 :=
  hp 50 1 229 3229 (by norm_num) pr49 (by decide +kernel) (by norm_num) (by decide +kernel) pr127
theorem hn51 : OMA.S_oeis_a114785.HasPrime 51 :=
  hp 51 3 233 333233 (by norm_num) pr50 (by decide +kernel) (by norm_num) (by decide +kernel) pr204
theorem hn52 : OMA.S_oeis_a114785.HasPrime 52 :=
  hp 52 8 239 33333333239 (by norm_num) pr51 (by decide +kernel) (by norm_num) (by decide +kernel) pr235
theorem hn53 : OMA.S_oeis_a114785.HasPrime 53 :=
  hp 53 5 241 33333241 (by norm_num) pr52 (by decide +kernel) (by norm_num) (by decide +kernel) pr223
theorem hn54 : OMA.S_oeis_a114785.HasPrime 54 :=
  hp 54 1 251 3251 (by norm_num) pr53 (by decide +kernel) (by norm_num) (by decide +kernel) pr128
theorem hn55 : OMA.S_oeis_a114785.HasPrime 55 :=
  hp 55 1 257 3257 (by norm_num) pr54 (by decide +kernel) (by norm_num) (by decide +kernel) pr129
theorem hn56 : OMA.S_oeis_a114785.HasPrime 56 :=
  hp 56 4 263 3333263 (by norm_num) pr55 (by decide +kernel) (by norm_num) (by decide +kernel) pr217
theorem hn57 : OMA.S_oeis_a114785.HasPrime 57 :=
  hp 57 3 269 333269 (by norm_num) pr56 (by decide +kernel) (by norm_num) (by decide +kernel) pr205
theorem hn58 : OMA.S_oeis_a114785.HasPrime 58 :=
  hp 58 1 271 3271 (by norm_num) pr57 (by decide +kernel) (by norm_num) (by decide +kernel) pr130
theorem hn59 : OMA.S_oeis_a114785.HasPrime 59 :=
  hp 59 4 277 3333277 (by norm_num) pr58 (by decide +kernel) (by norm_num) (by decide +kernel) pr218
theorem hn60 : OMA.S_oeis_a114785.HasPrime 60 :=
  hp 60 5 281 33333281 (by norm_num) pr59 (by decide +kernel) (by norm_num) (by decide +kernel) pr224
theorem hn61 : OMA.S_oeis_a114785.HasPrime 61 :=
  hp 61 3 283 333283 (by norm_num) pr60 (by decide +kernel) (by norm_num) (by decide +kernel) pr206
theorem hn62 : OMA.S_oeis_a114785.HasPrime 62 :=
  hp 62 6 293 333333293 (by norm_num) pr61 (by decide +kernel) (by norm_num) (by decide +kernel) pr227
theorem hn63 : OMA.S_oeis_a114785.HasPrime 63 :=
  hp 63 1 307 3307 (by norm_num) pr62 (by decide +kernel) (by norm_num) (by decide +kernel) pr132
theorem hn64 : OMA.S_oeis_a114785.HasPrime 64 :=
  hp 64 2 311 33311 (by norm_num) pr63 (by decide +kernel) (by norm_num) (by decide +kernel) pr183
theorem hn65 : OMA.S_oeis_a114785.HasPrime 65 :=
  hp 65 1 313 3313 (by norm_num) pr64 (by decide +kernel) (by norm_num) (by decide +kernel) pr133
theorem hn66 : OMA.S_oeis_a114785.HasPrime 66 :=
  hp 66 2 317 33317 (by norm_num) pr65 (by decide +kernel) (by norm_num) (by decide +kernel) pr184
theorem hn67 : OMA.S_oeis_a114785.HasPrime 67 :=
  hp 67 1 331 3331 (by norm_num) pr66 (by decide +kernel) (by norm_num) (by decide +kernel) pr137
theorem hn68 : OMA.S_oeis_a114785.HasPrime 68 :=
  hp 68 3 337 333337 (by norm_num) pr67 (by decide +kernel) (by norm_num) (by decide +kernel) pr207
theorem hn69 : OMA.S_oeis_a114785.HasPrime 69 :=
  hp 69 1 347 3347 (by norm_num) pr68 (by decide +kernel) (by norm_num) (by decide +kernel) pr139
theorem hn70 : OMA.S_oeis_a114785.HasPrime 70 :=
  hp 70 2 349 33349 (by norm_num) pr69 (by decide +kernel) (by norm_num) (by decide +kernel) pr185
theorem hn71 : OMA.S_oeis_a114785.HasPrime 71 :=
  hp 71 2 353 33353 (by norm_num) pr70 (by decide +kernel) (by norm_num) (by decide +kernel) pr186
theorem hn72 : OMA.S_oeis_a114785.HasPrime 72 :=
  hp 72 1 359 3359 (by norm_num) pr71 (by decide +kernel) (by norm_num) (by decide +kernel) pr140
theorem hn73 : OMA.S_oeis_a114785.HasPrime 73 :=
  hp 73 3 367 333367 (by norm_num) pr72 (by decide +kernel) (by norm_num) (by decide +kernel) pr209
theorem hn74 : OMA.S_oeis_a114785.HasPrime 74 :=
  hp 74 1 373 3373 (by norm_num) pr73 (by decide +kernel) (by norm_num) (by decide +kernel) pr143
theorem hn75 : OMA.S_oeis_a114785.HasPrime 75 :=
  hp 75 6 379 333333379 (by norm_num) pr74 (by decide +kernel) (by norm_num) (by decide +kernel) pr228
theorem hn76 : OMA.S_oeis_a114785.HasPrime 76 :=
  hp 76 3 383 333383 (by norm_num) pr75 (by decide +kernel) (by norm_num) (by decide +kernel) pr210
theorem hn77 : OMA.S_oeis_a114785.HasPrime 77 :=
  hp 77 1 389 3389 (by norm_num) pr76 (by decide +kernel) (by norm_num) (by decide +kernel) pr144
theorem hn78 : OMA.S_oeis_a114785.HasPrime 78 :=
  hp 78 3 397 333397 (by norm_num) pr77 (by decide +kernel) (by norm_num) (by decide +kernel) pr211
theorem hn79 : OMA.S_oeis_a114785.HasPrime 79 :=
  hp 79 4 401 3333401 (by norm_num) pr78 (by decide +kernel) (by norm_num) (by decide +kernel) pr219
theorem hn80 : OMA.S_oeis_a114785.HasPrime 80 :=
  hp 80 2 409 33409 (by norm_num) pr79 (by decide +kernel) (by norm_num) (by decide +kernel) pr187
theorem hn81 : OMA.S_oeis_a114785.HasPrime 81 :=
  hp 81 3 419 333419 (by norm_num) pr80 (by decide +kernel) (by norm_num) (by decide +kernel) pr212
theorem hn82 : OMA.S_oeis_a114785.HasPrime 82 :=
  hp 82 8 421 33333333421 (by norm_num) pr81 (by decide +kernel) (by norm_num) (by decide +kernel) pr236
theorem hn83 : OMA.S_oeis_a114785.HasPrime 83 :=
  hp 83 4 431 3333431 (by norm_num) pr82 (by decide +kernel) (by norm_num) (by decide +kernel) pr220
theorem hn84 : OMA.S_oeis_a114785.HasPrime 84 :=
  hp 84 1 433 3433 (by norm_num) pr83 (by decide +kernel) (by norm_num) (by decide +kernel) pr145
theorem hn85 : OMA.S_oeis_a114785.HasPrime 85 :=
  hp 85 3 439 333439 (by norm_num) pr84 (by decide +kernel) (by norm_num) (by decide +kernel) pr213
theorem hn86 : OMA.S_oeis_a114785.HasPrime 86 :=
  hp 86 34 443 3333333333333333333333333333333333443 (by norm_num) pr85 (by decide +kernel) (by norm_num) (by decide +kernel) pr240
theorem hn87 : OMA.S_oeis_a114785.HasPrime 87 :=
  hp 87 1 449 3449 (by norm_num) pr86 (by decide +kernel) (by norm_num) (by decide +kernel) pr146
theorem hn88 : OMA.S_oeis_a114785.HasPrime 88 :=
  hp 88 1 457 3457 (by norm_num) pr87 (by decide +kernel) (by norm_num) (by decide +kernel) pr147
theorem hn89 : OMA.S_oeis_a114785.HasPrime 89 :=
  hp 89 1 461 3461 (by norm_num) pr88 (by decide +kernel) (by norm_num) (by decide +kernel) pr148
theorem hn90 : OMA.S_oeis_a114785.HasPrime 90 :=
  hp 90 1 463 3463 (by norm_num) pr89 (by decide +kernel) (by norm_num) (by decide +kernel) pr149
theorem hn91 : OMA.S_oeis_a114785.HasPrime 91 :=
  hp 91 1 467 3467 (by norm_num) pr90 (by decide +kernel) (by norm_num) (by decide +kernel) pr150
theorem hn92 : OMA.S_oeis_a114785.HasPrime 92 :=
  hp 92 2 479 33479 (by norm_num) pr91 (by decide +kernel) (by norm_num) (by decide +kernel) pr188
theorem hn93 : OMA.S_oeis_a114785.HasPrime 93 :=
  hp 93 2 487 33487 (by norm_num) pr92 (by decide +kernel) (by norm_num) (by decide +kernel) pr189
theorem hn94 : OMA.S_oeis_a114785.HasPrime 94 :=
  hp 94 1 491 3491 (by norm_num) pr93 (by decide +kernel) (by norm_num) (by decide +kernel) pr151
theorem hn95 : OMA.S_oeis_a114785.HasPrime 95 :=
  hp 95 1 499 3499 (by norm_num) pr94 (by decide +kernel) (by norm_num) (by decide +kernel) pr152
theorem hn96 : OMA.S_oeis_a114785.HasPrime 96 :=
  hp 96 2 503 33503 (by norm_num) pr95 (by decide +kernel) (by norm_num) (by decide +kernel) pr190
theorem hn97 : OMA.S_oeis_a114785.HasPrime 97 :=
  hp 97 4 509 3333509 (by norm_num) pr96 (by decide +kernel) (by norm_num) (by decide +kernel) pr221
theorem hn98 : OMA.S_oeis_a114785.HasPrime 98 :=
  hp 98 2 521 33521 (by norm_num) pr97 (by decide +kernel) (by norm_num) (by decide +kernel) pr191
theorem hn99 : OMA.S_oeis_a114785.HasPrime 99 :=
  hp 99 5 523 33333523 (by norm_num) pr98 (by decide +kernel) (by norm_num) (by decide +kernel) pr225
theorem hn100 : OMA.S_oeis_a114785.HasPrime 100 :=
  hp 100 1 541 3541 (by norm_num) pr99 (by decide +kernel) (by norm_num) (by decide +kernel) pr153

end OMA.WA114785

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a114785_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.WA114785.hn4
  · exact OMA.WA114785.hn5
  · exact OMA.WA114785.hn6
  · exact OMA.WA114785.hn7
  · exact OMA.WA114785.hn8
  · exact OMA.WA114785.hn9
  · exact OMA.WA114785.hn10
  · exact OMA.WA114785.hn11
  · exact OMA.WA114785.hn12
  · exact OMA.WA114785.hn13
  · exact OMA.WA114785.hn14
  · exact OMA.WA114785.hn15
  · exact OMA.WA114785.hn16
  · exact OMA.WA114785.hn17
  · exact OMA.WA114785.hn18
  · exact OMA.WA114785.hn19
  · exact OMA.WA114785.hn20
  · exact OMA.WA114785.hn21
  · exact OMA.WA114785.hn22
  · exact OMA.WA114785.hn23
  · exact OMA.WA114785.hn24
  · exact OMA.WA114785.hn25
  · exact OMA.WA114785.hn26
  · exact OMA.WA114785.hn27
  · exact OMA.WA114785.hn28
  · exact OMA.WA114785.hn29
  · exact OMA.WA114785.hn30
  · exact OMA.WA114785.hn31
  · exact OMA.WA114785.hn32
  · exact OMA.WA114785.hn33
  · exact OMA.WA114785.hn34
  · exact OMA.WA114785.hn35
  · exact OMA.WA114785.hn36
  · exact OMA.WA114785.hn37
  · exact OMA.WA114785.hn38
  · exact OMA.WA114785.hn39
  · exact OMA.WA114785.hn40
  · exact OMA.WA114785.hn41
  · exact OMA.WA114785.hn42
  · exact OMA.WA114785.hn43
  · exact OMA.WA114785.hn44
  · exact OMA.WA114785.hn45
  · exact OMA.WA114785.hn46
  · exact OMA.WA114785.hn47
  · exact OMA.WA114785.hn48
  · exact OMA.WA114785.hn49
  · exact OMA.WA114785.hn50
  · exact OMA.WA114785.hn51
  · exact OMA.WA114785.hn52
  · exact OMA.WA114785.hn53
  · exact OMA.WA114785.hn54
  · exact OMA.WA114785.hn55
  · exact OMA.WA114785.hn56
  · exact OMA.WA114785.hn57
  · exact OMA.WA114785.hn58
  · exact OMA.WA114785.hn59
  · exact OMA.WA114785.hn60
  · exact OMA.WA114785.hn61
  · exact OMA.WA114785.hn62
  · exact OMA.WA114785.hn63
  · exact OMA.WA114785.hn64
  · exact OMA.WA114785.hn65
  · exact OMA.WA114785.hn66
  · exact OMA.WA114785.hn67
  · exact OMA.WA114785.hn68
  · exact OMA.WA114785.hn69
  · exact OMA.WA114785.hn70
  · exact OMA.WA114785.hn71
  · exact OMA.WA114785.hn72
  · exact OMA.WA114785.hn73
  · exact OMA.WA114785.hn74
  · exact OMA.WA114785.hn75
  · exact OMA.WA114785.hn76
  · exact OMA.WA114785.hn77
  · exact OMA.WA114785.hn78
  · exact OMA.WA114785.hn79
  · exact OMA.WA114785.hn80
  · exact OMA.WA114785.hn81
  · exact OMA.WA114785.hn82
  · exact OMA.WA114785.hn83
  · exact OMA.WA114785.hn84
  · exact OMA.WA114785.hn85
  · exact OMA.WA114785.hn86
  · exact OMA.WA114785.hn87
  · exact OMA.WA114785.hn88
  · exact OMA.WA114785.hn89
  · exact OMA.WA114785.hn90
  · exact OMA.WA114785.hn91
  · exact OMA.WA114785.hn92
  · exact OMA.WA114785.hn93
  · exact OMA.WA114785.hn94
  · exact OMA.WA114785.hn95
  · exact OMA.WA114785.hn96
  · exact OMA.WA114785.hn97
  · exact OMA.WA114785.hn98
  · exact OMA.WA114785.hn99
  · exact OMA.WA114785.hn100
