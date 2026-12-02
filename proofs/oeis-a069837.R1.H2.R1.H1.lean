import OMAReductions.R_oeis_a069837_R1_H2_R1

-- Step oeis-a069837.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a069837.R1.H2.R1
-- Credit: @vadimloginov
-- For each n from 101 to 128 an explicit n-digit prime with digits in {2,3,5,7}.
-- Adapted from our proof of oeis-a069837.R1.H1 (n = 1..100).
-- Primality is proved by Pocklington certificates (entries (q, e, a): prime q, exponent e,
-- witness a) checked by kernel evaluation of a modular exponentiation that is proved correct below.
-- The prime is N = A*10^66 + B with A + B = 77...78, so the repunit (10^66-1)/9 divides N - 1
-- and its square exceeds N; its prime factors are certified recursively.

namespace OMA.A069837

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
  decide (1 < N) && decide (N < 2 ^ 440) &&
    ((N - 1) % (ws.map fun w => w.1 ^ w.2.1).prod == 0) &&
    decide (N < (ws.map fun w => w.1 ^ w.2.1).prod * (ws.map fun w => w.1 ^ w.2.1).prod) &&
    ws.all fun w => (pm N 440 w.2.2 (N - 1) 1 == 1) &&
      (Nat.gcd (pm N 440 w.2.2 ((N - 1) / w.1) 1 + (N - 1)) N == 1)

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
  have hlt1 : N - 1 < 2 ^ 440 := by omega
  have hlt2 : (N - 1) / w.1 < 2 ^ 440 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
  refine ⟨w.2.2, pm N 440 w.2.2 ((N - 1) / w.1) 1, ?_, ?_, ?_⟩
  · have := pm_spec N 440 w.2.2 (N - 1) 1 hlt1
    rw [c1, one_mul] at this
    exact this.symm
  · have := pm_spec N 440 w.2.2 ((N - 1) / w.1) 1 hlt2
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

def good (n p : ℕ) : Bool :=
  decide (p < 10 ^ 129) && ((dg 129 p).length == n) &&
    (dg 129 p).all fun d => d == 2 || d == 3 || d == 5 || d == 7

lemma fin (n p : ℕ) (hp : p.Prime) (h : good n p = true) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
      ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨hlt, hlen⟩, hall⟩ := h
  rw [dg_eq 129 p hlt] at hlen hall
  exact ⟨p, hp, hlen, fun d hd => by simpa [or_assoc] using hall d hd⟩

theorem pr0 : Nat.Prime 2 := Nat.prime_two
theorem pr1 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 7 := by norm_num
theorem pr3 : Nat.Prime 11 := by norm_num
theorem pr4 : Nat.Prime 13 := by norm_num
theorem pr5 : Nat.Prime 17 := by norm_num
theorem pr6 : Nat.Prime 19 := by norm_num
theorem pr7 : Nat.Prime 23 := by norm_num
theorem pr8 : Nat.Prime 31 := by norm_num
theorem pr9 : Nat.Prime 37 := by norm_num
theorem pr10 : Nat.Prime 41 := by norm_num
theorem pr11 : Nat.Prime 67 := by norm_num
theorem pr12 : Nat.Prime 71 := by norm_num
theorem pr13 : Nat.Prime 73 := by norm_num
theorem pr14 : Nat.Prime 443 :=
  chk_prime _ [(17, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr5, pr4])
theorem pr15 : Nat.Prime 569 :=
  chk_prime _ [(71, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr12])
theorem pr16 : Nat.Prime 4093 :=
  chk_prime _ [(31, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr8, pr3])
theorem pr17 : Nat.Prime 8779 :=
  chk_prime _ [(19, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr3])
theorem pr18 : Nat.Prime 16811 :=
  chk_prime _ [(41, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr10])
theorem pr19 : Nat.Prime 21649 :=
  chk_prime _ [(41, 1, 2), (2, 4, 7)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr10, pr0])
theorem pr20 : Nat.Prime 51263 :=
  chk_prime _ [(19, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr6])
theorem pr21 : Nat.Prime 513239 :=
  chk_prime _ [(569, 1, 2), (41, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr15, pr10])
theorem pr22 : Nat.Prime 79165873 :=
  chk_prime _ [(443, 1, 2), (73, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr14, pr13])
theorem pr23 : Nat.Prime 185264483 :=
  chk_prime _ [(51263, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr20])
theorem pr24 : Nat.Prime 599144041 :=
  chk_prime _ [(16811, 1, 2), (3, 4, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr18, pr1])
theorem pr25 : Nat.Prime 183411838171 :=
  chk_prime _ [(185264483, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr23])
theorem pr26 : Nat.Prime 13350691154467 :=
  chk_prime _ [(79165873, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr22])
theorem pr27 : Nat.Prime 1344628210313298373 :=
  chk_prime _ [(13350691154467, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exacts [pr26])
theorem pr28 : Nat.Prime 52522552552555252552252255252255225777777777777777777777777777777725255225225222525225525522525522553 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17])
theorem pr29 : Nat.Prime 552525522222522552552225252222252255777777777777777777777777777777225252255555255225225552525555525523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17])
theorem pr30 : Nat.Prime 2555525255252552255552222522552225225777777777777777777777777777775222252522525225522225555255225552553 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17])
theorem pr31 : Nat.Prime 52252225525252222555522525522555525255777777777777777777777777777725525552252525555222255252255222252523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17])
theorem pr32 : Nat.Prime 225252225255555522225222522525552252525777777777777777777777777777552525552522222255552555255252225525253 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr33 : Nat.Prime 5225522552552255552525252222225252222255777777777777777777777777772552255225225522225252525555552525555523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr34 : Nat.Prime 22255222222522522522555255252522225555555777777777777777777777777755522555555255255255222522525255552222223 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr35 : Nat.Prime 252552225552225525552525525252222255525555777777777777777777777777525225552225552252225252252525555522252223 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr36 : Nat.Prime 2225522522222252525255225252252225525552255777777777777777777777775552255255555525252522552525525552252225523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr37 : Nat.Prime 25552552225552255225255555555255222525255255777777777777777777777752225225552225522552522222222522555252522523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr38 : Nat.Prime 255555522525225255555222555552552252225252255777777777777777777777522222255252552522222555222225225525552525523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16])
theorem pr39 : Nat.Prime 5522255555252525255552555555252225555552252225777777777777777777772255522222525252522225222222525552222225525553 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3])
theorem pr40 : Nat.Prime 22552522252555552525222255552522222555222522525777777777777777777755225255525222225252555522225255555222555255253 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3])
theorem pr41 : Nat.Prime 222225225555225222552225522522555255255252225555777777777777777777555552552222552555225552255255222522522525552223 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3])
theorem pr42 : Nat.Prime 2222525555552222222225552522555222522225552255555777777777777777775555252222225555555552225255222555255552225522223 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3])
theorem pr43 : Nat.Prime 22552522222255555255255255255552555222225222252555777777777777777755225255555522222522522522522225222555552555525223 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3])
theorem pr44 : Nat.Prime 552222552225522255252222522552555222555552552255555777777777777777225555225552255522525555255225222555222225225522223 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11])
theorem pr45 : Nat.Prime 5225225552525525252522225555252225525525252525555255777777777777772552552225252252525255552222525552252252525252222523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11])
theorem pr46 : Nat.Prime 22522552255252555222255255525225252552555225222222525777777777777755255225522525222555522522252552525225222552555555253 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11])
theorem pr47 : Nat.Prime 522552555222255555255525552555525225225555255525252525777777777777255225222555522222522252225222252552552222522252525253 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 3), (67, 1, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9])
theorem pr48 : Nat.Prime 5255522525255222252555252252255222555525522525255222225777777777772522255252522555525222525525522555222252255252522555553 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9])
theorem pr49 : Nat.Prime 22552225252552522225555525255255555225252555222252222255777777777755225552525225255552222252522522222552525222555525555523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9])
theorem pr50 : Nat.Prime 222255522525522555222252222552255522525252255225255222525777777777555522255252255222555525555225522255252525522552522555253 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9])
theorem pr51 : Nat.Prime 2252552225525525525222225255525522555522225252222225555225777777775525225552252252252555552522252255222255552525555552222553 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2), (23, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9, pr7])
theorem pr52 : Nat.Prime 25255552252555522522525255525522255555225555252252525222255777777752522225525222255255252522252255522222552222525525252555523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2), (23, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9, pr7])
theorem pr53 : Nat.Prime 552555252522222552252255222252525222225222222555222522255255777777225222525255555225525522555525252555552555555222555255522523 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2), (23, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9, pr7, pr4])
theorem pr54 : Nat.Prime 2222222225255555552255552552252252222552255252255555225255525777775555555552522222225522225225525525555225522525522222552522253 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2), (23, 1, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9, pr7, pr4])
theorem pr55 : Nat.Prime 52522525225555222255555522252555252555525222522525252255525225777725255252552222555522222255525222525222252555255252525522252553 :=
  chk_prime _ [(1344628210313298373, 1, 2), (183411838171, 1, 2), (599144041, 1, 2), (513239, 1, 2), (21649, 1, 2), (8779, 1, 2), (4093, 1, 2), (11, 2, 2), (67, 1, 2), (37, 1, 2), (23, 1, 2), (13, 1, 2), (7, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr27, pr25, pr24, pr21, pr19, pr17, pr16, pr3, pr11, pr9, pr7, pr4, pr2])

end OMA.A069837

theorem OMA.solution : OMA.R_oeis_a069837_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.A069837.fin _ 52522552552555252552252255252255225777777777777777777777777777777725255225225222525225525522525522553 OMA.A069837.pr28 (by decide +kernel)
  · exact OMA.A069837.fin _ 552525522222522552552225252222252255777777777777777777777777777777225252255555255225225552525555525523 OMA.A069837.pr29 (by decide +kernel)
  · exact OMA.A069837.fin _ 2555525255252552255552222522552225225777777777777777777777777777775222252522525225522225555255225552553 OMA.A069837.pr30 (by decide +kernel)
  · exact OMA.A069837.fin _ 52252225525252222555522525522555525255777777777777777777777777777725525552252525555222255252255222252523 OMA.A069837.pr31 (by decide +kernel)
  · exact OMA.A069837.fin _ 225252225255555522225222522525552252525777777777777777777777777777552525552522222255552555255252225525253 OMA.A069837.pr32 (by decide +kernel)
  · exact OMA.A069837.fin _ 5225522552552255552525252222225252222255777777777777777777777777772552255225225522225252525555552525555523 OMA.A069837.pr33 (by decide +kernel)
  · exact OMA.A069837.fin _ 22255222222522522522555255252522225555555777777777777777777777777755522555555255255255222522525255552222223 OMA.A069837.pr34 (by decide +kernel)
  · exact OMA.A069837.fin _ 252552225552225525552525525252222255525555777777777777777777777777525225552225552252225252252525555522252223 OMA.A069837.pr35 (by decide +kernel)
  · exact OMA.A069837.fin _ 2225522522222252525255225252252225525552255777777777777777777777775552255255555525252522552525525552252225523 OMA.A069837.pr36 (by decide +kernel)
  · exact OMA.A069837.fin _ 25552552225552255225255555555255222525255255777777777777777777777752225225552225522552522222222522555252522523 OMA.A069837.pr37 (by decide +kernel)
  · exact OMA.A069837.fin _ 255555522525225255555222555552552252225252255777777777777777777777522222255252552522222555222225225525552525523 OMA.A069837.pr38 (by decide +kernel)
  · exact OMA.A069837.fin _ 5522255555252525255552555555252225555552252225777777777777777777772255522222525252522225222222525552222225525553 OMA.A069837.pr39 (by decide +kernel)
  · exact OMA.A069837.fin _ 22552522252555552525222255552522222555222522525777777777777777777755225255525222225252555522225255555222555255253 OMA.A069837.pr40 (by decide +kernel)
  · exact OMA.A069837.fin _ 222225225555225222552225522522555255255252225555777777777777777777555552552222552555225552255255222522522525552223 OMA.A069837.pr41 (by decide +kernel)
  · exact OMA.A069837.fin _ 2222525555552222222225552522555222522225552255555777777777777777775555252222225555555552225255222555255552225522223 OMA.A069837.pr42 (by decide +kernel)
  · exact OMA.A069837.fin _ 22552522222255555255255255255552555222225222252555777777777777777755225255555522222522522522522225222555552555525223 OMA.A069837.pr43 (by decide +kernel)
  · exact OMA.A069837.fin _ 552222552225522255252222522552555222555552552255555777777777777777225555225552255522525555255225222555222225225522223 OMA.A069837.pr44 (by decide +kernel)
  · exact OMA.A069837.fin _ 5225225552525525252522225555252225525525252525555255777777777777772552552225252252525255552222525552252252525252222523 OMA.A069837.pr45 (by decide +kernel)
  · exact OMA.A069837.fin _ 22522552255252555222255255525225252552555225222222525777777777777755255225522525222555522522252552525225222552555555253 OMA.A069837.pr46 (by decide +kernel)
  · exact OMA.A069837.fin _ 522552555222255555255525552555525225225555255525252525777777777777255225222555522222522252225222252552552222522252525253 OMA.A069837.pr47 (by decide +kernel)
  · exact OMA.A069837.fin _ 5255522525255222252555252252255222555525522525255222225777777777772522255252522555525222525525522555222252255252522555553 OMA.A069837.pr48 (by decide +kernel)
  · exact OMA.A069837.fin _ 22552225252552522225555525255255555225252555222252222255777777777755225552525225255552222252522522222552525222555525555523 OMA.A069837.pr49 (by decide +kernel)
  · exact OMA.A069837.fin _ 222255522525522555222252222552255522525252255225255222525777777777555522255252255222555525555225522255252525522552522555253 OMA.A069837.pr50 (by decide +kernel)
  · exact OMA.A069837.fin _ 2252552225525525525222225255525522555522225252222225555225777777775525225552252252252555552522252255222255552525555552222553 OMA.A069837.pr51 (by decide +kernel)
  · exact OMA.A069837.fin _ 25255552252555522522525255525522255555225555252252525222255777777752522225525222255255252522252255522222552222525525252555523 OMA.A069837.pr52 (by decide +kernel)
  · exact OMA.A069837.fin _ 552555252522222552252255222252525222225222222555222522255255777777225222525255555225525522555525252555552555555222555255522523 OMA.A069837.pr53 (by decide +kernel)
  · exact OMA.A069837.fin _ 2222222225255555552255552552252252222552255252255555225255525777775555555552522222225522225225525525555225522525522222552522253 OMA.A069837.pr54 (by decide +kernel)
  · exact OMA.A069837.fin _ 52522525225555222255555522252555252555525222522525252255525225777725255252552222555522222255525222525222252555255252525522252553 OMA.A069837.pr55 (by decide +kernel)
