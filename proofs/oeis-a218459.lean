import OMAStatements.S_oeis_a218459

-- Counterexample to OEIS A218459 (Bill McEachen):
-- For the prime P = 350134925951 = 591722^2 + 667 * 1^2, there is no integer solution
-- to P = x^2 + d * y^2 for any 1 <= d < 667, so a(P) = 667.
-- However, d = 667 = 23 * 29 is odd and composite with least prime factor minFac(667) = 23,
-- and 23 % 4 = 3 != 1, refuting the conjecture that odd composite values of a(prime(n))
-- belong to A176255.
-- Credit: @MattGaiser

namespace OMA.DisproofA218459

/-- Modular exponentiation by repeated squaring with fuel: `pw m f b e = b ^ e % m` when `e < 2 ^ f`. -/
def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pw m f (b * b % m) (e / 2) * b % m
    else pw m f (b * b % m) (e / 2)

theorem pw_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → pw m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pw]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have key := ih (b * b % m) (e / 2) he2
    have hpow : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    by_cases h0 : e = 0
    · subst h0
      simp [pw]
    · by_cases h1 : e % 2 = 1
      · have hsplit : e = 2 * (e / 2) + 1 := by omega
        simp only [pw, h0, h1, if_false, if_true, key, hpow]
        conv_rhs => rw [hsplit, pow_succ]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hsplit : e = 2 * (e / 2) := by omega
        simp only [pw, h0, h1, if_false, key, hpow]
        rw [← hsplit]

def cert (p a : ℕ) (L : List ℕ) : Bool :=
  decide (1 < p) && (p - 1 == L.prod) && (pw p 64 a (p - 1) == 1) &&
    L.all (fun q => pw p 64 a ((p - 1) / q) != 1)

theorem prime_of_cert (p a : ℕ) (L : List ℕ) (hp64 : p < 2 ^ 64) (hc : cert p a L = true)
    (hL : ∀ q ∈ L, q.Prime) : p.Prime := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have hfuel : ∀ e, e ≤ p - 1 → pw p 64 a e = a ^ e % p := fun e he =>
    pw_spec p 64 a e (by omega)
  have hcast : ∀ e, (a : ZMod p) ^ e = ((a ^ e % p : ℕ) : ZMod p) := by
    intro e
    rw [ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hcast, ← hfuel _ le_rfl, hfull, Nat.cast_one]
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have h1 := hall q hx
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    rw [hcast, ← hfuel _ hle] at h
    have hlt : pw p 64 a ((p - 1) / q) < p := by
      rw [hfuel _ hle]
      exact Nat.mod_lt _ (by omega)
    have h2 := (ZMod.natCast_eq_natCast_iff' (pw p 64 a ((p - 1) / q)) 1 p).mp (by rw [h, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h2
    exact h1 h2

def P : ℕ := 350134925951
def E : ℕ := 175067462975

lemma prime_304465153 : Nat.Prime 304465153 := by
  refine prime_of_cert 304465153 15 [2, 2, 2, 2, 2, 2, 2, 2, 3, 61, 67, 97] (by norm_num)
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma prime_P : P.Prime := by
  dsimp [P]
  refine prime_of_cert 350134925951 26 [2, 5, 5, 23, 304465153] (by norm_num)
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_304465153

def Rep (d : ℕ) : Prop := ∃ x y : ℤ, (P : ℤ) = x ^ 2 + (d : ℤ) * y ^ 2

lemma not_sq_between {a s : ℤ} (hs : 0 ≤ s) (h1 : s ^ 2 < a) (h2 : a < (s + 1) ^ 2) (m : ℤ) :
    m ^ 2 ≠ a := by
  intro heq
  rcases le_or_gt 0 m with hm | hm
  · rcases le_or_gt m s with hms | hms
    · have hle : m ^ 2 ≤ s ^ 2 := by nlinarith
      linarith
    · have hge : s + 1 ≤ m := by omega
      have hle : (s + 1) ^ 2 ≤ m ^ 2 := by nlinarith
      linarith
  · have hm' : 0 ≤ -m := by omega
    rcases le_or_gt (-m) s with hms | hms
    · have hle : (-m) ^ 2 ≤ s ^ 2 := by nlinarith
      have hsq : (-m) ^ 2 = m ^ 2 := by ring
      linarith
    · have hge : s + 1 ≤ -m := by omega
      have hle : (s + 1) ^ 2 ≤ (-m) ^ 2 := by nlinarith
      have hsq : (-m) ^ 2 = m ^ 2 := by ring
      linarith

lemma zmod8_no_sol (r : ZMod 8)
    (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5) (u v : ZMod 8) :
    (7 : ZMod 8) ≠ u ^ 2 + r * v ^ 2 := by
  revert r hr u v
  decide

lemma no_rep_mod8 {d : ℕ} (hr : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 5) :
    ¬ Rep d := by
  rintro ⟨x, y, heq⟩
  have hP8 : ((P : ℤ) : ZMod 8) = 7 := by
    have hdiv : (P : ℤ) = 8 * 43766865743 + 7 := by dsimp [P] <;> norm_num
    rw [hdiv]
    push_cast
    first | decide | rfl
  have hd8 : ((d : ℤ) : ZMod 8) = ((d % 8 : ℕ) : ZMod 8) := by
    rw [Int.cast_natCast, ZMod.natCast_mod]
  have hc := congrArg (Int.castRingHom (ZMod 8)) heq
  simp only [map_add, map_mul, map_pow, Int.coe_castRingHom] at hc
  rw [hP8, hd8] at hc
  have hcast_r : ((d % 8 : ℕ) : ZMod 8) = 0 ∨ ((d % 8 : ℕ) : ZMod 8) = 1 ∨
      ((d % 8 : ℕ) : ZMod 8) = 2 ∨ ((d % 8 : ℕ) : ZMod 8) = 4 ∨ ((d % 8 : ℕ) : ZMod 8) = 5 := by
    rcases hr with h | h | h | h | h <;> rw [h] <;> simp
  exact zmod8_no_sol ((d % 8 : ℕ) : ZMod 8) hcast_r (x : ZMod 8) (y : ZMod 8) hc

lemma no_rep_euler {d : ℕ} (hd0 : 0 < d) (hdP : d < P) (hpw : pw P 64 d E = 1) :
    ¬ Rep d := by
  haveI : Fact P.Prime := ⟨prime_P⟩
  rintro ⟨x, y, heq⟩
  have hy_zmod : (y : ZMod P) ≠ 0 := by
    intro hy0
    have hdvd : (P : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y P).mp hy0
    rcases hdvd with ⟨k, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hx2 : x ^ 2 = (P : ℤ) := by dsimp [P] at heq ⊢; linarith
      exact not_sq_between (s := 591722) (by norm_num) (by dsimp [P] <;> norm_num)
        (by dsimp [P] <;> norm_num) x hx2
    · have hk2 : 1 ≤ k ^ 2 := by
        rcases lt_trichotomy k 0 with hk | rfl | hk
        · nlinarith
        · exact absurd rfl hk0
        · nlinarith
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd0
      have hx2 : (0 : ℤ) ≤ x ^ 2 := sq_nonneg x
      have hP2 : (0 : ℤ) < (P : ℤ) ^ 2 := by dsimp [P] <;> norm_num
      have hy2 : (P : ℤ) ^ 2 ≤ ((P : ℤ) * k) ^ 2 := by
        calc (P : ℤ) ^ 2 = (P : ℤ) ^ 2 * 1 := by ring
          _ ≤ (P : ℤ) ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left hk2 hP2.le
          _ = ((P : ℤ) * k) ^ 2 := by ring
      have hdy2 : (P : ℤ) ^ 2 ≤ (d : ℤ) * ((P : ℤ) * k) ^ 2 := by nlinarith
      have hPgt : (P : ℤ) < (P : ℤ) ^ 2 := by dsimp [P] <;> norm_num
      linarith
  have hd_zmod : ((d : ℕ) : ZMod P) ≠ 0 := by
    intro hd_zero
    have hdvd : P ∣ d := (ZMod.natCast_eq_zero_iff d P).mp hd_zero
    have hle : P ≤ d := Nat.le_of_dvd hd0 hdvd
    omega
  have hmod : (x : ZMod P) ^ 2 = -((d : ℕ) : ZMod P) * (y : ZMod P) ^ 2 := by
    have hc := congrArg (Int.castRingHom (ZMod P)) heq
    simp only [map_add, map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast,
      ZMod.natCast_self] at hc
    linear_combination -hc
  have hx_zmod : (x : ZMod P) ≠ 0 := by
    intro hx0
    rw [hx0] at hmod
    have hzero : (-((d : ℕ) : ZMod P)) * ((y : ZMod P) * (y : ZMod P)) = 0 := by
      linear_combination -hmod
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact hd_zmod (neg_eq_zero.mp h1)
    · rcases mul_eq_zero.mp h2 with hy | hy <;> exact hy_zmod hy
  have hdE : ((d : ℕ) : ZMod P) ^ E = 1 := by
    have hspec : pw P 64 d E = d ^ E % P := pw_spec P 64 d E (by dsimp [E] <;> norm_num)
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← hspec, hpw, Nat.cast_one]
  have hxF : (x : ZMod P) ^ (P - 1) = 1 := by
    simpa [ZMod.card P] using FiniteField.pow_card_sub_one_eq_one (x : ZMod P) hx_zmod
  have hyF : (y : ZMod P) ^ (P - 1) = 1 := by
    simpa [ZMod.card P] using FiniteField.pow_card_sub_one_eq_one (y : ZMod P) hy_zmod
  have h2E : 2 * E = P - 1 := by dsimp [E, P] <;> norm_num
  have hlhs : ((x : ZMod P) ^ 2) ^ E = 1 := by
    rw [← pow_mul, h2E, hxF]
  have hyE : ((y : ZMod P) ^ 2) ^ E = 1 := by
    rw [← pow_mul, h2E, hyF]
  have hneg1 : (-1 : ZMod P) ^ E = -1 := by
    have hE : E = 2 * 87533731487 + 1 := by dsimp [E] <;> norm_num
    rw [hE, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have hrhs : (-((d : ℕ) : ZMod P) * (y : ZMod P) ^ 2) ^ E = -1 := by
    rw [show -((d : ℕ) : ZMod P) * (y : ZMod P) ^ 2 =
      (-1 : ZMod P) * ((d : ℕ) : ZMod P) * ((y : ZMod P) ^ 2) by ring]
    rw [mul_pow, mul_pow, hneg1, hdE, hyE]
    ring
  have h1m1 : (1 : ZMod P) = -1 := by
    calc (1 : ZMod P) = ((x : ZMod P) ^ 2) ^ E := hlhs.symm
      _ = (-((d : ℕ) : ZMod P) * (y : ZMod P) ^ 2) ^ E := by rw [hmod]
      _ = -1 := hrhs
  have h20 : ((2 : ℕ) : ZMod P) = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    linear_combination h1m1
  have hdvd2 : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp h20
  have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  dsimp [P] at hle2
  omega

lemma no_rep_gauss_aux {d a s X Y : ℕ}
    (had : a < d) (hs1 : s * s < a) (hs2 : a < (s + 1) * (s + 1))
    (hXY : a * P = X * X + d * Y * Y)
    {x y : ℤ} (heq : (P : ℤ) = x ^ 2 + (d : ℤ) * y ^ 2)
    (hdvd1 : (P : ℤ) ∣ (X : ℤ) * y - (Y : ℤ) * x) : False := by
  haveI : Fact P.Prime := ⟨prime_P⟩
  rcases hdvd1 with ⟨k, hk⟩
  have hXY_int : (a : ℤ) * (P : ℤ) = (X : ℤ) ^ 2 + (d : ℤ) * (Y : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hXY
    push_cast at h
    linear_combination h
  have hbrah : ((X : ℤ) * x + (d : ℤ) * (Y : ℤ) * y) ^ 2 +
      (d : ℤ) * ((X : ℤ) * y - (Y : ℤ) * x) ^ 2 = (a : ℤ) * (P : ℤ) ^ 2 := by
    calc ((X : ℤ) * x + (d : ℤ) * (Y : ℤ) * y) ^ 2 +
          (d : ℤ) * ((X : ℤ) * y - (Y : ℤ) * x) ^ 2
        = ((X : ℤ) ^ 2 + (d : ℤ) * (Y : ℤ) ^ 2) * (x ^ 2 + (d : ℤ) * y ^ 2) := by ring
      _ = ((a : ℤ) * (P : ℤ)) * (P : ℤ) := by rw [← hXY_int, ← heq]
      _ = (a : ℤ) * (P : ℤ) ^ 2 := by ring
  set Z : ℤ := (X : ℤ) * x + (d : ℤ) * (Y : ℤ) * y
  have hZ2 : Z ^ 2 = (P : ℤ) ^ 2 * ((a : ℤ) - (d : ℤ) * k ^ 2) := by
    rw [hk] at hbrah
    linear_combination hbrah
  have hZ_zmod : (Z : ZMod P) = 0 := by
    have hc := congrArg (Int.castRingHom (ZMod P)) hZ2
    simp only [map_pow, map_mul, Int.coe_castRingHom, Int.cast_natCast,
      ZMod.natCast_self] at hc
    have hz2 : (Z : ZMod P) * (Z : ZMod P) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hz2 with h | h <;> exact h
  obtain ⟨m, hm⟩ : (P : ℤ) ∣ Z := (ZMod.intCast_zmod_eq_zero_iff_dvd Z P).mp hZ_zmod
  have hm_eq : (P : ℤ) ^ 2 * (m ^ 2 + (d : ℤ) * k ^ 2 - (a : ℤ)) = 0 := by
    rw [hm] at hZ2
    linear_combination hZ2
  have hP2_ne : ((P : ℤ) ^ 2) ≠ 0 := by dsimp [P] <;> norm_num
  have hmk : m ^ 2 + (d : ℤ) * k ^ 2 - (a : ℤ) = 0 := by
    rcases mul_eq_zero.mp hm_eq with h | h
    · exact absurd h hP2_ne
    · exact h
  have hk0 : k = 0 := by
    have had' : (a : ℤ) < (d : ℤ) := by exact_mod_cast had
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    rcases lt_trichotomy k 0 with hkn | rfl | hkp
    · have hk2 : 1 ≤ k ^ 2 := by nlinarith
      nlinarith
    · rfl
    · have hk2 : 1 ≤ k ^ 2 := by nlinarith
      nlinarith
  have hm2_eq : m ^ 2 = (a : ℤ) := by
    rw [hk0] at hmk
    linarith
  have hs1' : (s : ℤ) ^ 2 < (a : ℤ) := by
    have hc : (s : ℤ) * (s : ℤ) < (a : ℤ) := by exact_mod_cast hs1
    linarith [show (s : ℤ) ^ 2 = (s : ℤ) * (s : ℤ) by ring]
  have hs2' : (a : ℤ) < ((s : ℤ) + 1) ^ 2 := by
    have hc : (a : ℤ) < ((s + 1 : ℕ) : ℤ) * ((s + 1 : ℕ) : ℤ) := by exact_mod_cast hs2
    push_cast at hc
    linarith [show ((s : ℤ) + 1) ^ 2 = ((s : ℤ) + 1) * ((s : ℤ) + 1) by ring]
  exact not_sq_between (Nat.cast_nonneg s) hs1' hs2' m hm2_eq

lemma no_rep_gauss {d a s X Y : ℕ}
    (had : a < d) (hs1 : s * s < a) (hs2 : a < (s + 1) * (s + 1))
    (hXY : a * P = X * X + d * Y * Y) :
    ¬ Rep d := by
  haveI : Fact P.Prime := ⟨prime_P⟩
  rintro ⟨x, y, heq⟩
  have hXY_int : (a : ℤ) * (P : ℤ) = (X : ℤ) ^ 2 + (d : ℤ) * (Y : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hXY
    push_cast at h
    linear_combination h
  have hprod : ((X : ℤ) * y - (Y : ℤ) * x) * ((X : ℤ) * y + (Y : ℤ) * x) =
      (P : ℤ) * ((a : ℤ) * y ^ 2 - (Y : ℤ) ^ 2) := by
    calc ((X : ℤ) * y - (Y : ℤ) * x) * ((X : ℤ) * y + (Y : ℤ) * x)
        = ((X : ℤ) ^ 2 + (d : ℤ) * (Y : ℤ) ^ 2) * y ^ 2 -
            (Y : ℤ) ^ 2 * (x ^ 2 + (d : ℤ) * y ^ 2) := by ring
      _ = ((a : ℤ) * (P : ℤ)) * y ^ 2 - (Y : ℤ) ^ 2 * (P : ℤ) := by rw [← hXY_int, ← heq]
      _ = (P : ℤ) * ((a : ℤ) * y ^ 2 - (Y : ℤ) ^ 2) := by ring
  have hz : ((((X : ℤ) * y - (Y : ℤ) * x : ℤ) : ZMod P)) *
      ((((X : ℤ) * y + (Y : ℤ) * x : ℤ) : ZMod P)) = 0 := by
    have hc := congrArg (Int.castRingHom (ZMod P)) hprod
    simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self,
      zero_mul] at hc
    exact hc
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact no_rep_gauss_aux had hs1 hs2 hXY heq
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h1)
  · have heq' : (P : ℤ) = (-x) ^ 2 + (d : ℤ) * y ^ 2 := by linear_combination heq
    have hdvd' : (P : ℤ) ∣ (X : ℤ) * y - (Y : ℤ) * (-x) := by
      rw [show (X : ℤ) * y - (Y : ℤ) * (-x) = (X : ℤ) * y + (Y : ℤ) * x by ring]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h2
    exact no_rep_gauss_aux had hs1 hs2 hXY heq' hdvd'

def checkEntry (d tag a s X Y : ℕ) : Bool :=
  if tag == 0 then
    decide (d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 5)
  else if tag == 1 then
    decide (0 < d ∧ d < P) && (pw P 64 d E == 1)
  else if tag == 2 then
    decide (a < d ∧ s * s < a ∧ a < (s + 1) * (s + 1) ∧ a * P = X * X + d * Y * Y)
  else
    decide (1 ≤ a ∧ a < d ∧ d = a * s * s)

lemma soundEntry {d tag a s X Y : ℕ} (hc : checkEntry d tag a s X Y = true)
    (ih : ∀ m, 1 ≤ m → m < d → ¬ Rep m) : ¬ Rep d := by
  unfold checkEntry at hc
  by_cases ht0 : tag == 0
  · rw [if_pos ht0] at hc
    exact no_rep_mod8 (of_decide_eq_true hc)
  · rw [if_neg ht0] at hc
    by_cases ht1 : tag == 1
    · rw [if_pos ht1] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact no_rep_euler hc.1.1 hc.1.2 hc.2
    · rw [if_neg ht1] at hc
      by_cases ht2 : tag == 2
      · rw [if_pos ht2] at hc
        obtain ⟨had, hs1, hs2, hXY⟩ := of_decide_eq_true hc
        exact no_rep_gauss had hs1 hs2 hXY
      · rw [if_neg ht2] at hc
        obtain ⟨ha1, had, hd_eq⟩ := of_decide_eq_true hc
        rintro ⟨x, y, heq⟩
        refine ih a ha1 had ⟨x, (s : ℤ) * y, ?_⟩
        rw [hd_eq] at heq
        push_cast at heq ⊢
        linear_combination heq

def checkList : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | d, (tag, a, s, X, Y) :: rest =>
    checkEntry d tag a s X Y && checkList (d + 1) rest

lemma soundList (entries : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    ∀ d, checkList d entries = true →
      (∀ m, 1 ≤ m → m < d → ¬ Rep m) →
      (∀ m, 1 ≤ m → m < d + entries.length → ¬ Rep m) := by
  induction entries with
  | nil =>
    intro d _ ih m hm1 hmd
    simp at hmd
    exact ih m hm1 hmd
  | cons e rest ih_list =>
    obtain ⟨tag, a, s, X, Y⟩ := e
    intro d hc ih_prev
    simp only [checkList, Bool.and_eq_true] at hc
    have hd : ¬ Rep d := soundEntry hc.1 ih_prev
    have ih_next : ∀ m, 1 ≤ m → m < d + 1 → ¬ Rep m := by
      intro m hm1 hlt
      by_cases hmd : m = d
      · subst hmd; exact hd
      · exact ih_prev m hm1 (by omega)
    have hres := ih_list (d + 1) hc.2 ih_next
    intro m hm1 hlt
    simp only [List.length_cons] at hlt
    exact hres m hm1 (by omega)

def wits : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 3, 1, 658865, 163694), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 3, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (2, 5, 2, 1204078, 87833),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 11, 3, 985827, 258782), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 2, 1, 46856, 123189), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 6, 3, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 5, 2, 1101392, 95457), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 7, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 3, 5, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 2, 1, 67892, 94439),
  (2, 8, 2, 1570893, 64961), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 6, 2, 1345510, 58111), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 5, 2, 1222476, 53063), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 11, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 11, 3, 1672819, 99210), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (2, 5, 2, 328946, 121643),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 29, 5, 2344908, 201199), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 7, 2, 224123, 142636), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 11, 3, 1513037, 112698),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 14, 3, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 15, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 11, 3, 1919981, 34470), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 7, 2, 723843, 116084), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 3, 7, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 6, 5, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 18, 4, 2496196, 21263), (2, 8, 2, 1012733, 105671),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 41, 6, 1121646, 283465), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 19, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (3, 7, 5, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 20, 4, 2386033, 85533), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 6, 2, 925966, 82655), (2, 8, 2, 1482449, 57423),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 11, 3, 1760659, 62082),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 22, 3, 0, 0),
  (2, 7, 2, 1550141, 15532), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 23, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 10, 3, 1216232, 97207), (2, 15, 3, 208895, 155644), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 11, 3, 669395, 124662),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 2, 1, 551128, 42263),
  (2, 8, 2, 55839, 112013), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 6, 2, 514774, 89341), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 27, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 6, 2, 1449366, 775),
  (2, 8, 2, 1280345, 68583), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 17, 4, 2433594, 10747), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 31, 5, 3104409, 68020), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 3, 1, 995865, 14822),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 30, 3, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (3, 11, 5, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 7, 2, 836613, 79364), (3, 31, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 7, 2, 1555531, 10456), (2, 13, 3, 1675554, 77959), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 15, 3, 1539897, 99496),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 6, 7, 0, 0),
  (2, 5, 2, 120970, 76713), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 15, 3, 1790279, 81128), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 35, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 14, 3, 696586, 117851),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 6, 2, 1247090, 40909), (2, 17, 4, 1929992, 82533),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 83, 9, 3883647, 205502), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 5, 2, 1255636, 22659),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 38, 3, 0, 0),
  (3, 7, 7, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 3, 1, 977449, 16546), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (3, 14, 5, 0, 0), (3, 39, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 17, 4, 1978365, 75457), (2, 5, 2, 824102, 54633), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 3, 11, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 17, 4, 27071, 127519),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 19, 4, 1748337, 98450), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 15, 5, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 43, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 6, 2, 1007346, 52771),
  (2, 8, 2, 347333, 82797), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 5, 2, 913040, 48183), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 18, 4, 2509960, 2521), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 11, 3, 1939869, 14810), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 8, 2, 1378039, 47079), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 46, 3, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 47, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 17, 4, 1652782, 86847), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 14, 3, 1243122, 88351), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 17, 4, 2307403, 37871),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 111, 10, 5425777, 145868), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 7, 2, 1369089, 35954), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 19, 4, 247937, 120890), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 21, 4, 1379546, 109441), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 51, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (2, 17, 4, 1022252, 102951), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (3, 19, 5, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 12, 3, 382407, 91631),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 54, 3, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 15, 3, 2217001, 26116), (3, 55, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 11, 3, 542869, 84090), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 3, 13, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (2, 17, 4, 2437524, 4591), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 6, 2, 967042, 47437), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 23, 4, 1994887, 88002), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 59, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 15, 3, 439269, 97334),
  (2, 35, 5, 3500655, 506), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (3, 11, 7, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (2, 23, 4, 1461389, 104392),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 13, 3, 2132996, 1951), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (3, 22, 5, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 5, 2, 468880, 52519),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 62, 3, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 21, 4, 1162148, 103253), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 63, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 5, 2, 671804, 47703), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 17, 4, 1259519, 87213), (3, 23, 5, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 17, 4, 1971253, 59587),
  (2, 8, 2, 1359229, 40443), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 21, 4, 2410348, 51271), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 15, 3, 1882025, 53836), (2, 11, 3, 1810165, 31186),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (2, 15, 3, 1254887, 78352), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 67, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (2, 11, 3, 823403, 72306), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 5, 2, 1177532, 24411), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (2, 11, 3, 1769861, 34194),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (2, 14, 3, 1354166, 70233), (2, 24, 4, 1709843, 93785), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (3, 70, 3, 0, 0),
  (2, 23, 4, 1037643, 105148), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (3, 71, 3, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 14, 3, 280190, 85879),
  (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 5, 2, 988316, 34269), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (2, 26, 5, 1751008, 95499), (2, 21, 4, 2698086, 10505),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)]

lemma no_rep_lt_667 : ∀ d, 1 ≤ d → d < 667 → ¬ Rep d := by
  have hc : checkList 1 wits = true := by decide +kernel
  have hlen : 1 + wits.length = 667 := by decide +kernel
  have hres := soundList wits 1 hc (fun m hm1 hlt => by omega)
  rw [hlen] at hres
  exact hres

lemma sInf_eq_of (S : Set ℕ) (c : ℕ) (hc : c ∈ S) (hlt : ∀ L < c, L ∉ S) : sInf S = c :=
  le_antisymm (Nat.sInf_le hc) (le_csInf ⟨c, hc⟩ fun L hL => not_lt.1 fun h => hlt L h hL)

lemma a_P_eq : OMA.S_oeis_a218459.a P = 667 := by
  unfold OMA.S_oeis_a218459.a
  refine sInf_eq_of _ 667 ?_ ?_
  · refine ⟨by norm_num, 591722, 1, ?_⟩
    dsimp [P] <;> norm_num
  · intro d hd hmem
    exact no_rep_lt_667 d hmem.1 hd hmem.2

end OMA.DisproofA218459

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a218459.main) := by
  intro H
  have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime OMA.DisproofA218459.P) =
      OMA.DisproofA218459.P :=
    Nat.nth_count OMA.DisproofA218459.prime_P
  have h := H (Nat.count Nat.Prime OMA.DisproofA218459.P)
  dsimp only at h
  rw [hnth, OMA.DisproofA218459.a_P_eq] at h
  have hodd : Odd 667 := ⟨333, by norm_num⟩
  have hgt1 : 1 < 667 := by norm_num
  have hcomp : ¬ Nat.Prime 667 := by norm_num
  have hres := h hodd hgt1 hcomp
  have hmf : (667).minFac % 4 = 3 := by first | norm_num | decide +kernel
  omega
