import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2

-- Credit: @Cylonyx

/-! Check the short even heights. At larger heights, separate the cubic
and fifth-power outputs. At the other heights, prime support restrictions
combined with a finite check modulo 504 exclude the 13-smooth case. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem short_check : ∀ (m : Fin 20) (j : Fin 127),
    let d := 2 ^ (2 * m.val) - (2 * j.val + 3) ^ 5
    0 < d → (Nat.nthRoot 3 d) ^ 3 ≠ d := by decide

private theorem no_short {a b m : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hbo : b % 2 = 1) (hm : m < 20) : a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2 := by
  intro he
  have hpow : 0 < a ^ 3 := pow_pos (by omega) _
  rw [← pow_mul, Nat.mul_comm m 2] at he
  have hb256 : b < 256 := by
    have hk : (2 : ℕ) ^ (2 * m) < 2 ^ 40 := Nat.pow_lt_pow_right (by decide) (by omega)
    by_contra! hge
    have hp := Nat.pow_le_pow_left hge 5
    norm_num at hp hk
    omega
  let j : Fin 127 := ⟨(b - 3) / 2, by omega⟩
  have hj : 2 * j.val + 3 = b := by dsimp [j]; omega
  have hd : (2 : ℕ) ^ (2 * m) - b ^ 5 = a ^ 3 := by omega
  have ht := short_check ⟨m, hm⟩ j
  dsimp only at ht
  rw [hj, hd, Nat.nthRoot_pow (by decide : 3 ≠ 0)] at ht
  exact ht hpow rfl

private theorem cube_residue_of_square_height :
    ∀ (a : ZMod 9) (i : Fin 3), a ^ 3 = (4 : ZMod 9) ^ i.val → i.val = 0 := by decide

private theorem three_dvd_height {a b m : ℕ} (hb : 3 ∣ b)
    (he : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) : 3 ∣ m := by
  have hb9 : 9 ∣ b ^ 5 := by
    obtain ⟨j, rfl⟩ := hb
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (by decide : 9 ∣ (3 : ℕ) ^ 5) _
  have hcast := congrArg (fun n : ℕ => (n : ZMod 9)) he
  push_cast at hcast
  have hb0 : (b : ZMod 9) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hb9
  rw [hb0, add_zero, pow_right_comm, show (2 : ZMod 9) ^ 2 = 4 by decide] at hcast
  have hperiod : (4 : ZMod 9) ^ m = (4 : ZMod 9) ^ (m % 3) := by
    conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul,
      show (4 : ZMod 9) ^ 3 = 1 by decide, one_pow, mul_one]
  exact Nat.dvd_iff_mod_eq_zero.mpr
    (cube_residue_of_square_height (a : ZMod 9) ⟨m % 3, Nat.mod_lt _ (by decide)⟩ (hcast.trans hperiod))

/-- If 2 is not an `r`th power modulo a prime dividing `b`, the dyadic output is an `r`th power. -/
private theorem prime_dvd_dyadic_height_of_nonpower {r a b q k ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hdiv : r ∣ ℓ - 1)
    (h2 : (2 : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1)
    (hq : 0 < q) (hb : ℓ ∣ b) (he : a ^ r + b ^ q = 2 ^ k) : r ∣ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdegree : r * ((ℓ - 1) / r) = ℓ - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    have hℓ2 := hℓ.two_le
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hdiv
    omega
  have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff b ℓ).mpr hb
  have hc := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  push_cast at hc
  rw [hb0, zero_pow hq.ne', add_zero] at hc
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hr.ne_zero] at hc
    exact pow_ne_zero k htwo hc.symm
  have horder : orderOf ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) = r := by
    apply orderOf_eq_prime _ h2
    rw [← pow_mul, mul_comm, hdegree]
    exact ZMod.pow_card_sub_one_eq_one htwo
  have hpower : ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) ^ k = 1 := by
    rw [pow_right_comm, ← hc, ← pow_mul, hdegree]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpower

private theorem power_mem_of_support {r n : ℕ} {primes : List ℕ} {residues : List (ZMod 504)}
    (hone : (1 : ZMod 504) ∈ residues)
    (hclosed : primes.all (fun p => residues.all (fun z => decide ((p : ZMod 504) ^ r * z ∈ residues))) = true)
    (hn : 0 < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) :
    (n : ZMod 504) ^ r ∈ residues := by
  refine induction_on_primes (motive := fun n => 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) → (n : ZMod 504) ^ r ∈ residues)
    (by omega) (by intro _ _; simpa using hone) ?_ n hn hs
  intro p a hp ih hpa hs
  have ha : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpa)
  have hp' := hs p hp (dvd_mul_right _ _)
  have har := ih ha (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
  rw [Nat.cast_mul, mul_pow]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hclosed p hp') _ har)

private theorem square_height_residue {m : ℕ} (hm : 2 ≤ m) (h3 : ¬ 3 ∣ m) :
    (4 : ZMod 504) ^ m = 16 ∨ (4 : ZMod 504) ^ m = 256 := by
  have hperiod (t : ℕ) : (4 : ZMod 504) ^ 2 * ((4 : ZMod 504) ^ 3) ^ t = 16 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ ((4 : ZMod 504) ^ 3) t, ← mul_assoc, ih]
      decide
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hre : (4 : ZMod 504) ^ (2 + t) = 16 * (4 : ZMod 504) ^ (t % 3) := by
    conv_lhs => rw [← Nat.mod_add_div t 3]
    rw [pow_add, pow_add, pow_mul]
    calc
      _ = ((4 : ZMod 504) ^ 2 * ((4 : ZMod 504) ^ 3) ^ (t / 3)) * (4 : ZMod 504) ^ (t % 3) := by
        ac_rfl
      _ = _ := by rw [hperiod]
  have hrem : t % 3 = 0 ∨ t % 3 = 2 := by omega
  rcases hrem with h | h <;> rw [hre, h] <;> decide

/-- In the noncubic square branch, these two prime supports are incompatible
with the equation modulo 504. -/
private theorem no_smooth_dyadic_square {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : 2 ≤ m) (h3 : ¬ 3 ∣ m)
    (hap : ∀ p : ℕ, p.Prime → p ∣ a → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13)
    (hbp : ∀ p : ℕ, p.Prime → p ∣ b → p = 5 ∨ p = 11) :
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2 := by
  let cubes : List (ZMod 504) :=
    [1, 27, 35, 63, 91, 125, 161, 181, 189, 217, 225, 287, 315, 343, 351, 405, 413, 441, 449, 469]
  let fifths : List (ZMod 504) := [1, 5, 11, 25, 55, 101, 103, 121, 125, 275, 323, 367]
  have hac : (a : ZMod 504) ^ 3 ∈ cubes := by
    apply power_mem_of_support (primes := [3, 5, 7, 13]) (by decide) (by decide) ha
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hap p hp hd
  have hbf : (b : ZMod 504) ^ 5 ∈ fifths := by
    apply power_mem_of_support (primes := [5, 11]) (by decide) (by decide) hb
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hbp p hp hd
  have table : cubes.all (fun x => fifths.all (fun y => decide (x + y ≠ 16 ∧ x + y ≠ 256))) = true :=
    by decide
  have hne := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ hac) _ hbf)
  intro he
  have hc := congrArg (fun n : ℕ => (n : ZMod 504)) he
  push_cast at hc
  rw [pow_right_comm, show (2 : ZMod 504) ^ 2 = 4 by decide] at hc
  exact (square_height_residue hm h3).elim (fun h => hne.1 (hc.trans h))
    (fun h => hne.2 (hc.trans h))

/-- Output that is an exact cube. -/
def H1 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → 3 ∣ m → a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- Remaining heights with a prime beyond the six-prime set. -/
def H2 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 3 ∣ b →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    (∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 13 < q) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- A fifth-power output at a height outside the cubic child. -/
def H3 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → 5 ∣ m → a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

private theorem fifth_base_support {b : ℕ} (hbo : b % 2 = 1) (hb3 : ¬ 3 ∣ b)
    (hs : ∀ q : ℕ, q.Prime → q ∣ b → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13)
    (hc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) :
    ∀ q : ℕ, q.Prime → q ∣ b → q = 5 ∨ q = 11 := by
  intro q hq hd
  rcases hs q hq hd with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact (hb3 hd).elim
  · exact Or.inl rfl
  · exact (by decide : (2 : ZMod 7) ^ ((7 - 1) / 3 : ℕ) ≠ 1) (hc 7 hq hd (by decide)) |>.elim
  · exact Or.inr rfl
  · exact (by decide : (2 : ZMod 13) ^ ((13 - 1) / 3 : ℕ) ≠ 1) (hc 13 hq hd (by decide)) |>.elim

private theorem small_prime {q : ℕ} (hp : q.Prime) (hle : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have table : ∀ i : Fin 14, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
  exact table ⟨q, by omega⟩ hp

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 a b m ha hb hao hbo hcop h8 he
  by_cases hm : m < 20
  · exact no_short ha hb hbo hm he
  have hm20 : 20 ≤ m := by omega
  by_cases hdiv : 3 ∣ m
  · exact h1 ha hb hao hbo hcop h8 hm20 hdiv he
  by_cases hdiv5 : 5 ∣ m
  · exact h3 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 he
  have hb3 : ¬ 3 ∣ b := fun hb' => hdiv (three_dvd_height hb' he)
  have he' : a ^ 3 + b ^ 5 = (2 : ℕ) ^ (2 * m) := by
    simpa only [← pow_mul, Nat.mul_comm m 2] using he
  have hcube (ℓ : ℕ) (hℓ : ℓ.Prime) (hbℓ : ℓ ∣ b) (hdeg : 3 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1 := by
    by_contra h
    have := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 3) hℓ hdeg h (by decide) hbℓ he'
    omega
  have hfifth (ℓ : ℕ) (hℓ : ℓ.Prime) (haℓ : ℓ ∣ a) (hdeg : 5 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1 := by
    by_contra h
    have he'' : b ^ 5 + a ^ 3 = (2 : ℕ) ^ (2 * m) := by
      simpa only [Nat.add_comm] using he'
    have := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 5) hℓ hdeg h (by decide) haℓ he''
    omega
  by_cases hlarge : ∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 13 < q
  · exact h2 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 hb3 hcube hfifth hlarge he
  have hs : ∀ q : ℕ, q.Prime → q ∣ a * b → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
    intro q hp hq
    apply small_prime hp
    by_contra! h
    exact hlarge ⟨q, hp, hq, h⟩
  have hbs := fifth_base_support hbo hb3
    (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _)) hcube
  have has : ∀ q : ℕ, q.Prime → q ∣ a → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
    intro q hp hq
    rcases hs q hp (dvd_mul_of_dvd_left hq _) with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (by decide : (2 : ZMod 11) ^ ((11 - 1) / 5 : ℕ) ≠ 1) (hfifth 11 hp hq (by decide)) |>.elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact no_smooth_dyadic_square (by omega) (by omega) (by omega) hdiv has hbs he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2
