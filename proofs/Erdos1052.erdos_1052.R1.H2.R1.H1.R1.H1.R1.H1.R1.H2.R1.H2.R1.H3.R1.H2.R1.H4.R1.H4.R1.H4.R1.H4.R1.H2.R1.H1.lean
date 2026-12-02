import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1`

Shows that no unitary perfect number `n` has `padicValNat 2 n % 4496 = 2248` and unique odd
prime `p` with `p ^ 2 ∣ n` equal to `3`.
-/

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | _ + 1, 0 => 1 % m
  | fuel + 1, n + 1 =>
    let h := powModAux a m fuel ((n + 1) / 2)
    if (n + 1) % 2 = 0 then
      (h * h) % m
    else
      (a * ((h * h) % m)) % m

private lemma powModAux_eq (a m fuel n : ℕ) (hfuel : n < 2 ^ fuel) :
    powModAux a m fuel n = a ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; simp [powModAux]
  | succ fuel ih =>
    cases n with
    | zero => simp [powModAux]
    | succ n =>
      unfold powModAux
      have hlt : (n + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hfuel; omega
      rw [ih _ hlt]
      split_ifs with h
      · have heq : n + 1 = (n + 1) / 2 + (n + 1) / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · have heq : n + 1 = 1 + ((n + 1) / 2 + (n + 1) / 2) := by omega
        conv_rhs => rw [heq, pow_add, pow_one, pow_add]
        dsimp only
        rw [← Nat.mul_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def powMod (a n m : ℕ) : ℕ := powModAux a m 140 n

private lemma powMod_eq (a n m : ℕ) (hn : n < 2 ^ 140 := by norm_num) :
    powMod a n m = a ^ n % m :=
  powModAux_eq a m 140 n hn

private lemma zmod_pow_eq_one_of_powMod {p a n : ℕ} (h : powMod a n p = 1)
    (hn : n < 2 ^ 140 := by norm_num) :
    (a : ZMod p) ^ n = 1 := by
  have h1 : a ^ n % p = 1 := by rw [← powMod_eq a n p hn, h]
  have h2 : ((a ^ n % p : ℕ) : ZMod p) = (1 : ℕ) := by rw [h1]
  simpa [ZMod.natCast_mod] using h2

private lemma zmod_pow_ne_one_of_powMod {p a n : ℕ} (hp : 1 < p)
    (h1 : powMod a n p ≠ 1)
    (hn : n < 2 ^ 140 := by norm_num) :
    (a : ZMod p) ^ n ≠ 1 := by
  intro heq
  have hcast : ((a ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hmod : a ^ n % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
  rw [Nat.mod_eq_of_lt hp, ← powMod_eq a n p hn] at hmod
  exact h1 hmod

private lemma prime_27855029 : Nat.Prime 27855029 := by
  apply lucas_primality 27855029 (2 : ZMod 27855029)
  · exact zmod_pow_eq_one_of_powMod (by decide)
  · intro q hq hdvd
    have hfac : (27855029 - 1 : ℕ) = 2 ^ 2 * 991 * 7027 := by norm_num
    rw [hfac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h3
    · rcases hq.dvd_mul.mp h1 with h2 | h991
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        subst hq2; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
      · have hq991 : q = 991 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h991
        subst hq991; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
    · have hq7027 : q = 7027 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      subst hq7027; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)

set_option maxRecDepth 4000 in
private lemma prime_54660981897803 : Nat.Prime 54660981897803 := by
  apply lucas_primality 54660981897803 (2 : ZMod 54660981897803)
  · exact zmod_pow_eq_one_of_powMod (by decide)
  · intro q hq hdvd
    have hfac : (54660981897803 - 1 : ℕ) = 2 * 7 * 140167 * 27855029 := by norm_num
    rw [hfac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h4
    · rcases hq.dvd_mul.mp h1 with h2 | h3
      · rcases hq.dvd_mul.mp h2 with h2' | h7
        · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2'
          subst hq2; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
        · have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
          subst hq7; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
      · have hq140 : q = 140167 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
        subst hq140; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
    · have hq27 : q = 27855029 := (Nat.prime_dvd_prime_iff_eq hq prime_27855029).mp h4
      subst hq27; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)

private lemma prime_589793557 : Nat.Prime 589793557 := by
  apply lucas_primality 589793557 (5 : ZMod 589793557)
  · exact zmod_pow_eq_one_of_powMod (by decide)
  · intro q hq hdvd
    have hfac : (589793557 - 1 : ℕ) = 2 ^ 2 * 3 * 11 * 113 * 39541 := by norm_num
    rw [hfac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h5
    · rcases hq.dvd_mul.mp h1 with h2 | h4
      · rcases hq.dvd_mul.mp h2 with h3 | h11
        · rcases hq.dvd_mul.mp h3 with h2' | h3'
          · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
            subst hq2; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
          · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'
            subst hq3; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
        · have hq11 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
          subst hq11; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
      · have hq113 : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
        subst hq113; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
    · have hq39 : q = 39541 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
      subst hq39; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)

set_option maxRecDepth 4000 in
private lemma prime_1958346987901459 : Nat.Prime 1958346987901459 := by
  apply lucas_primality 1958346987901459 (3 : ZMod 1958346987901459)
  · exact zmod_pow_eq_one_of_powMod (by decide)
  · intro q hq hdvd
    have hfac : (1958346987901459 - 1 : ℕ) = 2 * 3 * 7 * 11 * 7187 * 589793557 := by norm_num
    rw [hfac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h6
    · rcases hq.dvd_mul.mp h1 with h2 | h5
      · rcases hq.dvd_mul.mp h2 with h3 | h4
        · rcases hq.dvd_mul.mp h3 with h4' | h7
          · rcases hq.dvd_mul.mp h4' with h2' | h3'
            · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2'
              subst hq2; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
            · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'
              subst hq3; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
          · have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
            subst hq7; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
        · have hq11 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
          subst hq11; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
      · have hq71 : q = 7187 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
        subst hq71; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
    · have hq58 : q = 589793557 := (Nat.prime_dvd_prime_iff_eq hq prime_589793557).mp h6
      subst hq58; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)

set_option maxRecDepth 4000 in
private lemma prime_P40 : Nat.Prime 3649242312614474433351969822813739057633 := by
  apply lucas_primality 3649242312614474433351969822813739057633 (5 : ZMod 3649242312614474433351969822813739057633)
  · exact zmod_pow_eq_one_of_powMod (by decide)
  · intro q hq hdvd
    have hfac : (3649242312614474433351969822813739057633 - 1 : ℕ) =
        2 ^ 5 * 3 ^ 2 * 223 * 281 * 1889 * 54660981897803 * 1958346987901459 := by norm_num
    rw [hfac] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h7
    · rcases hq.dvd_mul.mp h1 with h2 | h6
      · rcases hq.dvd_mul.mp h2 with h3 | h5
        · rcases hq.dvd_mul.mp h3 with h4 | h281
          · rcases hq.dvd_mul.mp h4 with h5' | h223
            · rcases hq.dvd_mul.mp h5' with h2' | h3'
              · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
                subst hq2; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
              · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3')
                subst hq3; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
            · have hq223 : q = 223 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h223
              subst hq223; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
          · have hq281 : q = 281 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h281
            subst hq281; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
        · have hq1889 : q = 1889 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
          subst hq1889; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
      · have hq54 : q = 54660981897803 := (Nat.prime_dvd_prime_iff_eq hq prime_54660981897803).mp h6
        subst hq54; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)
    · have hq19 : q = 1958346987901459 := (Nat.prime_dvd_prime_iff_eq hq prime_1958346987901459).mp h7
      subst hq19; exact zmod_pow_ne_one_of_powMod (by norm_num) (by decide)

private def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}

private lemma sum_unitaryDivisors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  have hpos : 0 < n := hn.2
  have hunion : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, hc⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · left; rfl
      · right; exact ⟨⟨h1, hlt⟩, hd, hc⟩
    · rintro (rfl | ⟨⟨h1, hlt⟩, hd, hc⟩)
      · exact ⟨⟨hpos, le_refl _⟩, dvd_refl _, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨h1, hlt.le⟩, hd, hc⟩
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hunion, Finset.sum_insert hnotmem, hn.1]
  ring

private lemma sum_unitaryDivisors_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    ∑ d ∈ unitaryDivisors (a * b), d = (∑ x ∈ unitaryDivisors a, x) * (∑ y ∈ unitaryDivisors b, y) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_nbij (fun p => p.1 * p.2)
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hx1, hxa⟩, hxd, hxc⟩, ⟨⟨hy1, hyb⟩, hyd, hyc⟩⟩
    refine ⟨⟨Nat.mul_pos hx1 hy1, Nat.mul_le_mul hxa hyb⟩, mul_dvd_mul hxd hyd, ?_⟩
    have hdiv : a * b / (x * y) = (a / x) * (b / y) := by
      obtain ⟨u, hu⟩ := hxd
      obtain ⟨v, hv⟩ := hyd
      have hx0 : x ≠ 0 := by omega
      have hy0 : y ≠ 0 := by omega
      have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
      rw [hu, hv, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hx0),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hy0)]
      have : x * u * (y * v) = (x * y) * (u * v) := by ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hxy0)]
    rw [hdiv]
    have h1 : x.Coprime (b / y) := (hcop.coprime_dvd_left hxd).coprime_dvd_right (Nat.div_dvd_of_dvd hyd)
    have h2 : y.Coprime (a / x) := (hcop.symm.coprime_dvd_left hyd).coprime_dvd_right (Nat.div_dvd_of_dvd hxd)
    exact (hxc.mul_right h1).mul_left (h2.mul_right hyc)
  · rintro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
    simp only [Finset.mem_coe, Finset.mem_product, unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    have hx12 : x1 ∣ x2 := (hcop.coprime_dvd_left hp1.1.2.1 |>.coprime_dvd_right hp2.2.2.1).dvd_of_dvd_mul_right ⟨y1, by linarith⟩
    have hx21 : x2 ∣ x1 := (hcop.coprime_dvd_left hp2.1.2.1 |>.coprime_dvd_right hp1.2.2.1).dvd_of_dvd_mul_right ⟨y2, by linarith⟩
    have hx : x1 = x2 := Nat.dvd_antisymm hx12 hx21
    dsimp only at heq
    subst hx
    have hy : y1 = y2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x1) heq
    exact Prod.ext rfl hy
  · intro d hd
    simp only [Finset.mem_coe, unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdab⟩, hdd, hdc⟩
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, unitaryDivisors, Finset.mem_filter, Finset.mem_Icc]
      have hd_eq : d = Nat.gcd d a * Nat.gcd d b := by
        have h1 : d ∣ Nat.gcd d a * Nat.gcd d b := by
          exact (Nat.dvd_gcd (dvd_refl d) hdd).trans (by
            have hgcd : Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := hcop.gcd_mul d
            rw [hgcd])
        have h2 : Nat.gcd d a * Nat.gcd d b ∣ d := by
          have hcop_ab : (Nat.gcd d a).Coprime (Nat.gcd d b) :=
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
          exact hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
        exact Nat.dvd_antisymm h1 h2
      have hga_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_left a (by omega)
      have hgb_pos : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left b (by omega)
      have hdiv_ab : a * b / d = (a / Nat.gcd d a) * (b / Nat.gcd d b) := by
        apply Nat.div_eq_of_eq_mul_left (by omega)
        have h1 : Nat.gcd d a * (a / Nat.gcd d a) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
        have h2 : Nat.gcd d b * (b / Nat.gcd d b) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right d b)
        calc a * b = (Nat.gcd d a * (a / Nat.gcd d a)) * (Nat.gcd d b * (b / Nat.gcd d b)) := by rw [h1, h2]
          _ = (a / Nat.gcd d a * (b / Nat.gcd d b)) * (Nat.gcd d a * Nat.gcd d b) := by ring
          _ = (a / Nat.gcd d a * (b / Nat.gcd d b)) * d := by rw [← hd_eq]
      have hdc' : (Nat.gcd d a * Nat.gcd d b).Coprime ((a / Nat.gcd d a) * (b / Nat.gcd d b)) := by
        rwa [← hd_eq, ← hdiv_ab]
      refine ⟨⟨⟨hga_pos, Nat.le_of_dvd ha (Nat.gcd_dvd_right d a)⟩, Nat.gcd_dvd_right d a,
        hdc'.coprime_dvd_left (dvd_mul_right _ _) |>.coprime_dvd_right (dvd_mul_right _ _)⟩,
        ⟨⟨hgb_pos, Nat.le_of_dvd hb (Nat.gcd_dvd_right d b)⟩, Nat.gcd_dvd_right d b,
        hdc'.coprime_dvd_left (dvd_mul_left _ _) |>.coprime_dvd_right (dvd_mul_left _ _)⟩⟩
    · simp only
      have h1 : d ∣ Nat.gcd d a * Nat.gcd d b := by
        have hgcd : Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := hcop.gcd_mul d
        rw [← hgcd]
        exact Nat.dvd_gcd (dvd_refl d) hdd
      have h2 : Nat.gcd d a * Nat.gcd d b ∣ d := by
        have hcop_ab : (Nat.gcd d a).Coprime (Nat.gcd d b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
        exact hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      exact Nat.dvd_antisymm h2 h1
  · intro _ _; rfl

private lemma one_add_prime_pow_dvd_two_mul {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hk : 0 < k) (hdvd : p ^ k ∣ n) (hndvd : ¬ p ^ (k + 1) ∣ n) :
    1 + p ^ k ∣ 2 * n := by
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; have := hn.2; omega
    · exact h
  have hndvd_m : ¬ p ∣ m := by
    intro hpm
    apply hndvd
    rw [hm, pow_succ]
    exact mul_dvd_mul_left (p ^ k) hpm
  have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd_m).pow_left k
  have hsum := sum_unitaryDivisors_eq_two_mul hn
  rw [hm, sum_unitaryDivisors_mul (pow_pos hp.pos k) hm_pos hcop] at hsum
  have hpk_sum : ∑ x ∈ unitaryDivisors (p ^ k), x = 1 + p ^ k := by
    have hset : unitaryDivisors (p ^ k) = {1, p ^ k} := by
      ext d
      simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd1, hdpk⟩, hdd, hdc⟩
        rw [Nat.dvd_prime_pow hp] at hdd
        rcases hdd with ⟨j, hjle, rfl⟩
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · left; simp
        · right
          rcases eq_or_lt_of_le hjle with rfl | hjlt
          · rfl
          · exfalso
            have hdiv : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div hjle hp.pos
            rw [hdiv] at hdc
            have h1 : p ∣ p ^ j := dvd_pow_self p hjpos.ne'
            have h2 : p ∣ p ^ (k - j) := dvd_pow_self p (by omega)
            have h3 : p ∣ Nat.gcd (p ^ j) (p ^ (k - j)) := Nat.dvd_gcd h1 h2
            rw [hdc.gcd_eq_one] at h3
            exact hp.not_dvd_one h3
      · rintro (rfl | rfl)
        · exact ⟨⟨le_refl 1, Nat.one_le_pow k p hp.pos⟩, one_dvd _, Nat.coprime_one_left _⟩
        · exact ⟨⟨Nat.one_le_pow k p hp.pos, le_refl _⟩, dvd_refl _,
            by rw [Nat.div_self (pow_pos hp.pos k)]; exact Nat.coprime_one_right _⟩
    rw [hset, Finset.sum_pair]
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
    omega
  rw [hpk_sum, ← hm] at hsum
  exact ⟨∑ y ∈ unitaryDivisors m, y, hsum.symm⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  refine ⟨0, fun n hn hsq ha => ?_⟩
  exfalso
  set a := padicValNat 2 n
  have ha_pos : 0 < a := by omega
  have h2a_dvd : 2 ^ a ∣ n := pow_padicValNat_dvd
  have h2a_ndvd : ¬ 2 ^ (a + 1) ∣ n := by
    intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hn.2.ne').mp h
    omega
  have h1_2a_dvd : 1 + 2 ^ a ∣ 2 * n :=
    one_add_prime_pow_dvd_two_mul hn Nat.prime_two ha_pos h2a_dvd h2a_ndvd
  have h2248_dvd : 2 ^ 2248 + 1 ∣ 2 ^ a + 1 := by
    have ha_eq : a = 2248 * (2 * (a / 4496) + 1) := by omega
    rw [ha_eq, pow_mul]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2 ^ 2248) 1 ⟨a / 4496, by omega⟩
  have hP40_dvd_2248 : 3649242312614474433351969822813739057633 ∣ 2 ^ 2248 + 1 := by
    have hmod : powMod 2 2248 3649242312614474433351969822813739057633 =
        3649242312614474433351969822813739057632 := by decide
    rw [powMod_eq 2 2248 _ (by norm_num)] at hmod
    omega
  have hP40_dvd_2n : 3649242312614474433351969822813739057633 ∣ 2 * n :=
    hP40_dvd_2248.trans (h2248_dvd.trans (by rwa [add_comm]))
  have hP40_dvd_n : 3649242312614474433351969822813739057633 ∣ n :=
    (prime_P40.coprime_iff_not_dvd.mpr (by decide)).dvd_of_dvd_mul_left hP40_dvd_2n
  have hP40_nsq : ¬ 3649242312614474433351969822813739057633 ^ 2 ∣ n := by
    intro h
    have := (hsq 3649242312614474433351969822813739057633).mp ⟨prime_P40, by norm_num, h⟩
    norm_num at this
  have hP40_add1 : 1 + 3649242312614474433351969822813739057633 ∣ 2 * n :=
    one_add_prime_pow_dvd_two_mul hn prime_P40 (k := 1) (by norm_num) (by simpa using hP40_dvd_n) (by simpa using hP40_nsq)
  have h46643_prime : Nat.Prime 46643 := by norm_num
  have h46643_dvd_2n : 46643 ∣ 2 * n :=
    (show 46643 ∣ 1 + 3649242312614474433351969822813739057633 by norm_num).trans hP40_add1
  have h46643_dvd_n : 46643 ∣ n :=
    (h46643_prime.coprime_iff_not_dvd.mpr (by decide)).dvd_of_dvd_mul_left h46643_dvd_2n
  have h46643_nsq : ¬ 46643 ^ 2 ∣ n := by
    intro h
    have := (hsq 46643).mp ⟨h46643_prime, by norm_num, h⟩
    norm_num at this
  have h46643_add1 : 1 + 46643 ∣ 2 * n :=
    one_add_prime_pow_dvd_two_mul hn h46643_prime (k := 1) (by norm_num) (by simpa using h46643_dvd_n) (by simpa using h46643_nsq)
  have h13sq_dvd_2n : 13 ^ 2 ∣ 2 * n :=
    (show 13 ^ 2 ∣ 1 + 46643 by norm_num).trans h46643_add1
  have h13sq_dvd_n : 13 ^ 2 ∣ n :=
    (show (13 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left h13sq_dvd_2n
  have h13_eq_3 := (hsq 13).mp ⟨by norm_num, by norm_num, h13sq_dvd_n⟩
  norm_num at h13_eq_3
