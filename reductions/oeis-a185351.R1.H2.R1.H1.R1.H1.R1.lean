import OMAReductions.R_oeis_a185351_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction

lemma geom_thirteen (b : ℕ) :
    13 ^ (b + 1) - 1 = 12 * sigma 1 (13 ^ b) := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13), mul_comm]
  exact Nat.sub_eq_of_eq_add (geom_sum_mul_add (12 : ℕ) (b + 1)).symm

lemma three_valuation (b : ℕ) :
    padicValNat 3 (sigma 1 (13 ^ b)) = padicValNat 3 (b + 1) := by
  have hs : sigma 1 (13 ^ b) ≠ 0 := (sigma_pos_iff.mpr (by positivity)).ne'
  have hv := padicValNat.pow_sub_pow (p := 3) (by decide) (by decide : (1 : ℕ) < 13)
    (by decide) (by decide) (Nat.succ_ne_zero b)
  rw [one_pow, geom_thirteen, padicValNat.mul (by decide) hs] at hv
  exact Nat.add_left_cancel hv

lemma three_powers (b j : ℕ) :
    3 ^ j ∣ sigma 1 (13 ^ b) ↔ 3 ^ j ∣ b + 1 := by
  have hs : sigma 1 (13 ^ b) ≠ 0 := (sigma_pos_iff.mpr (by positivity)).ne'
  rw [padicValNat_dvd_iff_le hs, three_valuation, padicValNat_dvd_iff_le (Nat.succ_ne_zero b)]

lemma coprime_sum (b : ℕ) (hb : Even b) : Nat.Coprime 26 (sigma 1 (13 ^ b)) := by
  obtain ⟨i, hi⟩ := hb
  have hs : 13 ^ (b + 1) = 12 * sigma 1 (13 ^ b) + 1 :=
    (Nat.sub_eq_iff_eq_add (Nat.one_le_iff_ne_zero.mpr (by positivity))).mp (geom_thirteen b)
  have hmod : 13 ^ (b + 1) % 24 = 13 := by
    rw [show b + 1 = 2 * i + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hd : 13 ∣ 13 ^ (b + 1) := dvd_pow_self _ (Nat.succ_ne_zero b)
  rw [hs] at hd hmod
  have h2 : Odd (sigma 1 (13 ^ b)) := Nat.odd_iff.mpr (by clear hd; omega)
  have h13 : ¬ 13 ∣ sigma 1 (13 ^ b) := by clear hmod; omega
  exact (Nat.coprime_two_left.mpr h2).mul_left
    ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13)

lemma extract {n k c d : ℕ} (hn : Odd n) (hk : Odd k) (hc3 : Nat.Coprime 3 k)
    (hc13 : Nat.Coprime 13 k) (hcd : c * d = 18)
    (hc : c ∣ sigma 1 (13 ^ (n + 1)))
    (h3 : ¬ 3 * c ∣ sigma 1 (13 ^ (n + 1)))
    (he : 13 * (sigma 1 (13 ^ (n + 1)) * sigma 1 k) = 18 * (13 ^ (n + 1) * k)) :
    ∃ t : ℕ, Odd t ∧ Nat.Coprime 39 t ∧ k = sigma 1 (13 ^ (n + 1)) / c * t ∧
      sigma 1 (13 ^ (n + 1)) * t = c * k ∧ sigma 1 k = d * 13 ^ n * t := by
  let s := sigma 1 (13 ^ (n + 1)) / c
  have hcs : c * s = sigma 1 (13 ^ (n + 1)) := Nat.mul_div_cancel' hc
  have hp : 0 < c * s := by rw [hcs, sigma_pos_iff]; positivity
  have cp : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have sp : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have h26 : Nat.Coprime 26 s :=
    (coprime_sum _ (show Even (n + 1) from hn.add_one)).of_dvd_right ⟨c, by rw [mul_comm, hcs]⟩
  have hs2 := h26.of_dvd_left (by decide : (2 : ℕ) ∣ 26)
  have hs13 := h26.of_dvd_left (by decide : (13 : ℕ) ∣ 26)
  have hs3 : Nat.Coprime 3 s := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    h3 (hcs ▸ (show 3 * c ∣ c * s by rw [mul_comm 3]; exact Nat.mul_dvd_mul_left _ h))
  have hs18 : Nat.Coprime 18 s := hs2.mul_left (hs3.pow_left 2)
  have hs : Nat.Coprime s (d * 13 ^ n) :=
    ((hs18.of_dvd_left (show d ∣ 18 from ⟨c, by rw [mul_comm, hcd]⟩)).mul_left (hs13.pow_left n)).symm
  have eq : s * sigma 1 k = (d * 13 ^ n) * k := by
    apply Nat.mul_left_cancel (show 0 < 13 * c by positivity)
    calc
      _ = 13 * (sigma 1 (13 ^ (n + 1)) * sigma 1 k) := by rw [← hcs]; ring
      _ = _ := he
      _ = _ := by rw [← hcd, pow_succ]; ring
  obtain ⟨t, ht⟩ := hs.dvd_of_dvd_mul_left (show s ∣ d * 13 ^ n * k from ⟨_, eq.symm⟩)
  have ht' : t ∣ k := ⟨s, by rw [mul_comm, ← ht]⟩
  refine ⟨t, (Nat.odd_mul.mp (ht ▸ hk)).2, (hc3.mul_left hc13).of_dvd_right ht', ht, ?_, ?_⟩
  · rw [ht, ← hcs, mul_assoc]
  · apply Nat.mul_left_cancel sp
    rw [eq, ht]
    ring

/-- For a prime occurring once in the indicated power difference, lifting the
exponent transfers its full multiplicity in the candidate to the cofactor. -/
lemma component_exponent {p r n c t k : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hr : r ∣ n + 2) (hr0 : 0 < r) (hpr : ¬ p ∣ r) (hpc : ¬ p ∣ 12 * c)
    (hpow : p ∣ 13 ^ r - 1) (hpow2 : ¬ p ^ 2 ∣ 13 ^ r - 1)
    (ht : Odd t) (hk : Odd k) (hs : sigma 1 (13 ^ (n + 1)) * t = c * k) :
    k.factorization p = padicValNat p ((n + 2) * t) + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h13 : 1 < (13 : ℕ) ^ r := one_lt_pow₀ (by decide) hr0.ne'
  have ht0 := ht.pos.ne'
  have hk0 := hk.pos.ne'
  have hzero : 12 * c ≠ 0 := fun h => hpc (h ▸ dvd_zero _)
  have hv : padicValNat p (13 ^ r - 1) = 1 := by
    have hz := Nat.sub_ne_zero_of_lt h13
    have h1 := (padicValNat_dvd_iff_le (p := p) (n := 1) hz).mp (by simpa using hpow)
    have h2 := mt (padicValNat_dvd_iff_le (p := p) (n := 2) hz).mpr hpow2
    omega
  obtain ⟨u, hu⟩ := hr
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hu; omega
  have hnd : ¬ p ∣ 13 ^ r := by
    intro h
    have h1 : p ∣ 1 := by
      have hh := Nat.dvd_sub h hpow
      rwa [Nat.sub_sub_self h13.le] at hh
    exact hp.not_dvd_one h1
  have hl := padicValNat.pow_sub_pow ho h13 hpow hnd hu0
  rw [one_pow, ← pow_mul, ← hu, hv] at hl
  have hmul : (13 ^ (n + 2) - 1) * t = 12 * c * k := by
    rw [geom_thirteen (n + 1), mul_assoc, hs, mul_assoc]
  have hpos : 13 ^ (n + 2) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt
    (one_lt_pow₀ (by decide : (1 : ℕ) < 13) (by omega))
  have hv' := congrArg (padicValNat p) hmul
  rw [padicValNat.mul hpos ht0, hl, padicValNat.mul hzero hk0,
    padicValNat.eq_zero_of_not_dvd hpc] at hv'
  rw [Nat.factorization_def k hp, hu, padicValNat.mul (Nat.mul_ne_zero hr0.ne' hu0) ht0,
    padicValNat.mul hr0.ne' hu0, padicValNat.eq_zero_of_not_dvd hpr]
  omega

lemma component_cases {p k w : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hk : Odd k) (hw : w ≠ 0) (h4 : ¬ 4 ∣ sigma 1 k)
    (he : k.factorization p = padicValNat p w + 1) :
    (k.factorization p = 1 ∧ p + 1 ∣ sigma 1 k) ∨
    (p ∣ w ∧ p ^ 2 + p + 1 ∣ sigma 1 k) ∨ p ^ 3 ∣ w := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : sigma 1 (p ^ k.factorization p) ∣ sigma 1 k := by
    have hm := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime
      ((Nat.coprime_ordCompl hp hk.pos.ne').pow_left (k.factorization p))
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hm
    exact ⟨_, hm⟩
  rw [sigma_one_apply_prime_pow hp] at hd
  by_cases h3 : p ^ 3 ∣ w
  · exact Or.inr (Or.inr h3)
  have hv := mt (padicValNat_dvd_iff_le hw).mpr h3
  have he' : k.factorization p = 1 ∨ k.factorization p = 2 ∨ k.factorization p = 3 := by omega
  rcases he' with h | h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [h] at hd
    simpa [Finset.sum_range_succ, add_comm] using hd
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · simpa using (padicValNat_dvd_iff_le (p := p) (n := 1) hw).mpr (by omega)
    · rw [h] at hd
      simpa [Finset.sum_range_succ, add_assoc, add_left_comm, add_comm] using hd
  · rw [h] at hd
    have hd' : (p + 1) * (p ^ 2 + 1) ∣ sigma 1 k := by
      convert hd using 1
      simp [Finset.sum_range_succ]
      ring
    exact False.elim (h4 ((Nat.mul_dvd_mul (even_iff_two_dvd.mp ho.add_one)
      (even_iff_two_dvd.mp (show Odd (p ^ 2) from ho.pow).add_one)).trans hd'))

lemma single_component {p k : ℕ} (hp : Nat.Prime p) (hk : Odd k)
    (he : k.factorization p = 1) :
    ∃ u : ℕ, k = p * u ∧ sigma 1 k = (p + 1) * sigma 1 u := by
  have h := Nat.ordProj_mul_ordCompl_eq_self k p
  have hc := Nat.coprime_ordCompl hp hk.pos.ne'
  rw [he, pow_one] at h hc
  refine ⟨_, h.symm, ?_⟩
  have hm := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  have hsig : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  rw [h, hsig] at hm
  exact hm

lemma unique_single {p q k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ho : Odd p) (ho' : Odd q) (hne : ¬ q ∣ p)
    (hk : Odd k) (h4 : ¬ 4 ∣ sigma 1 k) (he : k.factorization p = 1)
    (he' : k.factorization q = 1) : False := by
  obtain ⟨u, hu, hs⟩ := single_component hp hk he
  have hou := (Nat.odd_mul.mp (hu ▸ hk)).2
  rw [hu, Nat.factorization_mul hp.ne_zero hou.pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hne, zero_add] at he'
  obtain ⟨v, _, hs'⟩ := single_component hq hou he'
  rw [hs, hs', ← mul_assoc] at h4
  exact h4 (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (even_iff_two_dvd.mp ho.add_one)
    (even_iff_two_dvd.mp ho'.add_one)) _)

lemma cofactor_dvd {n k t d u : ℕ} (he : sigma 1 k = d * 13 ^ n * t)
    (hd : Nat.Coprime u d) (h13 : Nat.Coprime u 13) (hu : u ∣ sigma 1 k) : u ∣ t := by
  rw [he] at hu
  exact (hd.mul_right (h13.pow_right n)).dvd_of_dvd_mul_left hu

lemma fifth {n k t : ℕ} (hk : Odd k) (ht : Odd t)
    (h4 : ¬ 4 ∣ sigma 1 k) (h27 : ¬ 27 ∣ sigma 1 k)
    (hs : sigma 1 (13 ^ (n + 1)) * t = 1 * k)
    (he : sigma 1 k = 18 * 13 ^ n * t) (h5 : 5 ∣ n + 2) :
    (30941 ∣ (n + 2) * t ∧ 30941 ^ 2 + 30941 + 1 ∣ t) ∨ 30941 ^ 3 ∣ (n + 2) * t := by
  have hp : Nat.Prime 30941 := by norm_num
  have hv := component_exponent hp (by decide) h5 (by decide) (by decide) (by decide)
    (by decide) (by decide) ht hk hs
  rcases component_cases hp (by decide) hk (Nat.mul_ne_zero (by omega : n + 2 ≠ 0) ht.pos.ne') h4 hv with
    ⟨_, h⟩ | ⟨hw, h⟩ | h
  · exact False.elim (h27 ((by decide : 27 ∣ (30941 : ℕ) + 1).trans h))
  · exact Or.inl ⟨hw, cofactor_dvd he (by decide) (by decide) h⟩
  · exact Or.inr h

lemma seventh {n k t : ℕ} (hk : Odd k) (ht : Odd t) (h4 : ¬ 4 ∣ sigma 1 k)
    (hs : sigma 1 (13 ^ (n + 1)) * t = 1 * k)
    (he : sigma 1 k = 18 * 13 ^ n * t) (h7 : 7 ∣ n + 2) :
    (5229043 ∣ (n + 2) * t ∧ (5229043 ^ 2 + 5229043 + 1) / 3 ∣ t) ∨
      5229043 ^ 3 ∣ (n + 2) * t := by
  have hp : Nat.Prime 5229043 := by norm_num
  have hv := component_exponent hp (by decide) h7 (by decide) (by decide) (by decide)
    (by decide) (by decide) ht hk hs
  rcases component_cases hp (by decide) hk (Nat.mul_ne_zero (by omega : n + 2 ≠ 0) ht.pos.ne') h4 hv with
    ⟨_, h⟩ | ⟨hw, h⟩ | h
  · exact False.elim (h4 ((by decide : 4 ∣ (5229043 : ℕ) + 1).trans h))
  · refine Or.inl ⟨hw, cofactor_dvd he (by decide) (by decide) (dvd_trans ?_ h)⟩
    decide
  · exact Or.inr h

lemma third {n k t : ℕ} (hk : Odd k) (ht : Odd t) (h4 : ¬ 4 ∣ sigma 1 k)
    (hs : sigma 1 (13 ^ (n + 1)) * t = 3 * k)
    (he : sigma 1 k = 6 * 13 ^ n * t) (h3 : 3 ∣ n + 2) :
    31 ∣ t ∨ (61 ∣ (n + 2) * t ∧ 97 ∣ t) ∨ 61 ^ 3 ∣ (n + 2) * t := by
  have hp : Nat.Prime 61 := by norm_num
  have hv := component_exponent hp (by decide) h3 (by decide) (by decide) (by decide)
    (by decide) (by decide) ht hk hs
  rcases component_cases hp (by decide) hk (Nat.mul_ne_zero (by omega : n + 2 ≠ 0) ht.pos.ne') h4 hv with
    ⟨_, h⟩ | ⟨hw, h⟩ | h
  · exact Or.inl (cofactor_dvd he (by decide) (by decide) ((by decide : 31 ∣ (61 : ℕ) + 1).trans h))
  · exact Or.inr (Or.inl ⟨hw, cofactor_dvd he (by decide) (by decide)
      ((by decide : 97 ∣ (61 : ℕ) ^ 2 + 61 + 1).trans h)⟩)
  · exact Or.inr (Or.inr h)

lemma ninth {n k t : ℕ} (hk : Odd k) (ht : Odd t) (h4 : ¬ 4 ∣ sigma 1 k)
    (h3 : ¬ 3 ∣ sigma 1 k) (hs : sigma 1 (13 ^ (n + 1)) * t = 9 * k)
    (he : sigma 1 k = 2 * 13 ^ n * t) (h9 : 9 ∣ n + 2) :
    (31 ∣ t ∧ 1609669 ^ 3 ∣ (n + 2) * t) ∨
      (804835 ∣ t ∧ 61 ^ 3 ∣ (n + 2) * t) ∨ (61 * 1609669) ^ 3 ∣ (n + 2) * t := by
  have hp : Nat.Prime 61 := by norm_num
  have hq : Nat.Prime 1609669 := by norm_num
  have hw : (n + 2) * t ≠ 0 := by have := ht.pos; positivity
  have hv := component_exponent hp (by decide) ((by decide : (3 : ℕ) ∣ 9).trans h9)
    (by decide) (by decide) (by decide) (by decide) (by decide) ht hk hs
  have hv' := component_exponent hq (by decide) h9 (by decide) (by decide) (by decide)
    (by decide) (by decide) ht hk hs
  have hp' := (component_cases hp (by decide) hk hw h4 hv).imp_right fun h =>
    h.resolve_left fun h' => h3 ((by decide : 3 ∣ (61 : ℕ) ^ 2 + 61 + 1).trans h'.2)
  have hq' := (component_cases hq (by decide) hk hw h4 hv').imp_right fun h =>
    h.resolve_left fun h' => h3 ((by decide : 3 ∣ (1609669 : ℕ) ^ 2 + 1609669 + 1).trans h'.2)
  rcases hp' with ⟨ep, hp1⟩ | hp3 <;> rcases hq' with ⟨eq, hq1⟩ | hq3
  · exact False.elim (unique_single hp hq (by decide) (by decide) (by decide) hk h4 ep eq)
  · exact Or.inl ⟨cofactor_dvd he (by decide) (by decide)
      ((by decide : 31 ∣ (61 : ℕ) + 1).trans hp1), hq3⟩
  · exact Or.inr (Or.inl ⟨cofactor_dvd he (by decide) (by decide)
      ((by decide : 804835 ∣ (1609669 : ℕ) + 1).trans hq1), hp3⟩)
  · refine Or.inr (Or.inr ?_)
    rw [mul_pow]
    exact (by decide : Nat.Coprime (61 ^ 3) (1609669 ^ 3)).mul_dvd_of_dvd_of_dvd hp3 hq3

/-- No factor of 3 comes from the geometric sum. The factors at orders
five and seven can only occur to the second power or at least the fourth. -/
def H1 : Prop :=
  ∀ n t : ℕ, Odd n → ¬ 3 ∣ n + 2 → Odd t → Nat.Coprime 39 t →
    (5 ∣ n + 2 → (30941 ∣ (n + 2) * t ∧ 30941 ^ 2 + 30941 + 1 ∣ t) ∨
      30941 ^ 3 ∣ (n + 2) * t) →
    (7 ∣ n + 2 → (5229043 ∣ (n + 2) * t ∧ (5229043 ^ 2 + 5229043 + 1) / 3 ∣ t) ∨
      5229043 ^ 3 ∣ (n + 2) * t) →
    sigma 1 (sigma 1 (13 ^ (n + 1)) * t) ≠ 18 * 13 ^ n * t

/-- One factor of 3 comes from the geometric sum. The prime 61 forces
either 31, a factor of 97 together with 61, or a cube. -/
def H2 : Prop :=
  ∀ n t : ℕ, Odd n → 3 ∣ n + 2 → ¬ 9 ∣ n + 2 → Odd t → Nat.Coprime 39 t →
    (31 ∣ t ∨ (61 ∣ (n + 2) * t ∧ 97 ∣ t) ∨ 61 ^ 3 ∣ (n + 2) * t) →
    sigma 1 (sigma 1 (13 ^ (n + 1)) / 3 * t) ≠ 6 * 13 ^ n * t

/-- Both factors of 3 come from the geometric sum. The primes 61 and
1609669 cannot both occur once and neither can occur exactly twice. -/
def H3 : Prop :=
  ∀ n t : ℕ, Odd n → 9 ∣ n + 2 → ¬ 27 ∣ n + 2 → Odd t → Nat.Coprime 39 t →
    ((31 ∣ t ∧ 1609669 ^ 3 ∣ (n + 2) * t) ∨ (804835 ∣ t ∧ 61 ^ 3 ∣ (n + 2) * t) ∨
      (61 * 1609669) ^ 3 ∣ (n + 2) * t) →
    sigma 1 (sigma 1 (13 ^ (n + 1)) / 9 * t) ≠ 2 * 13 ^ n * t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a185351_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 b k hb hb2 hk hc3 hc13 _ h4 _ h27 he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hn : Odd n := by obtain ⟨i, hi⟩ := hb; exact Nat.odd_iff.mpr (by omega)
  have hd3 : 3 ∣ sigma 1 (13 ^ (n + 1)) ↔ 3 ∣ n + 2 := three_powers (n + 1) 1
  have hd9 : 9 ∣ sigma 1 (13 ^ (n + 1)) ↔ 9 ∣ n + 2 := three_powers (n + 1) 2
  have h27s : ¬ 27 ∣ sigma 1 (13 ^ (n + 1)) := fun h => h27 (dvd_mul_of_dvd_left h _)
  by_cases h9 : 9 ∣ n + 2
  · have ht3 : ¬ 3 ∣ sigma 1 k := fun h => h27 (Nat.mul_dvd_mul (hd9.mpr h9) h)
    have h27n : ¬ 27 ∣ n + 2 := mt (three_powers (n + 1) 3).mpr h27s
    obtain ⟨t, ht, hct, hkt, hs, ht'⟩ :=
      extract hn hk hc3 hc13 (by decide : 9 * (2 : ℕ) = 18) (hd9.mpr h9) h27s he
    exact h3 n t hn h9 h27n ht hct (ninth hk ht h4 ht3 hs ht' h9) (hkt ▸ ht')
  by_cases ha : 3 ∣ n + 2
  · obtain ⟨t, ht, hct, hkt, hs, ht'⟩ :=
      extract hn hk hc3 hc13 (by decide : 3 * (6 : ℕ) = 18) (hd3.mpr ha) (mt hd9.mp h9) he
    exact h2 n t hn ha h9 ht hct (third hk ht h4 hs ht' ha) (hkt ▸ ht')
  obtain ⟨t, ht, hct, hkt, hs, ht'⟩ :=
    extract hn hk hc3 hc13 (by decide : 1 * (18 : ℕ) = 18) (one_dvd _) (mt hd3.mp ha) he
  have h27k : ¬ 27 ∣ sigma 1 k := fun h => h27 (dvd_mul_of_dvd_right h _)
  rw [Nat.div_one] at hkt
  exact h1 n t hn ha ht hct (fifth hk ht h4 h27k hs ht') (seventh hk ht h4 hs ht') (hkt ▸ ht')

end OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H1_R1
