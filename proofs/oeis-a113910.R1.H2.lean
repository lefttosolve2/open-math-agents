import OMAReductions.R_oeis_a113910_R1
import Mathlib

open OMA.S_oeis_a113910

namespace OMA.A113910H2

/-- The part of the Moebius sum over proper divisors. -/
def Sf (n : ℕ) : ℤ :=
  ∑ d ∈ n.properDivisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ)

/-- Cleared denominator of `neck (i + 2) - neck i`. -/
def E (i : ℕ) : ℤ :=
  (i : ℤ) * lucas (i + 1) - 2 * lucas i + i * Sf (i + 2) - (i + 2) * Sf i

lemma lucas_rec (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  simp [lucas]

lemma lucasZ (n : ℕ) : (lucas (n + 2) : ℤ) = lucas n + lucas (n + 1) := by
  rw [lucas_rec]; push_cast; ring

lemma lucas_pos : ∀ n, 1 ≤ lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [lucas_rec]; have := lucas_pos n; omega

lemma lucas_mono (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ih.trans (OMA.R_oeis_a113910_R1.lucas_le_succ j)

lemma lucas_succ_le (a : ℕ) (ha : 2 ≤ a) : lucas (a + 1) ≤ 2 * lucas a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  have h1 : lucas (j + 2 + 1) = lucas (j + 1) + lucas (j + 2) := lucas_rec (j + 1)
  have h2 := OMA.R_oeis_a113910_R1.lucas_le_succ j
  omega

lemma growth25 (a : ℕ) (ha : 3 ≤ a) : 5 * lucas a ≤ 2 * lucas (a + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 3 := ⟨a - 3, by omega⟩
  have h1 : lucas (j + 3 + 2) = lucas (j + 3) + lucas (j + 4) := lucas_rec (j + 3)
  have h2 : lucas (j + 4) = lucas (j + 2) + lucas (j + 3) := lucas_rec (j + 2)
  have h3 : lucas (j + 3) = lucas (j + 1) + lucas (j + 2) := lucas_rec (j + 1)
  have h4 := OMA.R_oeis_a113910_R1.lucas_le_succ j
  omega

lemma lucas_sum (N : ℕ) : ∑ d ∈ Finset.range (N + 1), (lucas d : ℤ) = lucas (N + 2) - 1 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (lucas (N + 1 + 2) : ℤ) = lucas (N + 1) + lucas (N + 2) := lucasZ (N + 1)
    rw [h]; ring

lemma sum_odd (J : ℕ) : ∑ j ∈ Finset.range J, (lucas (2 * j + 1) : ℤ) = lucas (2 * J) - 2 := by
  induction J with
  | zero => decide
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (J + 1) = 2 * J + 2 by ring, lucasZ]
    ring

lemma sum_le_Icc (s : Finset ℕ) (N : ℕ) (hs : ∀ d ∈ s, 1 ≤ d ∧ d ≤ N) :
    ∑ d ∈ s, (lucas d : ℤ) ≤ lucas (N + 2) - 3 := by
  have hsub : s ⊆ (Finset.range (N + 1)).erase 0 := by
    intro d hd
    have := hs d hd
    rw [Finset.mem_erase, Finset.mem_range]
    omega
  calc ∑ d ∈ s, (lucas d : ℤ) ≤ ∑ d ∈ (Finset.range (N + 1)).erase 0, (lucas d : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = lucas (N + 2) - 3 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega)), lucas_sum,
          show lucas 0 = 2 from rfl]
        push_cast; ring

lemma sum_odd_le (s : Finset ℕ) (J : ℕ) (hs : ∀ d ∈ s, Odd d ∧ d < 2 * J) :
    ∑ d ∈ s, (lucas d : ℤ) ≤ lucas (2 * J) - 2 := by
  have hsub : s ⊆ (Finset.range J).image (fun j => 2 * j + 1) := by
    intro d hd
    obtain ⟨⟨t, ht⟩, hlt⟩ := hs d hd
    rw [Finset.mem_image]
    exact ⟨t, Finset.mem_range.mpr (by omega), ht.symm⟩
  calc ∑ d ∈ s, (lucas d : ℤ)
      ≤ ∑ d ∈ (Finset.range J).image (fun j => 2 * j + 1), (lucas d : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range J, (lucas (2 * j + 1) : ℤ) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simp only at h
        omega
    _ = lucas (2 * J) - 2 := sum_odd J

lemma abs_sum_mu_le (n : ℕ) (s : Finset ℕ) :
    |∑ d ∈ s, (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ)| ≤
      ∑ d ∈ s, (lucas d : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ lucas d)]
  exact mul_le_of_le_one_left (by positivity) ArithmeticFunction.abs_moebius_le_one

lemma two_le_div {d n : ℕ} (hd : d ∣ n) (hlt : d < n) : 2 ≤ n / d := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hlt
    · exact h
  rw [Nat.mul_div_cancel_left k hd0]
  rcases k with _ | _ | k
  · simp at hlt
  · simp at hlt
  · omega

lemma le_div_of_dvd {d n c : ℕ} (hc : 0 < c) (hd : d ∣ n) (h : c ≤ n / d) : d ≤ n / c := by
  rw [Nat.le_div_iff_mul_le hc]
  calc d * c ≤ d * (n / d) := Nat.mul_le_mul_left d h
    _ = n := Nat.mul_div_cancel' hd

lemma Sf_prime {p : ℕ} (hp : p.Prime) : Sf p = -1 := by
  unfold Sf
  rw [hp.properDivisors]
  simp [ArithmeticFunction.moebius_apply_prime hp, lucas]

lemma T_eq (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ)) =
      (lucas n : ℤ) + Sf n := by
  rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors,
    Nat.div_self (Nat.pos_of_ne_zero hn)]
  simp [Sf]

lemma neck_eq' (n : ℕ) (hn : n ≠ 0) : neck n = ((lucas n : ℚ) + (Sf n : ℚ)) / n := by
  rw [OMA.R_oeis_a113910_R1.neck_eq, T_eq n hn]
  push_cast
  ring

lemma crude (n : ℕ) : |Sf n| ≤ (lucas (n / 2 + 2) : ℤ) - 3 := by
  unfold Sf
  refine (abs_sum_mu_le n _).trans (sum_le_Icc _ _ fun d hd => ?_)
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨hdvd, hlt⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  exact ⟨hd0, le_div_of_dvd (by norm_num) hdvd (two_le_div hdvd hlt)⟩

lemma even_struct (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ∃ R : ℤ, Sf n = -(lucas (n / 2) : ℤ) + R ∧ |R| ≤ (lucas (n / 3 + 2) : ℤ) - 3 := by
  have h2n : 2 ∣ n := even_iff_two_dvd.mp he
  have hmem : n / 2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.div_dvd_of_dvd h2n, by omega⟩
  refine ⟨∑ d ∈ n.properDivisors.erase (n / 2),
    (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ), ?_, ?_⟩
  · unfold Sf
    rw [← Finset.add_sum_erase _ _ hmem, Nat.div_div_self h2n (by omega),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring
  · refine (abs_sum_mu_le n _).trans (sum_le_Icc _ _ fun d hd => ?_)
    rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
    obtain ⟨hne, hdvd, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have h2 := two_le_div hdvd hlt
    have h3 : 3 ≤ n / d := by
      rcases h2.eq_or_lt with h | h
      · exfalso
        apply hne
        rw [h, Nat.div_div_self hdvd (by omega)]
      · omega
    exact ⟨hd0, le_div_of_dvd (by norm_num) hdvd h3⟩

lemma odd_struct (n : ℕ) (hn : 2 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ q m : ℕ, 3 ≤ q ∧ q ≤ m ∧ q * m = n ∧ Odd m ∧
      -(lucas (m + 1) : ℤ) + 2 ≤ Sf n ∧ Sf n ≤ -(lucas (m - 2) : ℤ) - 2 := by
  have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq2 : n.minFac ≠ 2 := by
    intro h
    rw [h] at hqd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqd)
  have hq3 : 3 ≤ n.minFac := by have := hqp.two_le; omega
  have hqm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hqd
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hqq : n.minFac * n.minFac ≤ n.minFac * (n / n.minFac) := by
    rw [hqm, ← pow_two]; exact hsq
  have hqlem : n.minFac ≤ n / n.minFac := Nat.le_of_mul_le_mul_left hqq (by omega)
  have hmo : Odd (n / n.minFac) := Odd.of_dvd_nat ho (Dvd.intro_left _ hqm)
  have hmlt : n / n.minFac < n := by nlinarith
  have hmem : n / n.minFac ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro_left _ hqm, hmlt⟩
  obtain ⟨J, hJ⟩ := hmo
  have hS : Sf n = -(lucas (n / n.minFac) : ℤ) + ∑ d ∈ n.properDivisors.erase (n / n.minFac),
      (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ) := by
    unfold Sf
    rw [← Finset.add_sum_erase _ _ hmem, Nat.div_div_self hqd (by omega),
      ArithmeticFunction.moebius_apply_prime hqp]
    ring
  have hRb : |∑ d ∈ n.properDivisors.erase (n / n.minFac),
      (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ)| ≤ (lucas (2 * J) : ℤ) - 2 := by
    refine (abs_sum_mu_le n _).trans (sum_odd_le _ _ fun d hd => ?_)
    rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
    obtain ⟨hne, hdvd, hlt⟩ := hd
    have hk := two_le_div hdvd hlt
    have hqk : n.minFac ≤ n / d := Nat.minFac_le_of_dvd hk (Nat.div_dvd_of_dvd hdvd)
    have hdm : d ≤ n / n.minFac := le_div_of_dvd (by omega) hdvd hqk
    have hdo : Odd d := Odd.of_dvd_nat ho hdvd
    refine ⟨hdo, ?_⟩
    obtain ⟨t, rfl⟩ := hdo
    omega
  refine ⟨n.minFac, n / n.minFac, hq3, hqlem, hqm, ⟨J, hJ⟩, ?_, ?_⟩
  · rw [hS, hJ]
    rw [hJ] at hRb
    have h1 : (lucas (2 * J + 1 + 1) : ℤ) = lucas (2 * J) + lucas (2 * J + 1) := lucasZ (2 * J)
    have := (abs_le.mp hRb).1
    linarith
  · rw [hS, hJ]
    rw [hJ] at hRb
    have hJ1 : 1 ≤ J := by omega
    obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
    have e1 : 2 * (K + 1) + 1 - 2 = 2 * K + 1 := by omega
    have h1 : (lucas (2 * (K + 1) + 1) : ℤ) = lucas (2 * K + 1) + lucas (2 * (K + 1)) := by
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by ring, lucasZ,
        show 2 * K + 1 + 1 = 2 * (K + 1) by ring]
    rw [e1]
    have := (abs_le.mp hRb).2
    linarith

lemma m_sep (q0 m0 q2 m2 : ℕ) (hq0 : 3 ≤ q0) (hq2 : 3 ≤ q2) (h0 : q0 ≤ m0) (h2 : q2 ≤ m2)
    (ho0 : Odd m0) (ho2 : Odd m2) (h : q0 * m0 + 2 = q2 * m2) : m0 + 4 ≤ m2 ∨ m2 + 4 ≤ m0 := by
  obtain ⟨a, rfl⟩ := ho0
  obtain ⟨b, rfl⟩ := ho2
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases Nat.lt_or_ge (a + 1) b with h' | h'
    · left; omega
    · exfalso
      have hb : b = a + 1 := by omega
      subst hb
      rcases Nat.lt_or_ge q2 q0 with hq | hq
      · obtain ⟨c, rfl⟩ : ∃ c, q0 = q2 + c + 1 := ⟨q0 - q2 - 1, by omega⟩
        rcases c with _ | c
        · have : 2 * a + 3 = 2 * q2 := by nlinarith
          omega
        · nlinarith
      · nlinarith
  · exfalso
    rcases Nat.lt_or_ge q0 q2 with hq | hq
    · obtain ⟨c, rfl⟩ : ∃ c, q2 = q0 + c + 1 := ⟨q2 - q0 - 1, by omega⟩
      nlinarith
    · nlinarith
  · rcases Nat.lt_or_ge (b + 1) a with h' | h'
    · right; omega
    · exfalso
      have ha : a = b + 1 := by omega
      subst ha
      rcases Nat.lt_or_ge q0 q2 with hq | hq
      · obtain ⟨c, rfl⟩ : ∃ c, q2 = q0 + c + 1 := ⟨q2 - q0 - 1, by omega⟩
        rcases c with _ | c
        · have : 2 * b + 1 = 2 * q0 + 2 := by nlinarith
          omega
        · nlinarith
      · nlinarith

lemma odd_sep (i : ℕ) (hi : 3 ≤ i) (ho : Odd i) (htw : ¬ (i.Prime ∧ (i + 2).Prime)) :
    Sf i ≠ Sf (i + 2) := by
  have ho2 : Odd (i + 2) := ho.add_even even_two
  by_cases h0 : i.Prime
  · have h2 : ¬ (i + 2).Prime := fun h => htw ⟨h0, h⟩
    obtain ⟨q, m, hq, hqm, hn, hom, hlo, hup⟩ := odd_struct (i + 2) (by omega) ho2 h2
    rw [Sf_prime h0]
    have : (1 : ℤ) ≤ lucas (m - 2) := by exact_mod_cast lucas_pos _
    intro h; linarith
  · by_cases h2 : (i + 2).Prime
    · obtain ⟨q, m, hq, hqm, hn, hom, hlo, hup⟩ := odd_struct i (by omega) ho h0
      rw [Sf_prime h2]
      have : (1 : ℤ) ≤ lucas (m - 2) := by exact_mod_cast lucas_pos _
      intro h; linarith
    · obtain ⟨q0, m0, hq0, hqm0, hn0, hom0, hlo0, hup0⟩ := odd_struct i (by omega) ho h0
      obtain ⟨q2, m2, hq2, hqm2, hn2, hom2, hlo2, hup2⟩ := odd_struct (i + 2) (by omega) ho2 h2
      have hsep := m_sep q0 m0 q2 m2 hq0 hq2 hqm0 hqm2 hom0 hom2 (by omega)
      rcases hsep with hs | hs
      · have hl : (lucas (m0 + 1) : ℤ) ≤ lucas (m2 - 2) := by
          exact_mod_cast lucas_mono _ _ (by omega) (by omega)
        intro h; linarith
      · have hl : (lucas (m2 + 1) : ℤ) ≤ lucas (m0 - 2) := by
          exact_mod_cast lucas_mono _ _ (by omega) (by omega)
        intro h; linarith

lemma even_sep (i : ℕ) (h26 : 26 ≤ i) (he : Even i) : Sf i ≠ Sf (i + 2) := by
  have hev : i % 2 = 0 := Nat.even_iff.mp he
  obtain ⟨R0, h0, hR0⟩ := even_struct i (by omega) he
  obtain ⟨R2, h2, hR2⟩ := even_struct (i + 2) (by omega) (he.add even_two)
  have hk : (lucas ((i + 2) / 2) : ℤ) = lucas (i / 2 - 1) + lucas (i / 2) := by
    rw [show (i + 2) / 2 = (i / 2 - 1) + 2 by omega, lucasZ, show i / 2 - 1 + 1 = i / 2 by omega]
  have hm1 : (lucas ((i + 2) / 3 + 2) : ℤ) ≤ lucas (i / 3 + 2 + 1) := by
    exact_mod_cast lucas_mono _ _ (by omega) (by omega)
  have hm2 : (lucas (i / 3 + 2 + 2) : ℤ) ≤ lucas (i / 2 - 1) := by
    exact_mod_cast lucas_mono _ _ (by omega) (by omega)
  have hsum : (lucas (i / 3 + 2 + 2) : ℤ) = lucas (i / 3 + 2) + lucas (i / 3 + 2 + 1) := lucasZ _
  obtain ⟨a1, a2⟩ := abs_le.mp hR0
  obtain ⟨b1, b2⟩ := abs_le.mp hR2
  rw [h0, h2]
  intro h
  linarith

lemma not_good_of (i : ℕ) (hi : 1 ≤ i) (hne : Sf i ≠ Sf (i + 2))
    (hb : (i : ℤ) * (i + 2) * |Sf i - Sf (i + 2)| < |E i|) : ¬ Good i := by
  rintro ⟨-, hD, z, hz⟩
  have hx0 : (i : ℚ) ≠ 0 := by
    have : (0 : ℚ) < i := by exact_mod_cast hi
    exact this.ne'
  have hx2 : (i : ℚ) + 2 ≠ 0 := by positivity
  have h2 : ((i : ℚ) + 2) * neck (i + 2) =
      (lucas i : ℚ) + (lucas (i + 1) : ℚ) + (Sf (i + 2) : ℚ) := by
    rw [neck_eq' (i + 2) (by omega), lucas_rec]
    push_cast
    field_simp
  have h0 : (i : ℚ) * neck i = (lucas i : ℚ) + (Sf i : ℚ) := by
    rw [neck_eq' i (by omega)]
    field_simp
  unfold ratio at hz
  rw [div_eq_iff hD] at hz
  have key : ((z : ℚ) - i) * (E i : ℚ) = (i : ℚ) * ((i : ℚ) + 2) * ((Sf i : ℚ) - Sf (i + 2)) := by
    unfold E
    push_cast
    linear_combination (-((i : ℚ) * ((i : ℚ) + 2))) * hz - ((i : ℚ) * ((z : ℚ) + 2)) * h2 +
      ((z : ℚ) * ((i : ℚ) + 2)) * h0
  have keyZ : (z - (i : ℤ)) * E i = (i : ℤ) * ((i : ℤ) + 2) * (Sf i - Sf (i + 2)) := by
    exact_mod_cast key
  have hzi : z - (i : ℤ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at keyZ
    have hpos : (i : ℤ) * ((i : ℤ) + 2) ≠ 0 := by positivity
    rcases mul_eq_zero.mp keyZ.symm with h1 | h1
    · exact hpos h1
    · exact hne (sub_eq_zero.mp h1)
  have h1 : 1 ≤ |z - (i : ℤ)| := Int.one_le_abs hzi
  have habs := congrArg (fun t : ℤ => |t|) keyZ
  simp only [abs_mul] at habs
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ i),
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 2)] at habs
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (E i))]

/-- The growth inequality used for large indices. -/
def Pg (i : ℕ) : Prop :=
  ((i : ℤ) + 2) ^ 2 * lucas (i / 2 + 4) + 2 * lucas (i + 1) < (i : ℤ) * lucas (i + 1)

lemma growth_step (i : ℕ) (hi : 19 ≤ i) (h : Pg i) : Pg (i + 2) := by
  unfold Pg at h ⊢
  rw [show (i + 2) / 2 + 4 = (i / 2 + 4) + 1 by omega, show i + 2 + 1 = (i + 1) + 2 by omega]
  have hb : (lucas (i / 2 + 4 + 1) : ℤ) ≤ 2 * lucas (i / 2 + 4) := by
    exact_mod_cast lucas_succ_le (i / 2 + 4) (by omega)
  have hd : 5 * (lucas (i + 1) : ℤ) ≤ 2 * lucas (i + 1 + 2) := by
    exact_mod_cast growth25 (i + 1) (by omega)
  have ha : (0 : ℤ) < lucas (i / 2 + 4) := by exact_mod_cast lucas_pos _
  have hc : (0 : ℤ) < lucas (i + 1) := by exact_mod_cast lucas_pos _
  push_cast
  generalize (lucas (i / 2 + 4) : ℤ) = a at *
  generalize (lucas (i / 2 + 4 + 1) : ℤ) = b at *
  generalize (lucas (i + 1) : ℤ) = c at *
  generalize (lucas (i + 1 + 2) : ℤ) = d at *
  have hx : (19 : ℤ) ≤ i := by exact_mod_cast hi
  generalize (i : ℤ) = x at *
  have hclaim : 4 * (x + 4) ^ 2 * a < 5 * x * c := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have h1 := mul_le_mul_of_nonneg_right hcon (sq_nonneg (x + 2))
    have h2 := mul_lt_mul_of_pos_left h (by positivity : (0 : ℤ) < 4 * (x + 4) ^ 2)
    have hpoly : 0 < 5 * x * (x + 2) ^ 2 - 4 * (x + 4) ^ 2 * (x - 2) := by
      nlinarith [mul_pos (by positivity : (0 : ℤ) < x ^ 2) (by linarith : (0 : ℤ) < x - 4)]
    nlinarith [mul_pos hpoly hc]
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (x + 4)),
    mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℤ) ≤ x)]

lemma growth (i : ℕ) (hi : 19 ≤ i) : Pg i := by
  have key : ∀ j, Pg (19 + j) ∧ Pg (20 + j) := by
    intro j
    induction j with
    | zero => exact ⟨by unfold Pg; decide +kernel, by unfold Pg; decide +kernel⟩
    | succ j ih =>
      refine ⟨by rw [show 19 + (j + 1) = 20 + j by omega]; exact ih.2, ?_⟩
      rw [show 20 + (j + 1) = 19 + j + 2 by omega]
      exact growth_step _ (by omega) ih.1
  obtain ⟨j, rfl⟩ : ∃ j, i = 19 + j := ⟨i - 19, by omega⟩
  exact (key j).1

lemma quot_big (i : ℕ) (hi : 19 ≤ i) : (i : ℤ) * (i + 2) * |Sf i - Sf (i + 2)| < |E i| := by
  have hA := crude i
  have hB := crude (i + 2)
  rw [show (i + 2) / 2 + 2 = i / 2 + 2 + 1 by omega] at hB
  have hX : (lucas (i / 2 + 4) : ℤ) = lucas (i / 2 + 2) + lucas (i / 2 + 2 + 1) := lucasZ (i / 2 + 2)
  have hg := growth i hi
  unfold Pg at hg
  rw [hX] at hg
  have hLi : (lucas i : ℤ) ≤ lucas (i + 1) := by
    exact_mod_cast lucas_mono i (i + 1) (by omega) (by omega)
  have hsub : |Sf i - Sf (i + 2)| ≤
      ((lucas (i / 2 + 2) : ℤ) - 3) + ((lucas (i / 2 + 2 + 1) : ℤ) - 3) :=
    (abs_sub _ _).trans (add_le_add hA hB)
  have hA0 : (0 : ℤ) ≤ (lucas (i / 2 + 2) : ℤ) - 3 := (abs_nonneg _).trans hA
  have hB0 : (0 : ℤ) ≤ (lucas (i / 2 + 2 + 1) : ℤ) - 3 := (abs_nonneg _).trans hB
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB
  have hx : (19 : ℤ) ≤ i := by exact_mod_cast hi
  have hE : (i : ℤ) * (i + 2) *
      (((lucas (i / 2 + 2) : ℤ) - 3) + ((lucas (i / 2 + 2 + 1) : ℤ) - 3)) < E i := by
    unfold E
    generalize (lucas (i / 2 + 2) : ℤ) = A at *
    generalize (lucas (i / 2 + 2 + 1) : ℤ) = B at *
    generalize (lucas (i + 1) : ℤ) = c at *
    generalize (lucas i : ℤ) = l at *
    generalize Sf i = s0 at *
    generalize Sf (i + 2) = s2 at *
    generalize (i : ℤ) = x at *
    nlinarith [mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℤ) ≤ x),
      mul_le_mul_of_nonneg_left hA2 (by linarith : (0 : ℤ) ≤ x + 2),
      mul_nonneg (by linarith : (0 : ℤ) ≤ x + 2) (add_nonneg hA0 hB0),
      mul_nonneg (by linarith : (0 : ℤ) ≤ x + 2) (by linarith : (0 : ℤ) ≤ x + 1)]
  calc (i : ℤ) * (i + 2) * |Sf i - Sf (i + 2)|
      ≤ (i : ℤ) * (i + 2) *
        (((lucas (i / 2 + 2) : ℤ) - 3) + ((lucas (i / 2 + 2 + 1) : ℤ) - 3)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ < E i := hE
    _ ≤ |E i| := le_abs_self _

set_option maxRecDepth 100000 in
lemma S9 : Sf 9 = -4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S10 : Sf 10 = -13 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S12 : Sf 12 = -22 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S14 : Sf 14 = -31 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S15 : Sf 15 = -14 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S16 : Sf 16 = -47 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S18 : Sf 18 = -90 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S20 : Sf 20 = -127 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S22 : Sf 22 = -201 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S24 : Sf 24 = -362 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S26 : Sf 26 = -523 := by decide +kernel
lemma S11 : Sf 11 = -1 := Sf_prime (by norm_num)
lemma S13 : Sf 13 = -1 := Sf_prime (by norm_num)
lemma S17 : Sf 17 = -1 := Sf_prime (by norm_num)
lemma S19 : Sf 19 = -1 := Sf_prime (by norm_num)

lemma quot_small (i : ℕ) (h1 : 9 ≤ i) (h2 : i ≤ 18) :
    (i : ℤ) * (i + 2) * |Sf i - Sf (i + 2)| < |E i| := by
  interval_cases i <;>
    simp only [E, S9, S10, S11, S12, S13, S14, S15, S16, S17, S18, S19, S20, Nat.reduceAdd] <;>
    decide +kernel

lemma even_small (i : ℕ) (h1 : 9 ≤ i) (h2 : i < 26) (he : Even i) : Sf i ≠ Sf (i + 2) := by
  have hev : i % 2 = 0 := Nat.even_iff.mp he
  interval_cases i <;> first
    | omega
    | (simp only [S10, S12, S14, S16, S18, S20, S22, S24, S26, Nat.reduceAdd]; decide)

end OMA.A113910H2

theorem OMA.solution : OMA.R_oeis_a113910_R1.H2 := by
  intro i hi hg
  by_contra htw
  have hne : OMA.A113910H2.Sf i ≠ OMA.A113910H2.Sf (i + 2) := by
    rcases Nat.even_or_odd i with he | ho
    · by_cases h26 : 26 ≤ i
      · exact OMA.A113910H2.even_sep i h26 he
      · exact OMA.A113910H2.even_small i hi (by omega) he
    · exact OMA.A113910H2.odd_sep i (by omega) ho htw
  have hq : (i : ℤ) * (i + 2) * |OMA.A113910H2.Sf i - OMA.A113910H2.Sf (i + 2)| <
      |OMA.A113910H2.E i| := by
    by_cases h19 : 19 ≤ i
    · exact OMA.A113910H2.quot_big i h19
    · exact OMA.A113910H2.quot_small i hi (by omega)
  exact OMA.A113910H2.not_good_of i (by omega) hne hq hg
