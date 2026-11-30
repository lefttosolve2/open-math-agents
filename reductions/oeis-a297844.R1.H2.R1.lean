import OMAReductions.R_oeis_a297844_R1

-- Reduction oeis-a297844.R1.H2.R1 of step oeis-a297844.R1.H2
-- Credit: @AndreaCicca

/-!
Structural reduction of the odd composite branch `oeis-a297844.R1.H2`:
1. Any odd `m > 1` with `a m = 2 * p ^ 5` has `Even m.divisors.card` and `¬ IsSquare m`.
2. Since `¬ m.Prime`, `m.divisors.card = 4` is impossible (`d ^ 5 + 1 = t ^ 5` has no solution
   with `1 < d`), so `6 ≤ m.divisors.card` (ruling out odd semiprimes and odd prime cubes).
3. `m < p`.
4. Bounding the odd reciprocal fifth-power tail gives `1035 < m` in general and `7000 < m`
   when `¬ 3 ∣ m`. We split on `3 ∣ m` (`H1`) vs `¬ 3 ∣ m` (`H2`).
-/

namespace OMA.R_oeis_a297844_R1_H2_R1

open OMA.S_oeis_a297844

private theorem sum_mod_two_of_odd {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ d ∈ s, Odd (f d)) : (∑ d ∈ s, f d) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have hx_odd := Nat.odd_iff.mp (h x (Finset.mem_insert_self x t))
    have ht_odd := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    omega

private theorem even_card_divisors_and_not_square {p m : ℕ} (hm : 1 < m) (hodd : Odd m)
    (ha : a m = 2 * p ^ 5) : Even m.divisors.card ∧ ¬ IsSquare m := by
  have hm0 : m ≠ 0 := by omega
  have hterm_odd : ∀ d ∈ m.divisors, Odd ((max d (m / d)) ^ 5) := by
    intro d hd
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    have hboth : Odd d ∧ Odd (m / d) := by
      have hodd' := hodd
      rw [← hmul] at hodd'
      exact Nat.odd_mul.mp hodd'
    have hmax : Odd (max d (m / d)) := by
      rcases le_total d (m / d) with hle | hle
      · rw [max_eq_right hle]; exact hboth.2
      · rw [max_eq_left hle]; exact hboth.1
    exact hmax.pow
  have heven : Even m.divisors.card := by
    have hmod := sum_mod_two_of_odd hterm_odd
    change (a m) % 2 = m.divisors.card % 2 at hmod
    rw [ha] at hmod
    exact Nat.even_iff.mpr (by omega)
  refine ⟨heven, ?_⟩
  rintro ⟨r, hrr⟩
  have hrmem : r ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨r, hrr⟩, hm0⟩
  let L := m.divisors.filter (· < r)
  let U := m.divisors.filter (r < ·)
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro d hdL hdU
    have h1 := (Finset.mem_filter.mp hdL).2
    have h2 := (Finset.mem_filter.mp hdU).2
    omega
  have hunion : L ∪ U = m.divisors.erase r := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, L, U]
    constructor
    · rintro (⟨hd, hlt⟩ | ⟨hd, hgt⟩) <;> exact ⟨by omega, hd⟩
    · rintro ⟨hne, hd⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr ⟨hd, hgt⟩
  have hcard_er : m.divisors.card = L.card + U.card + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact (Finset.card_erase_add_one hrmem).symm
  have hbij : L.card = U.card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hdL
      have hd_mem := (Finset.mem_filter.mp hdL).1
      have hd_lt := (Finset.mem_filter.mp hdL).2
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩, ?_⟩
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1_mem := (Finset.mem_filter.mp hd₁).1
      have h2_mem := (Finset.mem_filter.mp hd₂).1
      have h1_dvd := (Nat.mem_divisors.mp h1_mem).1
      have h2_dvd := (Nat.mem_divisors.mp h2_mem).1
      have hpos : 0 < m / d₁ := by
        have := (Finset.mem_filter.mp hd₁).2
        have hm1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' h1_dvd
        nlinarith
      have hmul1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' h1_dvd
      have hmul2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' h2_dvd
      rw [← heq] at hmul2
      exact Nat.mul_right_cancel hpos (hmul1.trans hmul2.symm)
    · intro u huU
      have hu_mem := (Finset.mem_filter.mp huU).1
      have hu_gt := (Finset.mem_filter.mp huU).2
      have hu_dvd : u ∣ m := (Nat.mem_divisors.mp hu_mem).1
      have hum : u * (m / u) = m := Nat.mul_div_cancel' hu_dvd
      refine ⟨m / u, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_dvd, hm0⟩, ?_⟩, ?_⟩
      · by_contra hle
        rw [not_lt] at hle
        have hr0 : 0 < r := by nlinarith
        have hlt_sq : r * r < u * (m / u) := by nlinarith
        omega
      · exact Nat.div_div_self hu_dvd hm0
  rw [hbij] at hcard_er
  obtain ⟨k, hk⟩ := heven
  omega

private theorem six_le_card_divisors {p m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime)
    (heven : Even m.divisors.card) (hnsq : ¬ IsSquare m) (ha : a m = 2 * p ^ 5) :
    6 ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  set d := m.minFac
  set e := m / d
  have hp_d : d.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd_dvd : d ∣ m := Nat.minFac_dvd m
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun h => hnp (h ▸ hp_d))
  have hde_eq : d * e = m := Nat.mul_div_cancel' hd_dvd
  have hd1 : 1 < d := hp_d.one_lt
  have he1 : 1 < e := by nlinarith
  have he_lt : e < m := by nlinarith
  have hde_ne : d ≠ e := fun h => hnsq ⟨d, by rw [← hde_eq, h]⟩
  have hd_le_e : d ≤ e := by
    have he0 : e ≠ 0 := by omega
    have he_ne1 : e ≠ 1 := by omega
    have hep : e.minFac.Prime := Nat.minFac_prime he_ne1
    have hed : e.minFac ∣ m := (Nat.minFac_dvd e).trans (Nat.div_dvd_of_dvd hd_dvd)
    exact (Nat.minFac_le_of_dvd hep.two_le hed).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd e))
  have hde_lt : d < e := lt_of_le_of_ne hd_le_e hde_ne
  let T : Finset ℕ := {1, d, e, m}
  have hTsub : T ⊆ m.divisors := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hd_dvd, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩
  have hTcard : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hge4 : 4 ≤ m.divisors.card := hTcard ▸ Finset.card_le_card hTsub
  have hne4 : m.divisors.card ≠ 4 := by
    intro h4
    have hdiv_eq : T = m.divisors := Finset.eq_of_subset_of_card_le hTsub (by rw [hTcard, h4])
    have ha_eval : a m = 2 * (m ^ 5 + e ^ 5) := by
      unfold a
      rw [← hdiv_eq]
      dsimp [T]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      have hm1 : m / 1 = m := Nat.div_one m
      have hmm : m / m = 1 := Nat.div_self (by omega)
      have hmd : m / d = e := rfl
      have hme : m / e = d := by rw [← hde_eq]; exact Nat.mul_div_cancel d (by omega)
      rw [hm1, hmm, hmd, hme, max_eq_right hm.le, max_eq_right hde_lt.le,
        max_eq_left hde_lt.le, max_eq_left hm.le]
      ring
    have hm_prod : m = e * d := by rw [← hde_eq, mul_comm]
    have hpow_eq : e ^ 5 * (d ^ 5 + 1) = p ^ 5 := by
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc
        2 * (e ^ 5 * (d ^ 5 + 1)) = 2 * (e ^ 5 * d ^ 5 + e ^ 5) := by ring
        _ = 2 * ((e * d) ^ 5 + e ^ 5) := by rw [mul_pow]
        _ = 2 * (m ^ 5 + e ^ 5) := by rw [← hm_prod]
        _ = a m := ha_eval.symm
        _ = 2 * p ^ 5 := ha
    have hedvd : e ^ 5 ∣ p ^ 5 := ⟨d ^ 5 + 1, hpow_eq.symm⟩
    have hep : e ∣ p := (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp hedvd
    obtain ⟨t, rfl⟩ := hep
    rw [mul_pow] at hpow_eq
    have he5 : 0 < e ^ 5 := by positivity
    have hpow_cancel : d ^ 5 + 1 = t ^ 5 := Nat.mul_left_cancel he5 hpow_eq
    have hdt : d < t := by
      by_contra hle
      have hpow_le : t ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have hd1_le : (d + 1) ^ 5 ≤ t ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hexp : (d + 1) ^ 5 = d ^ 5 + 5 * d ^ 4 + 10 * d ^ 3 + 10 * d ^ 2 + 5 * d + 1 := by ring
    omega
  obtain ⟨k, hk⟩ := heven
  omega

private theorem m_lt_p {p m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime) (ha : a m = 2 * p ^ 5) :
    m < p := by
  have hm0 : m ≠ 0 := by omega
  set d := m.minFac
  have hp_d : d.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd_dvd : d ∣ m := Nat.minFac_dvd m
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun h => hnp (h ▸ hp_d))
  have hd1 : 1 < d := hp_d.one_lt
  let T : Finset ℕ := {1, d, m}
  have hTsub : T ⊆ m.divisors := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hd_dvd, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩
  have hsum_le : ∑ x ∈ T, (max x (m / x)) ^ 5 ≤ a m :=
    Finset.sum_le_sum_of_subset hTsub
  have hsum_eval : ∑ x ∈ T, (max x (m / x)) ^ 5 = 2 * m ^ 5 + (max d (m / d)) ^ 5 := by
    dsimp [T]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton, Nat.div_one, Nat.div_self (by omega),
      max_eq_right hm.le, max_eq_left hm.le]
    ring
  have hpos : 0 < (max d (m / d)) ^ 5 := by
    have : 0 < max d (m / d) := lt_of_lt_of_le (by omega) (le_max_left d (m / d))
    positivity
  have hpow_lt : m ^ 5 < p ^ 5 := by omega
  by_contra hle
  have hpow_le : p ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left (by omega) 5
  omega

private theorem sum_inv_odd_pow5_tail_ge (N : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 3 N, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 ≤
      1 / 2592 - 1 / (32 * ((N : ℚ) + 1) ^ 4) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 3 2 = ∅ := by decide
    rw [hIcc, Finset.sum_empty]
    norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 3 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    set t : ℚ := ((m + 1 : ℕ) : ℚ)
    have ht3 : (3 : ℚ) ≤ t := by
      dsimp [t]
      exact_mod_cast (by omega : 3 ≤ m + 1)
    have hstep : (1 : ℚ) / (2 * t + 1) ^ 5 ≤ 1 / (32 * t ^ 4) - 1 / (32 * (t + 1) ^ 4) := by
      have hden1 : (0 : ℚ) < (2 * t + 1) ^ 5 := by positivity
      have hden2 : (0 : ℚ) < 32 * t ^ 4 * (t + 1) ^ 4 := by positivity
      have hsub : 1 / (32 * t ^ 4) - 1 / (32 * (t + 1) ^ 4) =
          ((t + 1) ^ 4 - t ^ 4) / (32 * t ^ 4 * (t + 1) ^ 4) := by
        field_simp
      rw [hsub, div_le_div_iff₀ hden1 hden2]
      have hpoly : ((t + 1) ^ 4 - t ^ 4) * (2 * t + 1) ^ 5 - 32 * t ^ 4 * (t + 1) ^ 4 =
          96 * t ^ 8 + 384 * t ^ 7 + 736 * t ^ 6 + 864 * t ^ 5 + 648 * t ^ 4 +
            304 * t ^ 3 + 86 * t ^ 2 + 14 * t + 1 := by ring
      have ht0 : 0 ≤ t := by linarith
      nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3, pow_nonneg ht0 4,
        pow_nonneg ht0 5, pow_nonneg ht0 6, pow_nonneg ht0 7, pow_nonneg ht0 8]
    have ht_eq : (m : ℚ) + 1 = t := by push_cast [t]; ring
    have ht_succ : (((m + 1 : ℕ) : ℚ) + 1) = t + 1 := by push_cast [t]; ring
    rw [ht_eq] at ih
    rw [ht_succ]
    linarith

private theorem sum_inv_odd_pow5_tail (N : ℕ) :
    ∑ k ∈ Finset.Icc 3 N, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 ≤ 1 / 2592 := by
  by_cases hN : 2 ≤ N
  · have h := sum_inv_odd_pow5_tail_ge N hN
    have hpos : (0 : ℚ) ≤ 1 / (32 * ((N : ℚ) + 1) ^ 4) := by positivity
    linarith
  · have hIcc : Finset.Icc 3 N = ∅ := by ext x; simp; omega
    rw [hIcc, Finset.sum_empty]
    norm_num

private theorem a_upper_bound {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    (a m : ℚ) ≤
      2 * (m : ℚ) ^ 5 * (1 + (if 3 ∣ m then (1 : ℚ) / 243 else 0) + 1 / 3125 + 1 / 2592) := by
  classical
  have hm0 : m ≠ 0 := by omega
  let D' := (m.divisors.erase 1).erase m
  have h1mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
  have hmmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩
  have h1nem : (1 : ℕ) ≠ m := by omega
  have hsplit : m.divisors = insert m (insert 1 D') := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_erase, D']
    constructor
    · intro hd
      by_cases hdm : d = m
      · exact Or.inl hdm
      · by_cases hd1 : d = 1
        · exact Or.inr (Or.inl hd1)
        · exact Or.inr (Or.inr ⟨hdm, hd1, hd⟩)
    · rintro (rfl | rfl | ⟨_, _, hd⟩) <;> assumption
  have hm_not : m ∉ insert 1 D' := by simp [D', h1nem.symm]
  have h1_not : 1 ∉ D' := by simp [D']
  have ha_split : (a m : ℚ) =
      2 * (m : ℚ) ^ 5 + ∑ d ∈ D', ((max d (m / d) : ℕ) : ℚ) ^ 5 := by
    have hnat : a m = 2 * m ^ 5 + ∑ d ∈ D', (max d (m / d)) ^ 5 := by
      unfold a
      rw [hsplit, Finset.sum_insert hm_not, Finset.sum_insert h1_not,
        Nat.div_self (by omega), Nat.div_one, max_eq_left hm.le, max_eq_right hm.le]
      ring
    have hq : ((a m : ℕ) : ℚ) = ((2 * m ^ 5 + ∑ d ∈ D', (max d (m / d)) ^ 5 : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at hq
    exact hq
  let phi : ℕ → ℕ := fun d => (min d (m / d) - 1) / 2
  have hphi_props : ∀ d ∈ D', 2 * phi d + 1 = min d (m / d) ∧ 1 ≤ phi d ∧ phi d ≤ m ∧
      (¬ 3 ∣ m → 2 ≤ phi d) ∧
      ((max d (m / d) : ℕ) : ℚ) = (m : ℚ) / (2 * (phi d : ℚ) + 1) := by
    intro d hd
    have hdm : d ≠ m := (Finset.mem_erase.mp hd).1
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hd_mem : d ∈ m.divisors := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_gt1 : 1 < d := by omega
    have hmd_ne0 : m / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hmd_ne1 : m / d ≠ 1 := fun h1 => by rw [h1, mul_one] at hmul; exact hdm hmul
    have hmd_gt1 : 1 < m / d := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hmd_ne0) hmd_ne1.symm
    have hboth : Odd d ∧ Odd (m / d) := by
      have hodd' := hodd
      rw [← hmul] at hodd'
      exact Nat.odd_mul.mp hodd'
    have hmin_ge3 : 3 ≤ min d (m / d) := by
      have hd_ge3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hboth.1; omega
      have hmd_ge3 : 3 ≤ m / d := by obtain ⟨k, hk⟩ := hboth.2; omega
      exact le_min hd_ge3 hmd_ge3
    have hmin_odd : Odd (min d (m / d)) := by
      rcases le_total d (m / d) with hle | hle
      · rw [min_eq_left hle]; exact hboth.1
      · rw [min_eq_right hle]; exact hboth.2
    have hmin_dvd : min d (m / d) ∣ m := by
      rcases le_total d (m / d) with hle | hle
      · rw [min_eq_left hle]; exact hd_dvd
      · rw [min_eq_right hle]; exact Nat.div_dvd_of_dvd hd_dvd
    have hmin_le : min d (m / d) ≤ m := Nat.le_of_dvd (by omega) hmin_dvd
    obtain ⟨k, hk⟩ := hmin_odd
    have hk_eq : phi d = k := by dsimp [phi]; omega
    have h1eq : 2 * phi d + 1 = min d (m / d) := by omega
    have h3ne : ¬ 3 ∣ m → 2 ≤ phi d := by
      intro hn3
      have hne3 : min d (m / d) ≠ 3 := fun h => hn3 (h ▸ hmin_dvd)
      omega
    have hprod_eq : min d (m / d) * max d (m / d) = m := by
      rw [min_mul_max, hmul]
    have hrat_eq : ((max d (m / d) : ℕ) : ℚ) = (m : ℚ) / (2 * (phi d : ℚ) + 1) := by
      have hq : ((min d (m / d) : ℕ) : ℚ) * ((max d (m / d) : ℕ) : ℚ) = (m : ℚ) := by
        exact_mod_cast hprod_eq
      have hminq : ((min d (m / d) : ℕ) : ℚ) = 2 * (phi d : ℚ) + 1 := by
        exact_mod_cast h1eq.symm
      rw [hminq] at hq
      have hden : (2 * (phi d : ℚ) + 1) ≠ 0 := by positivity
      exact (eq_div_iff hden).mpr (by linarith)
    exact ⟨h1eq, by omega, by omega, h3ne, hrat_eq⟩
  let s := if 3 ∣ m then 1 else 2
  have hmaps : Set.MapsTo phi D' (Finset.Icc s m) := by
    intro d hd
    have hp := hphi_props d hd
    simp only [Finset.mem_coe, Finset.mem_Icc, s]
    split_ifs with h3
    · exact ⟨hp.2.1, hp.2.2.1⟩
    · exact ⟨hp.2.2.2.1 h3, hp.2.2.1⟩
  have hsum_term : ∑ d ∈ D', ((max d (m / d) : ℕ) : ℚ) ^ 5 =
      ∑ d ∈ D', (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(hphi_props d hd).2.2.2.2, div_pow]
  have hfib := Finset.sum_fiberwise_of_maps_to (f := fun d => (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5)
    hmaps
  have hfib_le : ∀ k ∈ Finset.Icc s m,
      (∑ d ∈ D' with phi d = k, (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5) ≤
        2 * ((m : ℚ) ^ 5 / (2 * (k : ℚ) + 1) ^ 5) := by
    intro k hk
    have hcongr : ∑ d ∈ D' with phi d = k, (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5 =
        ((D'.filter (fun d => phi d = k)).card : ℚ) * ((m : ℚ) ^ 5 / (2 * (k : ℚ) + 1) ^ 5) := by
      have h1 : ∑ d ∈ D' with phi d = k, (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5 =
          ∑ _d ∈ D' with phi _d = k, ((m : ℚ) ^ 5 / (2 * (k : ℚ) + 1) ^ 5) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.mp hd).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    have hcard_le2 : (D'.filter (fun d => phi d = k)).card ≤ 2 := by
      have hsub2 : D'.filter (fun d => phi d = k) ⊆ {2 * k + 1, m / (2 * k + 1)} := by
        intro d hd
        have hdD' := (Finset.mem_filter.mp hd).1
        have hphik := (Finset.mem_filter.mp hd).2
        have hmink : min d (m / d) = 2 * k + 1 := by
          rw [← (hphi_props d hdD').1, hphik]
        have hd_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hdD').2).2
        have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases le_total d (m / d) with hle | hle
        · left
          rwa [min_eq_left hle] at hmink
        · right
          rw [min_eq_right hle] at hmink
          rw [hmink] at hmul
          rw [← hmul]
          exact (Nat.mul_div_cancel d (by omega)).symm
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    have hcardQ : ((D'.filter (fun d => phi d = k)).card : ℚ) ≤ 2 := by exact_mod_cast hcard_le2
    exact mul_le_mul_of_nonneg_right hcardQ (by positivity)
  have hsum_Icc : ∑ k ∈ Finset.Icc s m, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 ≤
      (if 3 ∣ m then (1 : ℚ) / 243 else 0) + 1 / 3125 + 1 / 2592 := by
    by_cases h3 : 3 ∣ m
    · have hs_eq : s = 1 := if_pos h3
      rw [hs_eq, if_pos h3]
      have hsub_tail : Finset.Icc 1 m ⊆ insert 1 (insert 2 (Finset.Icc 3 m)) := by
        intro k hk
        simp only [Finset.mem_Icc, Finset.mem_insert] at hk ⊢
        omega
      have hsum1 : ∑ k ∈ Finset.Icc 1 m, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 ≤
          ∑ k ∈ insert 1 (insert 2 (Finset.Icc 3 m)), (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_tail fun _ _ _ => by positivity
      have h1not : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 m) := by simp
      have h2not : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
      rw [Finset.sum_insert h1not, Finset.sum_insert h2not] at hsum1
      have htail := sum_inv_odd_pow5_tail m
      norm_num at hsum1 htail ⊢
      linarith
    · have hs_eq : s = 2 := if_neg h3
      rw [hs_eq, if_neg h3]
      have hsub_tail : Finset.Icc 2 m ⊆ insert 2 (Finset.Icc 3 m) := by
        intro k hk
        simp only [Finset.mem_Icc, Finset.mem_insert] at hk ⊢
        omega
      have hsum1 : ∑ k ∈ Finset.Icc 2 m, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 ≤
          ∑ k ∈ insert 2 (Finset.Icc 3 m), (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_tail fun _ _ _ => by positivity
      have h2not : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
      rw [Finset.sum_insert h2not] at hsum1
      have htail := sum_inv_odd_pow5_tail m
      norm_num at hsum1 htail ⊢
      linarith
  calc
    (a m : ℚ) = 2 * (m : ℚ) ^ 5 + ∑ d ∈ D', (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5 := by
      rw [ha_split, hsum_term]
    _ = 2 * (m : ℚ) ^ 5 +
          ∑ k ∈ Finset.Icc s m, ∑ d ∈ D' with phi d = k, (m : ℚ) ^ 5 / (2 * (phi d : ℚ) + 1) ^ 5 := by
      rw [← hfib]
    _ ≤ 2 * (m : ℚ) ^ 5 + ∑ k ∈ Finset.Icc s m, 2 * ((m : ℚ) ^ 5 / (2 * (k : ℚ) + 1) ^ 5) := by
      linarith [Finset.sum_le_sum hfib_le]
    _ = 2 * (m : ℚ) ^ 5 * (1 + ∑ k ∈ Finset.Icc s m, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5) := by
      have hfactor : ∀ k ∈ Finset.Icc s m,
          2 * ((m : ℚ) ^ 5 / (2 * (k : ℚ) + 1) ^ 5) =
            (2 * (m : ℚ) ^ 5) * ((1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5) := fun k _ => by ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      ring
    _ ≤ 2 * (m : ℚ) ^ 5 * (1 + (if 3 ∣ m then (1 : ℚ) / 243 else 0) + 1 / 3125 + 1 / 2592) := by
      have hnonneg : (0 : ℚ) ≤ 2 * (m : ℚ) ^ 5 := by positivity
      have hsum_add : 1 + ∑ k ∈ Finset.Icc s m, (1 : ℚ) / (2 * (k : ℚ) + 1) ^ 5 ≤
          1 + (if 3 ∣ m then (1 : ℚ) / 243 else 0) + 1 / 3125 + 1 / 2592 := by linarith
      exact mul_le_mul_of_nonneg_left hsum_add hnonneg

private theorem lower_bounds_on_m {p m : ℕ} (hm : 1 < m) (hodd : Odd m) (hmp : m < p)
    (ha : a m = 2 * p ^ 5) : 1035 < m ∧ (¬ 3 ∣ m → 7000 < m) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm4_pos : (0 : ℚ) < (m : ℚ) ^ 4 := by positivity
  have hp_ge : (m : ℚ) + 1 ≤ (p : ℚ) := by exact_mod_cast (by omega : m + 1 ≤ p)
  have hp5_le : 2 * ((m : ℚ) + 1) ^ 5 ≤ (a m : ℚ) := by
    have hq : (a m : ℚ) = 2 * (p : ℚ) ^ 5 := by exact_mod_cast ha
    rw [hq]
    have h1 : ((m : ℚ) + 1) ^ 5 ≤ (p : ℚ) ^ 5 := pow_le_pow_left₀ (by linarith) hp_ge 5
    linarith
  have hm_exp : (m : ℚ) ^ 5 + 5 * (m : ℚ) ^ 4 ≤ ((m : ℚ) + 1) ^ 5 := by
    have hring : ((m : ℚ) + 1) ^ 5 =
        (m : ℚ) ^ 5 + 5 * (m : ℚ) ^ 4 + 10 * (m : ℚ) ^ 3 + 10 * (m : ℚ) ^ 2 + 5 * (m : ℚ) + 1 := by
      ring
    nlinarith [pow_nonneg hm_pos.le 2, pow_nonneg hm_pos.le 3]
  have ha_ub := a_upper_bound hm hodd
  constructor
  · have hcoef : (if 3 ∣ m then (1 : ℚ) / 243 else 0) + 1 / 3125 + 1 / 2592 < 1 / 207 := by
      split_ifs <;> norm_num
    have hmul_strict : 2 * (m : ℚ) ^ 5 * (1 + (if 3 ∣ m then (1 : ℚ) / 243 else 0) + 1 / 3125 + 1 / 2592) <
        2 * (m : ℚ) ^ 5 * (1 + 1 / 207) := by
      have hm5_pos : 0 < 2 * (m : ℚ) ^ 5 := by positivity
      exact mul_lt_mul_of_pos_left (by linarith) hm5_pos
    have hgap : (1035 : ℚ) * (m : ℚ) ^ 4 < (m : ℚ) ^ 5 := by linarith
    have hq : (1035 : ℚ) * (m : ℚ) ^ 4 < (m : ℚ) * (m : ℚ) ^ 4 := by
      calc
        (1035 : ℚ) * (m : ℚ) ^ 4 < (m : ℚ) ^ 5 := hgap
        _ = (m : ℚ) * (m : ℚ) ^ 4 := by ring
    have hltq : (1035 : ℚ) < (m : ℚ) := lt_of_mul_lt_mul_right hq hm4_pos.le
    exact_mod_cast hltq
  · intro hn3
    rw [if_neg hn3] at ha_ub
    have hgap : (7000 : ℚ) * (m : ℚ) ^ 4 < (m : ℚ) ^ 5 := by linarith
    have hq : (7000 : ℚ) * (m : ℚ) ^ 4 < (m : ℚ) * (m : ℚ) ^ 4 := by
      calc
        (7000 : ℚ) * (m : ℚ) ^ 4 < (m : ℚ) ^ 5 := hgap
        _ = (m : ℚ) * (m : ℚ) ^ 4 := by ring
    have hltq : (7000 : ℚ) < (m : ℚ) := lt_of_mul_lt_mul_right hq hm4_pos.le
    exact_mod_cast hltq

def H1 : Prop := ∀ p m : ℕ, 1035 < m → ¬ m.Prime → Odd m → 3 ∣ m →
    ¬ IsSquare m → Even m.divisors.card → 6 ≤ m.divisors.card → m < p →
    a m = 2 * p ^ 5 → p.Prime

def H2 : Prop := ∀ p m : ℕ, 7000 < m → ¬ m.Prime → Odd m → ¬ 3 ∣ m →
    ¬ IsSquare m → Even m.divisors.card → 6 ≤ m.divisors.card → m < p →
    a m = 2 * p ^ 5 → p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a297844_R1.H2 := by
  intro h1 h2 p m hm hnp hodd ha
  obtain ⟨heven, hnsq⟩ := even_card_divisors_and_not_square hm hodd ha
  have hge6 := six_le_card_divisors hm hnp heven hnsq ha
  have hmp := m_lt_p hm hnp ha
  obtain ⟨h1035, h7000⟩ := lower_bounds_on_m hm hodd hmp ha
  by_cases h3 : 3 ∣ m
  · exact h1 p m h1035 hnp hodd h3 hnsq heven hge6 hmp ha
  · exact h2 p m (h7000 h3) hnp hodd h3 hnsq heven hge6 hmp ha

end OMA.R_oeis_a297844_R1_H2_R1
