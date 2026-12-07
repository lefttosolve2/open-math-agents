import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1

-- Step Erdos393.erdos_393.R1.H1.R1.H2: hypothesis H2 of reduction Erdos393.erdos_393.R1.H1.R1
-- Credit: @kumoricc1222

/-!
# Coprime triple reduction for `a (a + m) = n!`

Dividing `m^2 + 4 * n! = (2a + m)^2` by `g = gcd(m^2, 4 * n!)` yields a coprime triple `A + B = C`
with `(2a + m)^2 ≤ m^2 * C` and `rad(ABC) ≤ 2 * m * 4^n * (2a + m)`.
-/

namespace OMA.P_Erdos393_erdos_393_R1_H1_R1_H2

private lemma radical_mul_le (u v : ℕ) :
    ABC.radical (u * v) ≤ ABC.radical u * ABC.radical v := by
  by_cases hu : u = 0
  · subst hu
    simp only [zero_mul, ABC.radical, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, ABC.radical, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  unfold ABC.radical
  rw [Nat.primeFactors_mul hu hv]
  have h1 : 1 ≤ (u.primeFactors ∩ v.primeFactors).prod id :=
    Finset.one_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  have hmul : (u.primeFactors ∪ v.primeFactors).prod id *
      (u.primeFactors ∩ v.primeFactors).prod id =
      u.primeFactors.prod id * v.primeFactors.prod id :=
    Finset.prod_union_inter
  calc (u.primeFactors ∪ v.primeFactors).prod id
      = (u.primeFactors ∪ v.primeFactors).prod id * 1 := (mul_one _).symm
    _ ≤ (u.primeFactors ∪ v.primeFactors).prod id *
          (u.primeFactors ∩ v.primeFactors).prod id := Nat.mul_le_mul_left _ h1
    _ = u.primeFactors.prod id * v.primeFactors.prod id := hmul

private lemma radical_le_of_primeFactors_subset {u v : ℕ} (hv : 0 < v)
    (hsub : u.primeFactors ⊆ v.primeFactors) : ABC.radical u ≤ v := by
  calc ABC.radical u
      = ∏ p ∈ u.primeFactors, p := rfl
    _ ≤ ∏ p ∈ v.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun _ _ => Nat.zero_le _)
          (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)

end OMA.P_Erdos393_erdos_393_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R1.H2 := by
  intro m a n hm ha
  set x : ℕ := 2 * a + m with hx_def
  have hx2 : x ^ 2 = m ^ 2 + 4 * n.factorial := by
    rw [hx_def]
    have h4 : 4 * (a * (a + m)) = 4 * n.factorial := congrArg (4 * ·) ha
    linarith [show (2 * a + m) ^ 2 = m ^ 2 + 4 * (a * (a + m)) by ring]
  set g : ℕ := Nat.gcd (m ^ 2) (4 * n.factorial) with hg_def
  have hm2_pos : 0 < m ^ 2 := by positivity
  have h4f_pos : 0 < 4 * n.factorial := Nat.mul_pos (by decide) (Nat.factorial_pos n)
  have hx_pos : 0 < x := by rw [hx_def]; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm2_pos
  have hg_m2 : g ∣ m ^ 2 := Nat.gcd_dvd_left _ _
  have hg_4f : g ∣ 4 * n.factorial := Nat.gcd_dvd_right _ _
  have hg_x2 : g ∣ x ^ 2 := by rw [hx2]; exact dvd_add hg_m2 hg_4f
  set A : ℕ := m ^ 2 / g
  set B : ℕ := 4 * n.factorial / g
  set C : ℕ := x ^ 2 / g
  have hAg : g * A = m ^ 2 := Nat.mul_div_cancel' hg_m2
  have hBg : g * B = 4 * n.factorial := Nat.mul_div_cancel' hg_4f
  have hCg : g * C = x ^ 2 := Nat.mul_div_cancel' hg_x2
  have hA_pos : 0 < A := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hAg; omega)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hBg; omega)
  have hC_pos : 0 < C := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hCg; omega)
  have hsum : A + B = C := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [mul_add, hAg, hBg, hCg, hx2]
  have hAB : A.Coprime B := by
    have hgcd : g * A.gcd B = g * 1 := by
      rw [← Nat.gcd_mul_left, hAg, hBg, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hgcd
  have hAC : A.Coprime C := by
    rw [← hsum]
    exact Nat.coprime_self_add_right.mpr hAB
  have hBC : B.Coprime C := by
    rw [← hsum, add_comm]
    exact Nat.coprime_self_add_right.mpr hAB.symm
  have hpair : ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact (huv rfl).elim
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact (huv rfl).elim
  have hxC : x ^ 2 ≤ m ^ 2 * C := by
    rw [← hCg]
    exact Nat.mul_le_mul_right C (Nat.le_of_dvd hm2_pos hg_m2)
  have hA_rad : ABC.radical A ≤ m := by
    apply OMA.P_Erdos393_erdos_393_R1_H1_R1_H2.radical_le_of_primeFactors_subset (by omega)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans ⟨g, by rw [mul_comm, hAg]⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_of_dvd_pow hdvd, by omega⟩
  have hC_rad : ABC.radical C ≤ x := by
    apply OMA.P_Erdos393_erdos_393_R1_H1_R1_H2.radical_le_of_primeFactors_subset hx_pos
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ x ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans ⟨g, by rw [mul_comm, hCg]⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_of_dvd_pow hdvd, hx_pos.ne'⟩
  have hB_rad : ABC.radical B ≤ 2 * 4 ^ n := by
    have h2P_pos : 0 < 2 * primorial n := Nat.mul_pos (by decide) (primorial_pos n)
    have hle : ABC.radical B ≤ 2 * primorial n := by
      apply OMA.P_Erdos393_erdos_393_R1_H1_R1_H2.radical_le_of_primeFactors_subset h2P_pos
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ 4 * n.factorial :=
        (Nat.dvd_of_mem_primeFactors hp).trans ⟨g, hBg.symm.trans (mul_comm g B)⟩
      refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, h2P_pos.ne'⟩
      rcases hpr.dvd_mul.mp hdvd with h4 | hf
      · have h2 : p ∣ 2 := hpr.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
        exact dvd_mul_of_dvd_left h2 _
      · have hpn : p ≤ n := hpr.dvd_factorial.mp hf
        have hmem : p ∈ (Finset.range (n + 1)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hmem) 2
    exact hle.trans (Nat.mul_le_mul_left 2 (primorial_le_four_pow n))
  have hrad : ABC.radical (A * B * C) ≤ 2 * m * 4 ^ n * x := by
    calc ABC.radical (A * B * C)
        ≤ ABC.radical (A * B) * ABC.radical C :=
          OMA.P_Erdos393_erdos_393_R1_H1_R1_H2.radical_mul_le (A * B) C
      _ ≤ (ABC.radical A * ABC.radical B) * ABC.radical C :=
          Nat.mul_le_mul_right _ (OMA.P_Erdos393_erdos_393_R1_H1_R1_H2.radical_mul_le A B)
      _ ≤ (m * (2 * 4 ^ n)) * x :=
          Nat.mul_le_mul (Nat.mul_le_mul hA_rad hB_rad) hC_rad
      _ = 2 * m * 4 ^ n * x := by ring
  exact ⟨A, B, C, hA_pos, hB_pos, hC_pos, hpair, hsum, hxC, hrad⟩
