import OMAReductions.R_PartitionParity_subbarao_even_R1_H1_R1

namespace OMA.P_PartitionParity_subbarao_even_R1_H1_R1_H3

open Polynomial Classical

private noncomputable abbrev q : Polynomial ℤ := Polynomial.X
private noncomputable abbrev z : Polynomial (Polynomial ℤ) := Polynomial.X

private noncomputable def polyA (N : ℕ) : Polynomial (Polynomial ℤ) :=
  ∏ n ∈ Finset.range N, (1 + C (q ^ (2 * n + 1)) * z)

private noncomputable def polyB (N : ℕ) : Polynomial (Polynomial ℤ) :=
  ∏ n ∈ Finset.range N, (z + C (q ^ (2 * n + 1)))

private noncomputable def polyP (N : ℕ) : Polynomial (Polynomial ℤ) :=
  polyA N * polyB N

private noncomputable def polyD (N : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 N, (1 - q ^ (2 * j))

private noncomputable def polyE (N k : ℕ) : Polynomial ℤ :=
  (∏ j ∈ Finset.Icc (N - k + 1) N, (1 - q ^ (2 * j))) *
    (∏ j ∈ Finset.Icc (k + 1) N, (1 - q ^ (2 * N + 2 * j)))

private lemma one_sub_q_pow_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - q ^ m : Polynomial ℤ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) h
  simp [q, Polynomial.coeff_X_pow, show 0 ≠ m by omega] at h0

private lemma q_pow_ne_zero (m : ℕ) : (q ^ m : Polynomial ℤ) ≠ 0 :=
  pow_ne_zero m Polynomial.X_ne_zero

private lemma polyA_comp (N : ℕ) :
    (1 + C q * z) * (polyA N).comp (C (q ^ 2) * z) =
      (1 + C (q ^ (2 * N + 1)) * z) * polyA N := by
  unfold polyA
  rw [Polynomial.prod_comp]
  have hterm : ∀ n : ℕ, (1 + C (q ^ (2 * n + 1)) * z).comp (C (q ^ 2) * z) =
      1 + C (q ^ (2 * (n + 1) + 1)) * z := by
    intro n
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    rw [← mul_assoc, ← map_mul, ← pow_add]
    congr 3
  simp_rw [hterm]
  have h1 : (∏ n ∈ Finset.range (N + 1), (1 + C (q ^ (2 * n + 1)) * z)) =
      (1 + C q * z) * (∏ n ∈ Finset.range N, (1 + C (q ^ (2 * (n + 1) + 1)) * z)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.mul_zero, zero_add, pow_one]
    ring
  have h2 : (∏ n ∈ Finset.range (N + 1), (1 + C (q ^ (2 * n + 1)) * z)) =
      (1 + C (q ^ (2 * N + 1)) * z) * (∏ n ∈ Finset.range N, (1 + C (q ^ (2 * n + 1)) * z)) := by
    rw [Finset.prod_range_succ]
    ring
  rw [← h1, h2]

private lemma polyB_comp (M : ℕ) :
    (z + C (q ^ (2 * M + 1))) * (polyB (M + 1)).comp (C (q ^ 2) * z) =
      C (q ^ (2 * M + 1)) * (1 + C q * z) * polyB (M + 1) := by
  have hL : (polyB (M + 1)).comp (C (q ^ 2) * z) =
      C (q ^ (2 * M + 1)) * (1 + C q * z) * polyB M := by
    unfold polyB
    rw [Finset.prod_range_succ', Polynomial.mul_comp, Polynomial.prod_comp]
    have h0 : (z + C (q ^ (2 * 0 + 1))).comp (C (q ^ 2) * z) = C q * (1 + C q * z) := by
      simp only [Nat.mul_zero, zero_add, pow_one, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, sq]
      ring
    have hstep : ∀ n : ℕ, (z + C (q ^ (2 * (n + 1) + 1))).comp (C (q ^ 2) * z) =
        C (q ^ 2) * (z + C (q ^ (2 * n + 1))) := by
      intro n
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [show C (q ^ 2) * (z + C (q ^ (2 * n + 1))) = C (q ^ 2) * z + C (q ^ 2) * C (q ^ (2 * n + 1)) by ring,
        ← map_mul, ← pow_add]
      congr 3; omega
    simp_rw [h0, hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow, ← pow_mul]
    have hpow : C (q ^ (2 * M)) * C q = C (q ^ (2 * M + 1)) := by
      rw [← map_mul, ← pow_succ]
    calc
      C (q ^ (2 * M)) * (∏ x ∈ Finset.range M, (z + C (q ^ (2 * x + 1)))) * (C q * (1 + C q * z))
          = (C (q ^ (2 * M)) * C q) * (1 + C q * z) *
              (∏ x ∈ Finset.range M, (z + C (q ^ (2 * x + 1)))) := by ring
      _ = C (q ^ (2 * M + 1)) * (1 + C q * z) *
            (∏ x ∈ Finset.range M, (z + C (q ^ (2 * x + 1)))) := by rw [hpow]
  rw [hL]
  have hR : polyB (M + 1) = polyB M * (z + C (q ^ (2 * M + 1))) := by
    unfold polyB; rw [Finset.prod_range_succ]
  rw [hR]
  ring

private lemma polyP_comp (N : ℕ) (hN : 1 ≤ N) :
    (z + C (q ^ (2 * N - 1))) * (polyP N).comp (C (q ^ 2) * z) =
      C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * z) * polyP N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hsub : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [hsub]
  unfold polyP
  rw [Polynomial.mul_comp]
  calc
    (z + C (q ^ (2 * M + 1))) * ((polyA (M + 1)).comp (C (q ^ 2) * z) *
        (polyB (M + 1)).comp (C (q ^ 2) * z))
        = (polyA (M + 1)).comp (C (q ^ 2) * z) *
            ((z + C (q ^ (2 * M + 1))) * (polyB (M + 1)).comp (C (q ^ 2) * z)) := by ring
    _ = (polyA (M + 1)).comp (C (q ^ 2) * z) *
            (C (q ^ (2 * M + 1)) * (1 + C q * z) * polyB (M + 1)) := by rw [polyB_comp]
    _ = C (q ^ (2 * M + 1)) * ((1 + C q * z) * (polyA (M + 1)).comp (C (q ^ 2) * z)) *
            polyB (M + 1) := by ring
    _ = C (q ^ (2 * M + 1)) * ((1 + C (q ^ (2 * (M + 1) + 1)) * z) * polyA (M + 1)) *
            polyB (M + 1) := by rw [polyA_comp]
    _ = C (q ^ (2 * M + 1)) * (1 + C (q ^ (2 * (M + 1) + 1)) * z) *
            (polyA (M + 1) * polyB (M + 1)) := by ring

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (f : Polynomial R) (a : R) (r : ℕ) :
    (f.comp (C a * Polynomial.X)).coeff r = a ^ r * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private lemma coeff_mul_top_of_natDegree_le {R : Type*} [CommRing R] {f g : Polynomial R}
    {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m + n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
    · have h2 : n < x.2 := by
        by_contra hle
        apply hne
        ext <;> dsimp <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero]
  · intro hnot
    simp [Finset.HasAntidiagonal.mem_antidiagonal] at hnot

private lemma polyP_deg_and_top (N : ℕ) :
    (polyP N).natDegree ≤ 2 * N ∧ (polyP N).coeff (2 * N) = q ^ (N ^ 2) := by
  induction N with
  | zero =>
    simp [polyP, polyA, polyB]
  | succ N ih =>
    have hstep : polyP (N + 1) = polyP N * ((1 + C (q ^ (2 * N + 1)) * z) * (z + C (q ^ (2 * N + 1)))) := by
      unfold polyP polyA polyB
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      ring
    set a : Polynomial ℤ := q ^ (2 * N + 1)
    set Q : Polynomial (Polynomial ℤ) := (1 + C a * z) * (z + C a)
    have hQeq : Q = C a + C (1 + a ^ 2) * z + C a * z ^ 2 := by
      dsimp only [Q]
      simp only [map_add, map_one, map_pow]
      ring
    have hQdeg : Q.natDegree ≤ 2 := by
      rw [hQeq]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [z])
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    have hQ2 : Q.coeff 2 = a := by
      rw [hQeq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    have hdeg : (polyP (N + 1)).natDegree ≤ 2 * (N + 1) := by
      rw [hstep]
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have htop : (polyP (N + 1)).coeff (2 * (N + 1)) = q ^ ((N + 1) ^ 2) := by
      rw [hstep, show 2 * (N + 1) = 2 * N + 2 by omega]
      rw [coeff_mul_top_of_natDegree_le ih.1 hQdeg, ih.2, hQ2]
      dsimp only [a]
      rw [← pow_add]
      congr 1
      ring
    exact ⟨hdeg, htop⟩

private lemma polyP_recurrence (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * N) :
    q ^ (2 * N - 1) * (1 - q ^ (2 * r)) * (polyP N).coeff r =
      q ^ (2 * r - 2) * (1 - q ^ (4 * N + 2 - 2 * r)) * (polyP N).coeff (r - 1) := by
  have hEq := congrArg (fun f => f.coeff r) (polyP_comp N hN)
  have hLHS : ((z + C (q ^ (2 * N - 1))) * (polyP N).comp (C (q ^ 2) * z)).coeff r =
      q ^ (2 * r - 2) * (polyP N).coeff (r - 1) +
        q ^ (2 * N - 1) * q ^ (2 * r) * (polyP N).coeff r := by
    cases r with
    | zero => omega
    | succ r' =>
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        coeff_comp_C_mul_X, coeff_comp_C_mul_X]
      simp only [Nat.add_sub_cancel]
      rw [← pow_mul, ← pow_mul]
      have h1 : 2 * r' = 2 * (r' + 1) - 2 := by omega
      rw [h1]
      ring
  have hRHS : (C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * z) * polyP N).coeff r =
      q ^ (2 * N - 1) * (polyP N).coeff r +
        q ^ (4 * N) * (polyP N).coeff (r - 1) := by
    have hre : C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * z) * polyP N =
        C (q ^ (2 * N - 1)) * polyP N + C (q ^ (4 * N)) * (z * polyP N) := by
      have hp : C (q ^ (2 * N - 1)) * C (q ^ (2 * N + 1)) = C (q ^ (4 * N)) := by
        rw [← map_mul, ← pow_add]
        congr 2
        omega
      calc
        C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * z) * polyP N
            = C (q ^ (2 * N - 1)) * polyP N + (C (q ^ (2 * N - 1)) * C (q ^ (2 * N + 1))) * (z * polyP N) := by ring
        _ = C (q ^ (2 * N - 1)) * polyP N + C (q ^ (4 * N)) * (z * polyP N) := by rw [hp]
    rw [hre, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases r with
    | zero => omega
    | succ r' =>
      simp only [Polynomial.coeff_X_mul, Nat.add_sub_cancel]
  rw [hLHS, hRHS] at hEq
  have hpow4 : q ^ (2 * r - 2) * q ^ (4 * N + 2 - 2 * r) = q ^ (4 * N) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    q ^ (2 * N - 1) * (1 - q ^ (2 * r)) * (polyP N).coeff r
        = q ^ (2 * N - 1) * (polyP N).coeff r - q ^ (2 * N - 1) * q ^ (2 * r) * (polyP N).coeff r := by ring
    _ = q ^ (2 * r - 2) * (polyP N).coeff (r - 1) - q ^ (4 * N) * (polyP N).coeff (r - 1) := by
          linear_combination -hEq
    _ = q ^ (2 * r - 2) * (polyP N).coeff (r - 1) -
          q ^ (2 * r - 2) * q ^ (4 * N + 2 - 2 * r) * (polyP N).coeff (r - 1) := by rw [hpow4]
    _ = q ^ (2 * r - 2) * (1 - q ^ (4 * N + 2 - 2 * r)) * (polyP N).coeff (r - 1) := by ring

private lemma polyE_step (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (1 - q ^ (2 * N + 2 * k)) * polyE N k = (1 - q ^ (2 * N + 2 - 2 * k)) * polyE N (k - 1) := by
  unfold polyE
  have h1 : Finset.Icc (N - k + 1) N = insert (N - k + 1) (Finset.Icc (N - (k - 1) + 1) N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1m : N - k + 1 ∉ Finset.Icc (N - (k - 1) + 1) N := by
    simp only [Finset.mem_Icc]
    omega
  have h2 : Finset.Icc (k - 1 + 1) N = insert k (Finset.Icc (k + 1) N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2m : k ∉ Finset.Icc (k + 1) N := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.prod_insert h1m, h2, Finset.prod_insert h2m]
  have heq : 2 * (N - k + 1) = 2 * N + 2 - 2 * k := by omega
  rw [heq]
  ring

private lemma D_mul_coeff_add (N : ℕ) (hN : 1 ≤ N) :
    ∀ d : ℕ, d ≤ N → polyD N * (polyP N).coeff (2 * N - d) = q ^ ((N - d) ^ 2) * polyE N (N - d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [(polyP_deg_and_top N).2]
    unfold polyE polyD
    have hE1 : Finset.Icc (N - N + 1) N = Finset.Icc 1 N := by congr 1; omega
    have hE2 : Finset.Icc (N + 1) N = ∅ := by ext x; simp
    rw [hE1, hE2, Finset.prod_empty, mul_one, mul_comm]
  | succ d ih =>
    intro hd
    have hih := ih (by omega)
    set k := N - d
    have hk1 : 1 ≤ k := by omega
    have hkN : k ≤ N := by omega
    have hrec := polyP_recurrence N hN (N + k) (by omega) (by omega)
    have h2r : 2 * (N + k) - 2 = (2 * N - 1) + (2 * k - 1) := by omega
    have h4N : 4 * N + 2 - 2 * (N + k) = 2 * N + 2 - 2 * k := by omega
    have hrsub : N + k - 1 = 2 * N - (d + 1) := by omega
    have hrval : N + k = 2 * N - d := by omega
    rw [h2r, h4N, pow_add, hrsub, hrval] at hrec
    have hrec' : (1 - q ^ (2 * (2 * N - d))) * (polyP N).coeff (2 * N - d) =
        q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) * (polyP N).coeff (2 * N - (d + 1)) := by
      apply mul_left_cancel₀ (q_pow_ne_zero (2 * N - 1))
      calc
        q ^ (2 * N - 1) * ((1 - q ^ (2 * (2 * N - d))) * (polyP N).coeff (2 * N - d))
            = q ^ (2 * N - 1) * (1 - q ^ (2 * (2 * N - d))) * (polyP N).coeff (2 * N - d) := by ring
        _ = q ^ (2 * N - 1) * q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
              (polyP N).coeff (2 * N - (d + 1)) := hrec
        _ = q ^ (2 * N - 1) * (q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
              (polyP N).coeff (2 * N - (d + 1))) := by ring
    have hstep := polyE_step N k hk1 hkN
    have hksub : N - (d + 1) = k - 1 := by omega
    have h2N2k : 2 * (2 * N - d) = 2 * N + 2 * k := by omega
    rw [h2N2k] at hrec'
    have hpowk : q ^ (k ^ 2) = q ^ (2 * k - 1) * q ^ ((k - 1) ^ 2) := by
      have hk21 : 1 ≤ 2 * k := by omega
      have hsq : k ^ 2 = (2 * k - 1) + (k - 1) ^ 2 := by zify [hk1, hk21]; ring
      rw [hsq, pow_add]
    have hmul : q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
        (polyD N * (polyP N).coeff (2 * N - (d + 1))) =
        q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
        (q ^ ((k - 1) ^ 2) * polyE N (k - 1)) := by
      calc
        q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
            (polyD N * (polyP N).coeff (2 * N - (d + 1)))
            = polyD N * (q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
                (polyP N).coeff (2 * N - (d + 1))) := by ring
        _ = polyD N * ((1 - q ^ (2 * N + 2 * k)) * (polyP N).coeff (2 * N - d)) := by rw [← hrec']
        _ = (1 - q ^ (2 * N + 2 * k)) * (polyD N * (polyP N).coeff (2 * N - d)) := by ring
        _ = (1 - q ^ (2 * N + 2 * k)) * (q ^ (k ^ 2) * polyE N k) := by rw [hih]
        _ = q ^ (k ^ 2) * ((1 - q ^ (2 * N + 2 * k)) * polyE N k) := by ring
        _ = q ^ (k ^ 2) * ((1 - q ^ (2 * N + 2 - 2 * k)) * polyE N (k - 1)) := by rw [hstep]
        _ = q ^ (2 * k - 1) * (1 - q ^ (2 * N + 2 - 2 * k)) *
              (q ^ ((k - 1) ^ 2) * polyE N (k - 1)) := by rw [hpowk]; ring
    rw [hksub]
    exact mul_left_cancel₀ (mul_ne_zero (q_pow_ne_zero _) (one_sub_q_pow_ne_zero (by omega))) hmul

private lemma D_mul_coeff_sub (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, k ≤ N → polyD N * (polyP N).coeff (N - k) = q ^ (k ^ 2) * polyE N k := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := D_mul_coeff_add N hN N le_rfl
    simpa [show 2 * N - N = N by omega, show N - N = 0 by omega] using h
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hrec := polyP_recurrence N hN (N - k) (by omega) (by omega)
    have h2N : 2 * N - 1 = (2 * (N - k) - 2) + (2 * k + 1) := by omega
    have h4N : 4 * N + 2 - 2 * (N - k) = 2 * N + 2 * (k + 1) := by omega
    have h2r : 2 * (N - k) = 2 * N + 2 - 2 * (k + 1) := by omega
    have hrsub : N - k - 1 = N - (k + 1) := by omega
    rw [h2N, h4N, hrsub, pow_add] at hrec
    rw [h2r] at hrec
    have h2r_sub : 2 * N + 2 - 2 * (k + 1) - 2 = 2 * (N - k) - 2 := by omega
    rw [h2r_sub] at hrec
    have hrec' : q ^ (2 * k + 1) * (1 - q ^ (2 * N + 2 - 2 * (k + 1))) * (polyP N).coeff (N - k) =
        (1 - q ^ (2 * N + 2 * (k + 1))) * (polyP N).coeff (N - (k + 1)) := by
      apply mul_left_cancel₀ (q_pow_ne_zero (2 * (N - k) - 2))
      calc
        q ^ (2 * (N - k) - 2) * (q ^ (2 * k + 1) * (1 - q ^ (2 * N + 2 - 2 * (k + 1))) *
            (polyP N).coeff (N - k))
            = q ^ (2 * (N - k) - 2) * q ^ (2 * k + 1) * (1 - q ^ (2 * N + 2 - 2 * (k + 1))) *
                (polyP N).coeff (N - k) := by ring
        _ = q ^ (2 * (N - k) - 2) * (1 - q ^ (2 * N + 2 * (k + 1))) *
              (polyP N).coeff (N - (k + 1)) := hrec
        _ = q ^ (2 * (N - k) - 2) * ((1 - q ^ (2 * N + 2 * (k + 1))) *
              (polyP N).coeff (N - (k + 1))) := by ring
    have hstep := polyE_step N (k + 1) (by omega) hk
    simp only [Nat.add_sub_cancel] at hstep
    have hpowk : q ^ (2 * k + 1) * q ^ (k ^ 2) = q ^ ((k + 1) ^ 2) := by
      rw [← pow_add]
      congr 1
      ring
    have hmul : (1 - q ^ (2 * N + 2 * (k + 1))) * (polyD N * (polyP N).coeff (N - (k + 1))) =
        (1 - q ^ (2 * N + 2 * (k + 1))) * (q ^ ((k + 1) ^ 2) * polyE N (k + 1)) := by
      calc
        (1 - q ^ (2 * N + 2 * (k + 1))) * (polyD N * (polyP N).coeff (N - (k + 1)))
            = polyD N * ((1 - q ^ (2 * N + 2 * (k + 1))) * (polyP N).coeff (N - (k + 1))) := by ring
        _ = polyD N * (q ^ (2 * k + 1) * (1 - q ^ (2 * N + 2 - 2 * (k + 1))) *
              (polyP N).coeff (N - k)) := by rw [← hrec']
        _ = q ^ (2 * k + 1) * (1 - q ^ (2 * N + 2 - 2 * (k + 1))) *
              (polyD N * (polyP N).coeff (N - k)) := by ring
        _ = q ^ (2 * k + 1) * (1 - q ^ (2 * N + 2 - 2 * (k + 1))) *
              (q ^ (k ^ 2) * polyE N k) := by rw [hih]
        _ = (q ^ (2 * k + 1) * q ^ (k ^ 2)) *
              ((1 - q ^ (2 * N + 2 - 2 * (k + 1))) * polyE N k) := by ring
        _ = q ^ ((k + 1) ^ 2) * ((1 - q ^ (2 * N + 2 * (k + 1))) * polyE N (k + 1)) := by
              rw [hpowk, ← hstep]
        _ = (1 - q ^ (2 * N + 2 * (k + 1))) * (q ^ ((k + 1) ^ 2) * polyE N (k + 1)) := by ring
    exact mul_left_cancel₀ (one_sub_q_pow_ne_zero (by omega)) hmul

private lemma D_mul_P_eq (N : ℕ) (hN : 1 ≤ N) :
    C (polyD N) * polyP N =
      ∑ r ∈ Finset.range (2 * N + 1),
        C (q ^ (((r : ℤ) - N).natAbs ^ 2) * polyE N ((r : ℤ) - N).natAbs) * z ^ r := by
  apply Polynomial.ext
  intro r
  rw [Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (2 * N + 1)) r]
  by_cases hr : r < 2 * N + 1
  · simp only [Finset.mem_range, hr, ↓reduceIte]
    by_cases hge : N ≤ r
    · have hadd := D_mul_coeff_add N hN (2 * N - r) (by omega)
      have heq1 : 2 * N - (2 * N - r) = r := by omega
      have heq2 : N - (2 * N - r) = ((r : ℤ) - N).natAbs := by omega
      rwa [heq1, heq2] at hadd
    · have hsub := D_mul_coeff_sub N hN (N - r) (by omega)
      have heq1 : N - (N - r) = r := by omega
      have heq2 : N - r = ((r : ℤ) - N).natAbs := by omega
      rwa [heq1, heq2] at hsub
  · simp only [Finset.mem_range, hr, ↓reduceIte]
    have hgt : (polyP N).natDegree < r := lt_of_le_of_lt (polyP_deg_and_top N).1 (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private def IsOneMod {R : Type*} [CommRing R] (B : ℕ) (f : Polynomial R) : Prop :=
  f.coeff 0 = 1 ∧ ∀ d : ℕ, 0 < d → d < B → f.coeff d = 0

private lemma isOneMod_one {R : Type*} [CommRing R] (B : ℕ) : IsOneMod B (1 : Polynomial R) := by
  refine ⟨by simp, fun d hd _ => by simp [Polynomial.coeff_one, show d ≠ 0 by omega]⟩

private lemma isOneMod_mul {R : Type*} [CommRing R] {B : ℕ} {f g : Polynomial R}
    (hf : IsOneMod B f) (hg : IsOneMod B g) : IsOneMod B (f * g) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, hf.1, hg.1, mul_one]
  · intro d hd hlt
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h1 : x.1 = 0
    · have h2 : 0 < x.2 := by omega
      rw [hg.2 x.2 h2 (by omega), mul_zero]
    · rw [hf.2 x.1 (by omega) (by omega), zero_mul]

private lemma isOneMod_one_sub_X_pow {R : Type*} [CommRing R] {B m : ℕ} (hB : 0 < m) (hle : B ≤ m) :
    IsOneMod B (1 - Polynomial.X ^ m : Polynomial R) := by
  refine ⟨?_, ?_⟩
  · simp [Polynomial.coeff_X_pow, show 0 ≠ m by omega]
  · intro d hd hlt
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, show d ≠ 0 by omega, show d ≠ m by omega]

private lemma isOneMod_one_add_X_pow {R : Type*} [CommRing R] {B m : ℕ} (hB : 0 < m) (hle : B ≤ m) :
    IsOneMod B (1 + Polynomial.X ^ m : Polynomial R) := by
  refine ⟨?_, ?_⟩
  · simp [Polynomial.coeff_X_pow, show 0 ≠ m by omega]
  · intro d hd hlt
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, show d ≠ 0 by omega, show d ≠ m by omega]

private lemma isOneMod_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (B : ℕ)
    (f : ι → Polynomial R) (hf : ∀ i ∈ s, IsOneMod B (f i)) :
    IsOneMod B (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOneMod_one B
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isOneMod_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isOneMod_polyE (N k : ℕ) (hk : k ≤ N) :
    IsOneMod (2 * (N - k + 1)) (polyE N k) := by
  unfold polyE
  apply isOneMod_mul
  · apply isOneMod_prod
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact isOneMod_one_sub_X_pow (by omega) (by omega)
  · apply isOneMod_prod
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact isOneMod_one_sub_X_pow (by omega) (by omega)

private lemma coeff_mul_isOneMod {R : Type*} [CommRing R] {B d : ℕ} {f g : Polynomial R}
    (hg : IsOneMod B g) (hd : d < B) : (f * g).coeff d = f.coeff d := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, 0)]
  · rw [hg.1, mul_one]
  · intro x hx hne
    have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h2 : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · dsimp; omega
      · exact h0
    rw [hg.2 x.2 (by omega) (by omega), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d))

private lemma coeff_X_pow_mul_isOneMod {R : Type*} [CommRing R] {B e d : ℕ} {g : Polynomial R}
    (hg : IsOneMod B g) (hbound : d < e + B) :
    (Polynomial.X ^ e * g).coeff d = if d = e then 1 else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2; simpa using hg.1
  · exact hg.2 (d - e) (by omega) (by omega)
  · omega
  · rfl

private lemma expand2_coeff {R : Type*} [CommRing R] (f : Polynomial R) (m : ℕ) :
    (f.comp (Polynomial.X ^ 2)).coeff (2 * m) = f.coeff m := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂]
  | monomial n b =>
    simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · ring
    · omega
    · omega
    · ring

private lemma expand3_isOneMod (B : ℕ) (f : Polynomial ℤ) (hf : IsOneMod B f) :
    IsOneMod (3 * B) (f.eval₂ (Polynomial.C.comp (Int.castRingHom (ZMod 2)))
      (Polynomial.X ^ 3 : Polynomial (ZMod 2))) := by
  have hcomp : f.eval₂ (Polynomial.C.comp (Int.castRingHom (ZMod 2)))
      (Polynomial.X ^ 3 : Polynomial (ZMod 2)) =
      (f.map (Int.castRingHom (ZMod 2))).comp (Polynomial.X ^ 3) := by
    clear hf
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.eval₂_add, Polynomial.map_add, Polynomial.add_comp, ih₁, ih₂]
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rfl
  have hcoeff : ∀ d : ℕ, ((f.map (Int.castRingHom (ZMod 2))).comp (Polynomial.X ^ 3)).coeff d =
      if 3 ∣ d then (f.coeff (d / 3) : ZMod 2) else 0 := by
    intro d
    set g := f.map (Int.castRingHom (ZMod 2))
    have hg : ∀ k, g.coeff k = (f.coeff k : ZMod 2) := fun k => Polynomial.coeff_map _ _
    suffices ∀ h : Polynomial (ZMod 2), (h.comp (Polynomial.X ^ 3)).coeff d =
        if 3 ∣ d then h.coeff (d / 3) else 0 by
      rw [this g, hg]
    intro h
    induction h using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂]
      split_ifs <;> simp
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h1 : d = 3 * n
      · subst h1
        rw [if_pos rfl, if_pos ⟨n, rfl⟩, show 3 * n / 3 = n by omega, if_pos rfl]
      · rw [if_neg h1, mul_zero]
        by_cases h2 : 3 ∣ d
        · rw [if_pos h2, if_neg (by omega), mul_zero]
        · rw [if_neg h2]
  rw [hcomp]
  refine ⟨?_, ?_⟩
  · rw [hcoeff 0]; simp [hf.1]
  · intro d hd hlt
    rw [hcoeff d]
    split_ifs with hdiv
    · rw [hf.2 (d / 3) (by omega) (by omega)]; simp
    · rfl

private noncomputable def eulerProd (N : ℕ) : Polynomial (ZMod 2) :=
  ∏ j ∈ Finset.Icc 1 N, (1 + Polynomial.X ^ j)

private lemma eulerProd_mod_stable (m M N : ℕ) (hmM : m ≤ M) (hMN : M ≤ N) :
    (eulerProd N).coeff m = (eulerProd M).coeff m := by
  unfold eulerProd
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  apply coeff_mul_isOneMod (B := M + 1)
  · apply isOneMod_prod
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact isOneMod_one_add_X_pow (by omega) (by omega)
  · omega

private lemma zmod2_one_sub (x : Polynomial (ZMod 2)) : 1 - x = 1 + x := by
  ext n
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add]
  have h : ∀ c : ZMod 2, -c = c := by decide
  rw [sub_eq_add_neg, h]

private lemma coeff_eulerProd_eq_pent (m : ℕ) :
    (eulerProd (3 * (m + 1))).coeff m =
      if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then (1 : ZMod 2) else 0 := by
  set N := m + 1
  have hN : 1 ≤ N := by omega
  set φq : Polynomial ℤ →+* Polynomial (ZMod 2) :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom (ZMod 2))) (Polynomial.X ^ 3)
  set Φ : Polynomial (Polynomial ℤ) →+* Polynomial (ZMod 2) :=
    Polynomial.eval₂RingHom φq Polynomial.X
  have hΦ_C : ∀ f : Polynomial ℤ, Φ (C f) = φq f := fun f => Polynomial.eval₂_C _ _
  have hΦ_z : Φ z = Polynomial.X := Polynomial.eval₂_X _ _
  have hφq_q : φq q = Polynomial.X ^ 3 := Polynomial.eval₂_X _ _
  have hEq := congrArg Φ (D_mul_P_eq N hN)
  have hLHS : Φ (C (polyD N) * polyP N) =
      Polynomial.X ^ N * (eulerProd (3 * N)).comp (Polynomial.X ^ 2) := by
    rw [map_mul, hΦ_C]
    unfold polyD polyP polyA polyB
    rw [map_mul, map_prod, map_prod, map_prod]
    have hD : ∀ j ∈ Finset.Icc 1 N, φq (1 - q ^ (2 * j)) = 1 + Polynomial.X ^ (6 * j) := by
      intro j _
      rw [map_sub, map_one, map_pow, hφq_q, ← pow_mul, zmod2_one_sub]
      congr 2; ring
    have hA : ∀ n ∈ Finset.range N, Φ (1 + C (q ^ (2 * n + 1)) * z) =
        1 + Polynomial.X ^ (6 * n + 4) := by
      intro n _
      rw [map_add, map_one, map_mul, hΦ_C, hΦ_z, map_pow, hφq_q, ← pow_mul, ← pow_succ]
      congr 2; ring
    have hB : ∀ n ∈ Finset.range N, Φ (z + C (q ^ (2 * n + 1))) =
        Polynomial.X * (1 + Polynomial.X ^ (6 * n + 2)) := by
      intro n _
      rw [map_add, hΦ_z, hΦ_C, map_pow, hφq_q, ← pow_mul]
      rw [show Polynomial.X * (1 + Polynomial.X ^ (6 * n + 2)) =
        Polynomial.X + Polynomial.X * Polynomial.X ^ (6 * n + 2) by ring, ← pow_succ']
      congr 2; omega
    rw [Finset.prod_congr rfl hD, Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hcomp : (eulerProd (3 * N)).comp (Polynomial.X ^ 2) =
        ∏ j ∈ Finset.Icc 1 (3 * N), (1 + Polynomial.X ^ (2 * j)) := by
      unfold eulerProd
      rw [Polynomial.prod_comp]
      apply Finset.prod_congr rfl
      intro j _
      simp [Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, ← pow_mul]
    rw [hcomp]
    have h3 : ∀ M : ℕ, (∏ j ∈ Finset.Icc 1 M, (1 + Polynomial.X ^ (6 * j) : Polynomial (ZMod 2))) *
        ((∏ n ∈ Finset.range M, (1 + Polynomial.X ^ (6 * n + 4))) *
          (∏ n ∈ Finset.range M, (1 + Polynomial.X ^ (6 * n + 2)))) =
        ∏ j ∈ Finset.Icc 1 (3 * M), (1 + Polynomial.X ^ (2 * j)) := by
      intro M
      induction M with
      | zero => simp
      | succ K ih =>
        have hIcc1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc3 : Finset.Icc 1 (3 * (K + 1)) =
            insert (3 * K + 3) (insert (3 * K + 2) (insert (3 * K + 1) (Finset.Icc 1 (3 * K)))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.prod_insert (by simp),
            Finset.prod_range_succ, Finset.prod_range_succ,
            hIcc3, Finset.prod_insert (by simp),
            Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        rw [← ih]
        have he1 : 2 * (3 * K + 3) = 6 * (K + 1) := by omega
        have he2 : 2 * (3 * K + 2) = 6 * K + 4 := by omega
        have he3 : 2 * (3 * K + 1) = 6 * K + 2 := by omega
        rw [he1, he2, he3]
        ring
    calc
      (∏ j ∈ Finset.Icc 1 N, (1 + Polynomial.X ^ (6 * j))) *
          ((∏ n ∈ Finset.range N, (1 + Polynomial.X ^ (6 * n + 4))) *
            (Polynomial.X ^ N * ∏ n ∈ Finset.range N, (1 + Polynomial.X ^ (6 * n + 2))))
          = Polynomial.X ^ N * ((∏ j ∈ Finset.Icc 1 N, (1 + Polynomial.X ^ (6 * j))) *
              ((∏ n ∈ Finset.range N, (1 + Polynomial.X ^ (6 * n + 4))) *
                (∏ n ∈ Finset.range N, (1 + Polynomial.X ^ (6 * n + 2))))) := by ring
      _ = Polynomial.X ^ N * ∏ j ∈ Finset.Icc 1 (3 * N), (1 + Polynomial.X ^ (2 * j)) := by rw [h3 N]
  have hRHS : Φ (∑ r ∈ Finset.range (2 * N + 1),
      C (q ^ (((r : ℤ) - N).natAbs ^ 2) * polyE N ((r : ℤ) - N).natAbs) * z ^ r) =
      ∑ r ∈ Finset.range (2 * N + 1),
        Polynomial.X ^ (3 * (((r : ℤ) - N).natAbs ^ 2) + r) *
          φq (polyE N ((r : ℤ) - N).natAbs) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul, hΦ_C, map_mul, map_pow, hφq_q, map_pow, hΦ_z, ← pow_mul]
    rw [mul_assoc, mul_comm (φq _), ← mul_assoc, ← pow_add]
  rw [hLHS, hRHS] at hEq
  have hcoeff := congrArg (fun f => f.coeff (N + 2 * m)) hEq
  rw [show N + 2 * m = 2 * m + N by omega, Polynomial.coeff_X_pow_mul, expand2_coeff,
    show 2 * m + N = N + 2 * m by omega, Polynomial.finset_sum_coeff] at hcoeff
  rw [hcoeff]
  have hterm : ∀ r ∈ Finset.range (2 * N + 1),
      (Polynomial.X ^ (3 * (((r : ℤ) - N).natAbs ^ 2) + r) *
        φq (polyE N ((r : ℤ) - N).natAbs)).coeff (N + 2 * m) =
      if N + 2 * m = 3 * (((r : ℤ) - N).natAbs ^ 2) + r then (1 : ZMod 2) else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    set k := ((r : ℤ) - N).natAbs
    have hk : k ≤ N := by omega
    have hE := expand3_isOneMod _ _ (isOneMod_polyE N k hk)
    apply coeff_X_pow_mul_isOneMod hE
    have hquad : 0 ≤ 3 * (k : ℤ) ^ 2 - 7 * (k : ℤ) + 4 := by
      have : (k : ℤ) = 0 ∨ (k : ℤ) = 1 ∨ (k : ℤ) = 2 ∨ 3 ≤ (k : ℤ) := by omega
      rcases this with h | h | h | h <;> nlinarith
    have hkr : (N : ℤ) - k ≤ r := by omega
    have hNm : (N : ℤ) = (m : ℤ) + 1 := by omega
    zify [hk]
    linarith
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hex
  · obtain ⟨k, hk⟩ := hex
    have hk_le : k.natAbs ≤ N := by
      have hNm : (N : ℤ) = (m : ℤ) + 1 := by omega
      have h1 : k * (3 * k - 1) = 2 * (m : ℤ) := hk.symm
      zify
      rcases le_or_gt 0 k with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    set r₀ : ℕ := (N - k).toNat
    have hr₀_eq : (r₀ : ℤ) = N - k := by omega
    have hr₀_mem : r₀ ∈ Finset.range (2 * N + 1) := by
      rw [Finset.mem_range]; omega
    have hr₀_cond : N + 2 * m = 3 * (((r₀ : ℤ) - N).natAbs ^ 2) + r₀ := by
      zify
      rw [sq_abs]
      nlinarith
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀_cond]
    · intro r hr hne
      rw [if_neg]
      intro hcond
      set k' : ℤ := (N : ℤ) - r
      have hk' : 2 * (m : ℤ) = k' * (3 * k' - 1) := by
        have habs : (((r : ℤ) - N).natAbs : ℤ) ^ 2 = k' ^ 2 := by
          have : (r : ℤ) - N = -k' := by omega
          rw [this]; simpa using Int.natAbs_sq (-k')
        have hcondZ : (N : ℤ) + 2 * m = 3 * k' ^ 2 + r := by
          zify at hcond
          rw [sq_abs] at hcond
          nlinarith
        linarith
      have hdiff : (k - k') * (3 * (k + k') - 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 hdiff with h1 | h2
      · apply hne; omega
      · omega
    · intro hnot; exact absurd hr₀_mem hnot
  · apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]
    intro hcond
    apply hex
    refine ⟨(N : ℤ) - r, ?_⟩
    set k' : ℤ := (N : ℤ) - r
    have habs : (((r : ℤ) - N).natAbs : ℤ) ^ 2 = k' ^ 2 := by
      have : (r : ℤ) - N = -k' := by omega
      rw [this]; simpa using Int.natAbs_sq (-k')
    have hcondZ : (N : ℤ) + 2 * m = 3 * k' ^ 2 + r := by
      zify at hcond
      rw [sq_abs] at hcond
      nlinarith
    linarith

private lemma coeff_eulerProd_cube_eq_tri (m : ℕ) :
    ((eulerProd (m + 1)) ^ 3).coeff m =
      if ∃ j : ℕ, 2 * m = j * (j + 1) then (1 : ZMod 2) else 0 := by
  set N := m + 1
  have hN : 1 ≤ N := by omega
  have hComp := congrArg (fun f => f.comp (C (-q) * z)) (D_mul_P_eq N hN)
  have hDeriv := congrArg (fun f => Polynomial.eval 1 (Polynomial.derivative f)) hComp
  have hLHS_comp : (C (polyD N) * polyP N).comp (C (-q) * z) =
      (1 - z) * (C (q ^ N * polyD N) *
        (∏ n ∈ Finset.range N, (1 - C (q ^ (2 * n + 2)) * z)) *
        (∏ n ∈ Finset.range (N - 1), (C (q ^ (2 * n + 2)) - z))) := by
    rw [Polynomial.mul_comp, Polynomial.C_comp]
    unfold polyP polyA polyB
    rw [Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
    have hA : ∀ n ∈ Finset.range N, (1 + C (q ^ (2 * n + 1)) * z).comp (C (-q) * z) =
        1 - C (q ^ (2 * n + 2)) * z := by
      intro n _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← map_mul]
      have : q ^ (2 * n + 1) * (-q) = -(q ^ (2 * n + 2)) := by rw [pow_succ]; ring
      rw [this, map_neg]
      ring
    rw [Finset.prod_congr rfl hA]
    have hBsplit : Finset.range N = insert 0 ((Finset.range (N - 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases x with
      | zero => simp; omega
      | succ x' => simp; omega
    have h0not : 0 ∉ (Finset.range (N - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
    have hBprod : ∏ n ∈ Finset.range N, (z + C (q ^ (2 * n + 1))).comp (C (-q) * z) =
        C q * (1 - z) * (C (q ^ (N - 1)) * ∏ n ∈ Finset.range (N - 1), (C (q ^ (2 * n + 2)) - z)) := by
      rw [hBsplit, Finset.prod_insert h0not, Finset.prod_map]
      have hB0 : (z + C (q ^ (2 * 0 + 1))).comp (C (-q) * z) = C q * (1 - z) := by
        simp only [Nat.mul_zero, zero_add, pow_one, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.C_comp, map_neg]
        ring
      have hBs : ∀ n ∈ Finset.range (N - 1),
          (z + C (q ^ (2 * (n + 1) + 1))).comp (C (-q) * z) = C q * (C (q ^ (2 * n + 2)) - z) := by
        intro n _
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, pow_succ, map_mul]
        ring
      rw [hB0]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.prod_congr rfl hBs, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow]
    rw [hBprod]
    have hqN : C (q ^ N * polyD N) = C (polyD N) * C q * C (q ^ (N - 1)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      have : q * q ^ (N - 1) = q ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
      calc q ^ N * polyD N = polyD N * (q * q ^ (N - 1)) := by rw [this]; ring
        _ = polyD N * q * q ^ (N - 1) := by ring
    rw [hqN]
    ring
  have hLHS_eval : Polynomial.eval 1 (Polynomial.derivative ((C (polyD N) * polyP N).comp (C (-q) * z))) =
      (-1 : Polynomial ℤ) ^ N * q ^ N * (polyD N) ^ 2 * polyD (N - 1) := by
    rw [hLHS_comp, Polynomial.derivative_mul]
    have hd1 : Polynomial.derivative (1 - z) = -1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    rw [hd1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hP1 : ∏ x ∈ Finset.range N, (1 - q ^ (2 * x + 2) * 1) = polyD N := by
      unfold polyD
      rw [show Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ by
        ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        cases x with
        | zero => simp
        | succ x' => simp]
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro x _
      simp [show 2 * x + 2 = 2 * (x + 1) by omega]
    have hP2 : ∏ x ∈ Finset.range (N - 1), (q ^ (2 * x + 2) - 1) =
        (-1 : Polynomial ℤ) ^ (N - 1) * polyD (N - 1) := by
      have hneg : ∀ x ∈ Finset.range (N - 1), q ^ (2 * x + 2) - 1 = (-1) * (1 - q ^ (2 * x + 2)) := by
        intro x _; ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      unfold polyD
      rw [show Finset.Icc 1 (N - 1) = (Finset.range (N - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ by
        ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        cases x with
        | zero => simp
        | succ x' => simp]
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro x _
      simp [show 2 * x + 2 = 2 * (x + 1) by omega]
    rw [hP1, hP2]
    have hsign : (-1 : Polynomial ℤ) * (-1) ^ (N - 1) = (-1) ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    calc
      -1 * (q ^ N * polyD N * polyD N * ((-1) ^ (N - 1) * polyD (N - 1)))
          = ((-1) * (-1) ^ (N - 1)) * q ^ N * (polyD N) ^ 2 * polyD (N - 1) := by ring
      _ = (-1) ^ N * q ^ N * (polyD N) ^ 2 * polyD (N - 1) := by rw [hsign]
  have hRHS_eval : Polynomial.eval 1 (Polynomial.derivative ((∑ r ∈ Finset.range (2 * N + 1),
      C (q ^ (((r : ℤ) - N).natAbs ^ 2) * polyE N ((r : ℤ) - N).natAbs) * z ^ r).comp (C (-q) * z))) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (r : Polynomial ℤ) * (-1) ^ r * q ^ ((((r : ℤ) - N).natAbs ^ 2) + r) *
          polyE N ((r : ℤ) - N).natAbs := by
    rw [Polynomial.sum_comp, map_sum, Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    have hnegq : (-q) ^ r = (-1 : Polynomial ℤ) ^ r * q ^ r := by
      rw [show -q = (-1) * q by ring, mul_pow]
    rw [hnegq]
    rw [pow_add]
    ring
  rw [hLHS_eval, hRHS_eval] at hDeriv
  have hMod := congrArg (fun f : Polynomial ℤ => (f.map (Int.castRingHom (ZMod 2))).coeff (N + 2 * m)) hDeriv
  have hmap_D : ∀ K : ℕ, (polyD K).map (Int.castRingHom (ZMod 2)) =
      (eulerProd K).comp (Polynomial.X ^ 2) := by
    intro K
    unfold polyD eulerProd
    rw [Polynomial.map_prod, Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, zmod2_one_sub]
  have hLHS_mod : (((-1 : Polynomial ℤ) ^ N * q ^ N * (polyD N) ^ 2 * polyD (N - 1)).map
      (Int.castRingHom (ZMod 2))).coeff (N + 2 * m) = ((eulerProd N) ^ 3).coeff m := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_X, hmap_D]
    have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
      ext d; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
    rw [hneg1, one_pow, one_mul, mul_assoc, show N + 2 * m = 2 * m + N by omega,
      Polynomial.coeff_X_pow_mul]
    have hDlast : (eulerProd N).comp (Polynomial.X ^ 2) =
        (eulerProd (N - 1)).comp (Polynomial.X ^ 2) * (1 + Polynomial.X ^ (2 * N)) := by
      unfold eulerProd
      have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp; omega), Polynomial.mul_comp]
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul]
      ring
    have hstab : (((eulerProd N).comp (Polynomial.X ^ 2)) ^ 2 *
        (eulerProd (N - 1)).comp (Polynomial.X ^ 2)).coeff (2 * m) =
        (((eulerProd N).comp (Polynomial.X ^ 2)) ^ 3).coeff (2 * m) := by
      rw [show (((eulerProd N).comp (Polynomial.X ^ 2)) ^ 3) =
          (((eulerProd N).comp (Polynomial.X ^ 2)) ^ 2 *
            (eulerProd (N - 1)).comp (Polynomial.X ^ 2)) * (1 + Polynomial.X ^ (2 * N)) by
        rw [hDlast]; ring]
      exact (coeff_mul_isOneMod (isOneMod_one_add_X_pow (by omega) (B := 2 * N) le_rfl) (by omega)).symm
    rw [hstab, ← Polynomial.pow_comp, expand2_coeff]
  rw [hLHS_mod] at hMod
  rw [hMod, Polynomial.map_sum, Polynomial.finset_sum_coeff]
  have hRHS_term : ∀ r ∈ Finset.range (2 * N + 1),
      (((r : Polynomial ℤ) * (-1) ^ r * q ^ ((((r : ℤ) - N).natAbs ^ 2) + r) *
        polyE N ((r : ℤ) - N).natAbs).map (Int.castRingHom (ZMod 2))).coeff (N + 2 * m) =
      if N + 2 * m = (((r : ℤ) - N).natAbs ^ 2) + r then (r : ZMod 2) else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    set k := ((r : ℤ) - N).natAbs
    have hk : k ≤ N := by omega
    have hE := isOneMod_polyE N k hk
    have hEmap : IsOneMod (2 * (N - k + 1)) ((polyE N k).map (Int.castRingHom (ZMod 2))) := by
      refine ⟨by rw [Polynomial.coeff_map, hE.1]; simp,
        fun d hd hlt => by rw [Polynomial.coeff_map, hE.2 d hd hlt]; simp⟩
    have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
      ext d; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_X, hneg1, one_pow, mul_one]
    rw [mul_assoc, show (r : Polynomial (ZMod 2)) = Polynomial.C (r : ZMod 2) by simp,
      Polynomial.coeff_C_mul]
    rw [coeff_X_pow_mul_isOneMod hEmap]
    · split_ifs <;> simp
    · have hkr : (r : ℤ) = (N : ℤ) + (k : ℤ) ∨ (r : ℤ) = (N : ℤ) - (k : ℤ) := by
        have := Int.natAbs_eq ((r : ℤ) - N)
        omega
      have hNm : (N : ℤ) = (m : ℤ) + 1 := by omega
      zify [hk]
      rcases hkr with h1 | h2
      · nlinarith
      · have : (k : ℤ) = 0 ∨ (k : ℤ) = 1 ∨ 2 ≤ (k : ℤ) := by omega
        rcases this with hk0 | hk1 | hk2 <;> nlinarith
  rw [Finset.sum_congr rfl hRHS_term]
  split_ifs with hex
  · obtain ⟨j, hj⟩ := hex
    have hjN : j + 1 ≤ N := by
      have hNm : N = m + 1 := rfl
      by_cases hj0 : j = 0
      · omega
      · nlinarith
    set r₁ : ℕ := N + j
    set r₂ : ℕ := N - j - 1
    have hr1_mem : r₁ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr2_mem : r₂ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr12_ne : r₁ ≠ r₂ := by omega
    have hr1_cond : N + 2 * m = (((r₁ : ℤ) - N).natAbs ^ 2) + r₁ := by
      have habs : ((r₁ : ℤ) - N).natAbs = j := by omega
      have hr1_eq : r₁ = N + j := rfl
      rw [habs]
      nlinarith
    have hr2_cond : N + 2 * m = (((r₂ : ℤ) - N).natAbs ^ 2) + r₂ := by
      have habs : ((r₂ : ℤ) - N).natAbs = j + 1 := by omega
      have hr2_add : r₂ + j + 1 = N := by omega
      rw [habs]
      nlinarith
    have honly : ∀ r ∈ Finset.range (2 * N + 1),
        (if N + 2 * m = (((r : ℤ) - N).natAbs ^ 2) + r then (r : ZMod 2) else 0) ≠ 0 →
        r = r₁ ∨ r = r₂ := by
      intro r _ hne
      have hcond : N + 2 * m = (((r : ℤ) - N).natAbs ^ 2) + r := by
        by_contra hc; exact hne (if_neg hc)
      set k' : ℤ := (r : ℤ) - N
      have habs : ((k'.natAbs : ℤ) ^ 2) = k' ^ 2 := Int.natAbs_sq k'
      have hfact : (k' - (j : ℤ)) * (k' + (j : ℤ) + 1) = 0 := by
        have hcondZ : (N : ℤ) + 2 * m = k' ^ 2 + r := by
          zify at hcond
          rw [sq_abs] at hcond
          linarith
        have hjZ : 2 * (m : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast hj
        nlinarith
      rcases mul_eq_zero.1 hfact with h1 | h2
      · left; omega
      · right; omega
    have hsum2 : ∑ r ∈ Finset.range (2 * N + 1),
        (if N + 2 * m = (((r : ℤ) - N).natAbs ^ 2) + r then (r : ZMod 2) else 0) =
        ∑ r ∈ ({r₁, r₂} : Finset ℕ),
          (if N + 2 * m = (((r : ℤ) - N).natAbs ^ 2) + r then (r : ZMod 2) else 0) := by
      symm
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro r hr hnot
        by_contra hne
        rcases honly r hr hne with rfl | rfl <;> simp at hnot
    rw [hsum2, Finset.sum_pair hr12_ne, if_pos hr1_cond, if_pos hr2_cond]
    rw [← Nat.cast_add, show r₁ + r₂ = 2 * (N - 1) + 1 by omega]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, zero_add]
  · apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]
    intro hcond
    apply hex
    set k' : ℤ := (r : ℤ) - N
    have habs : ((k'.natAbs : ℤ) ^ 2) = k' ^ 2 := Int.natAbs_sq k'
    have hcondZ : 2 * (m : ℤ) = k' * (k' + 1) := by
      zify at hcond
      rw [sq_abs] at hcond
      nlinarith
    by_cases hk0 : 0 ≤ k'
    · refine ⟨k'.toNat, ?_⟩
      have hkeq : (k'.toNat : ℤ) = k' := Int.toNat_of_nonneg hk0
      zify; rw [hkeq]; exact hcondZ
    · refine ⟨(-k' - 1).toNat, ?_⟩
      have hkeq : ((-k' - 1).toNat : ℤ) = -k' - 1 := Int.toNat_of_nonneg (by omega)
      zify; rw [hkeq]; nlinarith

private lemma powerSeries_coeff_cube_congr (f g : PowerSeries (ZMod 2)) (m : ℕ)
    (h : ∀ k ≤ m, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff m (f ^ 3) = PowerSeries.coeff m (g ^ 3) := by
  have hmul : ∀ (a₁ a₂ b₁ b₂ : PowerSeries (ZMod 2)) (n : ℕ),
      (∀ k ≤ n, PowerSeries.coeff k a₁ = PowerSeries.coeff k b₁) →
      (∀ k ≤ n, PowerSeries.coeff k a₂ = PowerSeries.coeff k b₂) →
      PowerSeries.coeff n (a₁ * a₂) = PowerSeries.coeff n (b₁ * b₂) := by
    intro a₁ a₂ b₁ b₂ n h1 h2
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [h1 x.1 (by omega), h2 x.2 (by omega)]
  have hsq : ∀ k ≤ m, PowerSeries.coeff k (f * f) = PowerSeries.coeff k (g * g) := by
    intro k hk
    exact hmul f f g g k (fun j hj => h j (by omega)) (fun j hj => h j (by omega))
  rw [show f ^ 3 = f * (f * f) by ring, show g ^ 3 = g * (g * g) by ring]
  exact hmul f (f * f) g (g * g) m h hsq

theorem main_proof : OMA.R_PartitionParity_subbarao_even_R1_H1_R1.H3 := by
  intro m
  set pent : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if ∃ k : ℤ, 2 * (n : ℤ) = k * (3 * k - 1) then 1 else 0
  set F : PowerSeries (ZMod 2) := ↑(eulerProd (m + 1))
  have hcongr : ∀ k ≤ m, PowerSeries.coeff k pent = PowerSeries.coeff k F := by
    intro k hk
    dsimp only [pent, F]
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, ← coeff_eulerProd_eq_pent k]
    by_cases hle : 3 * (k + 1) ≤ m + 1
    · exact (eulerProd_mod_stable k (3 * (k + 1)) (m + 1) (by omega) hle).symm
    · exact eulerProd_mod_stable k (m + 1) (3 * (k + 1)) (by omega) (by omega)
  have hcube := powerSeries_coeff_cube_congr pent F m hcongr
  have hpow : F ^ 3 = ↑((eulerProd (m + 1)) ^ 3) := by
    dsimp only [F]
    push_cast
    rfl
  rw [hpow, Polynomial.coeff_coe, coeff_eulerProd_cube_eq_tri m] at hcube
  simpa only [pent] using hcube

end OMA.P_PartitionParity_subbarao_even_R1_H1_R1_H3

theorem OMA.solution : OMA.R_PartitionParity_subbarao_even_R1_H1_R1.H3 :=
  OMA.P_PartitionParity_subbarao_even_R1_H1_R1_H3.main_proof
