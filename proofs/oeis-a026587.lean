import OMAStatements.S_oeis_a026587

section
open OMA.S_oeis_a026587
open Finset PowerSeries

private noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := mk fun n => (n : ℚ) * coeff n F
private lemma cθ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _
private lemma θa (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by ext n; simp [cθ, mul_add]
private lemma θs (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by ext n; simp [cθ, mul_sub]
private lemma θn (F : ℚ⟦X⟧) : θ (-F) = -θ F := by ext n; simp [cθ]
private lemma θm (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n; simp only [cθ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [← hp]; push_cast; ring
private lemma θC (c : ℚ) : θ (C c) = 0 := by ext n; rw [cθ, coeff_C]; split_ifs with h <;> simp [h]
private lemma θ1 : θ 1 = 0 := by rw [← map_one C, θC]
private lemma θN (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by rw [← map_ofNat C c, θC]
private lemma θX : θ X = X := by ext n; rw [cθ, coeff_X]; split_ifs with h <;> simp [h]
private lemma θXp (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n; rw [cθ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]; split_ifs with h <;> simp [h]
private lemma θ2 (F : ℚ⟦X⟧) : θ (F ^ 2) = 2 * F * θ F := by rw [pow_two, θm]; ring

private def wz : ℕ → ℚ | 0 => 1 | n + 1 => wz n - (if n = 0 then 1 else 0) + ∑ k : Fin n, wz k * wz (n - 1 - k)
private noncomputable def W : ℚ⟦X⟧ := mk wz

private lemma kerW : (W - 1) * (1 - X) = X ^ 2 * W ^ 2 := by
  have hq : W = 1 - X + X * W + X ^ 2 * W ^ 2 := by
    ext n; rcases n with _ | _ | m
    · simp [W, wz]
    · simp [W, wz, coeff_X_pow_mul', coeff_one, coeff_X]
    · rw [map_add, map_add, map_sub, coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega),
        show m + 1 + 1 - 2 = m by omega, pow_two, coeff_mul, coeff_one, if_neg (by omega),
        coeff_X, if_neg (by omega), sub_zero, zero_add]
      simp only [W, coeff_mk]
      rw [wz, if_neg (by omega), sub_zero, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]; simp
  linear_combination hq

private lemma T0 (i : ℕ) : T i 0 = 1 := by cases i with | zero => rfl | succ i => rw [T, if_neg (by omega), if_pos (Or.inl rfl)]
private lemma Tt (i : ℕ) : T i (2 * i) = 1 := by cases i with | zero => rfl | succ i => rw [T, if_neg (by omega), if_pos (Or.inr rfl)]
private lemma T1 (i : ℕ) : T (i + 1) 1 = (i + 1) / 2 := by rw [T, if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl)]
private lemma Tt1 (i : ℕ) : T (i + 1) (2 * (i + 1) - 1) = (i + 1) / 2 := by rw [T, if_neg (by omega), if_neg (by omega), if_pos (Or.inr rfl)]
private lemma Trec (i j : ℕ) (h1 : 2 ≤ j) (h2 : j ≤ 2 * i) :
    T (i + 1) j = T i (j - 2) + T i j + (if (i + 1 + j) % 2 = 1 then T i (j - 1) else 0) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; split_ifs <;> ring

private lemma Tsym (i j : ℕ) (h : j ≤ 2 * i) : T i (2 * i - j) = T i j := by
  induction i generalizing j with
  | zero => exact congrArg (T 0) (by omega)
  | succ i ih =>
    rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j ≤ 2 * i) ∨ j = 2 * i + 1 ∨ j = 2 * i + 2 by omega) with rfl | rfl | hj | rfl | rfl
    · rw [Nat.sub_zero, Tt, T0]
    · rw [Tt1, T1]
    · have a1 : T i (2 * (i + 1) - j - 2) = T i j := by rw [show 2 * (i + 1) - j - 2 = 2 * i - j by omega]; exact ih j (by omega)
      have a2 : T i (2 * (i + 1) - j) = T i (j - 2) := by rw [show 2 * (i + 1) - j = 2 * i - (j - 2) by omega]; exact ih (j - 2) (by omega)
      have a3 : T i (2 * (i + 1) - j - 1) = T i (j - 1) := by rw [show 2 * (i + 1) - j - 1 = 2 * i - (j - 1) by omega]; exact ih (j - 1) (by omega)
      rw [Trec i _ (by omega) (by omega), Trec i j hj.1 hj.2, a1, a2, a3, show (i + 1 + (2 * (i + 1) - j)) % 2 = (i + 1 + j) % 2 by omega]; ring
    · rw [show 2 * (i + 1) - (2 * i + 1) = 1 by omega, T1, show 2 * i + 1 = 2 * (i + 1) - 1 by omega, Tt1]
    · rw [show 2 * (i + 1) - (2 * i + 2) = 0 by omega, T0, show 2 * i + 2 = 2 * (i + 1) by ring, Tt]

private def v (n s : ℕ) : ℕ := if s ≤ n then T n (n - s) else 0
private lemma vB (n s : ℕ) (h : n < s) : v n s = 0 := by rw [v, if_neg (by omega)]
private lemma vE (n s : ℕ) (h : s ≤ n) : v n s = T n (n - s) := by rw [v, if_pos h]

private lemma vEd (n : ℕ) : v (n + 1) 0 = 2 * v n 1 := by
  rcases n with _ | n
  · decide
  · have hs := Tsym (n + 1) (n + 2) (by omega); rw [show 2 * (n + 1) - (n + 2) = n by omega] at hs
    rw [vE _ _ (by omega), vE _ _ (by omega), show n + 1 + 1 - 0 = n + 2 by omega, show n + 1 - 1 = n by omega,
      Trec (n + 1) (n + 2) (by omega) (by omega), if_neg (by omega), show n + 2 - 2 = n by omega, ← hs]; ring

private lemma vRec (n s : ℕ) (hs : 1 ≤ s) :
    v (n + 1) s = v n (s - 1) + v n (s + 1) + (if s % 2 = 1 then v n s else 0) := by
  rcases (show n + 1 < s ∨ s = n + 1 ∨ s = n ∨ s + 1 ≤ n by omega) with h | rfl | rfl | h
  · rw [vB _ _ h, vB n (s - 1) (by omega), vB n (s + 1) (by omega), vB n s (by omega)]; simp
  · rw [vE _ _ le_rfl, Nat.sub_self, T0, show n + 1 - 1 = n by omega, vE n n le_rfl, Nat.sub_self, T0,
      vB n (n + 1 + 1) (by omega), vB n (n + 1) (by omega)]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [vE _ _ (by omega), show m + 1 + 1 - (m + 1) = 1 by omega, T1, vE _ _ (by omega),
      show m + 1 - (m + 1 - 1) = 1 by omega, T1, vB _ (m + 1 + 1) (by omega), vE _ (m + 1) le_rfl, Nat.sub_self, T0]
    split_ifs <;> omega
  · rw [vE _ _ (by omega), vE n (s - 1) (by omega), vE n (s + 1) (by omega), vE n s (by omega),
      Trec n (n + 1 - s) (by omega) (by omega), show (n + 1 + (n + 1 - s)) % 2 = s % 2 by omega,
      show n + 1 - s - 2 = n - (s + 1) by omega, show n + 1 - s - 1 = n - s by omega, show n + 1 - s = n - (s - 1) by omega]
    ring

private noncomputable def F (s : ℕ) : ℚ⟦X⟧ := mk fun n => (v n s : ℚ)

private lemma KL : F 0 ^ 2 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) = 1 - 2 * X + X ^ 2 := by
  let α (n : ℕ) : Polynomial ℚ := ∑ m ∈ range (n + 1), Polynomial.C (v n (2 * m) : ℚ) * Polynomial.X ^ m
  let β (n : ℕ) : Polynomial ℚ := ∑ m ∈ range (n + 1), Polynomial.C (v n (2 * m + 1) : ℚ) * Polynomial.X ^ m
  have cα (n m : ℕ) : (α n).coeff m = (v n (2 * m) : ℚ) := by
    simp only [α, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [mem_range] at h; rw [vB n (2 * m) (by omega)]; simp
  have cβ (n m : ℕ) : (β n).coeff m = (v n (2 * m + 1) : ℚ) := by
    simp only [β, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [mem_range] at h; rw [vB n (2 * m + 1) (by omega)]; simp
  have pI (n : ℕ) : Polynomial.X * β (n + 1) = (Polynomial.X + 1) * α n - Polynomial.C (v n 0 : ℚ) + Polynomial.X * β n := by
    ext m; rw [Polynomial.coeff_add, Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_C]
    rcases m with _ | m
    · simp [cα]
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, cβ, cβ, cα, cα, if_neg (by omega),
        vRec n (2 * m + 1) (by omega), if_pos (by omega), show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
      push_cast; ring
  have pII (n : ℕ) : α (n + 1) = (Polynomial.X + 1) * β n + Polynomial.C (v n 1 : ℚ) := by
    ext m; rw [Polynomial.coeff_add, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_C]
    rcases m with _ | m
    · simp only [cα, cβ, Polynomial.coeff_X_mul_zero, mul_zero, zero_add]; rw [vEd]; push_cast; ring
    · rw [Polynomial.coeff_X_mul, cα, cβ, cβ, if_neg (by omega), vRec n (2 * (m + 1)) (by omega),
        if_neg (by omega), show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
  let e (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (W - 1) (α n)
  let f (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (W - 1) (β n)
  have efI (n : ℕ) : (W - 1) * f (n + 1) = W * e n - (v n 0 : ℚ⟦X⟧) + (W - 1) * f n := by
    have h := congrArg (Polynomial.aeval (W - 1)) (pI n)
    simp only [map_mul, map_sub, map_add, Polynomial.aeval_X, map_one, map_natCast] at h; linear_combination h
  have efII (n : ℕ) : e (n + 1) = W * f n + (v n 1 : ℚ⟦X⟧) := by
    have h := congrArg (Polynomial.aeval (W - 1)) (pII n)
    simp only [map_mul, map_add, Polynomial.aeval_X, map_one, map_natCast] at h; linear_combination h
  have kp : ∀ N, (1 - X) * (W - 1) - X ^ 2 * W * (∑ n ∈ range N, X ^ n * (v n 0 : ℚ⟦X⟧)) +
      X * (1 - X) * (W - 1) * (∑ n ∈ range N, X ^ n * (v n 1 : ℚ⟦X⟧)) =
      X ^ N * ((1 - X) * (W - 1) * e N + X * W * (W - 1) * f N) := fun N => by
    induction N with
    | zero => simp [e, f, α, β, show v 0 0 = 1 by decide, show v 0 1 = 0 by decide]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      linear_combination ih - X ^ (N + 1) * (1 - X) * (W - 1) * efII N - X ^ (N + 2) * W * efI N + X ^ N * e N * kerW
  have cml (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
    rw [coeff_mul]; exact sum_eq_zero fun p hp => by rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [h p.2 (by omega), mul_zero]
  have trF (s N j : ℕ) (hj : j < N) : coeff j (∑ n ∈ range N, X ^ n * ((v n s : ℕ) : ℚ⟦X⟧)) = coeff j (F s) := by
    rw [map_sum, sum_eq_single j]
    · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, coeff_zero_C]; simp [F]
    · intro m _ hm; rw [coeff_X_pow_mul']; split_ifs with h
      · rw [← map_natCast C, coeff_C, if_neg (by omega)]
      · rfl
    · intro h; rw [mem_range] at h; omega
  have ker : (1 - X) * (W - 1) - X ^ 2 * W * F 0 + X * (1 - X) * (W - 1) * F 1 = 0 := by
    ext K
    have h := congrArg (coeff K) (kp (K + 1))
    rw [coeff_X_pow_mul', if_neg (by omega)] at h
    have d0 : coeff K (X ^ 2 * W * (∑ n ∈ range (K + 1), X ^ n * ((v n 0 : ℕ) : ℚ⟦X⟧)) - X ^ 2 * W * F 0) = 0 := by
      rw [← mul_sub]; exact cml _ _ _ fun j hj => by rw [map_sub, trF 0 (K + 1) j (by omega), sub_self]
    have d1 : coeff K (X * (1 - X) * (W - 1) * (∑ n ∈ range (K + 1), X ^ n * ((v n 1 : ℕ) : ℚ⟦X⟧)) - X * (1 - X) * (W - 1) * F 1) = 0 := by
      rw [← mul_sub]; exact cml _ _ _ fun j hj => by rw [map_sub, trF 1 (K + 1) j (by omega), sub_self]
    rw [map_add, map_sub] at h; rw [map_sub] at d0 d1; rw [map_add, map_sub, map_zero]; linarith
  have ed : F 0 = 1 + X * (F 1 + F 1) := by
    ext n; rcases n with _ | m
    · simp [F, show v 0 0 = 1 by decide]
    · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
      simp only [F, map_add, coeff_mk]; rw [vEd m]; push_cast; ring
  have hF0 : F 0 * (2 * X ^ 2 * W - (1 - X) * (W - 1)) = (1 - X) * (W - 1) := by
    linear_combination (-2 : ℚ⟦X⟧) * ker - (1 - X) * (W - 1) * ed
  have hD : (2 * X ^ 2 * W - (1 - X) * (W - 1)) ^ 2 = (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) * (W - 1) ^ 2 := by
    linear_combination (-4 * X ^ 2) * kerW
  have wne : W - 1 ≠ 0 := fun h => by
    have h2 := congrArg (coeff 2) h; rw [map_sub, coeff_one, if_neg (by norm_num), map_zero, show coeff 2 W = 1 by simp [W, wz]] at h2; norm_num at h2
  apply mul_right_cancel₀ (pow_ne_zero 2 wne)
  linear_combination (-F 0 ^ 2) * hD + (F 0 * (2 * X ^ 2 * W - (1 - X) * (W - 1)) + (1 - X) * (W - 1)) * hF0

theorem OMA.solution : type_of% @OMA.S_oeis_a026587.main := by
  intro n hn
  have nz {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := fun e => h (by rw [e, map_zero])
  have ed : F 0 = 1 + X * (F 1 + F 1) := by
    ext k; rcases k with _ | m
    · simp [F, show v 0 0 = 1 by decide]
    · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
      simp only [F, map_add, coeff_mk]; rw [vEd m]; push_cast; ring
  have vo : F 1 = X * (F 0 + F 2 + F 1) := by
    ext k; rcases k with _ | m
    · simp [F, vB 0 1 (by omega)]
    · rw [coeff_succ_X_mul]; simp only [F, map_add, coeff_mk]
      rw [vRec m 1 (by omega), if_pos (by omega)]; push_cast; ring
  have e1 : (2 * X ^ 2) * F 2 = (-1 + X) + (1 - X - 2 * X ^ 2) * F 0 := by
    linear_combination (-2 * X) * vo + (1 - X) * ((-1 : ℚ⟦X⟧) * ed)
  have e2 : (4 * X ^ 2) * F 2 + (2 * X ^ 2) * θ (F 2) = X + (-X - 4 * X ^ 2) * F 0 + (1 - X - 2 * X ^ 2) * θ (F 0) := by
    have h := congrArg θ e1; simp only [θa, θs, θm, θ2, θXp, θX, θN, θ1, θn, Nat.cast_ofNat] at h; linear_combination h
  have o1 : (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3) * θ (F 0) = (8 * X ^ 2 - 4 * X ^ 3) * F 0 := by
    have h := congrArg θ KL; simp only [θa, θs, θm, θ2, θXp, θX, θN, θ1, θn, Nat.cast_ofNat] at h
    apply mul_left_cancel₀ (nz (by simp : constantCoeff ((1 - 2 * X + X ^ 2) : ℚ⟦X⟧) ≠ 0))
    linear_combination (F 0 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3)) * h -
      (2 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) * θ (F 0) + F 0 * (-2 * X - 6 * X ^ 2 + 12 * X ^ 3)) * KL
  let pl (cs : List ℚ) : ℚ⟦X⟧ := ∑ i ∈ range cs.length, C (cs.getD i 0) * X ^ i
  have cpm (cs : List ℚ) (G : ℚ⟦X⟧) (h : cs.length ≤ n + 1) :
      coeff n (pl cs * G) = ∑ i ∈ range cs.length, cs.getD i 0 * coeff (n - i) G := by
    simp only [pl, sum_mul, map_sum]
    exact sum_congr rfl fun i hi => by rw [mem_range] at hi; rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
  have cpb (cs : List ℚ) (h : cs.length ≤ n) : coeff n (pl cs) = 0 := by
    simp only [pl, map_sum]
    exact sum_eq_zero fun i hi => by rw [mem_range] at hi; rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have ode : pl [1, -3, -3, 11, 2, -8] * θ (F 2) + pl [2, -5, -8, 17, 2, -4] * F 2 = pl [0, 0, 4, -6, 2] := by
    have hK : ((X ^ 2 * (4)) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (nz (by rw [← map_ofNat C 4, constantCoeff_C]; norm_num))
    have h : (X ^ 2 * (4)) * ((1 - 3 * X - 3 * X ^ 2 + 11 * X ^ 3 + 2 * X ^ 4 - 8 * X ^ 5) * θ (F 2) +
        (2 - 5 * X - 8 * X ^ 2 + 17 * X ^ 3 + 2 * X ^ 4 - 4 * X ^ 5) * F 2) = (X ^ 2 * (4)) * (4 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4) := by
      linear_combination (2 * X - 4 * X ^ 2 - 10 * X ^ 3 - 4 * X ^ 4 + 24 * X ^ 5) * e1 +
        (2 - 6 * X - 6 * X ^ 2 + 22 * X ^ 3 + 4 * X ^ 4 - 16 * X ^ 5) * e2 + (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4) * o1
    rw [show pl [1, -3, -3, 11, 2, -8] = 1 - 3 * X - 3 * X ^ 2 + 11 * X ^ 3 + 2 * X ^ 4 - 8 * X ^ 5 by simp [pl, sum_range_succ, map_ofNat C]; ring,
      show pl [2, -5, -8, 17, 2, -4] = 2 - 5 * X - 8 * X ^ 2 + 17 * X ^ 3 + 2 * X ^ 4 - 4 * X ^ 5 by simp [pl, sum_range_succ, map_ofNat C]; ring,
      show pl [0, 0, 4, -6, 2] = 4 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4 by simp [pl, sum_range_succ, map_ofNat C]; ring]
    exact mul_left_cancel₀ hK h
  have h := congrArg (coeff n) ode
  rw [map_add, cpm _ _ (by norm_num; omega), cpm _ _ (by norm_num; omega), cpb _ (by norm_num; omega)] at h
  simp only [cθ, F, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  have ua (m : ℕ) (hm : 2 ≤ m) : (v m 2 : ℚ) = (a m : ℚ) := by rw [v, if_pos hm, a]
  have cs (k : ℕ) (hk : k ≤ n) : ((n - k : ℕ) : ℚ) = (n : ℚ) - k := by rw [Nat.cast_sub hk]
  rw [ua n (by omega), ua (n - 1) (by omega), ua (n - 2) (by omega), ua (n - 3) (by omega), ua (n - 4) (by omega), ua (n - 5) (by omega),
    cs 1 (by omega), cs 2 (by omega), cs 3 (by omega), cs 4 (by omega), cs 5 (by omega)] at h
  have goal : ((n : ℚ) + 2) * (a n : ℚ) = (3 * (n : ℚ) + 2) * (a (n - 1) : ℚ) + (3 * (n : ℚ) + 2) * (a (n - 2) : ℚ) -
      (11 * (n : ℚ) - 16) * (a (n - 3) : ℚ) - 2 * ((n : ℚ) - 3) * (a (n - 4) : ℚ) + 4 * (2 * (n : ℚ) - 9) * (a (n - 5) : ℚ) := by
    push_cast at h; linear_combination h
  exact_mod_cast goal

end
