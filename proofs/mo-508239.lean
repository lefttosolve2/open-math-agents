import OMAStatements.S_mo_508239

namespace OMA

open OMA.S_mo_508239

private def EqMod (N : ℕ) (P Q : Polynomial ℤ) : Prop :=
  ∀ k ≤ N, P.coeff k = Q.coeff k

private lemma EqMod.refl {N : ℕ} (P : Polynomial ℤ) : EqMod N P P :=
  fun _ _ => rfl

private lemma EqMod.symm {N : ℕ} {P Q : Polynomial ℤ} (h : EqMod N P Q) : EqMod N Q P :=
  fun k hk => (h k hk).symm

private lemma EqMod.trans {N : ℕ} {P Q R : Polynomial ℤ} (h1 : EqMod N P Q) (h2 : EqMod N Q R) :
    EqMod N P R :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma EqMod.mul {N : ℕ} {P₁ Q₁ P₂ Q₂ : Polynomial ℤ}
    (h1 : EqMod N P₁ Q₁) (h2 : EqMod N P₂ Q₂) : EqMod N (P₁ * P₂) (Q₁ * Q₂) := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ≤ N := by omega
  have hx2 : x.2 ≤ N := by omega
  rw [h1 x.1 hx1, h2 x.2 hx2]

private lemma EqMod.prod {N : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, EqMod N (f i) (g i)) : EqMod N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EqMod.refl]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact EqMod.mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma geom_mul_linear_eqMod (a : ℤ) (N : ℕ) :
    EqMod N ((1 + Polynomial.C a * Polynomial.X) *
      ∑ r ∈ Finset.range (N + 1), Polynomial.C ((-a) ^ r) * Polynomial.X ^ r) 1 := by
  have htel :
      (1 + Polynomial.C a * Polynomial.X) *
        ∑ r ∈ Finset.range (N + 1), Polynomial.C ((-a) ^ r) * Polynomial.X ^ r =
      1 - Polynomial.C ((-a) ^ (N + 1)) * Polynomial.X ^ (N + 1) := by
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, map_one, mul_one, pow_one, map_neg]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rw [pow_succ (-a) (N + 1), map_mul, map_neg, pow_succ Polynomial.X (N + 1)]
      ring
  intro k hk
  rw [htel, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : k ≠ N + 1 := by omega
  rw [if_neg hne, mul_zero, sub_zero]

private lemma chern_mul_segreSeries_eqMod {e : ℕ} (a : Fin e → ℤ) (N : ℕ) :
    EqMod N (chernPoly a * segreSeries a N) 1 := by
  have hprod : chernPoly a * segreSeries a N =
      ∏ j : Fin e, ((1 + Polynomial.C (a j) * Polynomial.X) *
        ∑ r ∈ Finset.range (N + 1), Polynomial.C ((-a j) ^ r) * Polynomial.X ^ r) := by
    unfold chernPoly segreSeries
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  have h1 : (1 : Polynomial ℤ) = ∏ _j : Fin e, (1 : Polynomial ℤ) := by simp
  conv_rhs => rw [h1]
  exact EqMod.prod Finset.univ _ _ (fun j _ => geom_mul_linear_eqMod (a j) N)

private lemma segreSeries_eqMod_of_le {e : ℕ} (a : Fin e → ℤ) {M N : ℕ} (hMN : M ≤ N) :
    EqMod M (segreSeries a N) (segreSeries a M) := by
  unfold segreSeries
  apply EqMod.prod Finset.univ
  intro j _ k hk
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hkM : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hkN : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  simp [hkM, hkN]

private lemma segreSeries_coeff_eq_segreClass {e : ℕ} (a : Fin e → ℤ) {k N : ℕ} (hkN : k ≤ N) :
    (segreSeries a N).coeff k = segreClass a k :=
  segreSeries_eqMod_of_le a hkN k (le_refl k)

private lemma porteous_eq_prod_coeff (n : ℕ) {e : ℕ} (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) :
    porteousCorank1 n a b = (chernPoly b * segreSeries a n).coeff n := by
  unfold porteousCorank1
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => (chernPoly b).coeff p * (segreSeries a n).coeff q)]
  apply Finset.sum_congr rfl
  intro p _
  rw [segreSeries_coeff_eq_segreClass a (Nat.sub_le n p)]

private lemma part1a_whitney {e : ℕ} (a : Fin e → ℤ) (m : ℕ) :
    ∑ p ∈ Finset.range (m + 1), (chernPoly a).coeff p * segreClass a (m - p) =
      if m = 0 then 1 else 0 := by
  have h1 := chern_mul_segreSeries_eqMod a m m (le_refl m)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => (chernPoly a).coeff p * (segreSeries a m).coeff q), Polynomial.coeff_one] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro p _
  rw [segreSeries_coeff_eq_segreClass a (Nat.sub_le m p)]

private lemma part1b_kernel_pushforward (n e : ℕ) (he : 1 ≤ e)
    (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) :
    kernelIncidenceDeg n a b = porteousCorank1 n a b := by
  unfold kernelIncidenceDeg porteousCorank1
  have hsub : Finset.range (n + 1) ⊆ Finset.range (n + e) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hge : ¬ (n + e - 1 - p < e - 1) := by omega
    have heq : n + e - 1 - p - (e - 1) = n - p := by omega
    rw [if_neg hge, heq]
  · intro p hp hnot
    rw [Finset.mem_range] at hp hnot
    have hlt : n + e - 1 - p < e - 1 := by omega
    rw [if_pos hlt, mul_zero]

private noncomputable def mobiusShift (c : ℤ) (D : ℕ) (F : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (F.coeff k) * Polynomial.X ^ k * (1 + Polynomial.C c * Polynomial.X) ^ (D - k)

private lemma mobiusShift_add (c : ℤ) (D : ℕ) (F G : Polynomial ℤ) :
    mobiusShift c D (F + G) = mobiusShift c D F + mobiusShift c D G := by
  unfold mobiusShift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_add, map_add]
  ring

private lemma mobiusShift_sum {ι : Type*} (s : Finset ι) (c : ℤ) (D : ℕ)
    (f : ι → Polynomial ℤ) :
    mobiusShift c D (∑ i ∈ s, f i) = ∑ i ∈ s, mobiusShift c D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mobiusShift]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mobiusShift_add, ih]

private lemma mobiusShift_monomial (c : ℤ) {D i : ℕ} (hi : i ≤ D) (a : ℤ) :
    mobiusShift c D (Polynomial.C a * Polynomial.X ^ i) =
      Polynomial.C a * Polynomial.X ^ i * (1 + Polynomial.C c * Polynomial.X) ^ (D - i) := by
  unfold mobiusShift
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro k _ hki
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hki, mul_zero, map_zero, zero_mul, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma poly_eq_sum_range_le {D : ℕ} (F : Polynomial ℤ) (hF : F.natDegree ≤ D) :
    F = ∑ k ∈ Finset.range (D + 1), Polynomial.C (F.coeff k) * Polynomial.X ^ k := by
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hm : m < D + 1
  · simp [Finset.mem_range.mpr hm]
  · simp only [Finset.mem_range, hm, ↓reduceIte]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma mobiusShift_mul (c : ℤ) {D₁ D₂ : ℕ} {F G : Polynomial ℤ}
    (hF : F.natDegree ≤ D₁) (hG : G.natDegree ≤ D₂) :
    mobiusShift c (D₁ + D₂) (F * G) = mobiusShift c D₁ F * mobiusShift c D₂ G := by
  conv_lhs => rw [poly_eq_sum_range_le F hF, poly_eq_sum_range_le G hG]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, mobiusShift_sum]
  conv_rhs => unfold mobiusShift
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : i ≤ D₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul :
      Polynomial.C (F.coeff i) * Polynomial.X ^ i * (Polynomial.C (G.coeff j) * Polynomial.X ^ j) =
      Polynomial.C (F.coeff i * G.coeff j) * Polynomial.X ^ (i + j) := by
    rw [map_mul, pow_add]
    ring
  rw [hmul, mobiusShift_monomial c (Nat.add_le_add hi' hj')]
  have hexp : D₁ + D₂ - (i + j) = (D₁ - i) + (D₂ - j) := by omega
  rw [hexp, pow_add, pow_add, map_mul]
  ring

private lemma mobiusShift_succ (c : ℤ) {D : ℕ} {F : Polynomial ℤ} (hF : F.natDegree ≤ D) :
    mobiusShift c (D + 1) F = (1 + Polynomial.C c * Polynomial.X) * mobiusShift c D F := by
  have h1 : (1 : Polynomial ℤ).natDegree ≤ 1 := by simp
  have hmul := mobiusShift_mul c hF h1
  rw [mul_one] at hmul
  rw [hmul, mul_comm]
  congr 1
  unfold mobiusShift
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [map_one, pow_zero, mul_one, Nat.sub_zero, pow_one, Polynomial.coeff_one,
    one_ne_zero, ↓reduceIte, map_zero, zero_mul, add_zero, one_mul]

private lemma mobiusShift_linear (c v : ℤ) :
    mobiusShift c 1 (1 + Polynomial.C v * Polynomial.X) =
      1 + Polynomial.C (v + c) * Polynomial.X := by
  unfold mobiusShift
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
    add_zero, map_one, pow_zero, mul_one, Nat.sub_zero, pow_one, Polynomial.coeff_one,
    one_ne_zero, ↓reduceIte, Polynomial.coeff_X_one, zero_add, Nat.sub_self, map_add]
  ring

private lemma chernPoly_natDegree_le {m : ℕ} (v : Fin m → ℤ) :
    (chernPoly v).natDegree ≤ m := by
  unfold chernPoly
  calc (∏ i : Fin m, (1 + Polynomial.C (v i) * Polynomial.X)).natDegree
      ≤ ∑ i : Fin m, (1 + Polynomial.C (v i) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin m, 1 := by
        apply Finset.sum_le_sum
        intro i _
        calc (1 + Polynomial.C (v i) * Polynomial.X).natDegree
            ≤ max (1 : Polynomial ℤ).natDegree (Polynomial.C (v i) * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by
              rw [Polynomial.natDegree_one]
              refine max_le (Nat.zero_le 1) ?_
              calc (Polynomial.C (v i) * Polynomial.X).natDegree
                  ≤ (Polynomial.C (v i)).natDegree + (Polynomial.X : Polynomial ℤ).natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 1 := by simp
    _ = m := by simp

private lemma mobiusShift_chernPoly (c : ℤ) :
    ∀ (m : ℕ) (v : Fin m → ℤ),
      mobiusShift c m (chernPoly v) = chernPoly (fun i => v i + c) := by
  intro m
  induction m with
  | zero =>
    intro v
    unfold chernPoly mobiusShift
    simp
  | succ m ih =>
    intro v
    have hsplit : chernPoly v = chernPoly (fun i : Fin m => v i.castSucc) *
        (1 + Polynomial.C (v (Fin.last m)) * Polynomial.X) := by
      unfold chernPoly
      rw [Fin.prod_univ_castSucc]
    have hsplit' : chernPoly (fun i : Fin (m + 1) => v i + c) =
        chernPoly (fun i : Fin m => v i.castSucc + c) *
          (1 + Polynomial.C (v (Fin.last m) + c) * Polynomial.X) := by
      unfold chernPoly
      rw [Fin.prod_univ_castSucc]
    have hlin_deg : (1 + Polynomial.C (v (Fin.last m)) * Polynomial.X).natDegree ≤ 1 := by
      calc (1 + Polynomial.C (v (Fin.last m)) * Polynomial.X).natDegree
          ≤ max (1 : Polynomial ℤ).natDegree
              (Polynomial.C (v (Fin.last m)) * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by
            rw [Polynomial.natDegree_one]
            refine max_le (Nat.zero_le 1) ?_
            calc (Polynomial.C (v (Fin.last m)) * Polynomial.X).natDegree
                ≤ (Polynomial.C (v (Fin.last m))).natDegree +
                    (Polynomial.X : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 1 := by simp
    rw [hsplit, hsplit', mobiusShift_mul c (chernPoly_natDegree_le _) hlin_deg,
      ih (fun i => v i.castSucc), mobiusShift_linear]

private lemma mobiusShift_eqMod (c : ℤ) {D N : ℕ} {F G : Polynomial ℤ} (h : EqMod N F G) :
    EqMod N (mobiusShift c D F) (mobiusShift c D G) := by
  intro m hm
  unfold mobiusShift
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hkN : k ≤ N
  · rw [h k hkN]
  · have hkm : m < k := by omega
    have hz : ∀ a : ℤ,
        (Polynomial.C a * Polynomial.X ^ k * (1 + Polynomial.C c * Polynomial.X) ^ (D - k)).coeff m = 0 := by
      intro a
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le.mpr hkm), mul_zero]
    rw [hz, hz]

private lemma eqMod_cancel_unit (N : ℕ) {Q F G : Polynomial ℤ}
    (hQ0 : Q.coeff 0 = 1) (h : EqMod N (Q * F) (Q * G)) : EqMod N F G := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff := h k hk
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hcoeff
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * F.coeff j),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * G.coeff j)] at hcoeff
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hcoeff
    have htail :
        ∑ i ∈ Finset.range k, Q.coeff (i + 1) * F.coeff (k - (i + 1)) =
        ∑ i ∈ Finset.range k, Q.coeff (i + 1) * G.coeff (k - (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : k - (i + 1) < k := by
        have := Finset.mem_range.mp hi
        omega
      rw [ih (k - (i + 1)) hi' (le_trans (le_of_lt hi') hk)]
    rw [htail, hQ0, one_mul, one_mul, Nat.sub_zero] at hcoeff
    exact add_left_cancel hcoeff

private lemma chernPoly_coeff_zero {m : ℕ} (v : Fin m → ℤ) : (chernPoly v).coeff 0 = 1 := by
  unfold chernPoly
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i _
  simp

private lemma part2_twist_invariance (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e)
    (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) (c : ℤ) :
    porteousCorank1 n (fun j => a j + c) (fun i => b i + c) = porteousCorank1 n a b := by
  let P : Polynomial ℤ := chernPoly b
  let Q : Polynomial ℤ := chernPoly a
  let Pc : Polynomial ℤ := chernPoly (fun i => b i + c)
  let Qc : Polynomial ℤ := chernPoly (fun j => a j + c)
  let R : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((P * segreSeries a n).coeff k) * Polynomial.X ^ k
  let Rc : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((Pc * segreSeries (fun j => a j + c) n).coeff k) * Polynomial.X ^ k
  have hR_deg : R.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (Polynomial.C ((P * segreSeries a n).coeff k) * Polynomial.X ^ k).natDegree
        ≤ (Polynomial.C ((P * segreSeries a n).coeff k)).natDegree +
            (Polynomial.X ^ k : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ n := by simp [hkn]
  have hR_eq : EqMod n R (P * segreSeries a n) := by
    intro k hk
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  have hRc_eq : EqMod n Rc (Pc * segreSeries (fun j => a j + c) n) := by
    intro k hk
    simp only [Rc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  have hP_QR : EqMod n P (Q * R) := by
    have h1 : EqMod n (Q * R) (Q * (P * segreSeries a n)) := EqMod.mul (EqMod.refl Q) hR_eq
    have h2 : Q * (P * segreSeries a n) = P * (Q * segreSeries a n) := by ring
    have h3 : EqMod n (P * (Q * segreSeries a n)) (P * 1) :=
      EqMod.mul (EqMod.refl P) (chern_mul_segreSeries_eqMod a n)
    rw [mul_one] at h3
    rw [h2] at h1
    exact (h1.trans h3).symm
  have hPc_QcRc : EqMod n Pc (Qc * Rc) := by
    have h1 : EqMod n (Qc * Rc) (Qc * (Pc * segreSeries (fun j => a j + c) n)) :=
      EqMod.mul (EqMod.refl Qc) hRc_eq
    have h2 : Qc * (Pc * segreSeries (fun j => a j + c) n) =
        Pc * (Qc * segreSeries (fun j => a j + c) n) := by ring
    have h3 : EqMod n (Pc * (Qc * segreSeries (fun j => a j + c) n)) (Pc * 1) :=
      EqMod.mul (EqMod.refl Pc) (chern_mul_segreSeries_eqMod (fun j => a j + c) n)
    rw [mul_one] at h3
    rw [h2] at h1
    exact (h1.trans h3).symm
  have hshift := mobiusShift_eqMod c (D := e + n) hP_QR
  have hne_eq : e + n = (n + e - 1) + 1 := by omega
  have hLHS_shift : mobiusShift c (e + n) P = (1 + Polynomial.C c * Polynomial.X) * Pc := by
    rw [hne_eq, mobiusShift_succ c (chernPoly_natDegree_le b), mobiusShift_chernPoly]
  have hRHS_shift : mobiusShift c (e + n) (Q * R) = Qc * mobiusShift c n R := by
    rw [mobiusShift_mul c (chernPoly_natDegree_le a) hR_deg, mobiusShift_chernPoly]
  rw [hLHS_shift, hRHS_shift] at hshift
  have hmul_c : EqMod n (Qc * ((1 + Polynomial.C c * Polynomial.X) * Rc))
      (Qc * mobiusShift c n R) := by
    have h1 : EqMod n ((1 + Polynomial.C c * Polynomial.X) * Pc)
        ((1 + Polynomial.C c * Polynomial.X) * (Qc * Rc)) :=
      EqMod.mul (EqMod.refl _) hPc_QcRc
    have h2 : (1 + Polynomial.C c * Polynomial.X) * (Qc * Rc) =
        Qc * ((1 + Polynomial.C c * Polynomial.X) * Rc) := by ring
    rw [h2] at h1
    exact h1.symm.trans hshift
  have hcancel : EqMod n ((1 + Polynomial.C c * Polynomial.X) * Rc) (mobiusShift c n R) :=
    eqMod_cancel_unit n (chernPoly_coeff_zero _) hmul_c
  let Rlow : Polynomial ℤ := ∑ k ∈ Finset.range n,
    Polynomial.C (R.coeff k) * Polynomial.X ^ k * (1 + Polynomial.C c * Polynomial.X) ^ (n - 1 - k)
  have hmob_split : mobiusShift c n R =
      (1 + Polynomial.C c * Polynomial.X) * Rlow + Polynomial.C (R.coeff n) * Polynomial.X ^ n := by
    unfold mobiusShift
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hRlow_deg : Rlow.natDegree < n := by
    have hle : Rlow.natDegree ≤ n - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hlin : (1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
        calc (1 + Polynomial.C c * Polynomial.X).natDegree
            ≤ max (1 : Polynomial ℤ).natDegree (Polynomial.C c * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by
              rw [Polynomial.natDegree_one]
              refine max_le (Nat.zero_le 1) ?_
              calc (Polynomial.C c * Polynomial.X).natDegree
                  ≤ (Polynomial.C c).natDegree + (Polynomial.X : Polynomial ℤ).natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 1 := by simp
      calc (Polynomial.C (R.coeff k) * Polynomial.X ^ k *
              (1 + Polynomial.C c * Polynomial.X) ^ (n - 1 - k)).natDegree
          ≤ (Polynomial.C (R.coeff k) * Polynomial.X ^ k).natDegree +
              ((1 + Polynomial.C c * Polynomial.X) ^ (n - 1 - k)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ k + (n - 1 - k) * (1 + Polynomial.C c * Polynomial.X).natDegree := by
            have h1 : (Polynomial.C (R.coeff k) * Polynomial.X ^ k).natDegree ≤ k := by
              calc (Polynomial.C (R.coeff k) * Polynomial.X ^ k).natDegree
                  ≤ (Polynomial.C (R.coeff k)).natDegree +
                      (Polynomial.X ^ k : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
                _ ≤ k := by simp
            exact Nat.add_le_add h1 Polynomial.natDegree_pow_le
        _ ≤ k + (n - 1 - k) * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hlin) _
        _ = n - 1 := by omega
    omega
  let W : Polynomial ℤ := Rc - Rlow
  have hW_eq : EqMod n ((1 + Polynomial.C c * Polynomial.X) * W)
      (Polynomial.C (R.coeff n) * Polynomial.X ^ n) := by
    intro k hk
    have hmulW : (1 + Polynomial.C c * Polynomial.X) * W =
        (1 + Polynomial.C c * Polynomial.X) * Rc - (1 + Polynomial.C c * Polynomial.X) * Rlow := by
      ring
    rw [hmulW, Polynomial.coeff_sub, hcancel k hk, hmob_split, Polynomial.coeff_add]
    ring
  have hW_zero : ∀ k < n, W.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      have hk := hW_eq k (le_of_lt hkn)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (ne_of_lt hkn), mul_zero] at hk
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hk
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero] at hk
        exact hk
      | succ m =>
        rw [Polynomial.coeff_X_mul, ih m (Nat.lt_succ_self m) (by omega), mul_zero, add_zero] at hk
        exact hk
  have hWn : W.coeff n = R.coeff n := by
    have hkn := hW_eq n (le_refl n)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at hkn
    rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hkn
    have hn_eq : n = (n - 1) + 1 := by omega
    have hprev : (Polynomial.X * W).coeff n = 0 := by
      conv_lhs => rw [hn_eq]
      rw [Polynomial.coeff_X_mul]
      exact hW_zero (n - 1) (by omega)
    rw [hprev, mul_zero, add_zero] at hkn
    exact hkn
  have hRlow_n : Rlow.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hRlow_deg
  have hRc_n : Rc.coeff n = R.coeff n := by
    have : W.coeff n = Rc.coeff n - Rlow.coeff n := Polynomial.coeff_sub Rc Rlow n
    rw [hRlow_n, sub_zero] at this
    exact this.symm.trans hWn
  rw [porteous_eq_prod_coeff, porteous_eq_prod_coeff, ← hRc_eq n (le_refl n), ← hR_eq n (le_refl n)]
  exact hRc_n

private lemma nonneg_coeff_mul {F G : Polynomial ℤ}
    (hF : ∀ k, 0 ≤ F.coeff k) (hG : ∀ k, 0 ≤ G.coeff k) :
    ∀ k, 0 ≤ (F * G).coeff k := by
  intro k
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hF x.1) (hG x.2))

private lemma nonneg_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) :
    ∀ k, 0 ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> omega
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonneg_coeff_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma chernPoly_coeff_nonneg {m : ℕ} (b : Fin m → ℤ) (hb : ∀ i, 0 ≤ b i) :
    ∀ k, 0 ≤ (chernPoly b).coeff k := by
  unfold chernPoly
  apply nonneg_coeff_prod
  intro i _ k
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split_ifs <;> linarith [hb i]

private lemma chernPoly_coeff_pos_of_pos :
    ∀ (m : ℕ) (b : Fin m → ℤ), (∀ i, 0 < b i) → ∀ k ≤ m, 0 < (chernPoly b).coeff k := by
  intro m
  induction m with
  | zero =>
    intro b _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [chernPoly_coeff_zero]
    omega
  | succ m ih =>
    intro b hb k hk
    have hsplit : chernPoly b = chernPoly (fun i : Fin m => b i.castSucc) *
        (1 + Polynomial.C (b (Fin.last m)) * Polynomial.X) := by
      unfold chernPoly
      rw [Fin.prod_univ_castSucc]
    rw [hsplit, mul_add, mul_one, mul_comm _ (Polynomial.C _ * Polynomial.X), mul_assoc,
      Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hnonneg := chernPoly_coeff_nonneg (fun i : Fin m => b i.castSucc)
      (fun i => le_of_lt (hb i.castSucc))
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, chernPoly_coeff_zero]
      omega
    | succ k' =>
      rw [Polynomial.coeff_X_mul]
      have hpos1 : 0 < b (Fin.last m) * (chernPoly (fun i : Fin m => b i.castSucc)).coeff k' :=
        mul_pos (hb (Fin.last m)) (ih (fun i => b i.castSucc) (fun i => hb i.castSucc) k' (by omega))
      have hnn2 : 0 ≤ (chernPoly (fun i : Fin m => b i.castSucc)).coeff (k' + 1) := hnonneg (k' + 1)
      linarith

private lemma segreClass_nonneg {e : ℕ} (a : Fin e → ℤ) (ha : ∀ j, a j ≤ 0) (m : ℕ) :
    0 ≤ segreClass a m := by
  unfold segreClass segreSeries
  apply nonneg_coeff_prod
  intro j _ k
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · rw [mul_one]
    exact pow_nonneg (by linarith [ha j]) r
  · rw [mul_zero]

private lemma segreClass_zero {e : ℕ} (a : Fin e → ℤ) : segreClass a 0 = 1 := by
  have h := part1a_whitney a 0
  simp [chernPoly_coeff_zero] at h
  exact h

private lemma part3_positivity (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e)
    (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) (hamp : ∀ i j, a j < b i) :
    0 < porteousCorank1 n a b := by
  have hne : (Finset.univ : Finset (Fin e)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let M : ℤ := Finset.univ.sup' hne a
  have haM : ∀ j : Fin e, a j + (-M) ≤ 0 := by
    intro j
    have hle : a j ≤ M := Finset.le_sup' a (Finset.mem_univ j)
    linarith
  have hbM : ∀ i : Fin (n + e - 1), 0 < b i + (-M) := by
    intro i
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne a
    have hlt := hamp i j₀
    linarith
  rw [← part2_twist_invariance n e hn he a b (-M)]
  unfold porteousCorank1
  rw [Finset.sum_range_succ, Nat.sub_self, segreClass_zero, mul_one]
  have hsum_nn : 0 ≤ ∑ p ∈ Finset.range n,
      (chernPoly (fun i => b i + (-M))).coeff p * segreClass (fun j => a j + (-M)) (n - p) := by
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg (chernPoly_coeff_nonneg _ (fun i => le_of_lt (hbM i)) p)
      (segreClass_nonneg _ haM (n - p))
  have hpos : 0 < (chernPoly (fun i => b i + (-M))).coeff n :=
    chernPoly_coeff_pos_of_pos (n + e - 1) (fun i => b i + (-M)) hbM n (by omega)
  linarith

end OMA

open OMA OMA.S_mo_508239 in
theorem OMA.solution : type_of% @OMA.S_mo_508239.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e a m
    exact part1a_whitney a m
  · intro n e he a b
    exact part1b_kernel_pushforward n e he a b
  · intro n e hn he a b c
    exact part2_twist_invariance n e hn he a b c
  · intro n e hn he a b hamp
    exact part3_positivity n e hn he a b hamp
  · refine ⟨?_, ?_⟩
    · rw [porteous_eq_prod_coeff]
      have hseg : segreSeries (fun _ : Fin 2 => (0 : ℤ)) 2 = 1 := by
        unfold segreSeries
        rw [Fin.prod_univ_two]
        simp [Finset.sum_range_succ]
      have hch : chernPoly (fun _ : Fin 3 => (1 : ℤ)) = (1 + Polynomial.X) ^ 3 := by
        unfold chernPoly
        rw [Fin.prod_univ_three]
        simp only [map_one, one_mul]
        ring
      rw [hseg, mul_one, hch]
      have hexp : (1 + Polynomial.X : Polynomial ℤ) ^ 3 =
          1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
        simp only [Polynomial.C_ofNat]
        ring
      rw [hexp]
      simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
    · intro K _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨x, y, z⟩
        unfold rankLeOne32 transMat32
        dsimp only
        constructor
        · rintro ⟨h1, h2, h3⟩
          simp only [zero_mul, mul_zero] at h1 h2 h3
          rcases mul_eq_zero.mp h1 with rfl | rfl
          · rcases mul_eq_zero.mp h3.symm with rfl | rfl
            · right; right; exact ⟨rfl, rfl⟩
            · right; left; exact ⟨rfl, rfl⟩
          · rcases mul_eq_zero.mp h2 with rfl | rfl
            · right; right; exact ⟨rfl, rfl⟩
            · left; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro ⟨x, y, z⟩
        unfold rankLeOne32 excessMat32
        dsimp only
        constructor
        · rintro ⟨h1, h2, h3⟩
          simp only [mul_zero] at h1 h2 h3
          by_cases hz : z = 0
          · left; exact hz
          · right
            exact ⟨(mul_eq_zero.mp h2).resolve_right hz,
              (mul_eq_zero.mp h3).resolve_right hz⟩
        · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
      · rintro ⟨v0, v1⟩
        unfold inKernel32 excessMat32
        constructor
        · intro h
          have h0 := h 0
          simp at h0
          exact h0
        · intro hv1 i
          dsimp only at hv1
          fin_cases i <;> simp [hv1]
      · intro x y hxy ⟨v0, v1⟩
        unfold inKernel32 excessMat32
        constructor
        · intro h
          have h0 := h 0
          have h1 := h 1
          simp at h0 h1
          rcases hxy with hx | hy
          · exact h0.resolve_left hx
          · exact h1.resolve_left hy
        · intro hv0 i
          dsimp only at hv0
          fin_cases i <;> simp [hv0]
