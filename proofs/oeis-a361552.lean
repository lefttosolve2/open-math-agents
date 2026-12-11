import OMAStatements.S_oeis_a361552

namespace A361552Proof

open Finset OMA.S_oeis_a361552 PowerSeries
open scoped PowerSeries

private noncomputable abbrev inv : ℤ⟦X⟧ → ℤ⟦X⟧ := OMA.S_oeis_a361552.invOfUnit
private noncomputable abbrev φ : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ := map (Int.castRingHom (ZMod 2))
private noncomputable abbrev ψ : ℤ⟦X⟧ →+* (ZMod 4)⟦X⟧ := map (Int.castRingHom (ZMod 4))
private noncomputable abbrev P : (ZMod 2)⟦X⟧ := PowerSeries.mk fun n => (A000041 n : ZMod 2)

private lemma coeff_two_mul {R : Type*} [CommRing R] (F : R⟦X⟧) (k : ℕ) :
    (2 * F).coeff k = 2 * F.coeff k := by
  rw [show (2 : R⟦X⟧) = C 2 from rfl, coeff_C_mul]

private lemma pent_ge (m : ℕ) : m ≤ m * (3 * m - 1) / 2 ∧ m ≤ m * (3 * m + 1) / 2 := by
  rcases m with _ | m
  · simp
  · have : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) - 1) := by
      have : 2 ≤ 3 * (m + 1) - 1 := by omega
      nlinarith
    have : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) + 1) := by nlinarith
    omega

private lemma coeff_mul_lt {R : Type*} [CommRing R] {F₁ F₂ G₁ G₂ : R⟦X⟧} {n : ℕ}
    (hF : ∀ j < n, F₁.coeff j = F₂.coeff j) (hG : ∀ j < n, G₁.coeff j = G₂.coeff j) :
    ∀ k < n, (F₁ * G₁).coeff k = (F₂ * G₂).coeff k := fun k hk => by
  simp only [coeff_mul]
  exact sum_congr rfl fun p hp => by
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [hF p.1 (by omega), hG p.2 (by omega)]

private lemma coeff_pow_lt {R : Type*} [CommRing R] {F₁ F₂ : R⟦X⟧} {n : ℕ}
    (hF : ∀ j < n, F₁.coeff j = F₂.coeff j) :
    ∀ e k, k < n → (F₁ ^ e).coeff k = (F₂ ^ e).coeff k
  | 0, _, _ => rfl
  | e + 1, k, hk => by
    rw [pow_succ, pow_succ]
    exact coeff_mul_lt (coeff_pow_lt hF e) hF k hk

private lemma coeff_inv_zero (A : ℤ⟦X⟧) : (inv A).coeff 0 = 1 := by
  rw [inv, OMA.S_oeis_a361552.invOfUnit, coeff_mk]; simp

private lemma coeff_inv_lt {A B : ℤ⟦X⟧} {n : ℕ} (h : ∀ j < n, A.coeff j = B.coeff j) :
    ∀ k < n, (inv A).coeff k = (inv B).coeff k := fun k hk => by
  simp only [inv, OMA.S_oeis_a361552.invOfUnit, coeff_mk]
  exact sum_congr rfl fun j _ => coeff_pow_lt (fun i hi => by simp [h i hi]) j k hk

private lemma coeff_X_pow_mul_lt {R : Type*} [CommRing R] {F G : R⟦X⟧} {p k : ℕ}
    (hp : 1 ≤ p) (h : ∀ j < k, F.coeff j = G.coeff j) :
    (X ^ p * F).coeff k = (X ^ p * G).coeff k := by
  simp only [coeff_X_pow_mul']
  split_ifs <;> [exact h _ (by omega); rfl]

private lemma coeff_pow_zero {F : ℤ⟦X⟧} (hF : F.coeff 0 = 0) :
    ∀ e k, k < e → (F ^ e).coeff k = 0
  | 0, _, hk => by omega
  | e + 1, k, hk => by
    rw [pow_succ, coeff_mul]
    exact sum_eq_zero fun p hp => by
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h2 : p.2 = 0
      · rw [h2, hF, mul_zero]
      · rw [coeff_pow_zero hF e p.1 (by omega), zero_mul]

private lemma mul_inv {A : ℤ⟦X⟧} (hA0 : A.coeff 0 = 1) : A * inv A = 1 := by
  set F := 1 - A
  have hF0 : F.coeff 0 = 0 := by rw [map_sub, coeff_one, if_pos rfl, hA0, sub_self]
  ext k
  have h2 : (F * inv A).coeff k = ∑ j ∈ range (k + 1), (F ^ (j + 1)).coeff k := by
    rw [coeff_mul]
    have hs : ∀ p ∈ HasAntidiagonal.antidiagonal k,
        F.coeff p.1 * (inv A).coeff p.2 = ∑ j ∈ range (k + 1), F.coeff p.1 * (F ^ j).coeff p.2 :=
      fun p hp => by
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [inv, OMA.S_oeis_a361552.invOfUnit, coeff_mk, mul_sum]
        exact sum_subset (range_mono (by omega)) fun j _ hn => by
          rw [mem_range] at hn; rw [coeff_pow_zero hF0 j p.2 (by omega), mul_zero]
    rw [sum_congr rfl hs, sum_comm]
    exact sum_congr rfl fun j _ => by rw [pow_succ', coeff_mul]
  rw [show A * inv A = inv A - F * inv A by rw [show A = 1 - F by simp [F]]; ring,
    map_sub, h2, inv, OMA.S_oeis_a361552.invOfUnit, coeff_mk,
    sum_range_succ', sum_range_succ, pow_zero, coeff_pow_zero hF0 (k + 1) k (by omega)]
  ring

private lemma inv_inv {I : ℤ⟦X⟧} (hI : I.coeff 0 = 1) : inv (inv I) = I := by
  calc inv (inv I) = I * (inv I * inv (inv I)) := by rw [← mul_assoc, mul_inv hI, one_mul]
    _ = I := by rw [mul_inv (coeff_inv_zero I), mul_one]

private lemma exists_fix (F : ℤ⟦X⟧ → ℕ → ℤ)
    (hF : ∀ A B k, (∀ j < k, A.coeff j = B.coeff j) → F A k = F B k) :
    ∃ A : ℤ⟦X⟧, ∀ k, A.coeff k = F A k :=
  ⟨.mk (wellFounded_lt.fix fun k ih => F (.mk fun j => if h : j < k then ih j h else 0) k),
    fun k => by rw [coeff_mk, WellFounded.fix_eq]; exact hF _ _ _ fun j hj => by simp [hj]⟩

private lemma exists_A359914 : ∃ B : ℤ⟦X⟧, SatisfiesA359914 B := by
  obtain ⟨B, hB⟩ := exists_fix (fun B k => if k = 0 then 1 else
      -∑ m ∈ Icc 1 k, (term359914 B m).coeff k) fun A B k h => by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk]; congr 1
      have hI := coeff_inv_lt h
      exact sum_congr rfl fun m hm => by
        have hm1 := (mem_Icc.1 hm).1; have hp := pent_ge m
        simp only [term359914, show (-1 : ℤ⟦X⟧) ^ m = C ((-1 : ℤ) ^ m) by simp, coeff_C_mul, map_add]
        congr 1; congr 1
        · exact coeff_X_pow_mul_lt (le_trans hm1 hp.1) fun j hj => by
            simp only [map_add, coeff_pow_lt h _ j hj, coeff_pow_lt hI _ j hj]
        · exact coeff_X_pow_mul_lt (le_trans hm1 hp.2) fun j hj => by
            simp only [map_add, coeff_pow_lt h _ j hj, coeff_pow_lt hI _ j hj]
  exact ⟨B, by simpa using hB 0, fun k hk => by rw [hB, if_neg (by omega), neg_add_cancel]⟩

private lemma exists_A361552 : ∃ A : ℤ⟦X⟧, SatisfiesA361552 A := by
  obtain ⟨I, hI⟩ := exists_fix (fun I k => if k = 0 then 1 else
      (∑ m ∈ Icc 1 k, (term361552 (inv I) m).coeff k) - if k = 1 then 2 else 0) fun I₁ I₂ k h => by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk]; congr 1
      have h1 := coeff_inv_lt h; have h2 := coeff_inv_lt h1
      exact sum_congr rfl fun m hm => by
        have hm1 := (mem_Icc.1 hm).1; have hp := pent_ge m
        simp only [term361552, map_add]
        congr 1
        · exact coeff_X_pow_mul_lt (le_trans hm1 hp.2) fun j hj => by
            simp only [map_sub, coeff_pow_lt h1 _ j hj, coeff_pow_lt h2 _ j hj]
        · exact coeff_X_pow_mul_lt (le_trans hm1 hp.1) fun j hj => by
            simp only [map_sub, coeff_pow_lt h2 _ j hj, coeff_pow_lt h1 _ j hj]
  have hI0 : I.coeff 0 = 1 := by simpa using hI 0
  refine ⟨inv I, coeff_inv_zero I, fun k hk => ?_⟩
  rw [show OMA.S_oeis_a361552.invOfUnit (inv I) = I from inv_inv hI0, hI k, if_neg (by omega)]; ring

private lemma coeff_inv_one {F : ℤ⟦X⟧} (h0 : F.coeff 0 = 1) {k : ℕ}
    (h : ∀ j < k, (φ F).coeff j = (1 : (ZMod 2)⟦X⟧).coeff j) :
    ∀ j < k, (φ (inv F)).coeff j = (1 : (ZMod 2)⟦X⟧).coeff j := fun j hj => by
  rw [← one_mul (φ (inv F)), ← coeff_mul_lt h (fun _ _ => rfl) j hj, ← map_mul, mul_inv h0, map_one]

private lemma coeff_X_pow_zero {F G : (ZMod 2)⟦X⟧} {k p : ℕ} (hp : 1 ≤ p)
    (hF : ∀ j < k, F.coeff j = (1 : (ZMod 2)⟦X⟧).coeff j)
    (hG : ∀ j < k, G.coeff j = (1 : (ZMod 2)⟦X⟧).coeff j) (e₁ e₂ : ℕ) :
    (X ^ p * (F ^ e₁ + G ^ e₂)).coeff k = 0 ∧ (X ^ p * (F ^ e₁ - G ^ e₂)).coeff k = 0 := by
  have h : ∀ j < k, (F ^ e₁).coeff j = (G ^ e₂).coeff j := fun j hj => by
    rw [coeff_pow_lt hF _ j hj, coeff_pow_lt hG _ j hj, one_pow, one_pow]
  exact ⟨by rw [coeff_X_pow_mul_lt hp (G := 0) fun j hj => by
              rw [map_add, h j hj, map_zero]; exact CharTwo.add_self_eq_zero _]; simp,
    by rw [coeff_X_pow_mul_lt hp (G := 0) fun j hj => by
            rw [map_sub, h j hj, sub_self, map_zero]]; simp⟩

private lemma map2_B {B : ℤ⟦X⟧} (hB : SatisfiesA359914 B) : φ B = 1 := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hB.1]
    · have hI := coeff_inv_one hB.1 ih
      have hsum : ∑ m ∈ Icc 1 k, (φ (term359914 B m)).coeff k = 0 := sum_eq_zero fun m hm => by
        have hm1 := (mem_Icc.1 hm).1; have hp := pent_ge m
        have hneg : (-1 : (ZMod 2)⟦X⟧) = 1 := by rw [← map_one C, ← map_neg]; exact congrArg C (by decide)
        simp only [term359914, map_mul, map_add, map_pow, map_neg, map_one, map_X, hneg, one_pow, one_mul,
          (coeff_X_pow_zero (le_trans hm1 hp.1) ih hI _ _).1,
          (coeff_X_pow_zero (le_trans hm1 hp.2) ih hI _ _).1, add_zero]
      have heq := congrArg (Int.castRingHom (ZMod 2)) (hB.2 k hk)
      simp only [map_add, map_sum, map_zero, ← coeff_map, hsum, add_zero] at heq
      rw [heq, coeff_one, if_neg (by omega)]

private lemma map2_A {A : ℤ⟦X⟧} (hA : SatisfiesA361552 A) : φ A = 1 := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hA.1]
    · have hI := coeff_inv_one hA.1 ih
      have hsum : ∑ m ∈ Icc 1 k, (φ (term361552 A m)).coeff k = 0 := sum_eq_zero fun m hm => by
        have hm1 := (mem_Icc.1 hm).1; have hp := pent_ge m
        simp only [term361552, map_add, map_mul, map_sub, map_pow, map_X,
          (coeff_X_pow_zero (le_trans hm1 hp.2) ih hI _ _).2,
          (coeff_X_pow_zero (le_trans hm1 hp.1) hI ih _ _).2, add_zero]
      have heq := congrArg (Int.castRingHom (ZMod 2)) (hA.2 k hk)
      simp only [map_add, map_neg, map_sum, ← coeff_map, hsum, add_zero] at heq
      have hIk : (φ (inv A)).coeff k = (1 : (ZMod 2)⟦X⟧).coeff k := by
        rw [coeff_one, if_neg (by omega)]
        rw [show Int.castRingHom (ZMod 2) (if k = 1 then 2 else 0) = 0 by split_ifs <;> decide,
          neg_eq_zero] at heq
        exact heq
      have hIle : ∀ j < k + 1, (φ (inv A)).coeff j = (1 : (ZMod 2)⟦X⟧).coeff j :=
        fun j hj => (lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim (hI j) (· ▸ hIk)
      rw [← mul_one (φ A), ← coeff_mul_lt (fun _ _ => rfl) hIle k (by omega),
        ← map_mul, mul_inv hA.1, map_one]

private lemma split_even {A : ℤ⟦X⟧} (h0 : A.coeff 0 = 1) (h2 : φ A = 1) :
    ∃ D : ℤ⟦X⟧, D.coeff 0 = 0 ∧ A = 1 + 2 * D ∧ ∀ k ≥ 1, A.coeff k = 2 * D.coeff k := by
  have hdvd : ∀ k ≥ 1, (2 : ℤ) ∣ A.coeff k := fun k hk =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp <| by
      simpa [coeff_one, show k ≠ 0 by omega] using congrArg (coeff k) h2
  refine ⟨PowerSeries.mk fun k => if k = 0 then 0 else A.coeff k / 2, by simp, ?_, fun k hk => by
    simp [show k ≠ 0 by omega, Int.mul_ediv_cancel' (hdvd k hk)]⟩
  ext k
  rw [map_add, coeff_one, coeff_two_mul, coeff_mk]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [h0]
  · simp [show k ≠ 0 by omega, Int.mul_ediv_cancel' (hdvd k hk)]

private lemma pent_nat (m : ℕ) : pentagonal (m : ℤ) = m * (3 * m - 1) / 2 := by
  rcases m with _ | m
  · decide
  · have h := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
    have hz : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) =
        (((m + 1) * (3 * (m + 1) - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * (m + 1))]; ring
    rw [hz] at h; omega

private lemma pent_neg (m : ℕ) : pentagonal (-(m : ℤ)) = m * (3 * m + 1) / 2 := by
  have h := two_mul_natCast_pentagonal_neg (m : ℤ)
  have hz : (m : ℤ) * (3 * (m : ℤ) + 1) = ((m * (3 * m + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hz] at h; omega

private lemma natAbs_le_pent (z : ℤ) : z.natAbs ≤ pentagonal z := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    rw [pent_nat]; exact (pent_ge _).1
  · conv_rhs => rw [show z = -(z.natAbs : ℤ) by omega]
    rw [pent_neg]; exact (pent_ge _).2

private noncomputable def pentZ (k : ℕ) : ℤ⟦X⟧ :=
  1 + ∑ m ∈ Icc 1 k, (X ^ (m * (3 * m - 1) / 2) + X ^ (m * (3 * m + 1) / 2))

private lemma pentZ_eq_sum (k : ℕ) : pentZ k = ∑ z ∈ Icc (-(k : ℤ)) k, X ^ pentagonal z := by
  induction k with
  | zero => simp [pentZ, show pentagonal 0 = 0 by decide]
  | succ k ih =>
    rw [pentZ, show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext; simp; omega,
      show Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Icc (-(k : ℤ)) k)) by ext; simp; omega,
      sum_insert (by simp), sum_insert (by simp; omega), sum_insert (by simp), ← ih, pentZ,
      pent_nat, pent_neg]
    ring

private lemma coeff_pentagonalSeries_eq {k j : ℕ} (hj : j ≤ k) :
    (pentagonalSeries (ZMod 2)).coeff j = (φ (pentZ k)).coeff j := by
  rw [pentZ_eq_sum, map_sum, map_sum]
  simp only [map_pow, map_X, coeff_X_pow]
  by_cases h : j ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := h
    have hmem : z ∈ Icc (-(k : ℤ)) k := mem_Icc.2 (by have := natAbs_le_pent z; omega)
    rw [coeff_pentagonalSeries_pentagonal,
      sum_eq_single z (fun _ _ hne => if_neg fun heq => hne (pentagonal_injective heq).symm)
        (fun hnot => (hnot hmem).elim), if_pos rfl]
    rcases Int.units_eq_one_or (Int.negOnePow z) with h1 | h1 <;> rw [h1] <;> decide
  · rw [coeff_pentagonalSeries_eq_zero _ h]
    exact (sum_eq_zero fun z _ => if_neg fun heq => h ⟨z, heq.symm⟩).symm

open scoped PowerSeries.WithPiTopology in
private lemma pentagonal_mul_P : pentagonalSeries (ZMod 2) * P = 1 := by
  have h := (WithPiTopology.hasProd_one_sub_X_pow _).mul
    (Nat.Partition.hasProd_powerSeriesMk_card_restricted (R := ZMod 2) fun _ => True)
  simp only [if_true, pow_mul, funext fun b =>
    WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
      (f := (X : (ZMod 2)⟦X⟧) ^ (b + 1)) (by simp)] at h
  simpa [P, A000041, Nat.Partition.restricted] using h.unique hasProd_one

private lemma four_ps4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
  rw [show (4 : (ZMod 4)⟦X⟧) = C (4 : ZMod 4) from rfl, show (4 : ZMod 4) = 0 by decide, map_zero]

private lemma one_add_two_mul_pow (F : (ZMod 4)⟦X⟧) (r : ℕ) : (1 + 2 * F) ^ r = 1 + 2 * r * F := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ih]; push_cast; linear_combination r * F ^ 2 * four_ps4

private lemma ψ_both {A D : ℤ⟦X⟧} (hA0 : A.coeff 0 = 1) (hAD : A = 1 + 2 * D) :
    ψ A = 1 + 2 * ψ D ∧ ψ (inv A) = 1 + 2 * ψ D := by
  have hA : ψ A = 1 + 2 * ψ D := by rw [hAD, map_add, map_one, map_mul, map_ofNat]
  have h1 : ψ A * ψ (inv A) = 1 := by rw [← map_mul, mul_inv hA0, map_one]
  have h2 : (1 + 2 * ψ D) * ψ A = 1 := by rw [hA]; linear_combination (ψ D + ψ D ^ 2) * four_ps4
  exact ⟨hA, by calc ψ (inv A) = (1 + 2 * ψ D) * (ψ A * ψ (inv A)) := by rw [← mul_assoc, h2, one_mul]
    _ = 1 + 2 * ψ D := by rw [h1, mul_one]⟩

private lemma eq_of_two_mul_pent {G T : ℤ⟦X⟧} (h0 : (G - T).coeff 0 = 0)
    (h : ∀ k ≥ 1, (2 * ψ (pentZ k * G - T)).coeff k = 0) : φ G = φ T * P := by
  have h1 : pentagonalSeries (ZMod 2) * φ G = φ T := by
    ext k
    have h2 : (((pentZ k * G - T).coeff k : ℤ) : ZMod 2) = 0 := by
      rcases k.eq_zero_or_pos with rfl | hk
      · rw [show pentZ 0 = 1 by simp [pentZ], one_mul, h0, Int.cast_zero]
      · have hk' := h k hk
        rw [coeff_two_mul, coeff_map] at hk'
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (pentZ k * G - T).coeff k) 4).mp
          (by push_cast; exact hk')
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨q, by omega⟩
    rw [map_sub, Int.cast_sub, sub_eq_zero] at h2
    rw [coeff_mul_lt (n := k + 1) (fun j hj => coeff_pentagonalSeries_eq (k := k) (by omega))
      (fun _ _ => rfl) k (by omega), ← map_mul, coeff_map, coeff_map]
    exact h2
  calc φ G = φ G * (pentagonalSeries (ZMod 2) * P) := by rw [pentagonal_mul_P, mul_one]
    _ = (pentagonalSeries (ZMod 2) * φ G) * P := by ring
    _ = φ T * P := by rw [h1]

private lemma half_B {B E : ℤ⟦X⟧} (hB : SatisfiesA359914 B)
    (hE0 : E.coeff 0 = 0) (hBE : B = 1 + 2 * E) : φ (1 + E) = P := by
  obtain ⟨hψB, hψI⟩ := ψ_both hB.1 hBE
  simpa using eq_of_two_mul_pent (G := 1 + E) (T := 1) (by simp [hE0]) fun k hk => by
    have hneg2 : ∀ m : ℕ, (-1 : (ZMod 4)⟦X⟧) ^ m * 2 = 2 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_assoc, ih]; linear_combination -four_ps4
    have hterm : ∀ m ∈ Icc 1 k, ψ (term359914 B m) =
        2 * (X ^ (m * (3 * m - 1) / 2) + X ^ (m * (3 * m + 1) / 2)) * (1 + ψ E) := fun m hm => by
      have hm1 := (mem_Icc.1 hm).1
      simp only [term359914, map_mul, map_add, map_pow, map_neg, map_one, map_X, hψB, hψI,
        one_add_two_mul_pow]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * m)]
      linear_combination
        (X ^ (m * (3 * m - 1) / 2) + X ^ (m * (3 * m + 1) / 2)) * (1 + ψ E) * hneg2 m +
        (-1 : (ZMod 4)⟦X⟧) ^ m *
          (X ^ (m * (3 * m - 1) / 2) * (3 * (m : (ZMod 4)⟦X⟧) - 1) +
           X ^ (m * (3 * m + 1) / 2) * (3 * (m : (ZMod 4)⟦X⟧))) * ψ E * four_ps4
    have heq : (ψ (B + ∑ m ∈ Icc 1 k, term359914 B m)).coeff k = 0 := by
      rw [coeff_map]; simpa using congrArg (Int.cast (R := ZMod 4)) (hB.2 k hk)
    have hsum : ψ (B + ∑ m ∈ Icc 1 k, term359914 B m) = 1 + 2 * ψ (pentZ k * (1 + E) - 1) := by
      rw [map_add, map_sum, sum_congr rfl hterm, hψB]
      simp only [pentZ, map_sub, map_mul, map_add, map_one, map_sum, map_pow, map_X,
        ← sum_mul, ← mul_sum]
      ring
    rw [hsum, map_add, coeff_one, if_neg (by omega), zero_add] at heq
    exact heq

private lemma half_A {A D : ℤ⟦X⟧} (hA : SatisfiesA361552 A)
    (hD0 : D.coeff 0 = 0) (hAD : A = 1 + 2 * D) : φ D = X * P := by
  obtain ⟨hψA, hψI⟩ := ψ_both hA.1 hAD
  simpa [map_X] using eq_of_two_mul_pent (G := D) (T := X)
    (by rw [map_sub, hD0, coeff_zero_X, sub_zero]) fun k hk => by
    have hterm : ∀ m ∈ Icc 1 k, ψ (term361552 A m) =
        2 * (X ^ (m * (3 * m - 1) / 2) + X ^ (m * (3 * m + 1) / 2)) * ψ D := fun m hm => by
      have hm1 := (mem_Icc.1 hm).1
      simp only [term361552, map_add, map_mul, map_sub, map_pow, map_X, hψA, hψI,
        one_add_two_mul_pow]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * m)]
      linear_combination -X ^ (m * (3 * m + 1) / 2) * ψ D * four_ps4
    have heq : (ψ (-inv A + ∑ m ∈ Icc 1 k, term361552 A m)).coeff k = (2 * ψ X).coeff k := by
      rw [coeff_map, coeff_two_mul, map_X, coeff_X]
      simpa [apply_ite] using congrArg (Int.cast (R := ZMod 4)) (hA.2 k hk)
    have hsum : ψ (-inv A + ∑ m ∈ Icc 1 k, term361552 A m) = -1 + 2 * ψ (pentZ k * D) := by
      rw [map_add, map_neg, map_sum, sum_congr rfl hterm, hψI]
      simp only [pentZ, map_mul, map_add, map_one, map_sum, map_pow, map_X, ← sum_mul, ← mul_sum]
      linear_combination -ψ D * four_ps4
    rw [hsum, map_add, map_neg, coeff_one, if_neg (by omega), neg_zero, zero_add] at heq
    rw [map_sub, mul_sub, map_sub, sub_eq_zero]
    exact heq

end A361552Proof

open A361552Proof PowerSeries OMA.S_oeis_a361552 in
theorem OMA.solution : type_of% @OMA.S_oeis_a361552.main := by
  refine ⟨exists_A361552, exists_A359914, fun A B hA hB => ?_⟩
  obtain ⟨D, hD0, hAD, hDk⟩ := split_even hA.1 (map2_A hA)
  obtain ⟨E, hE0, hBE, hEk⟩ := split_even hB.1 (map2_B hB)
  have hD := half_A hA hD0 hAD
  have hE := half_B hB hE0 hBE
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rcases n with _ | n
    · omega
    · have hA2 := hDk (n + 1) hn
      have hc := congrArg (coeff (n + 1)) hD
      rw [coeff_map, coeff_succ_X_mul, coeff_mk] at hc
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (D.coeff (n + 1) - A000041 n) 2).mp
        (by push_cast; exact sub_eq_zero.2 hc)
      simp only [Nat.add_sub_cancel]
      exact ⟨⟨D.coeff (n + 1), hA2⟩, by omega⟩
  · rcases n with _ | n
    · omega
    · have hc := congrArg (coeff (n + 1)) (hD.trans (congrArg (X * ·) hE.symm))
      simp only [coeff_map, coeff_succ_X_mul, map_add, map_one, coeff_one, if_neg (by omega : n ≠ 0),
        zero_add] at hc
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (E.coeff n - D.coeff (n + 1)) 2).mp
        (by push_cast; exact sub_eq_zero.2 hc.symm)
      have hA2 := hDk (n + 1) (by omega)
      have hB2 := hEk n (by omega)
      simp only [Nat.add_sub_cancel]
      exact Int.modEq_iff_dvd.2 ⟨q, by omega⟩
