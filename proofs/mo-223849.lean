import OMAStatements.S_mo_223849
import Mathlib

namespace OMA.Proof_mo_223849

open OMA.S_mo_223849

private def A0 : Set ℕ :=
  {m : ℕ | m = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ m = k ^ 2 + 1}

open Classical in
private lemma cut_card_ge (X : ℕ) (hX : 100 ≤ X) :
    Real.sqrt (X : ℝ) / 10 < ((cut A0 X).card : ℝ) := by
  let s : ℕ := Nat.sqrt (X - 1)
  have hsub : (Finset.Icc 1 s).image (fun k : ℕ => k ^ 2 + 1) ⊆ cut A0 X := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    unfold cut
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, Or.inr ⟨k, hk.1, rfl⟩⟩
    have hsq : k ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hk.2 2
    have hsle : s ^ 2 ≤ X - 1 := Nat.sqrt_le' (X - 1)
    omega
  have hinj : Set.InjOn (fun k : ℕ => k ^ 2 + 1) (Finset.Icc 1 s : Set ℕ) := by
    intro a _ b _ hab
    dsimp only at hab
    have hsq : a ^ 2 = b ^ 2 := by omega
    nlinarith
  have hcard_le : s ≤ (cut A0 X).card := by
    have h1 : ((Finset.Icc 1 s).image (fun k : ℕ => k ^ 2 + 1)).card ≤ (cut A0 X).card :=
      Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h1
    omega
  have hlt : X - 1 < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (X - 1)
    nlinarith
  have hXle : (X : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
    have : X ≤ (s + 1) ^ 2 := by omega
    exact_mod_cast this
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ (s : ℝ) + 1 := by
    have h1 := Real.sqrt_le_sqrt hXle
    rw [Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hsqrt_ge : (10 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h1 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2 := Real.sqrt_le_sqrt h1
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
    exact h2
  have hcard_real : (s : ℝ) ≤ ((cut A0 X).card : ℝ) := by exact_mod_cast hcard_le
  linarith

open Classical in
private lemma disc_prime_lt (X : ℕ) (hX : 100 ≤ X) :
    ∀ p : ℕ, p.Prime → p ∣ disc A0 X → (p : ℝ) < 10 * Real.sqrt (X : ℝ) := by
  intro p hp hdvd
  unfold disc at hdvd
  rw [hp.prime.dvd_finsetProd_iff] at hdvd
  rcases hdvd with ⟨q, hq, hpq⟩
  rw [Finset.mem_offDiag] at hq
  rcases hq with ⟨hq1, hq2, hqne⟩
  unfold cut at hq1 hq2
  rw [Finset.mem_filter, Finset.mem_Icc] at hq1 hq2
  have h1 : ∃ m : ℕ, 1 ≤ m ∧ q.1 = m ^ 2 + 1 := by
    rcases hq1.2 with h0 | hm
    · omega
    · exact hm
  have h2 : ∃ n : ℕ, 1 ≤ n ∧ q.2 = n ^ 2 + 1 := by
    rcases hq2.2 with h0 | hn
    · omega
    · exact hn
  rcases h1 with ⟨m, hm1, hm_eq⟩
  rcases h2 with ⟨n, hn1, hn_eq⟩
  have hmn : m ≠ n := by
    intro heq
    apply hqne
    rw [hm_eq, hn_eq, heq]
  have hdiff : ((q.1 : ℤ) - (q.2 : ℤ)) = ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ)) := by
    rw [hm_eq, hn_eq]
    push_cast
    ring
  rw [hdiff, Int.natAbs_mul] at hpq
  have hsum_nat : Int.natAbs ((m : ℤ) + (n : ℤ)) = m + n := by
    rw [show (m : ℤ) + (n : ℤ) = ((m + n : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  rw [hsum_nat] at hpq
  have hp_le : p ≤ m + n := by
    rcases hp.dvd_mul.mp hpq with hda | hdb
    · have hpos : 0 < Int.natAbs ((m : ℤ) - (n : ℤ)) := Int.natAbs_pos.mpr (by omega)
      have hle1 : p ≤ Int.natAbs ((m : ℤ) - (n : ℤ)) := Nat.le_of_dvd hpos hda
      have hle2 : Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ m + n := by omega
      omega
    · exact Nat.le_of_dvd (by omega) hdb
  have hm_sq : (m : ℝ) ^ 2 ≤ (X : ℝ) := by
    have : m ^ 2 ≤ X := by omega
    exact_mod_cast this
  have hn_sq : (n : ℝ) ^ 2 ≤ (X : ℝ) := by
    have : n ^ 2 ≤ X := by omega
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have := Real.sqrt_le_sqrt hm_sq
    rwa [Real.sqrt_sq (Nat.cast_nonneg m)] at this
  have hn_le : (n : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have := Real.sqrt_le_sqrt hn_sq
    rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at this
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hp_real : (p : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast hp_le
  linarith

private lemma sqrt_diff_bounds {x D ε : ℝ} (hx : 1 ≤ x) (hD : 0 < D) (hε : 0 < ε)
    (hbig : D / ε < x) :
    1 - ε < Real.sqrt ((x + 1) ^ 2 + D) - Real.sqrt (x ^ 2 + D) ∧
    Real.sqrt ((x + 1) ^ 2 + D) - Real.sqrt (x ^ 2 + D) < 1 := by
  let u : ℝ := Real.sqrt (x ^ 2 + D)
  let v : ℝ := Real.sqrt ((x + 1) ^ 2 + D)
  have hx0 : 0 < x := by linarith
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = x ^ 2 + D := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = (x + 1) ^ 2 + D := Real.sq_sqrt (by positivity)
  have hu_gt : x < u := by
    have hsq : x ^ 2 < x ^ 2 + D := by linarith
    have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq hx0.le] at hlt
  have hlt1 : v - u < 1 := by
    have : v ^ 2 < (u + 1) ^ 2 := by nlinarith
    nlinarith
  have hu_lt : u < x + D / (2 * x) := by
    have hsq : (x + D / (2 * x)) ^ 2 = x ^ 2 + D + (D / (2 * x)) ^ 2 := by
      field_simp; ring
    have hpos_sq : 0 < (D / (2 * x)) ^ 2 := by positivity
    have hr0 : 0 ≤ x + D / (2 * x) := by positivity
    nlinarith
  have hv_lt : v < x + 1 + D / (2 * (x + 1)) := by
    have hsq : (x + 1 + D / (2 * (x + 1))) ^ 2 = (x + 1) ^ 2 + D + (D / (2 * (x + 1))) ^ 2 := by
      field_simp; ring
    have hpos_sq : 0 < (D / (2 * (x + 1))) ^ 2 := by positivity
    have hr0 : 0 ≤ x + 1 + D / (2 * (x + 1)) := by positivity
    nlinarith
  have hfrac_le : D / (2 * (x + 1)) ≤ D / (2 * x) :=
    div_le_div_of_nonneg_left hD.le (by positivity) (by linarith)
  have hsum_lt : v + u < (2 * x + 1) + D / x := by
    have : D / (2 * x) + D / (2 * x) = D / x := by ring
    linarith
  have hprod : (v - u) * (v + u) = 2 * x + 1 := by nlinarith
  have hD_lt : D / x < ε := (div_lt_iff₀ hx0).mpr (by linarith [(div_lt_iff₀ hε).mp hbig])
  have hvu_pos : 0 < v + u := by linarith
  have hgt : 1 - ε < v - u := by
    by_cases hs : 1 - ε ≤ 0
    · have : 0 < v - u := by nlinarith
      linarith
    · push Not at hs
      have hmul : (1 - ε) * (v + u) < (1 - ε) * (2 * x + 1 + D / x) :=
        mul_lt_mul_of_pos_left hsum_lt hs
      have hstep : (1 - ε) * (2 * x + 1 + D / x) ≤ 2 * x + 1 := by
        nlinarith
      nlinarith
  exact ⟨hgt, hlt1⟩

private lemma no_quadratic_contains_A0 :
    ¬ ∃ a b c : ℝ, 0 < a ∧ ∀ m ∈ A0, ∃ n : ℕ, (m : ℝ) = a * (n : ℝ) ^ 2 + b * n + c := by
  rintro ⟨a, b, c, ha, hcov⟩
  let C : ℝ := c - b ^ 2 / (4 * a)
  have hcomp : ∀ x : ℝ, a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 + C := by
    intro x
    dsimp only [C]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  have hC_le : C ≤ 0 := by
    rcases hcov 0 (Or.inl rfl) with ⟨n0, hn0⟩
    rw [Nat.cast_zero, hcomp] at hn0
    have hsq : 0 ≤ a * ((n0 : ℝ) + b / (2 * a)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith
  let D : ℝ := 1 - C
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hex : ∀ k : ℕ, ∃ n : ℕ, ((k + 1 : ℕ) ^ 2 + 1 : ℕ) = a * (n : ℝ) ^ 2 + b * n + c := by
    intro k
    exact hcov ((k + 1) ^ 2 + 1) (Or.inr ⟨k + 1, by omega, rfl⟩)
  choose f hf using hex
  let sA : ℝ := Real.sqrt a
  have hsA_pos : 0 < sA := Real.sqrt_pos.mpr ha
  let m : ℤ := Int.ceil (1 / sA) - 1
  have hm_lt : (m : ℝ) < 1 / sA := by
    dsimp only [m]
    push_cast
    linarith [Int.ceil_lt_add_one (1 / sA)]
  have h1_le_m1 : 1 / sA ≤ (m : ℝ) + 1 := by
    dsimp only [m]
    push_cast
    linarith [Int.le_ceil (1 / sA)]
  let δ : ℝ := 1 / sA - (m : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨K1, hK1⟩ := exists_nat_gt (|b| / (2 * sA))
  obtain ⟨K2, hK2⟩ := exists_nat_gt (D / (sA * δ))
  let k : ℕ := max K1 K2
  have hk_ge1 : |b| / (2 * sA) < (k : ℝ) + 1 := by
    have : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left K1 K2
    linarith
  have hk_ge2 : D / (sA * δ) < (k : ℝ) + 1 := by
    have : (K2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right K1 K2
    linarith
  have hfk_eq : ∀ j : ℕ, k ≤ j →
      (f j : ℝ) + b / (2 * a) = Real.sqrt (((j : ℝ) + 1) ^ 2 + D) / sA := by
    intro j hj
    have hfj := hf j
    push_cast at hfj
    rw [hcomp] at hfj
    have hsq_eq : a * ((f j : ℝ) + b / (2 * a)) ^ 2 = ((j : ℝ) + 1) ^ 2 + D := by
      dsimp only [D]
      linarith
    have hj1 : |b| / (2 * sA) < (j : ℝ) + 1 := by
      have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hpos_val : 0 < (f j : ℝ) + b / (2 * a) := by
      by_contra hle
      push Not at hle
      have hfj0 : (0 : ℝ) ≤ (f j : ℝ) := Nat.cast_nonneg (f j)
      have habs_le : |(f j : ℝ) + b / (2 * a)| ≤ |b / (2 * a)| := by
        rw [abs_of_nonpos hle, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * a)]
        have hneg' : -|b| ≤ b := neg_abs_le b
        have h1 : -((f j : ℝ) + b / (2 * a)) ≤ -(b / (2 * a)) := by linarith
        have h2 : -(b / (2 * a)) = (-b) / (2 * a) := by rw [neg_div]
        have h3 : (-b) / (2 * a) ≤ |b| / (2 * a) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        linarith
      have hsq_le : ((f j : ℝ) + b / (2 * a)) ^ 2 ≤ (b / (2 * a)) ^ 2 := sq_le_sq.mpr habs_le
      have hmul : a * ((f j : ℝ) + b / (2 * a)) ^ 2 ≤ a * (b / (2 * a)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le ha.le
      have hrhs_eq : a * (b / (2 * a)) ^ 2 = (|b| / (2 * sA)) ^ 2 := by
        have hsA2 : sA ^ 2 = a := Real.sq_sqrt ha.le
        have hba : |b| ^ 2 = b ^ 2 := sq_abs b
        have ha0 : a ≠ 0 := ha.ne'
        have hsA0 : sA ≠ 0 := hsA_pos.ne'
        rw [div_pow, div_pow, hba, mul_pow, mul_pow, hsA2]
        field_simp
      have hlt_sq : (|b| / (2 * sA)) ^ 2 < ((j : ℝ) + 1) ^ 2 := by
        nlinarith [div_nonneg (abs_nonneg b) (by positivity : (0 : ℝ) ≤ 2 * sA)]
      linarith
    have hrhs_sq : (Real.sqrt (((j : ℝ) + 1) ^ 2 + D) / sA) ^ 2 = ((f j : ℝ) + b / (2 * a)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha.le, div_eq_iff ha.ne']
      linarith
    have hnonneg_rhs : 0 ≤ Real.sqrt (((j : ℝ) + 1) ^ 2 + D) / sA := by positivity
    nlinarith
  have hdiff_eq : ((f (k + 1) : ℤ) - (f k : ℤ) : ℝ) =
      (Real.sqrt ((((k : ℝ) + 1) + 1) ^ 2 + D) - Real.sqrt (((k : ℝ) + 1) ^ 2 + D)) / sA := by
    have h1 := hfk_eq (k + 1) (Nat.le_succ k)
    have h0 := hfk_eq k (le_refl k)
    push_cast at h1 ⊢
    rw [sub_div]
    linarith
  have hbounds := sqrt_diff_bounds (x := (k : ℝ) + 1) (D := D) (ε := sA * δ)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hD_pos (mul_pos hsA_pos hδ_pos) hk_ge2
  have hint_gt : (m : ℝ) < ((f (k + 1) : ℤ) - (f k : ℤ) : ℝ) := by
    rw [hdiff_eq]
    have hdiv := div_lt_div_of_pos_right hbounds.1 hsA_pos
    have hlhs : (1 - sA * δ) / sA = (m : ℝ) := by
      dsimp only [δ]
      have hsA0 : sA ≠ 0 := hsA_pos.ne'
      field_simp
      ring
    linarith
  have hint_lt : ((f (k + 1) : ℤ) - (f k : ℤ) : ℝ) < (m : ℝ) + 1 := by
    rw [hdiff_eq]
    have hdiv := div_lt_div_of_pos_right hbounds.2 hsA_pos
    linarith
  have hgt_z : m < (f (k + 1) : ℤ) - (f k : ℤ) := by exact_mod_cast hint_gt
  have hlt_z : (f (k + 1) : ℤ) - (f k : ℤ) < m + 1 := by exact_mod_cast hint_lt
  omega

private theorem disproof_proof : ¬ (type_of% @OMA.S_mo_223849.main) := by
  intro h
  exact no_quadratic_contains_A0 (h A0 ⟨100, fun X hX => ⟨cut_card_ge X hX, disc_prime_lt X hX⟩⟩)

end OMA.Proof_mo_223849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223849.main) :=
  OMA.Proof_mo_223849.disproof_proof
