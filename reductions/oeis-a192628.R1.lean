import OMAStatements.S_oeis_a192628

-- Reduction of the exact A192628 density conjecture.
-- The odd-square dissection follows Cooper and Riasanovsky, JIS 16 (2013), 13.1.8.
-- The dense component is related to the second Goellnitz-Gordon partition count.
-- Sources: https://oeis.org/A192628 and https://oeis.org/A036015 .

open PowerSeries Finset Filter
open OMA.S_oeis_a192628 (S count)
open scoped Topology

namespace OMA.R_oeis_a192628_R1

/-- Landau's sparsity theorem for integers represented by the binary form a² + 2b². -/
def H1 : Prop := by
  classical
  exact Tendsto (fun N : ℕ =>
    (((range N).filter (fun n => ∃ a b : ℕ, n = a^2 + 2*b^2)).card : ℝ) / N)
    atTop (nhds 0)

/-- The compressed triangular-series identity for the second Goellnitz-Gordon product. -/
def H2 : Prop := by
  classical
  let tri : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if ∃ k : ℕ, 2*n = k*(k+1) then 1 else 0
  let squares : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0
  let gg : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    ((Nat.Partition.restricted n (fun d => d%8=3 ∨ d%8=4 ∨ d%8=5)).card : ZMod 2)
  exact tri^7 = (1 + squares + squares^2) * gg^2

/-- The second Goellnitz-Gordon partition count is odd at half the indices. -/
def H3 : Prop := by
  classical
  let pred := fun n : ℕ => Odd ((Nat.Partition.restricted n (fun d => d%8=3 ∨ d%8=4 ∨ d%8=5)).card)
  exact Tendsto (fun N : ℕ =>
    ((@Finset.filter ℕ pred (Classical.decPred pred) (range N)).card : ℝ) / N)
    atTop (nhds (1/2))

section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a192628.main := by
  intro h1 h2 h3
  classical




  have bit_one_of_odd {d : ℕ} (hd : Odd d) : (d : (ZMod 2)) = 1 := by
    obtain ⟨a, ha⟩ := hd
    rw [ha, Nat.cast_add, Nat.cast_mul]
    simp [CharTwo.two_eq_zero]

  have bit_zero_of_even {d : ℕ} (hd : Even d) : (d : (ZMod 2)) = 0 := by
    obtain ⟨a, ha⟩ := hd
    rw [ha, Nat.cast_add, ← two_mul]
    simp [CharTwo.two_eq_zero]

  have bit_add_self (z : (ZMod 2)) : z + z = 0 := CharTwo.add_self_eq_zero z

  have bit_sq (z : (ZMod 2)) : z * z = z := by
    simpa [pow_two] using ZMod.pow_card z

  have sigma_double (n : ℕ) (hn : n ≠ 0) :
      (ArithmeticFunction.sigma 1 (2*n) : (ZMod 2)) = (ArithmeticFunction.sigma 1 n : (ZMod 2)) := by
    simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    symm
    apply Finset.sum_subset
    · intro d hd
      obtain ⟨hd, _⟩ := Nat.mem_divisors.mp hd
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
    · intro d hd hnot
      by_contra hc
      have hOdd : Odd d := Nat.not_even_iff_odd.mp (fun h => hc (bit_zero_of_even h))
      have hc' : d.Coprime 2 := by simpa [Nat.coprime_comm, Nat.coprime_two_left] using hOdd
      have hd' : d ∣ n := hc'.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hd)
      exact hnot (Nat.mem_divisors.mpr ⟨hd', hn⟩)

  have paired_product {n d : ℕ} (hd : d ∈ n.divisors) : d * (n / d) = n :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)

  have paired_in {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), (Nat.mem_divisors.mp hd).2⟩

  have paired_twice {n d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
    have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have h := paired_product hd
    have hp : 0 < n / d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h; omega)
    exact (congrArg (· / (n / d)) h).symm.trans (Nat.mul_div_cancel d hp)

  have sigma_odd_square {n : ℕ} (hn : Odd n) :
      (ArithmeticFunction.sigma 1 n : (ZMod 2)) = if IsSquare n then 1 else 0 := by
    classical
    simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    have hOne {d : ℕ} (hd : d ∈ n.divisors) : (d : (ZMod 2)) = 1 :=
      bit_one_of_odd (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    let cut : ℕ → (ZMod 2) := fun d => if d * d = n then 0 else 1
    have hcut : ∑ d ∈ n.divisors, cut d = 0 := by
      refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ (fun _ hd => paired_in hd)
        (fun _ hd => paired_twice hd)
      · intro d hd
        have hdd := paired_product hd
        have he : d * d = n ↔ (n / d) * (n / d) = n := by
          have hposd : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hdd; exact (Nat.ne_of_gt hn.pos) hdd.symm)
          have hpose : 0 < n / d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hdd; exact (Nat.ne_of_gt hn.pos) hdd.symm)
          constructor <;> intro h <;> nlinarith
        simp only [cut, he]
        split <;> simp [bit_add_self]
      · intro d hd hz hf
        apply hz
        have h := paired_product hd
        rw [hf] at h
        simp [cut, h]
    let hit : ℕ → (ZMod 2) := fun d => if d * d = n then 1 else 0
    have hrewrite : ∑ d ∈ n.divisors, (d : (ZMod 2)) = (∑ d ∈ n.divisors, cut d) + (∑ d ∈ n.divisors, hit d) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hOne hd]
      simp only [cut, hit]
      split <;> simp
    rw [hrewrite, hcut, zero_add]
    by_cases h : IsSquare n
    · rw [if_pos h]
      obtain ⟨r, hr⟩ := h
      have hm : r ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨r, hr⟩, Nat.ne_of_gt hn.pos⟩
      rw [Finset.sum_eq_single_of_mem r hm]
      · simp [hit, ← hr]
      · intro d _ hd
        have hd2 : d * d ≠ n := by intro he; apply hd; nlinarith
        simp [hit, hd2]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [hit, show d * d ≠ n from fun he => h ⟨d, he.symm⟩]

  have coeff_square (A : (PowerSeries (ZMod 2))) (n : ℕ) :
      coeff n (A ^ 2) = if 2 ∣ n then coeff (n / 2) A else 0 := by
    rw [pow_two, coeff_mul]
    rw [show (∑ p ∈ HasAntidiagonal.antidiagonal n, coeff p.1 A * coeff p.2 A) =
        ∑ j ∈ range (n + 1), coeff j A * coeff (n-j) A from
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A) n]
    let a := fun j => coeff j A
    let u : ℕ → (ZMod 2) := fun j => if j = n - j then 0 else a j * a (n - j)
    let v : ℕ → (ZMod 2) := fun j => if j = n - j then a j * a (n - j) else 0
    have hu : ∑ j ∈ range (n + 1), u j = 0 := by
      refine Finset.sum_involution (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh : n - (n - j) = j := by omega
        by_cases h : j = n-j
        · simp only [u, hh, if_pos h, if_pos h.symm, zero_add]
        · simp only [u, hh, if_neg h, if_neg (Ne.symm h)]
          rw [mul_comm (a (n-j)) (a j), bit_add_self]
      · intro j _ hnz heq
        exact hnz (if_pos heq.symm)
      · intro j _
        simp only [mem_range]
        omega
      · intro j hj
        have := Finset.mem_range.mp hj
        omega
    calc
      (∑ j ∈ range (n + 1), a j * a (n - j)) = ∑ j ∈ range (n + 1), (u j + v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [u, v]
        split <;> simp
      _ = ∑ j ∈ range (n + 1), v j := by rw [Finset.sum_add_distrib, hu, zero_add]
      _ = _ := by
        by_cases h : 2 ∣ n
        · have hhalf : n / 2 = n - n / 2 := by omega
          rw [if_pos h, Finset.sum_eq_single_of_mem (n/2) (by simp only [mem_range]; omega)]
          · simp only [v, if_pos hhalf, ← hhalf, bit_sq, a]
          · intro j _ hj
            have hne : j ≠ n - j := by omega
            simp [v, hne]
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have hne : j ≠ n - j := by omega
          simp [v, hne]

  have square_expand (A : (PowerSeries (ZMod 2))) : A ^ 2 = expand 2 (by decide) A := by
    ext n
    rw [coeff_square, coeff_expand]

  let D : (PowerSeries (ZMod 2)) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

  have sigma_square_add : OMA.S_oeis_a192628.Sigma ^ 2 + OMA.S_oeis_a192628.Sigma = D := by
    ext n
    rw [map_add, coeff_square]
    simp only [D, OMA.S_oeis_a192628.Sigma, coeff_mk]
    by_cases hn : n = 0
    · subst n
      simp [bit_add_self]
    · by_cases h : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h
        have hm : m ≠ 0 := by omega
        have hh : ¬ Odd (2*m) := by rw [Nat.odd_iff]; omega
        rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide), if_neg hm,
          if_neg hn, if_neg (fun hp => hh hp.1), sigma_double _ hm, bit_add_self]
      · have hOdd : Odd n := Nat.not_even_iff_odd.mp (fun he => h he.two_dvd)
        rw [if_neg h, if_neg hn, zero_add, sigma_odd_square hOdd]
        simp [hOdd]

  have sigma_mul_inv : OMA.S_oeis_a192628.Sigma * (OMA.S_oeis_a192628.Sigma⁻¹) = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [← coeff_zero_eq_constantCoeff]
    simp [OMA.S_oeis_a192628.Sigma]

  have ps_add_self (A : (PowerSeries (ZMod 2))) : A + A = 0 := by
    ext n
    rw [map_add, map_zero, bit_add_self]

  have inverse_functional : (OMA.S_oeis_a192628.Sigma⁻¹) = 1 + D * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 := by
    rw [← sigma_square_add, add_mul]
    have h1 : OMA.S_oeis_a192628.Sigma ^ 2 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 = 1 := by rw [← mul_pow, sigma_mul_inv, one_pow]
    have h2 : OMA.S_oeis_a192628.Sigma * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 = (OMA.S_oeis_a192628.Sigma⁻¹) := by rw [pow_two, ← mul_assoc, sigma_mul_inv, one_mul]
    rw [h1, h2, ← add_assoc, ps_add_self, zero_add]

  have inverse_dissection : (OMA.S_oeis_a192628.Sigma⁻¹) = 1 + D + D ^ 3 + D ^ 7 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 8 := by
    have hh : ∀ B C : (PowerSeries (ZMod 2)), (B + C) ^ 2 = B ^ 2 + C ^ 2 := by
      intro B C
      calc
        _ = B ^ 2 + C ^ 2 + (B*C + B*C) := by ring
        _ = _ := by rw [ps_add_self, add_zero]
    have h2 : (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 = 1 + D ^ 2 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 4 := by
      conv_lhs => rw [inverse_functional]
      rw [hh, one_pow, mul_pow, ← pow_mul]
    have h4 : (OMA.S_oeis_a192628.Sigma⁻¹) ^ 4 = 1 + D ^ 4 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 8 := by
      calc
        _ = ((OMA.S_oeis_a192628.Sigma⁻¹) ^ 2) ^ 2 := by rw [← pow_mul]
        _ = (1 + D ^ 2 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 4) ^ 2 := by rw [h2]
        _ = _ := by rw [hh, one_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc
      (OMA.S_oeis_a192628.Sigma⁻¹) = 1 + D * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 2 := inverse_functional
      _ = 1 + D * (1 + D ^ 2 * (1 + D ^ 4 * (OMA.S_oeis_a192628.Sigma⁻¹) ^ 8)) := by rw [h2, h4]
      _ = _ := by ring







  have mul_coeff_witness {A B : (PowerSeries (ZMod 2))} {n : ℕ} (hn : coeff n (A*B) ≠ 0) :
      ∃ i j : ℕ, i+j=n ∧ coeff i A ≠ 0 ∧ coeff j B ≠ 0 := by
    classical
    by_contra! h
    apply hn
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases eq_or_ne (coeff p.1 A) 0 with he | he
    · simp [he]
    · simp [h p.1 p.2 (HasAntidiagonal.mem_antidiagonal.mp hp) he]

  have pow_four_expand (A : (PowerSeries (ZMod 2))) : A^4 = expand 4 (by decide) A := by
    calc
      _ = (A^2)^2 := by rw [← pow_mul]
      _ = expand 2 (by decide) (expand 2 (by decide) A) := by
        rw [square_expand (A^2), square_expand A]
      _ = _ := (expand_mul 2 (by decide) 2 (by decide) A).symm

  have pow_eight_expand (A : (PowerSeries (ZMod 2))) : A^8 = expand 8 (by decide) A := by
    calc
      _ = (A^4)^2 := by rw [← pow_mul]
      _ = expand 2 (by decide) (expand 4 (by decide) A) := by
        rw [square_expand (A^4), pow_four_expand A]
      _ = _ := (expand_mul 2 (by decide) 4 (by decide) A).symm

  have coeff_four (A : (PowerSeries (ZMod 2))) (n : ℕ) : coeff n (A^4) = if 4 ∣ n then coeff (n/4) A else 0 := by
    rw [pow_four_expand, coeff_expand]

  have d_support {n : ℕ} (hn : coeff n D ≠ 0) : Odd n ∧ IsSquare n := by
    by_contra h
    apply hn
    simp [D, h]

  have odd_square_mod_eight {n : ℕ} (hn : Odd n) (hs : IsSquare n) : n % 8 = 1 := by
    obtain ⟨r, rfl⟩ := hs
    have ho : Odd r := hn.of_dvd_nat ⟨r,rfl⟩
    rw [Nat.mul_mod]
    have h8 : r % 8 < 8 := Nat.mod_lt _ (by decide)
    have hodd : (r % 8) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide), ← Nat.odd_iff]; exact ho
    interval_cases hr : r % 8 <;> norm_num [hr] at *

  have d_power_residue (k : ℕ) {n : ℕ} (hn : coeff n (D^k) ≠ 0) : n % 8 = k % 8 := by
    induction k generalizing n with
    | zero =>
        by_cases hz : n = 0
        · subst n; rfl
        · exact False.elim (hn (by rw [pow_zero, coeff_one, if_neg hz]))
    | succ k ih =>
        rw [pow_succ] at hn
        obtain ⟨i,j,rfl,hi,hj⟩ := mul_coeff_witness hn
        rw [Nat.add_mod, ih hi, odd_square_mod_eight (d_support hj).1 (d_support hj).2]
        exact (Nat.add_mod k 1 8).symm

  have cube_support {n : ℕ} (hn : coeff n (D^3) ≠ 0) :
      n % 8 = 3 ∧ ∃ a b : ℕ, n = a^2 + 2*b^2 := by
    refine ⟨d_power_residue 3 hn, ?_⟩
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one] at hn
    obtain ⟨i,j,hs,hi,hj⟩ := mul_coeff_witness hn
    rw [coeff_square] at hj
    have hd : 2 ∣ j := by by_contra h; simp [h] at hj
    rw [if_pos hd] at hj
    obtain ⟨a,ha⟩ := (d_support hi).2
    obtain ⟨b,hb⟩ := (d_support hj).2
    refine ⟨a,b,?_⟩
    have h2 : 2 * (j/2) = j := Nat.mul_div_cancel' hd
    rw [← hs, ha, ← h2, hb, pow_two, pow_two]

  have tail_residue {n : ℕ} (hn : coeff n (D^7 * (OMA.S_oeis_a192628.Sigma⁻¹)^8) ≠ 0) : n % 8 = 7 := by
    obtain ⟨i,j,rfl,hi,hj⟩ := mul_coeff_witness hn
    rw [pow_eight_expand, coeff_expand] at hj
    have h8 : 8 ∣ j := by by_contra h; simp [h] at hj
    rw [Nat.add_mod, d_power_residue 7 hi, Nat.mod_eq_zero_of_dvd h8]

  have residue_cover {n : ℕ} (hn : n ∈ S) :
      n = 0 ∨ IsSquare n ∨ (∃ a b : ℕ, n = a^2 + 2*b^2) ∨ n % 8 = 7 := by
    change coeff n (OMA.S_oeis_a192628.Sigma⁻¹) ≠ 0 at hn
    rw [inverse_dissection] at hn
    simp only [map_add] at hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    rw [coeff_one, if_neg h0, zero_add] at hn
    by_cases hD : coeff n D = 0
    · rw [hD, zero_add] at hn
      by_cases h3 : coeff n (D^3) = 0
      · rw [h3, zero_add] at hn
        exact Or.inr (Or.inr (Or.inr (tail_residue hn)))
      · exact Or.inr (Or.inr (Or.inl (cube_support h3).2))
    · exact Or.inr (Or.inl (d_support hD).2)

  have tail_eq_on_seven {n : ℕ} (hn : n%8=7) : coeff n (OMA.S_oeis_a192628.Sigma⁻¹) = coeff n (D^7 * (OMA.S_oeis_a192628.Sigma⁻¹)^8) := by
    have hD : coeff n D = 0 := by
      by_contra h
      have hz := d_power_residue 1 (by simpa only [pow_one] using h)
      omega
    have h3 : coeff n (D^3) = 0 := by
      by_contra h
      have := d_power_residue 3 h
      omega
    conv_lhs => rw [inverse_dissection]
    simp [hD, h3, coeff_one, show n ≠ 0 by omega]

  let Tri : (PowerSeries (ZMod 2)) := by
    classical
    exact PowerSeries.mk fun n => if ∃ k : ℕ, 2*n = k*(k+1) then 1 else 0
  let PosSq : (PowerSeries (ZMod 2)) := PowerSeries.mk fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0
  let Core : (PowerSeries (ZMod 2)) := Tri^7 * (1 + PosSq + PosSq^2)⁻¹

  have d_eq_tri : D = expand 8 (by decide) Tri * X := by
    classical
    ext n
    cases n with
    | zero => rw [coeff_zero_mul_X]; simp [D]
    | succ n =>
        rw [coeff_succ_mul_X, coeff_expand]
        simp only [D, Tri, coeff_mk]
        have issq (h : Odd (n+1) ∧ IsSquare (n+1)) : ∃ k : ℕ, n = 4*(k*(k+1)) := by
          obtain ⟨r,hr⟩ := h.2
          obtain ⟨k,hk⟩ := h.1.of_dvd_nat (show r ∣ n+1 from ⟨r,hr⟩)
          refine ⟨k,?_⟩
          rw [hk] at hr
          nlinarith
        by_cases hn : 8 ∣ n
        · rw [if_pos hn]
          congr 1
          apply propext
          have he := Nat.mul_div_cancel' hn
          constructor
          · intro h
            obtain ⟨k,hk⟩ := issq h
            exact ⟨k, by omega⟩
          · rintro ⟨k,hk⟩
            have heq : n = 4*(k*(k+1)) := by omega
            exact ⟨⟨n/2, by omega⟩, ⟨2*k+1, by nlinarith⟩⟩
        · rw [if_neg hn, if_neg]
          intro h
          obtain ⟨k,hk⟩ := issq h
          apply hn
          have hk' : 2 ∣ k * (k+1) := by
            rcases Nat.even_or_odd k with h | h
            · exact dvd_mul_of_dvd_left h.two_dvd _
            · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
          obtain ⟨m,hm⟩ := hk'
          exact ⟨m, by omega⟩

  have sq_four_iff (m : ℕ) : IsSquare (4*m) ↔ IsSquare m := by
    constructor
    · rintro ⟨a,ha⟩
      have hd : 2 ∣ a*a := ⟨2*m, by omega⟩
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hd with h | h <;>
        obtain ⟨b,rfl⟩ := h <;> exact ⟨b, by nlinarith⟩
    · rintro ⟨a,rfl⟩
      exact ⟨2*a, by ring⟩

  have psq_square_add : PosSq ^ 4 + PosSq = D := by
    ext n
    rw [map_add, coeff_four]
    simp only [PosSq, D, coeff_mk]
    by_cases hz : n=0
    · subst n; simp
    by_cases hd : 4 ∣ n
    · obtain ⟨b,rfl⟩ := hd
      have hb : b ≠ 0 := by omega
      have ho : ¬ Odd (4*b) := by rw [Nat.odd_iff]; omega
      rw [if_pos (dvd_mul_right 4 b), Nat.mul_div_cancel_left _ (by decide)]
      by_cases h : IsSquare b <;> simp [hz, hb, ho, sq_four_iff, h, CharTwo.add_self_eq_zero]
    · rw [if_neg hd, zero_add]
      by_cases ho : Odd n
      · simp [ho, hz]
      · have hns : ¬ IsSquare n := by
          rintro ⟨a,rfl⟩
          rcases Nat.even_or_odd a with h | h
          · obtain ⟨b,rfl⟩ := h
            apply hd
            exact ⟨b*b, by ring⟩
          · exact ho (h.mul h)
        simp [hns]

  have sigma_eq_squares : OMA.S_oeis_a192628.Sigma = 1 + PosSq + PosSq^2 := by
    let B : (PowerSeries (ZMod 2)) := 1 + PosSq + PosSq^2
    have add_sq_char (p q : (PowerSeries (ZMod 2))) : (p+q)^2 = p^2 + q^2 := by
      rw [square_expand, map_add, ← square_expand, ← square_expand]
    have hB : B^2 + B = D := by
      dsimp [B]
      rw [add_sq_char, add_sq_char, one_pow, ← pow_mul]
      calc
        _ = (PosSq^4 + PosSq) + ((1:(PowerSeries (ZMod 2)))+1) + (PosSq^2 + PosSq^2) := by ring
        _ = _ := by rw [ps_add_self, add_zero, ps_add_self, add_zero,
          psq_square_add]
    let W : (PowerSeries (ZMod 2)) := OMA.S_oeis_a192628.Sigma+B
    have hw : W * (W+1) = 0 := by
      change (OMA.S_oeis_a192628.Sigma+B) * ((OMA.S_oeis_a192628.Sigma+B)+1) = 0
      calc
        _ = (OMA.S_oeis_a192628.Sigma+B)^2 + (OMA.S_oeis_a192628.Sigma+B) := by ring
        _ = (OMA.S_oeis_a192628.Sigma^2+OMA.S_oeis_a192628.Sigma)+(B^2+B) := by rw [add_sq_char]; ring
        _ = 0 := by rw [sigma_square_add, hB, ps_add_self]
    have hw0 : W + 1 ≠ 0 := by
      intro h
      have hc := congrArg (coeff 0) h
      simp [W, B, OMA.S_oeis_a192628.Sigma, PosSq,
        CharTwo.add_self_eq_zero] at hc
    have hz := (mul_eq_zero.mp hw).resolve_right hw0
    change OMA.S_oeis_a192628.Sigma+B = 0 at hz
    have h := congrArg (· + B) hz
    rwa [add_assoc, ps_add_self, add_zero, zero_add] at h

  have core_exact (m : ℕ) : coeff (8*m+7) (OMA.S_oeis_a192628.Sigma⁻¹) = coeff m Core := by
    have hm : (8*m+7)%8=7 := by omega
    rw [tail_eq_on_seven hm, d_eq_tri, mul_pow, pow_eight_expand]
    rw [← map_pow]
    have hh : (expand 8 (by decide) (Tri^7) * X^7) * expand 8 (by decide) (OMA.S_oeis_a192628.Sigma⁻¹) =
        (expand 8 (by decide) (Tri^7 * (OMA.S_oeis_a192628.Sigma⁻¹))) * X^7 := by rw [map_mul]; ring
    rw [hh, coeff_mul_X_pow', if_pos (by omega : 7 ≤ 8*m+7), Nat.add_sub_cancel,
      coeff_expand_mul]
    simp only [Core, sigma_eq_squares]






  let window (P : ℕ → Prop) (N : ℕ) : Finset ℕ :=
    @Finset.filter ℕ P (Classical.decPred P) (range N)

  have mem_window {P : ℕ → Prop} {N n : ℕ} : n ∈ window P N ↔ n < N ∧ P n := by
    simp [window]

  let population (P : ℕ → Prop) (N : ℕ) : ℕ := (window P N).card

  let ratio (P : ℕ → Prop) (N : ℕ) : ℝ := (population P N : ℝ) / N

  have population_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
      population P N ≤ population Q N := by
    classical
    unfold population
    apply card_le_card
    intro n hn
    obtain ⟨hn, hp⟩ := mem_window.mp hn
    exact mem_window.mpr ⟨hn, h n hp⟩

  have population_union {P Q : ℕ → Prop} (N : ℕ) :
      population (fun n => P n ∨ Q n) N ≤ population P N + population Q N := by
    classical
    have he : window (fun n => P n ∨ Q n) N = window P N ∪ window Q N := by
      ext n
      simp only [mem_window, mem_union]
      tauto
    simp only [population, he]
    exact card_union_le _ _

  have population_split (P Q : ℕ → Prop) (N : ℕ) :
      population P N = population (fun n => P n ∧ Q n) N + population (fun n => P n ∧ ¬Q n) N := by
    classical
    let a := window (fun n => P n ∧ Q n) N
    let b := window (fun n => P n ∧ ¬Q n) N
    have he : window P N = a ∪ b := by
      ext n
      simp only [a, b, mem_window, mem_union]
      tauto
    have hd : Disjoint a b := by
      refine Finset.disjoint_left.mpr fun _ ha hb => ?_
      exact (mem_window.mp hb).2.2 (mem_window.mp ha).2.2
    calc
      population P N = (a ∪ b).card := congrArg card he
      _ = a.card + b.card := card_union_of_disjoint hd
      _ = _ := rfl

  have square_population (N : ℕ) : population (fun n : ℕ => IsSquare n) N ≤ Nat.sqrt N + 1 := by
    classical
    have hsub : window (fun n : ℕ => IsSquare n) N ⊆
        (range (Nat.sqrt N + 1)).image (fun r => r*r) := by
      intro n hn
      simp only [mem_window, mem_range, mem_image] at hn ⊢
      obtain ⟨hN, r, rfl⟩ := hn
      have h : r ≤ Nat.sqrt N := Nat.le_sqrt.mpr (Nat.le_of_lt hN)
      exact ⟨r, by omega, rfl⟩
    exact (card_le_card hsub).trans (by simpa using card_image_le (s := range (Nat.sqrt N + 1)) (f := fun r => r*r))

  have zero_population (N : ℕ) : population (fun n => n=0) N ≤ 1 := by
    classical
    have h : window (fun n => n=0) N ⊆ {0} := by
      simp only [subset_iff, mem_window, mem_singleton]
      exact fun _ h => h.2
    unfold population
    simpa using card_le_card h

  have sqrt_ratio : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) / N) atTop (nhds 0) := by
    simp_rw [Real.sqrt_div_self]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

  have sqrt_bound (N : ℕ) : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [pow_two]
    exact_mod_cast (Nat.sqrt_le N)

  have error_density_zero (hquad : Tendsto (ratio (fun n => ∃ a b : ℕ, n=a^2+2*b^2)) atTop (nhds 0)) :
      Tendsto (ratio (fun n => n ∈ S ∧ n%8≠7)) atTop (nhds 0) := by
    have hbound (N : ℕ) : population (fun n => n ∈ S ∧ n%8≠7) N ≤
        Nat.sqrt N + 2 + population (fun n => ∃ a b : ℕ, n=a^2+2*b^2) N := by
      have hm := population_mono (P := fun n => n ∈ S ∧ n%8≠7)
        (Q := fun n => (n=0 ∨ IsSquare n) ∨ ∃ a b : ℕ, n=a^2+2*b^2)
        (fun n h => by
          rcases residue_cover h.1 with h0 | h1 | h2 | h3
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
          · exact False.elim (h.2 h3)) N
      have hu := population_union (P := fun n => (n=0 ∨ IsSquare n))
        (Q := fun n => ∃ a b : ℕ, n=a^2+2*b^2) N
      have hv := population_union (P := fun n => n=0) (Q := fun n : ℕ => IsSquare n) N
      have hs := square_population N
      have hz := zero_population N
      omega
    have h2 : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (nhds 0) := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_zero] using
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    have hg := (sqrt_ratio.add h2).add hquad
    rw [add_zero, add_zero] at hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)) (fun N => ?_)
    have hc : (population (fun n => n ∈ S ∧ n%8≠7) N : ℝ) ≤
        (Nat.sqrt N : ℝ) + 2 + population (fun n => ∃ a b : ℕ, n=a^2+2*b^2) N := by
      exact_mod_cast hbound N
    have hd : (population (fun n => n ∈ S ∧ n%8≠7) N : ℝ) ≤
        Real.sqrt (N : ℝ) + 2 + population (fun n => ∃ a b : ℕ, n=a^2+2*b^2) N := by
      linarith [sqrt_bound N]
    simpa only [ratio, add_div] using div_le_div_of_nonneg_right hd (Nat.cast_nonneg N)

  have seven_compressed (hOdd : ∀ m : ℕ, coeff (2*m+1) Core = 0) (N : ℕ) :
      population (fun n => n ∈ S ∧ n%8=7) N =
        population (fun m => coeff (2*m) Core ≠ 0) ((N+8)/16) := by
    classical
    let e : ℕ ↪ ℕ := ⟨fun m => 16*m+7, by intro a b h; dsimp at h; omega⟩
    have he : (window (fun m => coeff (2*m) Core ≠ 0) ((N+8)/16)).map e =
        window (fun n => n ∈ S ∧ n%8=7) N := by
      ext n
      simp only [Finset.mem_map, mem_window]
      change (∃ m : ℕ, (m < (N+8)/16 ∧ coeff (2*m) Core ≠ 0) ∧ 16*m+7=n) ↔
        n < N ∧ n ∈ S ∧ n%8=7
      constructor
      · rintro ⟨m, ⟨hm, hc⟩, rfl⟩
        refine ⟨by omega, ?_, by omega⟩
        change coeff (16*m+7) OMA.S_oeis_a192628.Sigma⁻¹ ≠ 0
        rwa [show 16*m+7=8*(2*m)+7 by omega, core_exact]
      · rintro ⟨hn, hs, hr⟩
        have hrep : n = 8*(n/8)+7 := by omega
        have hc : coeff (n/8) Core ≠ 0 := by
          change coeff n OMA.S_oeis_a192628.Sigma⁻¹ ≠ 0 at hs
          rwa [← core_exact, ← hrep]
        have heven : (n/8)%2=0 := by
          by_contra hn2
          have h : n/8 = 2*(n/16)+1 := by omega
          apply hc
          rw [h, hOdd]
        refine ⟨n/16, ⟨by omega, ?_⟩, by omega⟩
        have he : 2*(n/16)=n/8 := by omega
        rw [he]
        exact hc
    unfold population
    rw [← he, card_map]

  have compressed_tendsto_atTop : Tendsto (fun N : ℕ => (N+8)/16) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (16*b)] with N hN
    omega

  have compressed_scale : Tendsto (fun N : ℕ => (((N+8)/16 : ℕ) : ℝ) / N) atTop (nhds (1/16)) := by
    let r : ℕ → ℝ := fun N => (8 : ℝ) - ((N+8)%16 : ℕ)
    have hr : Tendsto (fun N : ℕ => r N / N) atTop (nhds 0) := by
      have hlim : Tendsto (fun N : ℕ => (8 : ℝ) / N) atTop (nhds 0) := by
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_zero] using
          ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8)
      have hh := hlim.neg
      rw [neg_zero] at hh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh hlim (fun N => ?_) (fun N => ?_)
      · rw [← neg_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        dsimp [r]
        have h := Nat.mod_lt (N+8) (by decide : 0 < 16)
        have h' : (((N+8)%16 : ℕ) : ℝ) < 16 := by exact_mod_cast h
        linarith
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        dsimp [r]
        have h : (0 : ℝ) ≤ (((N+8)%16 : ℕ) : ℝ) := by positivity
        linarith
    have hy := (tendsto_const_nhds (x := (1:ℝ))).add hr |>.div_const 16
    rw [add_zero] at hy
    refine hy.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have ha := Nat.mod_add_div (N+8) 16
    have ha' : (((N+8)%16 : ℕ) : ℝ) + 16*(((N+8)/16 : ℕ) : ℝ) = N+8 := by exact_mod_cast ha
    dsimp [r]
    field_simp [hN0]
    linarith

  have seven_density (hOdd : ∀ m : ℕ, coeff (2*m+1) Core = 0)
      (hCore : Tendsto (ratio (fun m => coeff (2*m) Core ≠ 0)) atTop (nhds (1/2))) :
      Tendsto (ratio (fun n => n ∈ S ∧ n%8=7)) atTop (nhds (1/32)) := by
    have hh := (hCore.comp compressed_tendsto_atTop).mul compressed_scale
    rw [show (1/2 : ℝ)*(1/16)=1/32 by norm_num] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (8:ℕ)] with N hN
    have hn : ((N+8)/16 : ℕ) ≠ 0 := by omega
    have hn' : (((N+8)/16 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [Function.comp_apply, ratio, seven_compressed hOdd]
    rw [div_mul_div_comm, mul_comm (((N+8)/16 : ℕ) : ℝ) (N : ℝ), mul_div_mul_right _ _ hn']

  -- The binary-form side, the odd coefficients of the compressed quotient, and the even coefficients' density. 
  have density_from_three
      (hquad : Tendsto (ratio (fun n => ∃ a b : ℕ, n=a^2+2*b^2)) atTop (nhds 0))
      (hOdd : ∀ m : ℕ, coeff (2*m+1) Core = 0)
      (hCore : Tendsto (ratio (fun m => coeff (2*m) Core ≠ 0)) atTop (nhds (1/2))) :
      type_of% @OMA.S_oeis_a192628.main := by
    have ht := (seven_density hOdd hCore).add (error_density_zero hquad)
    rw [add_zero] at ht
    refine ht.congr fun N => ?_
    simp only [ratio, ← add_div, ← Nat.cast_add, ← population_split]
    rfl






  -- A036015: partitions into parts congruent to 3, 4 or 5 modulo 8. 
  let GGCount (n : ℕ) : ℕ :=
    (Nat.Partition.restricted n (fun d => d%8=3 ∨ d%8=4 ∨ d%8=5)).card

  let GG : PowerSeries (ZMod 2) := PowerSeries.mk fun n => (GGCount n : ZMod 2)

  have gg_bit (n : ℕ) : coeff n GG ≠ 0 ↔ Odd (GGCount n) := by
    simp only [GG, coeff_mk]
    rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]

  have core_eq_gg_sq (h : Tri^7 = (1 + PosSq + PosSq^2) * GG^2) : Core = GG^2 := by
    unfold Core
    rw [h, ← sigma_eq_squares, mul_right_comm, sigma_mul_inv, one_mul]

  have even_gg_bit (h : Tri^7 = (1 + PosSq + PosSq^2) * GG^2) (m : ℕ) :
      coeff (2*m) Core ≠ 0 ↔ Odd (GGCount m) := by
    rw [core_eq_gg_sq h, coeff_square, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left _ (by decide), gg_bit]

  have odd_gg_zero (h : Tri^7 = (1 + PosSq + PosSq^2) * GG^2) (m : ℕ) :
      coeff (2*m+1) Core = 0 := by
    rw [core_eq_gg_sq h, coeff_square, if_neg (by omega)]

  -- Root reduction to a binary-form counting theorem, a q-series identity and partition parity. 
  have density_from_partition
      (hquad : Tendsto (ratio (fun n => ∃ a b : ℕ, n=a^2+2*b^2)) atTop (nhds 0))
      (hId : Tri^7 = (1 + PosSq + PosSq^2) * GG^2)
      (hParity : Tendsto (ratio (fun n => Odd (GGCount n))) atTop (nhds (1/2))) :
      type_of% @OMA.S_oeis_a192628.main := by
    refine density_from_three hquad (odd_gg_zero hId) ?_
    have hfun : (fun n => Odd (GGCount n)) = (fun n => coeff (2*n) Core ≠ 0) :=
      funext fun n => propext ((even_gg_bit hId n).symm)
    rwa [hfun] at hParity



  exact density_from_partition h1 h2 h3

end

end OMA.R_oeis_a192628_R1
