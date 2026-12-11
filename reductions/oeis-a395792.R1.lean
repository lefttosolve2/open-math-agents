import OMAStatements.S_oeis_a395792

-- Reduction oeis-a395792.R1 of A395792: Numbers k such that k-3 and k+3 are prime and gcd(k, sigma(k)) is prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a395792_R1

open Filter Set
open OMA.S_oeis_a395792 (InSeq sigma)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e60a07c2ae65de3d8ea8017f845a1db17ca9a902/reductions/oeis-a347770.R1.lean#L56-L89 (via LTS Wiki)
private theorem cast_divisor {m d : ℕ} (hm : Odd m) (hd : d ∈ m.divisors) : (d : ZMod 2) = 1 := by
  have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  exact ZMod.natCast_eq_one_iff_odd.mpr (Odd.of_dvd_nat hm hdvd)

private theorem sigma_even {m : ℕ} (hm : Odd m) (hsq : ¬ IsSquare m) :
    Even (∑ d ∈ m.divisors, d) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hsq ⟨0, rfl⟩
  have key : ∑ d ∈ m.divisors, ((d : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd' : m / d ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
      rw [cast_divisor hm hd, cast_divisor hm hd']
      decide
    · intro d hd _ heq
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      apply hsq
      refine ⟨d, ?_⟩
      have h1 : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have heq' : m / d = d := heq
      rw [heq'] at h1
      exact h1.symm
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0
  have key' : ((∑ d ∈ m.divisors, d : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_sum]
    exact key
  exact ZMod.natCast_eq_zero_iff_even.mp key'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e60a07c2ae65de3d8ea8017f845a1db17ca9a902/reductions/oeis-a347770.R1.lean#L151-L194 (via LTS Wiki)
private theorem odd_divisors (a : ℕ) {u : ℕ} (hu : Odd u) :
    (2 ^ a * u).divisors.filter (fun d => Odd d) = u.divisors := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hu (by decide)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hodd⟩
    have hcop : Nat.Coprime d (2 ^ a) := Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hodd)
    exact ⟨hcop.dvd_of_dvd_mul_left hd, hu0⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨Dvd.dvd.mul_left hd (2 ^ a), Nat.mul_ne_zero (pow_ne_zero a (by decide)) hu0⟩,
      Odd.of_dvd_nat hu hd⟩

private theorem sigma_cast (a : ℕ) {u : ℕ} (hu : Odd u) :
    ((∑ d ∈ (2 ^ a * u).divisors, d : ℕ) : ZMod 2) = ((∑ d ∈ u.divisors, d : ℕ) : ZMod 2) := by
  rw [Nat.cast_sum, Nat.cast_sum, ← odd_divisors a hu, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro d _
  by_cases hd : Odd d
  · rw [if_pos hd]
  · rw [if_neg hd]
    exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp hd)

private theorem form_of_sigma_odd {e : ℕ} (he : e ≠ 0) (hodd : Odd (∑ d ∈ e.divisors, d)) :
    IsSquare e ∨ ∃ q : ℕ, e = 2 * q ^ 2 := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hsu : Odd (∑ d ∈ u.divisors, d) := by
    have h1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
    rw [sigma_cast a hu] at h1
    exact ZMod.natCast_eq_one_iff_odd.mp h1
  have husq : IsSquare u := by
    by_contra hns
    exact Nat.not_even_iff_odd.mpr hsu (sigma_even hu hns)
  obtain ⟨r, rfl⟩ := husq
  rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · left
    exact ⟨2 ^ b * r, by ring⟩
  · right
    exact ⟨2 ^ b * r, by ring⟩

private theorem gcd_twice_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    (2 * q).gcd (sigma (2 * q)) = 2 := by
  have hodd := hq.odd_of_ne_two (by omega)
  have prime_sigma (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = 1 + p := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp)
  have hsig : sigma (2 * q) = 3 * (q + 1) := by
    rw [sigma, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.mpr hodd),
      prime_sigma 2 Nat.prime_two, prime_sigma q hq, show 1 + 2 = 3 by decide, Nat.add_comm 1 q]
  have hn : ¬ q ∣ sigma (2 * q) := by
    rw [hsig, hq.dvd_mul]
    rintro (h | h)
    · exact (not_le_of_gt hq3) (Nat.le_of_dvd (by decide) h)
    · exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr h)
  obtain ⟨j, hj⟩ := hodd
  have hfactor : sigma (2 * q) = 2 * (3 * (j + 1)) := by
    rw [hsig, hj]
    ring
  have hcop : q.Coprime (3 * (j + 1)) := by
    refine hq.coprime_iff_not_dvd.mpr fun h => hn ?_
    rw [hfactor]
    exact h.trans (Nat.dvd_mul_left _ _)
  rw [hfactor, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

/-- The prime gcd can be odd only at a square or twice a square. -/
private theorem exceptional_form {k : ℕ} (hk : InSeq k) (hne : k.gcd (sigma k) ≠ 2) :
    IsSquare k ∨ ∃ m : ℕ, k = 2 * m ^ 2 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime (0 - 3)) hk.1
  have hEvenK : Even k := by
    have ho := Nat.odd_iff.mp (hk.2.1.odd_of_ne_two (by omega))
    exact Nat.even_iff.mpr (by omega)
  have hOddSigma : Odd (sigma k) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hd : 2 ∣ k.gcd (sigma k) := Nat.dvd_gcd hEvenK.two_dvd he.two_dvd
    rcases (Nat.dvd_prime hk.2.2).mp hd with h | h
    · omega
    · exact hne h.symm
  exact form_of_sigma_odd hk0 hOddSigma

private theorem exceptional_count (N : ℕ) :
    {k : ℕ | k ≤ N ∧ InSeq k ∧ k.gcd (sigma k) ≠ 2}.ncard ≤ 2 * (N.sqrt + 1) := by
  let R := Iio (N.sqrt + 1)
  let S := (fun m : ℕ => m ^ 2) '' R
  let D := (fun m : ℕ => 2 * m ^ 2) '' R
  have hR : R.Finite := finite_Iio _
  have hsub : {k : ℕ | k ≤ N ∧ InSeq k ∧ k.gcd (sigma k) ≠ 2} ⊆ S ∪ D := by
    rintro k ⟨hle, hk, hne⟩
    rcases exceptional_form hk hne with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      exact ⟨m, Nat.lt_succ_of_le (Nat.le_sqrt.mpr hle), by simp [pow_two]⟩
    · right
      refine ⟨m, Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_), rfl⟩
      rw [pow_two] at hle
      omega
  calc
    _ ≤ (S ∪ D).ncard := ncard_le_ncard hsub ((hR.image _).union (hR.image _))
    _ ≤ S.ncard + D.ncard := ncard_union_le S D
    _ ≤ 2 * (N.sqrt + 1) := by
      have hS : S.ncard ≤ R.ncard := ncard_image_le hR
      have hD : D.ncard ≤ R.ncard := ncard_image_le hR
      have hcount : R.ncard = N.sqrt + 1 := ncard_Iio_nat _
      omega

private theorem triple_count_le (N : ℕ) :
    {q : ℕ | 2 * q ≤ N ∧ 3 < q ∧ q.Prime ∧ (2 * q - 3).Prime ∧ (2 * q + 3).Prime}.ncard ≤
      {k : ℕ | k ≤ N ∧ InSeq k}.ncard := by
  let P := {q : ℕ | 2 * q ≤ N ∧ 3 < q ∧ q.Prime ∧ (2 * q - 3).Prime ∧ (2 * q + 3).Prime}
  have hi : Function.Injective (fun q : ℕ => 2 * q) := by
    intro x y h
    dsimp at h
    omega
  rw [← ncard_image_of_injective P hi]
  refine ncard_le_ncard ?_ ((finite_Iic N).subset fun _ h => h.1)
  rintro _ ⟨q, ⟨hN, h3, hq, hp, hr⟩, rfl⟩
  exact ⟨hN, hp, hr, by rw [gcd_twice_prime hq h3]; exact Nat.prime_two⟩

/-- A lower-growth estimate for all prime pairs at distance six. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    ({k : ℕ | k ≤ N ∧ (k - 3).Prime ∧ (k + 3).Prime}.ncard : ℝ) /
      (((N.sqrt : ℝ) + 1) * ((N.sqrt.sqrt : ℝ) + 1))) atTop atTop

/-- Selecting midpoints that are twice a prime loses at most a factor of order `N ^ (1/4)`.
The count excludes `q ≤ 3`, for which the divisor-sum argument does not apply. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ({k : ℕ | k ≤ N ∧ (k - 3).Prime ∧ (k + 3).Prime}.ncard : ℝ) ≤
      ((N.sqrt.sqrt : ℝ) + 1) *
        ({q : ℕ | 2 * q ≤ N ∧ 3 < q ∧ q.Prime ∧ (2 * q - 3).Prime ∧ (2 * q + 3).Prime}.ncard : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395792.main := by
  intro h₁ h₂
  obtain ⟨c, hc, hselection⟩ := h₂
  let T (N : ℕ) := {k : ℕ | k ≤ N ∧ InSeq k}
  let G (N : ℕ) := {k : ℕ | k ≤ N ∧ InSeq k ∧ k.gcd (sigma k) = 2}
  let B (N : ℕ) := {k : ℕ | k ≤ N ∧ InSeq k ∧ k.gcd (sigma k) ≠ 2}
  let R (N : ℕ) : ℝ := (N.sqrt : ℝ) + 1
  have hR (N : ℕ) : 0 < R N := by dsimp [R]; positivity
  have htotal : Tendsto (fun N => ((T N).ncard : ℝ) / R N) atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [(tendsto_atTop.mp h₁) (M / c), hselection] with N hl hs
    let Q : ℝ := (N.sqrt.sqrt : ℝ) + 1
    have hQ : 0 < Q := by dsimp [Q]; positivity
    have hl' := (le_div_iff₀ (mul_pos (hR N) hQ)).mp hl
    have htr :
        ({q : ℕ | 2 * q ≤ N ∧ 3 < q ∧ q.Prime ∧ (2 * q - 3).Prime ∧ (2 * q + 3).Prime}.ncard : ℝ) ≤
          ((T N).ncard : ℝ) := by
      exact_mod_cast triple_count_le N
    have hh' : M * R N * Q ≤ ((T N).ncard : ℝ) * Q := by
      calc
        M * R N * Q = c * (M / c * (R N * Q)) := by field_simp [hc.ne'] <;> ring
        _ ≤ Q * ((T N).ncard : ℝ) := (mul_le_mul_of_nonneg_left hl' hc.le).trans
          (hs.trans (mul_le_mul_of_nonneg_left htr hQ.le))
        _ = ((T N).ncard : ℝ) * Q := mul_comm _ _
    exact (le_div_iff₀ (hR N)).mpr (le_of_mul_le_mul_right hh' hQ)
  have hpos : ∀ᶠ N in atTop, 0 < ((T N).ncard : ℝ) := by
    filter_upwards [htotal.eventually_gt_atTop 0] with N hn
    exact (div_pos_iff_of_pos_right (hR N)).mp hn
  have hupper : Tendsto (fun N => 2 * (((T N).ncard : ℝ) / R N)⁻¹) atTop (nhds 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp htotal).const_mul (2 : ℝ))
  have hbad : Tendsto (fun N => ((B N).ncard : ℝ) / ((T N).ncard : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hupper
    filter_upwards [hpos] with N hn
    rw [inv_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hn]
    change ((B N).ncard : ℝ) ≤ 2 * ((N.sqrt : ℝ) + 1)
    exact_mod_cast exceptional_count N
  have hconstant : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hlimit := hconstant.sub hbad
  change Tendsto (fun N => ((G N).ncard : ℝ) / ((T N).ncard : ℝ)) atTop (nhds 1)
  apply (show Tendsto (fun N => 1 - ((B N).ncard : ℝ) / ((T N).ncard : ℝ))
      atTop (nhds 1) from by simpa using hlimit).congr'
  filter_upwards [hpos] with N hn
  have hsub : G N ⊆ T N := fun _ h => ⟨h.1, h.2.1⟩
  have hfin : (T N).Finite := (finite_Iic N).subset fun _ h => h.1
  have hdiff : B N = T N \ G N := by
    ext k
    simp only [B, T, G, mem_setOf_eq, mem_diff]
    tauto
  rw [hdiff, ncard_diff hsub (hfin.subset hsub), Nat.cast_sub (ncard_le_ncard hsub hfin)]
  field_simp [hn.ne'] <;> ring

end OMA.R_oeis_a395792_R1
