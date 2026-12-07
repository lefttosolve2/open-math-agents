import OMAStatements.S_oeis_a006318

open Finset Polynomial OMA.S_oeis_a006318

namespace OMA.R_oeis_a006318_R3

private theorem schroder_lead_coeff (p n k : ℕ) (hk : k ≤ n) :
    (schroderPoly p n).coeff (n - k) = (schroder k : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    have hj' := mem_range.mp hj
    have h : n - k ≠ n - j := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem schroder_shape (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n ∧ (schroderPoly p n).Monic := by
  have hlead : (schroderPoly p n).coeff n = 1 := by
    simpa [schroder] using schroder_lead_coeff p n 0 (by omega)
  have hd : (schroderPoly p n).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hlead ▸ one_ne_zero)
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  exact ⟨hd, by simpa [Monic, leadingCoeff, hd] using hlead⟩

private theorem linear_power_recurrence {p n : ℕ} (a : ZMod p)
    (he : schroderPoly p n = (X + C a) ^ n) (k : ℕ) (hk : k + 1 ≤ n) :
    ((k : ZMod p) + 1) * (schroder (k + 1) : ZMod p) =
      ((n : ZMod p) - k) * a * (schroder k : ZMod p) := by
  have hcoeff (j : ℕ) (hj : j ≤ n) :
      (schroder j : ZMod p) = a ^ j * n.choose j := by
    rw [← schroder_lead_coeff p n j hj, he, coeff_X_add_C_pow,
      Nat.sub_sub_self hj, Nat.choose_symm hj]
  rw [hcoeff (k + 1) hk, hcoeff k (by omega), pow_succ]
  have hc : (n.choose (k + 1) : ZMod p) * (k + 1) =
      (n.choose k : ZMod p) * ((n : ZMod p) - k) := by
    have h := congrArg (fun v : ℕ => (v : ZMod p)) (Nat.choose_succ_right_eq n k)
    simpa [Nat.cast_sub (show k ≤ n by omega)] using h
  linear_combination a ^ k * a * hc

/-- No odd prime makes a degree at least three Schröder section a pure linear power. -/
theorem not_linear_power {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 < n)
    (a : ZMod p) : schroderPoly p n ≠ (X + C a) ^ n := by
  let : Fact p.Prime := ⟨hp⟩
  intro he
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h0 := linear_power_recurrence a he 0 (by omega)
  have h1 := linear_power_recurrence a he 1 (by omega)
  have h2 := linear_power_recurrence a he 2 (by omega)
  have s0 : schroder 0 = 1 := by
    norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have s1 : schroder 1 = 2 := by
    norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have s2 : schroder 2 = 6 := by
    norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have s3 : schroder 3 = 22 := by
    norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  have s4 : schroder 4 = 90 := by
    norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  norm_num [s0, s1, s2, s3] at h0 h1 h2
  have ha2 : (2 : ZMod p) * (a + 4) = 0 := by linear_combination h1 - 2 * h0
  have ha := (mul_eq_zero.mp ha2).resolve_left htwo
  have hsix : (6 : ZMod p) = 0 := by linear_combination h2 - 6 * h0 - 12 * ha
  by_cases hn3 : n = 3
  · subst n
    have hthree : (3 : ZMod p) = 0 :=
      (mul_eq_zero.mp (show (2 : ZMod p) * 3 = 0 by linear_combination hsix)).resolve_left htwo
    exact htwo (by simpa [hthree] using h0)
  · have h3 := linear_power_recurrence a he 3 (by omega)
    norm_num [s3, s4] at h3
    exact htwo (by linear_combination 9 * hsix - h3 + 22 * h0 + 66 * ha)

/-- A quotient with only scalar Frobenius fixed points cannot have two
distinct monic irreducible factors. A coprime factorization supplies a
nonconstant fixed idempotent by Bézout's identity. -/
private theorem primary_of_scalar_fixed {p : ℕ} (hp : p.Prime) (f : (ZMod p)[X])
    (hm : f.Monic) (hpos : 0 < f.natDegree)
    (hfix : ∀ z : AdjoinRoot f, z ^ p = z → ∃ c : ZMod p, z = AdjoinRoot.of f c) :
    ∃ (g : (ZMod p)[X]) (r : ℕ), g.Monic ∧ Irreducible g ∧ 0 < r ∧ f = g ^ r := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hgm, hgi, hgf⟩ := exists_monic_irreducible_factor f (not_isUnit_of_natDegree_pos f hpos)
  have hfin := finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hgi) hgm hm.ne_zero
  let r := multiplicity g f
  have hr : 0 < r := multiplicity_pos_of_dvd hgf
  obtain ⟨h, hfactor, hgh⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  change f = g ^ r * h at hfactor
  have hcop : IsCoprime (g ^ r) h := (hgi.coprime_iff_not_dvd.mpr hgh).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  let e := u * g ^ r
  have hei : e - 1 = -(v * h) := by
    dsimp [e]
    linear_combination huv
  have hdiv : f ∣ e * (e - 1) := by
    rw [hfactor, hei]
    exact ⟨-(u * v), by dsimp [e]; ring⟩
  have hid : IsIdempotentElem (AdjoinRoot.mk f e) := by
    have heq := AdjoinRoot.mk_eq_zero.mpr hdiv
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, sub_eq_zero] at heq
    exact heq
  obtain ⟨c, hc⟩ := hfix (AdjoinRoot.mk f e) (hid.pow_eq hp.ne_zero)
  have hsub : f ∣ e - C c := AdjoinRoot.mk_eq_mk.mp hc
  have hge : g ∣ e := dvd_mul_of_dvd_right (dvd_pow_self g hr.ne') _
  have hgc : g ∣ C c := by
    have hz := dvd_sub hge (hgf.trans hsub)
    simpa using hz
  have hc0 : c = 0 := by
    by_contra hne
    exact hgi.not_isUnit (isUnit_of_dvd_unit hgc (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)))
  rw [hc0, C_0, sub_zero] at hsub
  have hhe : h ∣ e := (Dvd.intro_left _ hfactor.symm).trans hsub
  have hhe1 : h ∣ e - 1 := by simp [hei]
  have hunit : IsUnit h := isUnit_of_dvd_one (by simpa using dvd_sub hhe hhe1)
  have hhm : h.Monic := (hgm.pow r).of_mul_monic_left (hfactor ▸ hm)
  exact ⟨g, r, hgm, hgi, hr, by simpa [hhm.eq_one_of_isUnit hunit] using hfactor⟩

/-- Find a bounded odd prime where the Berlekamp fixed space consists
entirely of constants. At exceptional primes also test squarefreeness. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
    (∀ z : AdjoinRoot (schroderPoly p n), z ^ p = z →
      ∃ c : ZMod p, z = AdjoinRoot.of (schroderPoly p n) c) ∧
    ((n < 5 ∨ p ∣ n * (n + 1)) → Squarefree (schroderPoly p n))

/-- Exclude powers of nonlinear irreducibles at the nonexceptional primes. -/
def H2 : Prop := ∀ n p : ℕ, 5 ≤ n → p.Prime → p ≠ 2 → p < n * (n + 1) →
    ¬p ∣ n * (n + 1) → ∀ (g : (ZMod p)[X]) (r : ℕ), g.Monic → Irreducible g →
    2 ≤ g.natDegree → 2 ≤ r → schroderPoly p n ≠ g ^ r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006318.main := by
  intro h1 h2 n hn
  obtain ⟨p, hp, hp2, hbound, hfix, hs⟩ := h1 n hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd, hm⟩ := schroder_shape p n
  obtain ⟨g, r, hgm, hgi, hr, he⟩ := primary_of_scalar_fixed hp _ hm (by omega) hfix
  refine ⟨p, hp, hbound, ?_⟩
  suffices r = 1 by simpa [he, this] using hgi
  by_contra hr1
  by_cases hex : n < 5 ∨ p ∣ n * (n + 1)
  · have hsf : Squarefree (g ^ r) := he ▸ hs hex
    exact hr1 ((hsf.eq_zero_or_one_of_pow_of_not_isUnit hgi.not_isUnit).resolve_left hr.ne')
  · by_cases hlinear : g.natDegree = 1
    · have hedeg := congrArg natDegree he
      rw [hd, hgm.natDegree_pow, hlinear, mul_one] at hedeg
      rw [hgm.eq_X_add_C hlinear, ← hedeg] at he
      exact not_linear_power hp hp2 hn _ he
    · have hgpos := hgi.natDegree_pos
      exact h2 n p (by omega) hp hp2 hbound (by tauto) g r hgm hgi (by omega) (by omega) he

end OMA.R_oeis_a006318_R3
