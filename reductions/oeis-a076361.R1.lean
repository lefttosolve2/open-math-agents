import OMAStatements.S_oeis_a076361

/-! For a rough squarefree m with 4m-1 prime, one of four multipliers
works according to the number of distinct prime factors of m. -/
namespace OMA.R_oeis_a076361_R1

open OMA.S_oeis_a076361
open ArithmeticFunction (isMultiplicative_sigma)


private theorem sigma_large : sigma 129600 = 476377 := by
  change ArithmeticFunction.sigma 1 (64 * (81 * 25)) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 64 (81*25)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25)]
  decide +kernel

private theorem d_large : d 129600 = 105 := by
  change ArithmeticFunction.sigma 0 (64 * (81 * 25)) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 64 (81*25)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25)]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem d_four_sigma_large : d (4*476377) = 36 := by
  change ArithmeticFunction.sigma 0 (4*(127*(121*31))) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 (127*(121*31))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 127 (121*31)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 121 31)]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem d_four_sigma_400 : d (4 * 961) = 9 := by
  change ArithmeticFunction.sigma 0 (4 * 31^2) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 (31^2)),
    ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 31)]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem choose_multiplier {r : ℕ} (lo : 1 ≤ r) (hi : r ≤ 4) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 129600 ∧ 4 * sigma a ≤ 1905508 ∧
      d (4*sigma a) * 2^r = sigma (2*d a) := by
  interval_cases r
  · exact ⟨4, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · refine ⟨64, by decide, by decide, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨400, by decide, by decide, ?_, ?_⟩
    · rw [show sigma 400 = 961 by decide +kernel]; decide
    · rw [show sigma 400 = 961 by decide +kernel, d_four_sigma_400,
        show d 400 = 15 by decide +kernel]; decide +kernel
  · refine ⟨129600, by decide, by decide, ?_, ?_⟩
    · rw [sigma_large]
    · rw [sigma_large, d_large, d_four_sigma_large]; decide +kernel

private theorem squarefree_divisors {m : ℕ} (hs : Squarefree m) :
    d m = 2 ^ m.primeFactors.card := by
  rw [d, ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hs.ne_zero]
  calc
    _ = ∏ _q ∈ m.primeFactors, 2 := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [Nat.factorization_eq_one_of_squarefree hs
        (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)]
    _ = _ := by simp

private theorem transfer {m p a r : ℕ} (hp : p.Prime) (hp4 : p+1=4*m)
    (ha : 0<a) (hap : a<p) (hs : Squarefree m)
    (hr : m.primeFactors.card = r) (hc : 4*sigma a < m.minFac)
    (row : d (4*sigma a)*2^r = sigma (2*d a)) : a*p ∈ a076361Set := by
  have cap : a.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_lt hap) (Nat.le_of_dvd ha h))).symm
  have sp : sigma p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp)
  have dp : d p = 2 := by
    simpa using (ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) hp)
  have spos : 0 < sigma a := ArithmeticFunction.sigma_pos _ _ ha.ne'
  have cop := (Nat.coprime_of_lt_minFac (by positivity : 4*sigma a ≠ 0) hc).symm
  refine ⟨Nat.mul_pos ha hp.pos, ?_⟩
  have lhs : sigma (a*p) = (4*sigma a)*m := by
    change ArithmeticFunction.sigma 1 (a*p) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime cap]
    change sigma a * sigma p = _
    rw [sp, hp4]; ring
  have rhs : d (a*p) = 2*d a := by
    change ArithmeticFunction.sigma 0 (a*p) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime cap]
    change d a * d p = _
    rw [dp, Nat.mul_comm]
  rw [lhs,rhs]
  change ArithmeticFunction.sigma 0 ((4*sigma a)*m) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime cop]
  change d (4*sigma a)*d m = _
  rwa [squarefree_divisors hs,hr]

/-- A lower bound supplied by the linear sieve and Bombieri--Vinogradov. -/
def H1 : Prop := ∀ B : ℕ, ∃ t : ℕ, B < t ∧
  t^8 < (((Finset.Ioc t (t^9)).filter (fun m => t^2 ≤ m.minFac)).filter (fun m => (4*m-1).Prime)).card

/-- Upper bound for the rough cofactors lost to a repeated prime factor. -/
def H2 : Prop := ∀ t : ℕ, 2 ≤ t →
  (((Finset.Ioc t (t^9)).filter (fun m => t^2 ≤ m.minFac)).filter (fun m => ¬ Squarefree m)).card ≤ t^8

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076361.main := by
  intro sieve squareloss
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,ht,hsieve⟩ := sieve (max B 1905508)
  have hB : B < t := lt_of_le_of_lt (le_max_left ..) ht
  have hbig : 1905508 < t := lt_of_le_of_lt (le_max_right ..) ht
  obtain ⟨m,hgood,hnobad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (squareloss t (by omega)) hsieve)
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hgood
  have hs : Squarefree m := by
    by_contra h
    exact hnobad (Finset.mem_filter.mpr ⟨hm,h⟩)
  obtain ⟨hint,hmin⟩ := Finset.mem_filter.mp hm
  obtain ⟨htm,hmupper⟩ := Finset.mem_Ioc.mp hint
  have ht2 : t ≤ t^2 := Nat.le_self_pow (by decide) t
  have lower : (t^2)^m.primeFactors.card ≤ m := calc
    _ = ∏ _q ∈ m.primeFactors, t^2 := by simp
    _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod' (fun q hq =>
      hmin.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
        (Nat.dvd_of_mem_primeFactors hq)))
    _ = m := Nat.prod_primeFactors_of_squarefree hs
  have upper : m.primeFactors.card ≤ 4 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by positivity : 0<t^2) h
    have ht10 : t^9 < t^10 := Nat.pow_lt_pow_right (by omega) (by decide)
    rw [←pow_mul] at hpow
    change t^10 ≤ (t^2)^m.primeFactors.card at hpow
    omega
  have pos : 1 ≤ m.primeFactors.card := by
    by_contra! h
    have he := Finset.card_eq_zero.mp (show m.primeFactors.card=0 by omega)
    rcases Nat.primeFactors_eq_empty.mp he with h|h <;> omega
  obtain ⟨a,ha,hbound,hc,hrow⟩ := choose_multiplier pos upper
  have hp4 : 4*m-1+1=4*m := by omega
  refine ⟨a*(4*m-1), transfer hp hp4 ha (by omega) hs rfl (by omega) hrow, ?_⟩
  exact lt_of_lt_of_le (by omega : B<4*m-1) (Nat.le_mul_of_pos_left _ ha)

end OMA.R_oeis_a076361_R1
