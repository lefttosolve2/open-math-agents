import OMAStatements.S_oeis_a293453

-- Credit: @JohannesDav
namespace ZumkellerCounterexample
open OMA.S_oeis_a293453 Finset

private def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

private theorem half_of_term {n : ℕ} (h : IsTerm n) : IsZumkeller (sigma n/2) := h.2

private theorem factor_step (p e m : ℕ) (hp : p.Prime) (hc : (p^e).Coprime m) :
    sigma (p^e*m) = (∑ i ∈ range (e+1), p^i) * sigma m := by
  rw [sigma,hc.sum_divisors_mul,← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rfl

private theorem subset_half {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.divisors)
    (heq : (∑ d ∈ s,d) = ∑ d ∈ n.divisors \ s,d) :
    2*(∑ d ∈ s,d) = sigma n := by
  have h := sum_sdiff (f := id) hs
  change (∑ d ∈ n.divisors \ s,d) + (∑ d ∈ s,d) = sigma n at h
  omega

private theorem witness {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (hd : ∀ d ∈ s,d ∣ n) (h : 2*(∑ d ∈ s,d) = sigma n) : IsZumkeller n := by
  have hs : s ⊆ n.divisors := fun d hh => Nat.mem_divisors.mpr ⟨hd d hh,hn⟩
  refine ⟨by omega,s,hs,?_⟩
  have he := sum_sdiff (f := id) hs
  change (∑ d ∈ n.divisors \ s,d) + (∑ d ∈ s,d) = sigma n at he
  omega

private theorem necessary {n : ℕ} (h : IsZumkeller n) :
    2*n ≤ sigma n ∧ 2 ∣ sigma n := by
  obtain ⟨hn,s,hs,h⟩ := h
  have hh := subset_half hs h
  refine ⟨?_,⟨∑ d ∈ s,d,hh.symm⟩⟩
  by_cases hm : n ∈ s
  · have H := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
    change n ≤ ∑ d ∈ s,d at H
    omega
  · have hm' : n ∈ n.divisors \ s := mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,hm⟩
    have H := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm'
    change n ≤ ∑ d ∈ n.divisors \ s,d at H
    omega

private theorem sigma273456 : sigma 273456 = 795212 := by
  rw [show 273456 = (2^4*(3^4*(211^1*1))) by decide,
    factor_step 2 4 _ (by norm_num) (by decide),
    factor_step 3 4 _ (by norm_num) (by decide),
    factor_step 211 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273457 : sigma 273457 = 273458 := by
  rw [show 273457 = (273457^1*1) by decide,
    factor_step 273457 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273458 : sigma 273458 = 416028 := by
  rw [show 273458 = (2^1*(73^1*(1873^1*1))) by decide,
    factor_step 2 1 _ (by norm_num) (by decide),
    factor_step 73 1 _ (by norm_num) (by decide),
    factor_step 1873 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273459 : sigma 273459 = 364616 := by
  rw [show 273459 = (3^1*(91153^1*1)) by decide,
    factor_step 3 1 _ (by norm_num) (by decide),
    factor_step 91153 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273460 : sigma 273460 = 636804 := by
  rw [show 273460 = (2^2*(5^1*(11^2*(113^1*1)))) by decide,
    factor_step 2 2 _ (by norm_num) (by decide),
    factor_step 5 1 _ (by norm_num) (by decide),
    factor_step 11 2 _ (by norm_num) (by decide),
    factor_step 113 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273461 : sigma 273461 = 275424 := by
  rw [show 273461 = (151^1*(1811^1*1)) by decide,
    factor_step 151 1 _ (by norm_num) (by decide),
    factor_step 1811 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273462 : sigma 273462 = 663552 := by
  rw [show 273462 = (2^1*(3^1*(7^1*(17^1*(383^1*1))))) by decide,
    factor_step 2 1 _ (by norm_num) (by decide),
    factor_step 3 1 _ (by norm_num) (by decide),
    factor_step 7 1 _ (by norm_num) (by decide),
    factor_step 17 1 _ (by norm_num) (by decide),
    factor_step 383 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273463 : sigma 273463 = 278008 := by
  rw [show 273463 = (61^1*(4483^1*1)) by decide,
    factor_step 61 1 _ (by norm_num) (by decide),
    factor_step 4483 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273464 : sigma 273464 = 512760 := by
  rw [show 273464 = (2^3*(34183^1*1)) by decide,
    factor_step 2 3 _ (by norm_num) (by decide),
    factor_step 34183 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273465 : sigma 273465 = 486720 := by
  rw [show 273465 = (3^2*(5^1*(59^1*(103^1*1)))) by decide,
    factor_step 3 2 _ (by norm_num) (by decide),
    factor_step 5 1 _ (by norm_num) (by decide),
    factor_step 59 1 _ (by norm_num) (by decide),
    factor_step 103 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273466 : sigma 273466 = 410202 := by
  rw [show 273466 = (2^1*(136733^1*1)) by decide,
    factor_step 2 1 _ (by norm_num) (by decide),
    factor_step 136733 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273467 : sigma 273467 = 296400 := by
  rw [show 273467 = (19^1*(37^1*(389^1*1))) by decide,
    factor_step 19 1 _ (by norm_num) (by decide),
    factor_step 37 1 _ (by norm_num) (by decide),
    factor_step 389 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma273468 : sigma 273468 = 687568 := by
  rw [show 273468 = (2^2*(3^1*(13^1*(1753^1*1)))) by decide,
    factor_step 2 2 _ (by norm_num) (by decide),
    factor_step 3 1 _ (by norm_num) (by decide),
    factor_step 13 1 _ (by norm_num) (by decide),
    factor_step 1753 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma397606 : sigma 397606 = 689472 := by
  rw [show 397606 = (2^1*(11^2*(31^1*(53^1*1)))) by decide,
    factor_step 2 1 _ (by norm_num) (by decide),
    factor_step 11 2 _ (by norm_num) (by decide),
    factor_step 31 1 _ (by norm_num) (by decide),
    factor_step 53 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma318402 : sigma 318402 = 846963 := by
  rw [show 318402 = (2^1*(3^2*(7^2*(19^2*1)))) by decide,
    factor_step 2 1 _ (by norm_num) (by decide),
    factor_step 3 2 _ (by norm_num) (by decide),
    factor_step 7 2 _ (by norm_num) (by decide),
    factor_step 19 2 _ (by norm_num) (by decide)]
  decide

private theorem sigma331776 : sigma 331776 = 991111 := by
  rw [show 331776 = (2^12*(3^4*1)) by decide,
    factor_step 2 12 _ (by norm_num) (by decide),
    factor_step 3 4 _ (by norm_num) (by decide)]
  decide

private theorem sigma343784 : sigma 343784 = 750690 := by
  rw [show 343784 = (2^3*(7^2*(877^1*1))) by decide,
    factor_step 2 3 _ (by norm_num) (by decide),
    factor_step 7 2 _ (by norm_num) (by decide),
    factor_step 877 1 _ (by norm_num) (by decide)]
  decide

private theorem sigma392 : sigma 392 = 855 := by
  rw [show 392 = (2^3*(7^2*1)) by decide,
    factor_step 2 3 _ (by norm_num) (by decide),
    factor_step 7 2 _ (by norm_num) (by decide)]
  decide

theorem z456 : IsZumkeller 273456 := by
  apply witness (by decide) ({1, 81, 3798, 5697, 7596, 10128, 11394, 15192, 17091, 22788, 30384, 273456} : Finset ℕ)
  · decide
  · rw [sigma273456]; decide

theorem z460 : IsZumkeller 273460 := by
  apply witness (by decide) ({2, 484, 2260, 2420, 2486, 4972, 6215, 12430, 13673, 273460} : Finset ℕ)
  · decide
  · rw [sigma273460]; decide

theorem z462 : IsZumkeller 273462 := by
  apply witness (by decide) ({2, 3, 42, 51, 383, 1149, 8043, 13022, 16086, 19533, 273462} : Finset ℕ)
  · decide
  · rw [sigma273462]; decide

theorem z468 : IsZumkeller 273468 := by
  apply witness (by decide) ({1, 39, 156, 3506, 5259, 7012, 10518, 21036, 22789, 273468} : Finset ℕ)
  · decide
  · rw [sigma273468]; decide

theorem gap1 (n : ℕ) (hl : 273456 < n) (hu : n < 273460) : ¬ IsZumkeller n := by
  intro h
  have H := (necessary h).1
  interval_cases n
  · rw [sigma273457] at H; omega
  · rw [sigma273458] at H; omega
  · rw [sigma273459] at H; omega

theorem gap2 (n : ℕ) (hl : 273460 < n) (hu : n < 273462) : ¬ IsZumkeller n := by
  intro h
  have H := (necessary h).1
  interval_cases n
  · rw [sigma273461] at H; omega

theorem gap3 (n : ℕ) (hl : 273462 < n) (hu : n < 273468) : ¬ IsZumkeller n := by
  intro h
  have H := (necessary h).1
  interval_cases n
  · rw [sigma273463] at H; omega
  · rw [sigma273464] at H; omega
  · rw [sigma273465] at H; omega
  · rw [sigma273466] at H; omega
  · rw [sigma273467] at H; omega


/-- Every divisor not divisible by 877 divides 392. These small divisors have
total 855, too small to represent the residue of the required half sum. -/
private theorem not343784 : ¬ IsZumkeller 343784 := by
  rintro ⟨_,s,hs,he⟩
  have hh := subset_half hs he
  rw [sigma343784] at hh
  let L := s.filter (fun d => ¬ 877 ∣ d)
  let H := s.filter (fun d => 877 ∣ d)
  have hL : L ⊆ (392:ℕ).divisors := by
    intro d hd
    obtain ⟨hdS,hd'⟩ := mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp (hs hdS)).1
    have hp : Nat.Prime 877 := by norm_num
    have hc := (hp.coprime_iff_not_dvd.mpr hd').symm
    exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right (show d ∣ 392*877 from hdiv),by decide⟩
  have hlt := sum_le_sum_of_subset (f:=id) hL
  change (∑ d ∈ L,d) ≤ sigma 392 at hlt
  rw [sigma392] at hlt
  have hH : 877 ∣ ∑ d ∈ H,d := Finset.dvd_sum (fun _ h => (mem_filter.mp h).2)
  have he' := sum_filter_add_sum_filter_not s (fun d => 877 ∣ d) id
  change (∑ d ∈ H,d)+(∑ d ∈ L,d)=(∑ d ∈ s,d) at he'
  omega

theorem notTerm456 : ¬ IsTerm 273456 := by
  intro H
  have h := half_of_term H
  rw [sigma273456] at h
  change IsZumkeller 397606 at h
  have hn := necessary h
  rw [sigma397606] at hn
  omega

theorem notTerm460 : ¬ IsTerm 273460 := by
  intro H
  have h := half_of_term H
  rw [sigma273460] at h
  change IsZumkeller 318402 at h
  have hn := necessary h
  rw [sigma318402] at hn
  omega

theorem notTerm462 : ¬ IsTerm 273462 := by
  intro H
  have h := half_of_term H
  rw [sigma273462] at h
  change IsZumkeller 331776 at h
  have hn := necessary h
  rw [sigma331776] at hn
  omega

theorem notTerm468 : ¬ IsTerm 273468 := by
  intro H
  have h := half_of_term H
  rw [sigma273468] at h
  change IsZumkeller 343784 at h
  exact not343784 h

end ZumkellerCounterexample

namespace ZumkellerCounterexample

private theorem nextCount {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (ha : P a) (lt : a < b) (gap : ∀ n, a < n → n < b → ¬ P n) :
    Nat.count P b = Nat.count P a + 1 := by
  rw [← Nat.count_succ_eq_succ_count ha]
  apply le_antisymm _ (Nat.count_monotone P lt)
  by_contra! bad
  obtain ⟨x, hx, px⟩ := Nat.exists_of_count_lt_count bad
  exact gap x hx.1 hx.2 px

theorem fourCounterexample (P Q : ℕ → Prop) {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    (g1 : ∀ n, a < n → n < b → ¬ P n)
    (g2 : ∀ n, b < n → n < c → ¬ P n)
    (g3 : ∀ n, c < n → n < d → ¬ P n)
    (na : ¬ Q a) (nb : ¬ Q b) (nc : ¬ Q c) (nd : ¬ Q d) :
    ¬ (∀ j : ℕ, ∃ i < 4, Q (Nat.nth P (j + i))) := by
  classical
  let j := Nat.count P a
  have h1 : Nat.count P b = j + 1 := nextCount pa hab g1
  have h2 : Nat.count P c = j + 2 := by rw [nextCount pb hbc g2, h1]
  have h3 : Nat.count P d = j + 3 := by rw [nextCount pc hcd g3, h2]
  intro H
  obtain ⟨i, hi, h⟩ := H j
  interval_cases i
  · exact na (by simpa [j, Nat.nth_count pa] using h)
  · exact nb (by rwa [← h1, Nat.nth_count pb] at h)
  · exact nc (by rwa [← h2, Nat.nth_count pc] at h)
  · exact nd (by rwa [← h3, Nat.nth_count pd] at h)

end ZumkellerCounterexample

open OMA.S_oeis_a293453 ZumkellerCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293453.main) :=
  fourCounterexample IsZumkeller IsTerm
    (a := 273456) (b := 273460) (c := 273462) (d := 273468)
    (by decide) (by decide) (by decide) z456 z460 z462 z468 gap1 gap2 gap3
    notTerm456 notTerm460 notTerm462 notTerm468
