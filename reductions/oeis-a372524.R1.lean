import OMAStatements.S_oeis_a372524

-- Credit: @ordinarybob

namespace OMA.R_oeis_a372524_R1

open OMA.S_oeis_a372524

private theorem sum_factor_mul {left right : ℕ} (hl : left ≠ 0) (hr : right ≠ 0) :
    sopfr (left * right) = sopfr left + sopfr right := by
  simpa [sopfr] using (Nat.perm_primeFactorsList_mul hl hr).sum_eq

private theorem sum_factor_prime {prime : ℕ} (hp : prime.Prime) : sopfr prime = prime := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

private theorem prime_product_pos (support : Finset ℕ) (hp : ∀ p ∈ support, Nat.Prime p) :
    0 < ∏ p ∈ support, p := Finset.prod_pos fun p member => (hp p member).pos

private theorem sum_factor_prod (support : Finset ℕ) (hp : ∀ p ∈ support, Nat.Prime p) :
    sopfr (∏ p ∈ support, p) = ∑ p ∈ support, p := by
  induction support using Finset.induction_on with
  | empty => simp [sopfr]
  | @insert p rest fresh ih =>
    have prime := hp p (Finset.mem_insert_self p rest)
    have tail : ∀ q ∈ rest, Nat.Prime q := fun q member => hp q (Finset.mem_insert_of_mem member)
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh, sum_factor_mul prime.ne_zero
      (prime_product_pos rest tail).ne', sum_factor_prime prime, ih tail]

private theorem factor_list_bounds (values : List ℕ) (hp : ∀ p ∈ values, 2 ≤ p) :
    (values ≠ [] → 2 ≤ values.prod) ∧ values.sum ≤ values.prod ∧
      (2 ≤ values.length → 2 * values.sum ≤ values.prod + 4) := by
  induction values with
  | nil => simp
  | cons first tail ih =>
    have head := hp first (by simp)
    have smaller := ih (fun p member => hp p (by simp [member]))
    by_cases empty : tail = []
    · subst tail; simp [head]
    · obtain ⟨extra, ha⟩ := Nat.exists_eq_add_of_le head
      obtain ⟨more, hb⟩ := Nat.exists_eq_add_of_le (smaller.1 empty)
      have hs := smaller.2.1
      rw [hb] at hs
      simp only [List.prod_cons, List.sum_cons, List.length_cons, ha, hb]
      constructor
      · intro; nlinarith [Nat.zero_le (extra * more)]
      · constructor
        · nlinarith [Nat.zero_le (extra * more)]
        · intro; nlinarith [Nat.zero_le (extra * more)]

private theorem cofactor_bounds {num : ℕ} (positive : num ≠ 0) :
    sopfr num ≤ num ∧ (num.Prime ∨ num = 1 ∨ 2 * sopfr num ≤ num + 4) := by
  have bounds := factor_list_bounds num.primeFactorsList fun p found =>
    (Nat.prime_of_mem_primeFactorsList found).two_le
  have product := Nat.prod_primeFactorsList positive
  refine ⟨by simpa [sopfr, product] using bounds.2.1, ?_⟩
  cases shape : num.primeFactorsList with
  | nil => exact Or.inr (Or.inl (by simpa [shape] using product.symm))
  | cons first tail =>
    cases tail with
    | nil =>
      have prime : Nat.Prime first := Nat.prime_of_mem_primeFactorsList (n := num) (by simp [shape])
      exact Or.inl (by simpa [show num = first by simpa [shape] using product.symm] using prime)
    | cons second rest =>
      exact Or.inr (Or.inr (by simpa [sopfr, product] using bounds.2.2 (by simp [shape])))

private theorem seven_prime_product (support : Finset ℕ) (hc : support.card = 7)
    (hp : ∀ p ∈ support, Nat.Prime p) : 510510 ≤ ∏ p ∈ support, p := by
  let small := support.filter (· < 17)
  have sub : small ⊆ support := Finset.filter_subset _ _
  have listed : small ∈ ((Finset.range 17).filter Nat.Prime).powerset := by
    apply Finset.mem_powerset.mpr
    intro p member
    obtain ⟨inside, lt⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, hp p inside⟩
  have cert : ∀ t ∈ ((Finset.range 17).filter Nat.Prime).powerset,
      510510 ≤ 17 ^ (7 - t.card) * ∏ p ∈ t, p := by decide
  have large : ∀ p ∈ support \ small, 17 ≤ p := by
    intro p member
    obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
    exact Nat.le_of_not_gt fun lt => outside (Finset.mem_filter.mpr ⟨inside, lt⟩)
  have bound := Finset.prod_le_prod' large
  have size : (support \ small).card = 7 - small.card := by rw [Finset.card_sdiff_of_subset sub, hc]
  calc
    510510 ≤ 17 ^ (7 - small.card) * ∏ p ∈ small, p := cert _ listed
    _ ≤ (∏ p ∈ support \ small, p) * ∏ p ∈ small, p :=
      Nat.mul_le_mul_right _ (by simpa [size] using bound)
    _ = ∏ p ∈ support, p := Finset.prod_sdiff sub

private theorem eight_witness : shared 188166439641180 = 8 ∧
    (188166439641180 : ℕ).primeFactors.card = 9 ∧ ¬ Nat.Prime 188166439641180 := by
  let factors : List ℕ := [2,2,3,5,7,11,13,17,19,9699611]
  let common : List ℕ := [2,3,5,7,11,13,17,19]
  have lastPrime : Nat.Prime 9699611 := by norm_num
  have fact : factors.Perm (Nat.primeFactorsList 188166439641180) := by
    apply Nat.primeFactorsList_unique (by decide)
    intro p member
    simp [factors] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | decide
  have base : common.Perm (Nat.primeFactorsList 9699690) :=
    Nat.primeFactorsList_unique (by decide) (by decide)
  have total : sopfr 188166439641180 = 9699690 := fact.sum_eq.symm.trans (by decide)
  have ff : Nat.primeFactors 188166439641180 = factors.toFinset :=
    (List.toFinset_eq_of_perm _ _ fact).symm
  have fc : Nat.primeFactors 9699690 = common.toFinset :=
    (List.toFinset_eq_of_perm _ _ base).symm
  rw [shared, total, ff, fc]
  exact ⟨by decide, by decide, by norm_num⟩

private theorem shared_decomposition {num : ℕ} (hn : 1 < num) (support : Finset ℕ)
    (inNum : support ⊆ num.primeFactors) (inSum : support ⊆ (sopfr num).primeFactors)
    (nonempty : support.Nonempty) :
    let product := ∏ p ∈ support, p
    let total := ∑ p ∈ support, p
    ∃ cofactor, cofactor ≠ 0 ∧ num = product * cofactor ∧
      product ∣ total + sopfr cofactor ∧ product ≤ total + sopfr cofactor := by
  intro product total
  have primes : ∀ p ∈ support, Nat.Prime p := fun p member => (Nat.mem_primeFactors.mp (inNum member)).1
  have prodPos : 0 < product := prime_product_pos _ primes
  obtain ⟨one, inside⟩ := nonempty
  have sumPos : sopfr num ≠ 0 := (Nat.mem_primeFactors.mp (inSum inside)).2.2
  have divNum : product ∣ num :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) inNum).trans num.prod_primeFactors_dvd
  have divSum : product ∣ sopfr num :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) inSum).trans (sopfr num).prod_primeFactors_dvd
  obtain ⟨cofactor, fact⟩ := divNum
  have nonzero : cofactor ≠ 0 := by intro hz; simp [hz] at fact; omega
  have totalEq : sopfr num = total + sopfr cofactor := by
    conv_lhs => rw [fact, sum_factor_mul prodPos.ne' nonzero, sum_factor_prod support primes]
  rw [totalEq] at divSum sumPos
  exact ⟨cofactor, nonzero, fact, divSum, Nat.le_of_dvd (Nat.pos_of_ne_zero sumPos) divSum⟩

private theorem support_ratio {count floor : ℕ} (support : Finset ℕ) (size : support.card = count + 1)
    (primes : ∀ p ∈ support, Nat.Prime p)
    (previous : ∀ t : Finset ℕ, t.card = count → (∀ p ∈ t, Nat.Prime p) → floor ≤ ∏ p ∈ t, p) :
    let product := ∏ p ∈ support, p
    (∀ p ∈ support, floor * p ≤ product) ∧ floor * (∑ p ∈ support, p) ≤ (count + 1) * product := by
  intro product
  have each : ∀ p ∈ support, floor * p ≤ product := by
    intro p member
    have rest := previous (support.erase p) (by rw [Finset.card_erase_of_mem member, size]; omega)
      (fun q found => primes q (Finset.mem_of_mem_erase found))
    exact (Nat.mul_le_mul_right p rest).trans_eq (Finset.prod_erase_mul _ _ member)
  refine ⟨each, ?_⟩
  calc
    floor * (∑ p ∈ support, p) = ∑ p ∈ support, floor * p := Finset.mul_sum _ _ _
    _ ≤ ∑ _p ∈ support, product := Finset.sum_le_sum each
    _ = (count + 1) * product := by simp [size]

set_option maxRecDepth 8192 in
private theorem eight_lower {num : ℕ} (hn : 1 < num) (hc : shared num = 8) :
    188166439641180 ≤ num := by
  by_contra neg
  have below : num < 188166439641180 := by omega
  let support := num.primeFactors ∩ (sopfr num).primeFactors
  let product := ∏ p ∈ support, p
  let total := ∑ p ∈ support, p
  have size : support.card = 8 := hc
  have inNum : support ⊆ num.primeFactors := Finset.inter_subset_left
  have inSum : support ⊆ (sopfr num).primeFactors := Finset.inter_subset_right
  have primes : ∀ p ∈ support, Nat.Prime p := fun p member => (Nat.mem_primeFactors.mp (inNum member)).1
  obtain ⟨cofactor, nonzero, fact, divSum, minSum⟩ := shared_decomposition hn support inNum inSum
    (Finset.card_pos.mp (show 0 < support.card by omega))
  change num = product * cofactor at fact
  change product ∣ total + sopfr cofactor at divSum
  change product ≤ total + sopfr cofactor at minSum
  have bounds := cofactor_bounds nonzero
  obtain ⟨each, summed⟩ := support_ratio (count := 7) support size primes seven_prime_product
  change ∀ p ∈ support, 510510 * p ≤ product at each
  change 510510 * total ≤ 8 * product at summed
  have small : ∀ p ∈ support, p < 29 := by
    intro p member
    by_contra large
    have term := each p member
    have hp : 14804790 ≤ product := by omega
    have hd : 14000000 ≤ cofactor := by have h := bounds.1; omega
    have := Nat.mul_le_mul hp hd
    omega
  have listed : support ∈ ((Finset.range 29).filter Nat.Prime).powersetCard 8 := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨fun p member => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small p member), primes p member⟩, size⟩
  have cert : ∀ t ∈ ((Finset.range 29).filter Nat.Prime).powersetCard 8,
      let radical := ∏ p ∈ t, p
      let sum := ∑ p ∈ t, p
      sum + 1 < radical ∧ 188166439641180 ≤ radical * (2 * radical - 2 * sum - 4) ∧
      (radical * (radical - sum) < 188166439641180 →
        1 < (radical - sum).gcd 3507 ∧ (radical - sum).gcd 3507 < radical - sum) := by decide
  obtain ⟨big, compositeFloor, noPrime⟩ := cert support listed
  change total + 1 < product at big
  change 188166439641180 ≤ product * (2 * product - 2 * total - 4) at compositeFloor
  change product * (product - total) < 188166439641180 →
    1 < (product - total).gcd 3507 ∧ (product - total).gcd 3507 < product - total at noPrime
  have short : cofactor < 2 * product - 2 * total - 4 := by
    by_contra hs
    have := Nat.mul_le_mul_left product (Nat.le_of_not_gt hs)
    omega
  rcases bounds.2 with prime | unit | composite
  · rw [sum_factor_prime prime] at divSum
    obtain ⟨multiple, hm⟩ := divSum
    have atLeastOne : 0 < multiple := by
      by_contra hz
      have zero : multiple = 0 := by omega
      simp [zero] at hm
      omega
    have exactOne : multiple = 1 := by
      by_contra different
      have := Nat.mul_le_mul_left product (show 2 ≤ multiple by omega)
      omega
    have eq : cofactor = product - total := by simp [exactOne] at hm; omega
    have proper := noPrime (by simpa [← eq, fact] using below)
    rw [← eq] at proper
    have alternative := (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left cofactor 3507)
    omega
  · have h := bounds.1; omega
  · omega

theorem index_eight : a 8 = 188166439641180 := by
  let family : Set ℕ := {num | 1 < num ∧ ¬ num.Prime ∧ shared num = 8}
  have member : 188166439641180 ∈ family := ⟨by decide, eight_witness.2.2, eight_witness.1⟩
  have least := Nat.sInf_mem (show family.Nonempty from ⟨_, member⟩)
  exact le_antisymm (Nat.sInf_le member) (eight_lower least.1 least.2.2)

private theorem raise_prime_floor (count cutoff floor : ℕ)
    (slots : ((Finset.range cutoff).filter Nat.Prime).card ≤ count)
    (previous : ∀ t : Finset ℕ, t.card = count → (∀ p ∈ t, Nat.Prime p) → floor ≤ ∏ p ∈ t, p)
    (support : Finset ℕ) (size : support.card = count + 1) (primes : ∀ p ∈ support, Nat.Prime p) :
    floor * cutoff ≤ ∏ p ∈ support, p := by
  have found : ∃ p ∈ support, cutoff ≤ p := by
    by_contra! small
    have sub : support ⊆ (Finset.range cutoff).filter Nat.Prime := fun p member =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small p member), primes p member⟩
    have := Finset.card_le_card sub
    omega
  obtain ⟨p, member, large⟩ := found
  have rest := previous (support.erase p) (by rw [Finset.card_erase_of_mem member, size]; omega)
    (fun q inside => primes q (Finset.mem_of_mem_erase inside))
  exact (Nat.mul_le_mul rest large).trans_eq (Finset.prod_erase_mul _ _ member)

private theorem least_factor_product_pow (values : List ℕ) (primes : ∀ p ∈ values, 2 ≤ p) :
    2 ^ values.length ≤ values.prod := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    rw [List.length_cons, pow_succ, List.prod_cons, mul_comm head]
    exact Nat.mul_le_mul (ih (fun p member => primes p (by simp [member]))) (primes head (by simp))

private theorem largest_cofactor {num : ℕ} (positive : 1 < num) (below : num < 2147483648) :
    ∃ prime extra : ℕ, prime.Prime ∧ 0 < extra ∧ num = extra * prime ∧
      sopfr num = sopfr extra + prime ∧ sopfr num ≤ 31 * prime := by
  have nonempty := Nat.nonempty_primeFactors.mpr positive
  let prime := num.primeFactors.max' nonempty
  have member : prime ∈ num.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp, ⟨extra, product⟩, nz⟩ := Nat.mem_primeFactors.mp member
  have extraPos : 0 < extra := by
    by_contra h
    have z : extra = 0 := by omega
    simp [z] at product
    omega
  have powBound := least_factor_product_pow num.primeFactorsList fun p inside =>
    (Nat.prime_of_mem_primeFactorsList inside).two_le
  rw [Nat.prod_primeFactorsList nz] at powBound
  have lengthBound : num.primeFactorsList.length ≤ 31 := by
    by_contra long
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 31 ≤ num.primeFactorsList.length by omega)
    change 2147483648 ≤ 2 ^ num.primeFactorsList.length at h
    omega
  have cap := List.sum_le_card_nsmul num.primeFactorsList prime fun p inside =>
    Finset.le_max' _ _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr inside)
  refine ⟨prime, extra, hp, extraPos, product.trans (Nat.mul_comm _ _), ?_, ?_⟩
  · conv_lhs => rw [product, sum_factor_mul hp.ne_zero extraPos.ne', sum_factor_prime hp, add_comm]
  · exact (show sopfr num ≤ num.primeFactorsList.length * prime by simpa [sopfr] using cap).trans
      (Nat.mul_le_mul_right _ lengthBound)

set_option maxRecDepth 8192 in
private theorem nine_witness : shared 447933788867835270 = 9 ∧
    (447933788867835270 : ℕ).primeFactors.card = 10 ∧ ¬ Nat.Prime 447933788867835270 := by
  let factors : List ℕ := [2,3,3,5,7,11,13,17,19,23,669278507]
  let common : List ℕ := [2,3,3,5,7,11,13,17,19,23]
  have lastPrime : Nat.Prime 669278507 := by norm_num
  have fact : factors.Perm (Nat.primeFactorsList 447933788867835270) := by
    apply Nat.primeFactorsList_unique (by decide)
    intro p member
    simp [factors] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | decide
  have base : common.Perm (Nat.primeFactorsList 669278610) :=
    Nat.primeFactorsList_unique (by decide) (by decide)
  have total : sopfr 447933788867835270 = 669278610 := fact.sum_eq.symm.trans (by decide)
  have ff : Nat.primeFactors 447933788867835270 = factors.toFinset :=
    (List.toFinset_eq_of_perm _ _ fact).symm
  have fc : Nat.primeFactors 669278610 = common.toFinset :=
    (List.toFinset_eq_of_perm _ _ base).symm
  rw [shared, total, ff, fc]
  exact ⟨by decide, by decide, by norm_num⟩

set_option maxRecDepth 8192 in
private theorem ninth_certificate :
    let core : Finset ℕ := {2,3,5,7,11,13}
    ∀ tail ∈ (((Finset.range 40).filter Nat.Prime) \ core).powersetCard 3,
    ∀ extra ∈ Finset.Icc 3 9, ∀ multiple ∈ Finset.Icc 1 3,
      let product := ∏ p ∈ tail ∪ core, p
      let total := ∑ p ∈ tail ∪ core, p
      let prime := multiple * product - total - sopfr extra
      let divisor := prime.gcd (2*3*5*41*83*5573*5653*7477)
      product * extra * prime < 447933788867835270 → 1 < divisor ∧ divisor < prime := by
  unfold sopfr
  decide +kernel

private theorem nine_lower {num : ℕ} (hn : 1 < num) (hc : shared num = 9) :
    447933788867835270 ≤ num := by
  by_contra neg
  have below : num < 447933788867835270 := by omega
  let support := num.primeFactors ∩ (sopfr num).primeFactors
  let product := ∏ p ∈ support, p
  let total := ∑ p ∈ support, p
  have size : support.card = 9 := hc
  have inNum : support ⊆ num.primeFactors := Finset.inter_subset_left
  have inSum : support ⊆ (sopfr num).primeFactors := Finset.inter_subset_right
  have primes : ∀ p ∈ support, Nat.Prime p := fun p member => (Nat.mem_primeFactors.mp (inNum member)).1
  have eight := raise_prime_floor 7 19 510510 (by decide) seven_prime_product
  have nine := raise_prime_floor 8 23 9699690 (by decide) eight
  have ten := raise_prime_floor 9 29 223092870 (by decide) nine
  have pLower : 223092870 ≤ product := nine support size primes
  obtain ⟨each, ratio⟩ := support_ratio (count := 8) support size primes eight
  change ∀ p ∈ support, 9699690 * p ≤ product at each
  change 9699690 * total ≤ 9 * product at ratio
  obtain ⟨cofactor, nonzero, fact, divSum, minSum⟩ := shared_decomposition hn support inNum inSum
    (Finset.card_pos.mp (show 0 < support.card by omega))
  change num = product * cofactor at fact
  change product ∣ total + sopfr cofactor at divSum
  change product ≤ total + sopfr cofactor at minSum
  have sumCap := (cofactor_bounds nonzero).1
  have dUpper : cofactor < 2147483648 := by
    by_contra ge
    have := Nat.mul_le_mul pLower (show 2147483648 ≤ cofactor by omega)
    omega
  obtain ⟨prime, extra, hp, positive, split, sumEq, maxCap⟩ :=
    largest_cofactor (show 1 < cofactor by omega) dUpper
  have qFirst : 7000000 ≤ prime := by omega
  have bFirst : extra < 600 := by
    by_contra large
    have := Nat.mul_le_mul (show 600 ≤ extra by omega) qFirst
    omega
  have bSum := (cofactor_bounds positive.ne').1
  have qLower : 223092000 ≤ prime := by omega
  have full : num = product * extra * prime := by rw [fact, split, Nat.mul_assoc]
  have bUpper : extra ≤ 9 := by
    by_contra high
    have := Nat.mul_le_mul (Nat.mul_le_mul pLower (show 10 ≤ extra by omega)) qLower
    omega
  have pFirst : product < 670000000 := by
    by_contra high
    have := Nat.mul_le_mul (show 670000000 ≤ product by omega) (show 669000000 ≤ cofactor by omega)
    omega
  have excluded : ∀ p : ℕ, p.Prime → p ∉ support → 6469693230 ≤ p * product := by
    intro p primeP fresh
    have bound := ten (insert p support) (by rw [Finset.card_insert_of_notMem fresh, size])
      (fun q member => (Finset.mem_insert.mp member).elim (fun equal => equal ▸ primeP) (primes q))
    simpa only [Finset.prod_insert fresh] using bound
  have two : 2 ∈ support := by
    by_contra missing
    have := excluded 2 Nat.prime_two missing
    omega
  have odds : support.filter Odd = support.erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨inside, odd⟩
      exact ⟨fun eq => (by subst p; exact (by decide : ¬ Odd 2) odd), inside⟩
    · rintro ⟨different, inside⟩
      exact ⟨inside, (primes p inside).odd_of_ne_two different⟩
  have evenTotal : Even total := (Finset.even_sum_iff_even_card_odd (fun p : ℕ => p)).mpr
    (by rw [odds, Finset.card_erase_of_mem two, size]; decide)
  have evenSum : 2 ∣ total + (sopfr extra + prime) := by
    rw [← sumEq]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) two).trans divSum
  have bLower : 3 ≤ extra := by
    by_contra small
    have hOdd := hp.eq_two_or_odd.resolve_left (by omega)
    have ht := evenTotal.two_dvd
    have cases : extra = 1 ∨ extra = 2 := by omega
    rcases cases with eq | eq
    · rw [eq, show sopfr 1 = 0 by simp [sopfr]] at evenSum; omega
    · rw [eq, sum_factor_prime Nat.prime_two] at evenSum; omega
  have pUpper : product < 387000000 := by
    by_contra large
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 387000000 ≤ product by omega) bLower)
      (show 386900000 ≤ prime by omega)
    omega
  let core : Finset ℕ := {2,3,5,7,11,13}
  have coreSub : core ⊆ support := by
    intro p member
    have coreFacts : ∀ p ∈ core, Nat.Prime p ∧ p ≤ 13 := by decide
    obtain ⟨isPrime, upper⟩ := coreFacts p member
    by_contra absent
    have tooLarge := excluded p isPrime absent
    have := Nat.mul_le_mul upper (show product ≤ 387000000 by omega)
    omega
  let tail := support \ core
  have listed : tail ∈ (((Finset.range 40).filter Nat.Prime) \ core).powersetCard 3 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro p member
      obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
      have bound := each p inside
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), primes p inside⟩, outside⟩
    · change (support \ core).card = 3
      rw [Finset.card_sdiff_of_subset coreSub, size, show core.card = 6 by decide]
  rw [sumEq] at divSum
  obtain ⟨multiple, multiples⟩ := divSum
  have mLow : 1 ≤ multiple := by
    by_contra zero
    have z : multiple = 0 := by omega
    rw [z, Nat.mul_zero] at multiples; omega
  have mHigh : multiple ≤ 3 := by
    by_contra large
    have more := Nat.mul_le_mul_left product (show 4 ≤ multiple by omega)
    have := Nat.mul_le_mul (Nat.mul_le_mul pLower bLower) (show 669278610 ≤ prime by omega)
    omega
  have primeEq : multiple * product - total - sopfr extra = prime := by rw [Nat.mul_comm]; omega
  have combined : tail ∪ core = support := Finset.sdiff_union_of_subset coreSub
  have combinedLiteral : tail ∪ ({2,3,5,7,11,13} : Finset ℕ) = support := combined
  have cert := ninth_certificate tail listed extra (Finset.mem_Icc.mpr ⟨bLower, bUpper⟩)
    multiple (Finset.mem_Icc.mpr ⟨mLow, mHigh⟩)
  change (∏ p ∈ tail ∪ core, p) * extra * (multiple * (∏ p ∈ tail ∪ core, p) -
    (∑ p ∈ tail ∪ core, p) - sopfr extra) < 447933788867835270 → _ at cert
  simp only [combined, combinedLiteral] at cert
  change product * extra * (multiple * product - total - sopfr extra) < 447933788867835270 →
    1 < (multiple * product - total - sopfr extra).gcd (2*3*5*41*83*5573*5653*7477) ∧
      (multiple * product - total - sopfr extra).gcd (2*3*5*41*83*5573*5653*7477) <
        multiple * product - total - sopfr extra at cert
  rw [primeEq] at cert
  have proper := cert (by simpa only [full] using below)
  have alternative := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left prime (2*3*5*41*83*5573*5653*7477))
  omega

theorem index_nine : a 9 = 447933788867835270 := by
  let family : Set ℕ := {num | 1 < num ∧ ¬ num.Prime ∧ shared num = 9}
  have member : 447933788867835270 ∈ family := ⟨by decide, nine_witness.2.2, nine_witness.1⟩
  have least := Nat.sInf_mem (show family.Nonempty from ⟨_, member⟩)
  exact le_antisymm (Nat.sInf_le member) (nine_lower least.1 least.2.2)

private theorem fully_shared_floor {num count : ℕ} (atLeast : 2 ≤ count) (size : shared num = count)
    (allShared : num.primeFactors ⊆ (sopfr num).primeFactors) : 2 ^ (2 * 3 ^ (count-2)) ≤ num := by
  let support := num.primeFactors
  have card : support.card = count := by simpa only [shared, Finset.inter_eq_left.mpr allShared] using size
  have nonempty := Finset.card_pos.mp (show 0 < support.card by omega)
  let greatest := support.max' nonempty
  have inside : greatest ∈ support := Finset.max'_mem _ _
  have isPrime := (Nat.mem_primeFactors.mp inside).1
  have nz := (Nat.mem_primeFactors.mp inside).2.2
  let rest := support.erase greatest
  have restSize : rest.card = count-1 := by simp only [rest, Finset.card_erase_of_mem inside, card]
  have minRest : 2 * 3 ^ (count - 2) ≤ ∏ p ∈ rest, p := by
    by_cases two : 2 ∈ rest
    · have low : ∀ p ∈ rest.erase 2, 3 ≤ p := by
        intro p found
        obtain ⟨ne, within⟩ := Finset.mem_erase.mp found
        have h := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase within)).1.two_le
        omega
      have restCard : (rest.erase 2).card = count - 2 := by rw [Finset.card_erase_of_mem two, restSize]; omega
      have bound : 3 ^ (count - 2) ≤ ∏ p ∈ rest.erase 2, p := by simpa [restCard] using Finset.prod_le_prod' low
      rw [Nat.mul_comm 2, ← Finset.prod_erase_mul rest (fun p => p) two]
      exact Nat.mul_le_mul_right _ bound
    · have low : ∀ p ∈ rest, 3 ≤ p := by
        intro p found
        have ne : p ≠ 2 := fun eq => two (eq ▸ found)
        have h := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase found)).1.two_le
        omega
      have countEq : rest.card = count - 2 + 1 := by omega
      have bound : 3 ^ (count - 2) * 3 ≤ ∏ p ∈ rest, p := by
        simpa only [Finset.prod_const, countEq, pow_succ] using Finset.prod_le_prod' low
      omega
  have shareDiv := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) allShared).trans
    (sopfr num).prod_primeFactors_dvd
  have shareBound := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (allShared inside)).2.2) shareDiv
  have sumBound : sopfr num ≤ num.primeFactorsList.length * greatest :=
    List.sum_le_card_nsmul num.primeFactorsList greatest fun p member =>
      Finset.le_max' _ _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr member)
  have scaled := (Nat.mul_le_mul_right greatest minRest).trans_eq (Finset.prod_erase_mul _ _ inside)
  have lengthBound : 2 * 3 ^ (count - 2) ≤ num.primeFactorsList.length :=
    Nat.le_of_mul_le_mul_right ((scaled.trans shareBound).trans sumBound) isPrime.pos
  have prodBound := least_factor_product_pow num.primeFactorsList fun p member => (Nat.prime_of_mem_primeFactorsList member).two_le
  exact ((Nat.pow_le_pow_right (by decide : 0 < 2) lengthBound).trans prodBound).trans_eq (Nat.prod_primeFactorsList nz)

private theorem dyadic_support (count : ℕ) :
    ∃ support : Finset ℕ, support.card = count ∧ (∀ p ∈ support, Nat.Prime p) ∧
      ∀ p ∈ support, p ≤ 2 ^ count := by
  induction count with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ count ih =>
    obtain ⟨support, size, primes, cap⟩ := ih
    obtain ⟨prime, hp, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ count) (by positivity)
    have fresh : prime ∉ support := fun member => (not_le_of_gt lower) (cap prime member)
    refine ⟨insert prime support, by rw [Finset.card_insert_of_notMem fresh, size], ?_, ?_⟩
    · intro p member
      exact (Finset.mem_insert.mp member).elim (fun eq => eq ▸ hp) (primes p)
    · intro p member
      rw [pow_succ, Nat.mul_comm]
      rcases Finset.mem_insert.mp member with rfl | found
      · exact upper
      · have h := cap p found; omega

private theorem dyadic_sum (level value : ℕ) (low : 2 ≤ value) (high : value ≤ 2 ^ level + 2) :
    ∃ num : ℕ, 0 < num ∧ sopfr num = value ∧ num ≤ 2 ^ ((level + 2)^2) := by
  induction level generalizing value with
  | zero =>
    have cases : value = 2 ∨ value = 3 := by norm_num at high; omega
    rcases cases with rfl | rfl
    · exact ⟨2, by decide, sum_factor_prime Nat.prime_two, by decide⟩
    · exact ⟨3, by decide, sum_factor_prime (by decide), by decide⟩
  | succ level ih =>
    by_cases small : value ≤ 2 ^ level + 2
    · obtain ⟨num, pos, eq, bound⟩ := ih value low small
      exact ⟨num, pos, eq, bound.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) 2))⟩
    · have ppos : 0 < 2^level := by positivity
      have halfNonzero : (value-2)/2 ≠ 0 := by omega
      obtain ⟨prime, hp, left, right⟩ := Nat.exists_prime_lt_and_le_two_mul ((value-2)/2) halfNonzero
      have scale := high
      rw [pow_succ] at scale
      have tailLow : 2 ≤ value-prime := by omega
      have tailHigh : value-prime ≤ 2^level+2 := by omega
      obtain ⟨tail, pos, eq, bound⟩ := ih (value-prime) tailLow tailHigh
      have pbound : prime ≤ 2 ^ (level + 1) := by omega
      refine ⟨tail * prime, Nat.mul_pos pos hp.pos, ?_, ?_⟩
      · rw [sum_factor_mul pos.ne' hp.ne_zero, eq, sum_factor_prime hp]; omega
      · calc
          tail * prime ≤ 2 ^ ((level + 2)^2) * 2 ^ (level + 1) := Nat.mul_le_mul bound pbound
          _ = 2 ^ ((level+2)^2 + (level+1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ ((level+1+2)^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem product_support (support : Finset ℕ) (primes : ∀ p ∈ support, Nat.Prime p) :
    (∏ p ∈ support, p).primeFactors = support := by
  induction support using Finset.induction_on with
  | empty => simp
  | @insert p tail fresh ih =>
    have hp := primes p (Finset.mem_insert_self _ _)
    have rest : ∀ q ∈ tail, Nat.Prime q := fun q inside => primes q (Finset.mem_insert_of_mem inside)
    rw [Finset.prod_insert fresh, Nat.primeFactors_mul hp.ne_zero (prime_product_pos tail rest).ne', hp.primeFactors, ih rest,
      Finset.singleton_union]

private theorem polynomial_cutoff (count : ℕ) (large : 10 ≤ count) :
    count^2 + (count^2 + count + 2)^2 < 2 * 3 ^ (count - 2) := by
  obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le large
  have grow : ∀ t : ℕ, (10+t)^2 + ((10+t)^2+(10+t)+2)^2 < 2*3^(8+t) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      calc
        (10+(t+1))^2 + ((10+(t+1))^2+(10+(t+1))+2)^2 ≤ 3*((10+t)^2+((10+t)^2+(10+t)+2)^2) := by ring_nf; omega
        _ < 3*(2*3^(8+t)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2*3^(8+(t+1)) := by rw [← Nat.add_assoc, pow_succ]; ring
  simpa only [show 10 + offset - 2 = 8 + offset by omega] using grow offset

private theorem large_witness {count : ℕ} (large : 10 ≤ count) :
    ∃ num : ℕ, 1 < num ∧ ¬ num.Prime ∧ shared num = count ∧ num < 2 ^ (2 * 3 ^ (count-2)) := by
  obtain ⟨support, size, primes, cap⟩ := dyadic_support count
  obtain ⟨one, member⟩ := Finset.card_pos.mp (show 0 < support.card by omega)
  let product := ∏ p ∈ support, p
  have prodPos : 0 < product := prime_product_pos _ primes
  have hp := primes one member
  have oneLow := hp.two_le
  have pLow : 2 ≤ product := oneLow.trans (Nat.le_of_dvd prodPos (Finset.dvd_prod_of_mem (fun p => p) member))
  have prodUpper : product ≤ 2^(count^2) := by
    calc
      product ≤ (2^count)^count := by simpa only [Finset.prod_const, size] using Finset.prod_le_prod' cap
      _ = 2^(count^2) := by rw [← pow_mul, pow_two count]
  have sumBound := (cofactor_bounds prodPos.ne').1
  have targetLow : 2 ≤ product * one - sopfr product := by
    have := Nat.mul_le_mul_left product oneLow
    omega
  have targetUp : product * one ≤ 2^(count^2 + count) := by
    rw [pow_add]; exact Nat.mul_le_mul prodUpper (cap one member)
  obtain ⟨extra, extraPos, extraSum, extraUp⟩ := dyadic_sum (count^2+count) _ targetLow
    (show product * one - sopfr product ≤ 2^(count^2+count)+2 by omega)
  have eLow : 2 ≤ extra := by have := (cofactor_bounds extraPos.ne').1; omega
  have sumEq : sopfr (product * extra) = product * one := by
    rw [sum_factor_mul prodPos.ne' extraPos.ne', extraSum]; omega
  have primeSupport : product.primeFactors = support := product_support _ primes
  have sumSupport : (product * one).primeFactors = support := by
    rw [Nat.primeFactors_mul prodPos.ne' hp.ne_zero, primeSupport, hp.primeFactors, Finset.union_singleton,
      Finset.insert_eq_of_mem member]
  refine ⟨product * extra, (show 1 < 2 * 2 by decide).trans_le (Nat.mul_le_mul pLow eLow),
    Nat.not_prime_mul (by omega) (by omega), ?_, ?_⟩
  · rw [shared, sumEq, sumSupport, Nat.primeFactors_mul prodPos.ne' extraPos.ne', primeSupport,
      Finset.inter_eq_right.mpr Finset.subset_union_left, size]
  · calc
      product * extra ≤ 2^(count^2) * 2^((count^2+count+2)^2) := Nat.mul_le_mul prodUpper extraUp
      _ = 2^(count^2+(count^2+count+2)^2) := (pow_add _ _ _).symm
      _ < 2^(2*3^(count-2)) := Nat.pow_lt_pow_right (by decide) (polynomial_cutoff count large)

set_option maxRecDepth 8192 in
private theorem cheaper_witness {count : ℕ} (low : 4 ≤ count) :
    ∃ num : ℕ, 1 < num ∧ ¬ num.Prime ∧ shared num = count ∧ num < 2 ^ (2 * 3 ^ (count-2)) := by
  by_cases large : 10 ≤ count
  · exact large_witness large
  have values : count = 4 ∨ count = 5 ∨ count = 6 ∨ count = 7 ∨ count = 8 ∨ count = 9 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨40530, by decide, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨37838430, by decide, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨900569670, by decide, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨781767956970, by decide, by norm_num, by decide +kernel,
      (show 781767956970 < 2^64 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩
  · exact ⟨188166439641180, by decide, eight_witness.2.2, eight_witness.1,
      (show 188166439641180 < 2^64 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩
  · exact ⟨447933788867835270, by decide, nine_witness.2.2, nine_witness.1,
      (show 447933788867835270 < 2^64 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩

private theorem finite_minimum {count value : ℕ} (positive : 1 < value) (composite : ¬ value.Prime)
    (atValue : shared value = count) (previous : ∀ k ∈ Finset.range value, shared k ≠ count) : a count = value := by
  let family : Set ℕ := {num | 1 < num ∧ ¬ num.Prime ∧ shared num = count}
  have member : value ∈ family := ⟨positive, composite, atValue⟩
  have least := Nat.sInf_mem (show family.Nonempty from ⟨value, member⟩)
  refine le_antisymm (Nat.sInf_le member) ?_
  by_contra smaller
  exact previous _ (Finset.mem_range.mpr (Nat.lt_of_not_ge smaller)) least.2.2

set_option maxRecDepth 16384 in
private theorem small_card {count : ℕ} (low : 2 ≤ count) (high : count ≤ 3) :
    (a count).primeFactors.card = count + 1 := by
  have cases : count = 2 ∨ count = 3 := by omega
  rcases cases with rfl | rfl
  · rw [finite_minimum (value := 30) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [finite_minimum (value := 1530) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)]
    decide +kernel

private theorem least_data {count : ℕ} (large : 4 ≤ count) :
    1 < a count ∧ ¬ (a count).Prime ∧ shared (a count) = count ∧ a count < 2^(2*3^(count-2)) := by
  obtain ⟨witness, positive, composite, sharing, bound⟩ := cheaper_witness large
  let family : Set ℕ := {num | 1 < num ∧ ¬ num.Prime ∧ shared num = count}
  have member : witness ∈ family := ⟨positive, composite, sharing⟩
  have least := Nat.sInf_mem (show family.Nonempty from ⟨_, member⟩)
  exact ⟨least.1, least.2.1, least.2.2, (Nat.sInf_le member).trans_lt bound⟩

theorem lower_cardinality (count : ℕ) (low : 2 ≤ count) : count < (a count).primeFactors.card := by
  by_cases small : count ≤ 3
  · rw [small_card low small]; omega
  obtain ⟨_, _, sharing, below⟩ := least_data (show 4 ≤ count by omega)
  let common := (a count).primeFactors ∩ (sopfr (a count)).primeFactors
  have size : common.card = count := sharing
  have sub : common ⊆ (a count).primeFactors := Finset.inter_subset_left
  by_contra notStrict
  have same : common = (a count).primeFactors := Finset.eq_of_subset_of_card_le sub (by omega)
  have allShared : (a count).primeFactors ⊆ (sopfr (a count)).primeFactors := by
    intro p member
    exact (Finset.mem_inter.mp (show p ∈ common by rwa [same])).2
  exact (not_lt_of_ge (fully_shared_floor low sharing allShared)) below

def H1 : Prop := ∀ num : ℕ, 4 ≤ shared num → shared num ≠ 8 → shared num ≠ 9 →
  sopfr num = (∏ p ∈ num.primeFactors ∩ (sopfr num).primeFactors, p) →
  ∀ p q : ℕ, p ∈ num.primeFactors → q ∈ num.primeFactors → p ≠ q → ¬ p ∣ sopfr num → ¬ q ∣ sopfr num →
  ∃ smaller : ℕ, smaller < num ∧ 1 < smaller ∧ ¬ smaller.Prime ∧ shared smaller = shared num

def H2 : Prop := ∀ num : ℕ, 4 ≤ shared num → shared num ≠ 8 → shared num ≠ 9 →
  2 * (∏ p ∈ num.primeFactors ∩ (sopfr num).primeFactors, p) ≤ sopfr num →
  ∀ p q : ℕ, p ∈ num.primeFactors → q ∈ num.primeFactors → p ≠ q → ¬ p ∣ sopfr num → ¬ q ∣ sopfr num →
  ∃ smaller : ℕ, smaller < num ∧ 1 < smaller ∧ ¬ smaller.Prime ∧ shared smaller = shared num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372524.main := by
  intro atRadical aboveRadical count low
  by_cases small : count ≤ 3
  · exact small_card low small
  by_cases eight : count = 8
  · subst count; rw [index_eight]; exact eight_witness.2.1
  by_cases nine : count = 9
  · subst count; rw [index_nine]; exact nine_witness.2.1
  let num := a count
  let common := num.primeFactors ∩ (sopfr num).primeFactors
  let outside := num.primeFactors \ (sopfr num).primeFactors
  let radical := ∏ p ∈ common, p
  obtain ⟨_, _, sharing, _⟩ := least_data (show 4 ≤ count by omega)
  change shared num = count at sharing
  have card : common.card = count := sharing
  have countEq : outside.card + common.card = num.primeFactors.card := Finset.card_sdiff_add_card_inter _ _
  have lower : count < num.primeFactors.card := lower_cardinality _ low
  change num.primeFactors.card = count + 1
  by_contra wrong
  obtain ⟨p, pOutside, q, qOutside, distinct⟩ := Finset.one_lt_card.mp (show 1 < outside.card by omega)
  obtain ⟨inP, outP⟩ := Finset.mem_sdiff.mp pOutside
  obtain ⟨inQ, outQ⟩ := Finset.mem_sdiff.mp qOutside
  obtain ⟨some, member⟩ := Finset.card_pos.mp (show 0 < common.card by omega)
  have sumNZ := (Nat.mem_primeFactors.mp (Finset.mem_inter.mp member).2).2.2
  have excludedP : ¬ p ∣ sopfr num := fun div => outP ((Nat.mem_primeFactors_of_ne_zero sumNZ).mpr
    ⟨(Nat.mem_primeFactors.mp inP).1, div⟩)
  have excludedQ : ¬ q ∣ sopfr num := fun div => outQ ((Nat.mem_primeFactors_of_ne_zero sumNZ).mpr
    ⟨(Nat.mem_primeFactors.mp inQ).1, div⟩)
  have div : radical ∣ sopfr num := (Finset.prod_dvd_prod_of_subset common (sopfr num).primeFactors
    (fun p => p) Finset.inter_subset_right).trans (sopfr num).prod_primeFactors_dvd
  obtain ⟨multiple, hm⟩ := div
  have nonzero : multiple ≠ 0 := by intro eq; rw [eq, Nat.mul_zero] at hm; exact sumNZ hm
  have smaller : ∃ other : ℕ, other < num ∧ 1 < other ∧ ¬ other.Prime ∧ shared other = shared num := by
    by_cases one : multiple = 1
    · apply atRadical num (by omega) (by omega) (by omega) (by simpa [one] using hm) p q inP inQ distinct excludedP excludedQ
    · have bound : 2 * radical ≤ sopfr num := by
        rw [hm, Nat.mul_comm 2]
        exact Nat.mul_le_mul_left radical (by omega)
      exact aboveRadical num (by omega) (by omega) (by omega) bound p q inP inQ distinct excludedP excludedQ
  obtain ⟨other, strict, positive, composite, same⟩ := smaller
  have previous : num ≤ other := Nat.sInf_le (s := {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ shared k = count})
    ⟨positive, composite, same.trans sharing⟩
  omega

end OMA.R_oeis_a372524_R1
