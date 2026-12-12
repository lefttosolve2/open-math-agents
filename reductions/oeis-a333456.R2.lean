import OMAStatements.S_oeis_a333456

-- Reduction oeis-a333456.R2 of oeis-a333456.
-- Credit: @DoyeonKim3604
namespace OMA.R_oeis_a333456_R2

open Finset OMA.S_oeis_a333456

-- Source: https://github.com/minimumnz/open-math-agents/blob/12095b5d44dd21daea40cd401a8798acfc9a66e4/reductions/oeis-a333457.R1.lean

private lemma floor_sum (v H : ℕ) (h : Nat.log 10 v < H) :
    9*(∑ i ∈ range H, v/10^(i+1))+(Nat.digits 10 v).sum=v := by
  have tail : ∑ i ∈ range ((Nat.log 10 v)+1), v/10^(i+1) =
      ∑ i ∈ range H, v/10^(i+1) := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    simp only [mem_range,not_lt] at hi
    exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt (by decide) (by omega))
  have id := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p:=10) v
  rw [tail] at id
  have := Nat.digit_sum_le 10 v
  omega

/-- Equality of digit sums under scalar multiplication means there were no
carries, including across the prescribed decimal cut. -/
theorem no_carry (t v j : ℕ)
    (eq : (Nat.digits 10 (t*v)).sum=t*(Nat.digits 10 v).sum) :
    (t*v)/10^j=t*(v/10^j) := by
  cases j with
  | zero => simp
  | succ j =>
    let H := max (Nat.log 10 v) (max (Nat.log 10 (t*v)) j)+1
    have a := floor_sum v H (by dsimp [H]; omega)
    have b := floor_sum (t*v) H (by dsimp [H]; omega)
    have le (i : ℕ) : t*(v/10^(i+1)) ≤ t*v/10^(i+1) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have sums : ∑ i ∈ range H, t*(v/10^(i+1)) = ∑ i ∈ range H, t*v/10^(i+1) := by
      rw [← Finset.mul_sum]; rw [eq] at b; nlinarith [congrArg (t*·) a]
    exact ((sum_eq_sum_iff_of_le (fun i _ => le i)).mp sums j
      (mem_range.mpr (by dsimp [H]; omega))).symm

/-- Among all divisors s of 10^r, only 10^r can be the digit sum of s*p
when p is prime to ten and its digit sum is 10^r. -/
theorem unique_cofactor {s r p : ℕ} (hp : p.Prime) (pbig : 5 < p)
    (ds : (Nat.digits 10 p).sum=10^r) (dvd : s ∣ 10^r)
    (fixed : (Nat.digits 10 (s*p)).sum=s) : s=10^r := by
  obtain ⟨t,ht⟩ := dvd
  have transport : t*(s*p)=10^r*p := by rw [ht]; ring
  have same : (Nat.digits 10 (t*(s*p))).sum = t*(Nat.digits 10 (s*p)).sum := by
    rw [transport,Nat.digits_base_pow_mul (by decide) hp.pos,List.sum_append,fixed]
    simpa [ds,ht] using Nat.mul_comm s t
  have no := no_carry t (s*p) r same
  rw [transport,Nat.mul_div_cancel_left _ (by positivity)] at no
  have td : t ∣ p := ⟨_,no⟩
  rcases (Nat.dvd_prime hp).mp td with one|ep
  · simpa [one] using ht.symm
  · have pr : p ∣ 10^r := ⟨s,by rw [ht,ep,Nat.mul_comm]⟩
    have := hp.dvd_of_dvd_pow pr
    have divs : (10:ℕ).divisors = {1,2,5,10} := by decide
    have mem := Nat.mem_divisors.mpr ⟨this,by decide⟩
    rw [divs] at mem; simp only [mem_insert,mem_singleton] at mem
    rcases mem with a|a|a|rfl <;> first | omega | norm_num at hp



/-- Decimal digit sum is subadditive under repeated addition. -/
theorem digit_sum_mul_le (t v : ℕ) :
    (Nat.digits 10 (t*v)).sum ≤ t * (Nat.digits 10 v).sum := by
  let H := max (Nat.log 10 v) (Nat.log 10 (t*v)) + 1
  have a := floor_sum v H (by dsimp [H]; omega)
  have b := floor_sum (t*v) H (by dsimp [H]; omega)
  have le : t * (∑ i ∈ range H, v/10^(i+1)) ≤
      ∑ i ∈ range H, t*v/10^(i+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  nlinarith [congrArg (t*·) a]

theorem divisor_digit_bound {h d P : ℕ} (hd : d ∣ 10^h) (hp : 0 < P) :
    (Nat.digits 10 P).sum ≤ (10^h/d) * (Nat.digits 10 (d*P)).sum := by
  calc (Nat.digits 10 P).sum =
        (Nat.digits 10 ((10^h/d)*(d*P))).sum := by
          rw [← Nat.mul_assoc, Nat.div_mul_cancel hd,
              Nat.digits_base_pow_mul (by decide) hp]
          simp
    _ ≤ _ := digit_sum_mul_le _ _

theorem niven_forces_product_bound {h d P : ℕ} (hd : d ∣ 10^h) (hp : 0 < P)
    (hc : ((Nat.digits 10 (d*P)).sum).Coprime P) (niven : IsNiven (d*P)) :
    (Nat.digits 10 P).sum ≤ 10^h := by
  have divides := hc.dvd_of_dvd_mul_right niven.2
  have pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  calc (Nat.digits 10 P).sum ≤ _ := divisor_digit_bound hd hp
    _ ≤ (10^h/d)*d := Nat.mul_le_mul_left _ (Nat.le_of_dvd pos divides)
    _ = 10^h := Nat.div_mul_cancel hd

/-- A Niven divisor containing one selected prime has the full decimal cofactor. -/
theorem niven_singleton {h d p : ℕ} (hd : d ∣ 10^h) (hp : p.Prime) (pbig : 5 < p)
    (sp : (Nat.digits 10 p).sum = 10^h)
    (small : (Nat.digits 10 (d*p)).sum < p) (niven : IsNiven (d*p)) :
    d = 10^h := by
  have pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  have spos := Nat.pos_of_dvd_of_pos niven.2 niven.1
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt spos small)).symm
  have low := Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_right niven.2)
  have high := divisor_digit_bound hd hp.pos
  rw [sp] at high
  have cancel : (10^h/d)*d ≤ (10^h/d)*(Nat.digits 10 (d*p)).sum :=
    (Nat.div_mul_cancel hd).le.trans high
  have qpos : 0 < 10^h/d := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) pos
  have ge := Nat.le_of_mul_le_mul_left cancel qpos
  exact unique_cofactor hp pbig sp hd (by omega)

/-- Any selected product whose sum exceeds the base excludes every corresponding divisor. -/
theorem nonsingleton_excluded {h d : ℕ} {S : Finset ℕ} (hd : d ∣ 10^h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (small : ∀ p ∈ S, (Nat.digits 10 (d * ∏ q ∈ S, q)).sum < p)
    (large : 10^h < (Nat.digits 10 (∏ q ∈ S, q)).sum) :
    ¬ IsNiven (d * ∏ q ∈ S, q) := by
  intro niven
  have positive : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (primes q hq).pos)
  have spos := Nat.pos_of_dvd_of_pos niven.2 niven.1
  have cop : ((Nat.digits 10 (d * ∏ q ∈ S, q)).sum).Coprime (∏ q ∈ S, q) :=
    Nat.Coprime.prod_right fun p hp =>
      ((primes p hp).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt spos (small p hp))).symm
  exact (Nat.not_le_of_lt large) (niven_forces_product_bound hd positive cop niven)

theorem interval_assembly (C : ℕ → ℕ) (h₀ : ℕ)
    (initial : ∀ n, 1 ≤ n → n ≤ C h₀ → ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n)
    (unbounded : ∀ h, h ≤ C h)
    (gap : ∀ h, h₀ ≤ h → C (h+1) ≤ C h + (2*h+3))
    (fill : ∀ h, h₀ ≤ h → ∀ j, j ≤ 2*h+3 →
      ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = C h + j) :
    ∀ n, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n := by
  have upto : ∀ r n, 1 ≤ n → n ≤ C (h₀+r) →
      ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n := by
    intro r
    induction r with
    | zero => simpa using initial
    | succ r ih =>
      intro n hn hbound
      by_cases old : n ≤ C (h₀+r)
      · exact ih n hn old
      · have hhigh := gap (h₀+r) (by omega)
        change n ≤ C ((h₀+r)+1) at hbound
        obtain ⟨k,hk,he⟩ := fill (h₀+r) (by omega) (n-C (h₀+r)) (by omega)
        exact ⟨k,hk,by omega⟩
  intro n hn
  exact upto n n hn (by have := unbounded (h₀+n); omega)


theorem power_ten_is_niven (h : ℕ) : IsNiven (10^h) := by
  refine ⟨by positivity, ?_⟩
  have ds := Nat.digits_base_pow_mul (b:=10) (k:=h) (m:=1) (by decide) (by decide)
  have one : (Nat.digits 10 1).sum = 1 := by decide
  have sum : (Nat.digits 10 (10^h)).sum = 1 := by
    simpa [List.sum_append, one] using congrArg List.sum ds
  rw [sum]
  exact one_dvd _

theorem base_count_lower (h : ℕ) : h+1 ≤ nivenDivisorCount (10^h) := by
  have card : (range (h+1)).card ≤ ((10^h).divisors.filter IsNiven).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => 10^j)
    · intro j hj
      have hj' : j ≤ h := by simpa using hj
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨pow_dvd_pow 10 hj', by positivity⟩,
                             power_ten_is_niven j⟩
    · intro i _ j _ he
      exact Nat.pow_right_injective (by decide : 2 ≤ 10) he
  simpa [nivenDivisorCount] using card

theorem ten_power_divisor_card (h : ℕ) : (10^h).divisors.card = (h+1)*(h+1) := by
  have cop : (2^h).Coprime (5^h) := ((show Nat.Coprime 2 5 from by decide).pow_left _).pow_right _
  rw [show (10:ℕ)^h = 2^h * 5^h by rw [← mul_pow]; rfl, cop.card_divisors_mul,
      Nat.divisors_prime_pow (by decide : Nat.Prime 2),
      Nat.divisors_prime_pow (by decide : Nat.Prime 5)]
  simp

theorem base_count_gap (h : ℕ) :
    nivenDivisorCount (10^(h+1)) ≤ nivenDivisorCount (10^h) + (2*h+3) := by
  let A := (10^h).divisors
  let D := (10^(h+1)).divisors
  have sub : A ⊆ D := by
    intro x hx
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans
      (pow_dvd_pow 10 (by omega : h ≤ h+1)), by positivity⟩
  have decomp : D.filter IsNiven ⊆ (A.filter IsNiven) ∪ (D \ A) := by
    intro x hx
    obtain ⟨hd,hn⟩ := mem_filter.mp hx
    by_cases ha : x ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hn⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd,ha⟩)
  have diff : (D \ A).card = 2*h+3 := by
    have inc : D.card = A.card + (2*h+3) := by
      dsimp [A,D]
      rw [ten_power_divisor_card, ten_power_divisor_card]
      ring
    rw [Finset.card_sdiff_of_subset sub, inc]
    omega
  calc (D.filter IsNiven).card ≤ _ := Finset.card_le_card decomp
    _ ≤ (A.filter IsNiven).card+(D \ A).card := Finset.card_union_le _ _
    _ = _ := by rw [diff]; rfl

/-- It suffices to certify the finite prefix and to construct the indicated
short blocks above the actual counts for powers of ten. -/
theorem global_from_product_windows (h₀ : ℕ)
    (initial : ∀ n, 1 ≤ n → n ≤ nivenDivisorCount (10^h₀) →
       ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n)
    (fill : ∀ h, h₀ ≤ h → ∀ j, j ≤ 2*h+3 →
      ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = nivenDivisorCount (10^h) + j) :
    ∀ n, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n :=
  interval_assembly (fun h => nivenDivisorCount (10^h)) h₀ initial
    (fun h => by have := base_count_lower h; omega) (fun h _ => base_count_gap h) fill


theorem factor_divisor_of_prime_product (S : Finset ℕ) (primes : ∀ p ∈ S, Nat.Prime p)
    {v : ℕ} (hv : v ∣ ∏ p ∈ S, p) :
    ∃ T ⊆ S, v = ∏ p ∈ T, p := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    have hv' : v = 1 := by simpa using hv
    exact ⟨∅,by simp,by simp [hv']⟩
  | @insert p S fresh ih =>
    rw [Finset.prod_insert fresh] at hv
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hv
    obtain ⟨T,hT,hb⟩ := ih (fun q hq => primes q (mem_insert_of_mem hq)) hb
    rcases (Nat.dvd_prime (primes p (mem_insert_self ..))).mp ha with eqOne | eqPrime
    · exact ⟨T,Subset.trans hT (Finset.subset_insert _ _),by simpa [eqOne] using hb⟩
    · have notin : p ∉ T := fun h => fresh (hT h)
      exact ⟨insert p T,Finset.insert_subset_insert _ hT,by rw [Finset.prod_insert notin, hb, eqPrime]⟩

/-- Exact classification in the registry's divisor set for a set of primes
satisfying the digit-sum conditions of the counting argument. -/
theorem exact_niven_divisors (h : ℕ) (S : Finset ℕ)
    (primes : ∀ p ∈ S, Nat.Prime p) (prime_lt : ∀ p ∈ S, 5 < p)
    (single : ∀ p ∈ S, (Nat.digits 10 p).sum = 10^h)
    (size : ∀ d, d ∣ 10^h → ∀ T ⊆ S, ∀ p ∈ S, (Nat.digits 10 (d * ∏ q ∈ T, q)).sum < p)
    (high : ∀ T ⊆ S, 2 ≤ T.card → 10^h < (Nat.digits 10 (∏ q ∈ T, q)).sum) :
    ((10^h * ∏ p ∈ S, p).divisors.filter IsNiven) =
      ((10^h).divisors.filter IsNiven) ∪ S.image (10^h * ·) := by
  have pos : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (primes q hq).pos)
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨d,v,hd,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hx).1
    obtain ⟨T,hT,rfl⟩ := factor_divisor_of_prime_product S primes hv
    by_cases empty : T = ∅
    · subst T
      simp only [Finset.prod_empty, Nat.mul_one] at hn ⊢
      exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by positivity⟩, hn⟩)
    by_cases multiple : 2 ≤ T.card
    · exact False.elim ((nonsingleton_excluded hd (fun q hq => primes q (hT hq))
        (fun q hq => size d hd T hT q (hT hq)) (high T hT multiple)) hn)
    have one : T.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp one
    have ps : p ∈ S := hT (by simp)
    have ed := niven_singleton hd (primes p ps) (prime_lt p ps) (single p ps)
      (by simpa using size d hd {p} hT p ps) (by simpa using hn)
    apply mem_union_right
    exact mem_image.mpr ⟨p,ps,by simp [ed]⟩
  · intro hx
    rcases mem_union.mp hx with base | act
    · obtain ⟨hdiv,hn⟩ := mem_filter.mp base
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hdiv).1 _, by positivity⟩, hn⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp act
      have pp : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
      have pd := (primes p hp).pos
      have digit : (Nat.digits 10 (10^h*p)).sum = 10^h := by
        rw [Nat.digits_base_pow_mul (b:=10) (by decide) pd]; simp [single p hp]
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ pp,by positivity⟩,
        by exact ⟨by positivity, by rw [digit]; exact Nat.dvd_mul_right _ _⟩⟩

theorem exact_count (h : ℕ) (S : Finset ℕ)
    (primes : ∀ p ∈ S, Nat.Prime p) (prime_lt : ∀ p ∈ S, 5 < p)
    (single : ∀ p ∈ S, (Nat.digits 10 p).sum = 10^h)
    (size : ∀ d, d ∣ 10^h → ∀ T ⊆ S, ∀ p ∈ S, (Nat.digits 10 (d * ∏ q ∈ T, q)).sum < p)
    (high : ∀ T ⊆ S, 2 ≤ T.card → 10^h < (Nat.digits 10 (∏ q ∈ T, q)).sum) :
    nivenDivisorCount (10^h * ∏ p ∈ S, p) = nivenDivisorCount (10^h) + S.card := by
  have disj : Disjoint ((10^h).divisors.filter IsNiven) (S.image (10^h * ·)) := by
    apply Finset.disjoint_left.mpr
    intro x hbase hprod
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hprod
    have le := Nat.le_of_dvd (by positivity : 0 < 10^h)
      (Nat.mem_divisors.mp (mem_filter.mp hbase).1).1
    have bp := prime_lt p hp
    have bpos : 0 < 10^h := by positivity
    nlinarith
  unfold nivenDivisorCount
  rw [exact_niven_divisors h S primes prime_lt single size high,
    Finset.card_union_of_disjoint disj, Finset.card_image_of_injective]
  exact fun _ _ he => Nat.eq_of_mul_eq_mul_left (by positivity) he


-- H1 is a deliberately relaxed integer consequence of Corollary 3 and Lemma 37
-- of Lehmann, arXiv:2606.04677v1. The lower cut is below every such prime.
def H1 : Prop :=
  ∀ h : ℕ, 100 ≤ h →
    let B := 10^h
    let L := (2*B+8)/9
    let U := 10^L
    ∃ A : Finset ℕ, U ≤ 100*B^2*A.card ∧
      ∀ p ∈ A, Nat.Prime p ∧ 9*(h+L*(2*h+3)+1) < p ∧ p ≤ U ∧ (Nat.digits 10 p).sum=B

-- H2 is a finite selection statement for any sufficiently numerous set of primes.
-- It does not assume a digit sum for the primes themselves.
def H2 : Prop :=
  ∀ h : ℕ, 100 ≤ h →
    let B := 10^h
    let L := (2*B+8)/9
    let U := 10^L
    ∀ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p ∧ p ≤ U) → U ≤ 100*B^2*A.card →
      ∀ j ≤ 2*h+3, ∃ S ⊆ A, S.card = j ∧
        ∀ T ⊆ S, 2 ≤ T.card → B < (Nat.digits 10 (∏ q ∈ T, q)).sum

-- For the finite range, a separate pinned-kernel calculation finds all 1827 counts with exponents at most 132.
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ nivenDivisorCount (10^100) →
    ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n

theorem subset_product_size {L t h d : ℕ} {T : Finset ℕ}
    (hd : d ∣ 10^h) (upper : ∀ p ∈ T, p ≤ 10^L) (hc : T.card ≤ t) :
    (Nat.digits 10 (d * ∏ q ∈ T, q)).sum ≤ 9*(h+L*t+1) := by
  have product : ∏ q ∈ T, q ≤ (10^L)^T.card := by
    calc ∏ q ∈ T, q ≤ ∏ _ ∈ T, (10:ℕ)^L := Finset.prod_le_prod' upper
      _ = _ := by simp
  have partialBound : d * (∏ q ∈ T, q) ≤ 10^h * (10^L)^t :=
    Nat.mul_le_mul (Nat.le_of_dvd (by positivity) hd)
      (product.trans (Nat.pow_le_pow_right (by positivity) hc))
  have bound : d * (∏ q ∈ T, q) ≤ 10^(h+L*t) := by
    simpa [pow_add, pow_mul] using partialBound

  have lim := lt_of_le_of_lt bound
    (Nat.pow_lt_pow_right (by decide : 1 < 10) (Nat.lt_succ_self (h+L*t)))
  have len := (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr lim
  have sum := (Nat.digits 10 (d * ∏ q ∈ T, q)).sum_le_card_nsmul 9 fun x hx =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hx)
  rw [smul_eq_mul] at sum
  exact sum.trans (by nlinarith)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a333456.main := by
  intro available select initial
  apply global_from_product_windows 100 initial
  intro h hh j hj
  let B := 10^h
  let L := (2*B+8)/9
  obtain ⟨A,hcard,hA⟩ := available h hh
  obtain ⟨S,hS,hj',high⟩ := select h hh A
    (fun p hp => ⟨(hA p hp).1,(hA p hp).2.2.1⟩) hcard j hj
  have pr (p) (hp : p ∈ S) := (hA p (hS hp)).1
  have size : ∀ d, d ∣ 10^h → ∀ T ⊆ S, ∀ p ∈ S, (Nat.digits 10 (d * ∏ q ∈ T, q)).sum < p := by
    intro d hd T hT p hp
    have small := subset_product_size (L:=L) hd (fun q hq => (hA q (hS (hT hq))).2.2.1)
      ((Finset.card_le_card hT).trans (hj'.le.trans hj))
    exact lt_of_le_of_lt small (hA p (hS hp)).2.1
  have big : ∀ p ∈ S, 5 < p := by
    intro p hp
    have threshold := (hA p (hS hp)).2.1
    omega
  have positive : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (pr q hq).pos)
  exact ⟨10^h * ∏ q ∈ S, q, Nat.succ_le_of_lt (Nat.mul_pos (by positivity) positive), by
    rw [exact_count h S pr big (fun p hp => (hA p (hS hp)).2.2.2) size high,hj']⟩

end OMA.R_oeis_a333456_R2
