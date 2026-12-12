import OMAReductions.R_oeis_a067730_R1_H1_R2

-- Reduction oeis-a067730.R1.H1.R2.H1.R1 of step oeis-a067730.R1.H1.R2.H1
-- Credit: @vovakirdan

namespace OMA.R_oeis_a067730_R1_H1_R2_H1_R1

open ArithmeticFunction Finset OMA.OddSigmaHelpers

/- A067730. The predecessor has four distinct prime factors.

   We rule out a successor with at most two prime factors. A disjoint
   support bound first forces the complete predecessor support and one
   prime on the right. Capping the larger prime at 107 then gives a
   small finite set of pairs. Filtering the two exponent residues modulo
   12 and 60 leaves only (13,59) and (17,31). For each we lift to 180,
   1260 and 2520, testing the square class of the predecessor by Euler's
   criterion at each new prime. All finite tests are kernel decisions.

   For a successor with three prime factors, we also rule out all cases
   except 15 dividing the predecessor. Upper bounds on both abundancy
   indices force lower bounds on every odd prime dividing n.
-/

/- The majorant and the argument with multiples of divisors follow
   reductions/oeis-a067730.R1.H2.R1.lean. Both use the parent Euler bound. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b15457ec332122467bb10ad6a92cb8a962d81f96/reductions/oeis-a067730.R1.H2.R1.lean
lemma sparse {m k : ℕ} (hm : Odd m) (card : m.primeFactors.card≤k) :
    (sigma 1 m : ℚ) ≤ (m:ℚ) * (23/22:ℚ)^k * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
  have nz : m≠0 := by rintro rfl;simp at hm
  let c := fun (p : ℕ) => (23/22:ℚ)*(if p∈({3,5,7,11,13,17,19} : Finset ℕ) then (22*p)/(23*((p:ℚ)-1)) else 1)
  have bound := sigma_upper nz c (by
    intro p h
    have pr := Nat.prime_of_mem_primeFactors h
    have p2 : p≠2 := by intro e; exact hm.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors h)
    by_cases sm : p∈({3,5,7,11,13,17,19} : Finset ℕ)
    · simp only [mem_insert,mem_singleton] at sm
      rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [c]
    · have large : 23≤p := by
        by_contra! no
        interval_cases p <;> contradiction
      have largeq : (23:ℚ)≤p := by exact_mod_cast large
      simp only [c,if_neg sm,mul_one]
      constructor <;> linarith)
  have wnon : 0 ≤ (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
    apply prod_nonneg
    intro p h
    have mmp := Nat.prime_of_mem_primeFactors (mem_inter.mp h).1
    have l : (2:ℚ)≤p := by exact_mod_cast mmp.two_le
    exact div_nonneg (by positivity) (by linarith)
  simp only [c,prod_mul_distrib,prod_const,←prod_filter] at bound
  have eq : m.primeFactors.filter (·∈({3,5,7,11,13,17,19} : Finset ℕ)) = m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ) := by ext; simp
  rw [eq] at bound
  change (sigma 1 m:ℚ)≤((23/22:ℚ)^m.primeFactors.card * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))*(m:ℚ) at bound
  have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤23/22) card
  calc
    _ ≤ ((23/22:ℚ)^m.primeFactors.card * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))*(m:ℚ) := bound
    _ ≤ ((23/22:ℚ)^k * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))*(m:ℚ) := by gcongr
    _ = _ := by ring

/- The divisor-image argument is the one in Mathlib's
Nat.abundancyIndex_le_of_dvd, written with integer cross products. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b15457ec332122467bb10ad6a92cb8a962d81f96/reductions/oeis-a067730.R1.H2.R1.lean
lemma mono_divisor {N d : ℕ} (pos : N≠0) (dvd : d∣N) : N*sigma 1 d ≤ d*sigma 1 N := by
  obtain ⟨k,rfl⟩ := dvd
  have kn : k≠0 := by rintro rfl;simp at pos
  have sub : d.divisors.image (fun i=>i*k) ⊆ (d*k).divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hi) (dvd_refl k),pos⟩
  have s := (sum_image (f:=fun i : ℕ=>i) (mul_left_injective₀ kn).injOn).symm.trans_le (sum_le_sum_of_subset sub)
  rw [sigma_one_apply,sigma_one_apply]
  apply le_of_eq_of_le (show d*k*(∑i∈d.divisors,i)=d*((∑i∈d.divisors,i)*k) by ring)
  refine Nat.mul_le_mul_left _ ?_
  rwa [Finset.sum_mul]

/- The two small supports are disjoint. The finite certificates use a
common denominator threshold of 34993/10000, attained already at n=4999.
Only the four-prime support on the left can be dominant in the 4+2 case. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma cap1 : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset,
    ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card ≤ 4 → B.card ≤ 1 →
    let U := (23/22:ℚ)^4 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A + (23/22:ℚ)^1 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B
    U ≤ 3490/1000 ∧ (34993 ≤ 10000 * U → False) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma cap2 : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset,
    ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card ≤ 4 → B.card ≤ 2 →
    let U := (23/22:ℚ)^4 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A + (23/22:ℚ)^2 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B
    U ≤ 3558/1000 ∧ (34993 ≤ 10000 * U → (∃ r ∈ ({11,13,17,19} : Finset ℕ), A = {3,5,7,r}) ∧ 0 < B.card) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma cap3 : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset,
    ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card ≤ 4 → B.card ≤ 3 →
    let U := (23/22:ℚ)^4 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A + (23/22:ℚ)^3 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B
    U ≤ 3622/1000 ∧ (34993 ≤ 10000 * U → ((3∈A ∧ 5∈A) ∨ (3∈B ∧ 5∈B ∧ 7∈B ∧ 11∈A ∧ 13∈A ∧ (17∈A ∨ 19∈A))) ∧ (7∈A ∨ 7∈B)) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
lemma cap4 : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset,
    ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card ≤ 4 → B.card ≤ 4 →
    let U := (23/22:ℚ)^4 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A + (23/22:ℚ)^4 * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B
    U ≤ 3677/1000 ∧ (34993 ≤ 10000 * U → (3∈A ∨ 3∈B) ∧ (5∈A ∨ 5∈B) ∧ (7∈A ∨ 7∈B)) := by
  decide +kernel

/- Adapt the combined bound, disjointness and scaling from the same file
   to four factors on the left and a threshold of 4999. -/
lemma combined {n k : ℕ} (hn : 4998<n) (he : Even n) (hX : (n-1).primeFactors.card≤4)
    (hY : (n+1).primeFactors.card≤k) :
    let A := (n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    let B := (n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    (sigma 1 (n-1):ℚ)+sigma 1 (n+1)≤ ((n:ℚ)+1)*((23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B) := by
  dsimp only
  obtain ⟨u,hu⟩ := he
  have X := sparse (m:=n-1) (k:=4) (by exact ⟨u-1,by omega⟩) hX
  have Y := sparse (m:=n+1) (k:=k) (by exact ⟨u,by omega⟩) hY
  have weight {m : ℕ} : 0 ≤ (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
    apply prod_nonneg
    intro p h
    have mmp := Nat.prime_of_mem_primeFactors (mem_inter.mp h).1
    have l : (2:ℚ)≤p := by exact_mod_cast mmp.two_le
    exact div_nonneg (by positivity) (by linarith)
  have cmp : ((n-1:ℕ):ℚ) ≤ (n:ℚ)+1 := by exact_mod_cast (show n-1≤n+1 by omega)
  push_cast at Y
  have X' : (sigma 1 (n-1):ℚ)≤((n:ℚ)+1)*(23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)) := by
    refine X.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp (by positivity)) weight
  linarith only [X',Y]

lemma classify {n k : ℕ} (hn : 4998<n) (he : Even n) (hX : (n-1).primeFactors.card≤4)
    (hY : (n+1).primeFactors.card≤k) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    let A := (n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    let B := (n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    A∈({3,5,7,11,13,17,19} : Finset ℕ).powerset ∧ B∈({3,5,7,11,13,17,19} : Finset ℕ).powerset ∧ Disjoint A B ∧ A.card≤4 ∧ B.card≤k ∧
    34993 ≤ 10000*((23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B) := by
  dsimp only
  have dis : Disjoint ((n-1).primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) ((n+1).primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
    rw [disjoint_left]; intro p x y
    have h := (mem_inter.mp x).2
    have dl := Nat.dvd_of_mem_primeFactors (mem_inter.mp x).1
    have dr := Nat.dvd_of_mem_primeFactors (mem_inter.mp y).1
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right,dis,
    (card_le_card inter_subset_left).trans hX,(card_le_card inter_subset_left).trans hY,?_⟩
  have up := combined hn he hX hY
  let U := (23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))
  change _≤((n:ℚ)+1)*U at up
  have low := sigma_double (by omega : 0<n) he
  have lowQ : 7*(n:ℚ) ≤ 2*((sigma 1 (n-1):ℚ)+sigma 1 (n+1)) := by exact_mod_cast (eq ▸ low : _)
  change 34993≤10000*U
  have np : (4999:ℚ)≤n := by exact_mod_cast (show 4999≤n by omega)
  by_contra! h
  nlinarith only [lowQ,up,h,np,mul_nonneg (sub_nonneg.mpr np) (sub_nonneg.mpr (show U≤7/2 by linarith))]

lemma access {n k : ℕ} (hn : 4998<n) (he : Even n) (hx : (n-1).primeFactors.card≤4)
    (hy : (n+1).primeFactors.card≤k) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    let A := (n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    let B := (n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    A∈({3,5,7,11,13,17,19} : Finset ℕ).powerset ∧ B∈(({3,5,7,11,13,17,19} : Finset ℕ)\A).powerset ∧ A.card≤4 ∧ B.card≤k ∧
    34993≤10000*((23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B) := by
  obtain ⟨a,b,dis,x,y,z⟩ := classify hn he hx hy eq
  exact ⟨a,mem_powerset.mpr (fun q h => mem_sdiff.mpr ⟨(mem_powerset.mp b) h,fun h' => disjoint_left.mp dis h' h⟩),x,y,z⟩

lemma scale {n k d : ℕ} {C : ℚ} (hn : 4998<n) (he : Even n) (hx : (n-1).primeFactors.card≤4)
    (hy : (n+1).primeFactors.card≤k) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n))
    (cap : (23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))≤C)
    (div : d∣2*n) : 9998*(sigma 1 d:ℚ) ≤ 5000*d*C := by
  have z := combined hn he hx hy
  have hi := z.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  have e : (sigma 1 (n-1):ℚ)+sigma 1 (n+1)=sigma 1 (2*n) := by exact_mod_cast eq
  rw [e] at hi
  have lo : (2*(n:ℚ))*(sigma 1 d:ℚ) ≤ (d:ℚ)*(sigma 1 (2*n):ℚ) := by exact_mod_cast mono_divisor (N:=2*n) (by positivity) div
  have full := lo.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0≤(d:ℚ)))
  have large : (4999:ℚ)≤n := by exact_mod_cast (show 4999≤n by omega)
  by_contra! fail
  have cpos : 0≤C := by
    by_contra! neg
    have h := mul_neg_of_pos_of_neg (show (0:ℚ)<n+1 by positivity) neg
    linarith only [hi,h,Nat.cast_nonneg (α:=ℚ) (sigma 1 (2*n))]
  have diff : (d:ℚ)*C ≤ 2*(sigma 1 d:ℚ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) cpos]
  nlinarith only [full,fail,mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr diff)]

/- Quadratic characters of the left neighbour in successive lifts of
the two exponents. Each lift tests only the newly available primes.
The last level is a contradiction even without any lower bound on
the exponents other than positivity. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
lemma no13 : ∀ u v : Fin 12,
    (13^(u.val+1)*59^(v.val+1))%420 = 107 →
    ∀ a b : Fin 5,
    let i := u.val + 12*a.val
    let j := v.val + 12*b.val
    (13^(i+1)*59^(j+1))%11 = 2 →
    ∀ z ∈ (({3,5,7,11} : Finset ℕ).powerset.image (fun s => ∏ i ∈ s, i)), (13^(i+1)*59^(j+1))%8 = (z+2)%8 →
    (∀ m ∈ ({13,31,61} : Finset ℕ),
      (((13^(i+1)*59^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 3,
    let i := i + 60*a.val
    let j := j + 60*b.val
    (∀ m ∈ ({19,37,181} : Finset ℕ),
      (((13^(i+1)*59^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 7,
    let i := i + 180*a.val
    let j := j + 180*b.val
    (∀ m ∈ ({29,43,71,127,211,421,631} : Finset ℕ),
      (((13^(i+1)*59^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 2,
    let i := i + 1260*a.val
    let j := j + 1260*b.val
    (∀ m ∈ ({41,73,281} : Finset ℕ),
      (((13^(i+1)*59^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    False := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
lemma no17 : ∀ u v : Fin 12,
    (17^(u.val+1)*31^(v.val+1))%420 = 107 →
    ∀ a b : Fin 5,
    let i := u.val + 12*a.val
    let j := v.val + 12*b.val
    (17^(i+1)*31^(j+1))%11 = 2 →
    ∀ z ∈ (({3,5,7,11} : Finset ℕ).powerset.image (fun s => ∏ i ∈ s, i)), (17^(i+1)*31^(j+1))%8 = (z+2)%8 →
    (∀ m ∈ ({13,31,61} : Finset ℕ),
      (((17^(i+1)*31^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 3,
    let i := i + 60*a.val
    let j := j + 60*b.val
    (∀ m ∈ ({19,37,181} : Finset ℕ),
      (((17^(i+1)*31^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 7,
    let i := i + 180*a.val
    let j := j + 180*b.val
    (∀ m ∈ ({29,43,71,127,211,421,631} : Finset ℕ),
      (((17^(i+1)*31^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 2,
    let i := i + 1260*a.val
    let j := j + 1260*b.val
    (∀ m ∈ ({41,73,281} : Finset ℕ),
      (((17^(i+1)*31^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    False := by
  decide +kernel

/- The larger prime is capped at 107. A surviving support must already
have both primes below the cap. Exponents are coded by their predecessors.
The modulus 420 encodes the four conditions at 4,3,5,7. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 500000 in
lemma squeeze : ∀ r ∈ ({11,13,17,19} : Finset ℕ), ∀ p ∈ ({11,13,17,19} : Finset ℕ), r ≠ p →
    ∀ q ∈ Icc 12 107, p < q → r ≠ q → Nat.Prime q →
      (7:ℚ)/2 ≤ 35/16 * (r/((r:ℚ)-1)) + p/((p:ℚ)-1) * (q/((q:ℚ)-1)) →
      q < 107 ∧ (∀ i j : Fin 12, (p^(i.val+1)*q^(j.val+1))%420 = 107 →
        ∀ a b : Fin 5,
          (r = 11 → (p^(i.val+12*a.val+1)*q^(j.val+12*b.val+1))%11 = 2) →
          (r = 13 → (p^(i.val+12*a.val+1)*q^(j.val+12*b.val+1))%13 = 2) →
          r = 11 ∧ ((p = 13 ∧ q = 59) ∨ (p = 17 ∧ q = 31))) := by
  decide +kernel

lemma periodic {m d p : ℕ} (cycle : p^(d+1)%m = p%m) (i : ℕ) :
    p^(i%d+1) ≡ p^(i+1) [MOD m] := by
  have H (k : ℕ) : p^(i%d+1) ≡ p^(i%d+d*k+1) [MOD m] := by
    induction k with
    | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
    | succ k ih =>
      apply ih.trans
      rw [show i%d+d*(k+1)+1 = i%d+d*k+(d+1) by ring, pow_succ p (i%d+d*k), pow_add p (i%d+d*k) (d+1)]
      exact Nat.ModEq.mul_left _ (Nat.ModEq.symm cycle)
  simpa only [Nat.mod_add_div] using H (i/d)

lemma product_period {m d p q : ℕ} (pa : p^(d+1)%m = p%m)
    (pb : q^(d+1)%m = q%m) (i j : ℕ) :
    p^(i%d+1)*q^(j%d+1)%m = p^(i+1)*q^(j+1)%m :=
  (periodic pa i).mul (periodic pb j)

lemma square_part {A : ℕ} (hA : A ≠ 0) :
    ∃ z ∈ A.primeFactors.powerset.image (fun s => ∏ i ∈ s, i), ∃ x : ℕ, A = z*x^2 := by
  let T := A.primeFactors.filter (fun p => A.factorization p % 2 = 1)
  refine ⟨∏ p ∈ T, p, mem_image.mpr ⟨T, mem_powerset.mpr (filter_subset _ _),rfl⟩,
    ∏ p ∈ A.primeFactors, p ^ (A.factorization p / 2), ?_⟩
  apply (Nat.prod_primeFactors_pow_factorization hA).trans
  unfold T
  rw [prod_filter, ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul]
  split
  · rw [← pow_succ', show A.factorization p / 2 * 2 + 1 = A.factorization p by omega]
  · rw [one_mul, show A.factorization p / 2 * 2 = A.factorization p by omega]

lemma character {A z x p q i j m d : ℕ} (hA : A ≠ 0)
    (hB : p^(i+1)*q^(j+1) = A+2) (hz : A = z*x^2)
    (hp : m.Prime) (big : 11 < m) (outside : m ∉ A.primeFactors)
    (pa : p^(d+1)%m = p%m) (pb : q^(d+1)%m = q%m) :
    (((p^(i%d+1)*q^(j%d+1) + m - 2)%m)^(m/2))%m = z^(m/2)%m := by
  have cp : x.Coprime m := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    apply outside
    exact Nat.mem_primeFactors.mpr ⟨hp, by rw [hz]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) z, hA⟩
  have hx := Nat.ModEq.pow_totient cp
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [Nat.totient_prime hp, show m - 1 = 2 * (m / 2) by omega, pow_mul] at hx
  have H : p^(i%d+1)*q^(j%d+1) + m ≡ A + 2 [MOD m] := by
    change _ % m = _ % m
    rw [Nat.add_mod_right, product_period pa pb, hB]
  have L := Nat.ModEq.sub_right (a:=2) (by omega) (by omega) H
  rw [Nat.add_sub_cancel] at L
  rw [show (p^(i%d+1)*q^(j%d+1) + m - 2)%m = A%m from L, ← Nat.pow_mod, hz, mul_pow]
  simpa using (show z^(m/2)*(x^2)^(m/2)%m = z^(m/2)*1%m from hx.mul_left _)

lemma parity8 {A z x : ℕ} (h : A = z*x^2) (ha : A%4=1) :
    (A+2)%8 = (z+2)%8 := by
  have hx : x%2=1 := by
    by_contra e
    have e' : 2 ∣ x := by omega
    have dv : 2^2 ∣ A := h.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd e' 2) z
    omega
  have f : x^2%8=1 := by
    rw [Nat.pow_mod]
    have o : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
    rcases o with o|o|o|o <;> rw [o]
  rw [h, Nat.add_mod, Nat.mul_mod, f, mul_one, Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]

lemma last_pair {p q : ℕ} (choice : (p = 13 ∧ q = 59) ∨ (p = 17 ∧ q = 31)) :
    ∀ u v : Fin 12,
    (p^(u.val+1)*q^(v.val+1))%420 = 107 →
    ∀ a b : Fin 5,
    let i := u.val + 12*a.val
    let j := v.val + 12*b.val
    (p^(i+1)*q^(j+1))%11 = 2 →
    ∀ z ∈ (({3,5,7,11} : Finset ℕ).powerset.image (fun s => ∏ i ∈ s, i)), (p^(i+1)*q^(j+1))%8 = (z+2)%8 →
    (∀ m ∈ ({13,31,61} : Finset ℕ),
      (((p^(i+1)*q^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 3,
    let i := i + 60*a.val
    let j := j + 60*b.val
    (∀ m ∈ ({19,37,181} : Finset ℕ),
      (((p^(i+1)*q^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 7,
    let i := i + 180*a.val
    let j := j + 180*b.val
    (∀ m ∈ ({29,43,71,127,211,421,631} : Finset ℕ),
      (((p^(i+1)*q^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    ∀ a b : Fin 2,
    let i := i + 1260*a.val
    let j := j + 1260*b.val
    (∀ m ∈ ({41,73,281} : Finset ℕ),
      (((p^(i+1)*q^(j+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m) →
    False := by
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no13
  · exact no17

lemma exclude {A p q i j : ℕ} (ha : A ≠ 0) (ha4 : A%4=1)
    (pa : A.primeFactors = {3,5,7,11})
    (hb : p^(i+1)*q^(j+1) = A+2)
    (c0 : (p^(i%12+1)*q^(j%12+1))%420 = 107)
    (c1 : (p^(i%60+1)*q^(j%60+1))%11 = 2)
    (choice : (p = 13 ∧ q = 59) ∨ (p = 17 ∧ q = 31)) : False := by
  obtain ⟨z,hz,x,hx⟩ := square_part ha
  rw [pa] at hz
  have c8 : (p^(i%60+1)*q^(j%60+1))%8 = (z+2)%8 := by
    have H : p^(60+1)%8 = p%8 ∧ q^(60+1)%8 = q%8 := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    rw [product_period H.1 H.2, hb, parity8 hx ha4]
  have H60 : ∀ m ∈ ({13,31,61} : Finset ℕ),
      (((p^(i%60+1)*q^(j%60+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m := by
    have G : ∀ m ∈ ({13,31,61} : Finset ℕ), Nat.Prime m ∧ 11 < m ∧
        p^(60+1)%m = p%m ∧ q^(60+1)%m = q%m := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    intro m hm
    obtain ⟨mp,mb,pc,qc⟩ := G m hm
    exact character ha hb hx mp mb (by rw [pa]; simp; omega) pc qc
  have H180 : ∀ m ∈ ({19,37,181} : Finset ℕ),
      (((p^(i%180+1)*q^(j%180+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m := by
    have G : ∀ m ∈ ({19,37,181} : Finset ℕ), Nat.Prime m ∧ 11 < m ∧
        p^(180+1)%m = p%m ∧ q^(180+1)%m = q%m := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    intro m hm
    obtain ⟨mp,mb,pc,qc⟩ := G m hm
    exact character ha hb hx mp mb (by rw [pa]; simp; omega) pc qc
  have H1260 : ∀ m ∈ ({29,43,71,127,211,421,631} : Finset ℕ),
      (((p^(i%1260+1)*q^(j%1260+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m := by
    have G : ∀ m ∈ ({29,43,71,127,211,421,631} : Finset ℕ), Nat.Prime m ∧ 11 < m ∧
        p^(1260+1)%m = p%m ∧ q^(1260+1)%m = q%m := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    intro m hm
    obtain ⟨mp,mb,pc,qc⟩ := G m hm
    exact character ha hb hx mp mb (by rw [pa]; simp; omega) pc qc
  have H2520 : ∀ m ∈ ({41,73,281} : Finset ℕ),
      (((p^(i%2520+1)*q^(j%2520+1) + m - 2)%m)^(m/2))%m = (z^(m/2))%m := by
    have G : ∀ m ∈ ({41,73,281} : Finset ℕ), Nat.Prime m ∧ 11 < m ∧
        p^(2520+1)%m = p%m ∧ q^(2520+1)%m = q%m := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    intro m hm
    obtain ⟨mp,mb,pc,qc⟩ := G m hm
    exact character ha hb hx mp mb (by rw [pa]; simp; omega) pc qc
  have L := last_pair choice ⟨i%12,by omega⟩ ⟨j%12,by omega⟩ c0
    ⟨i/12%5,by omega⟩ ⟨j/12%5,by omega⟩
  dsimp only at L
  rw [← Nat.mod_mul, ← Nat.mod_mul] at L
  have L' := L c1 z hz c8 H60 ⟨i/60%3,by omega⟩ ⟨j/60%3,by omega⟩
  dsimp only at L'
  rw [← Nat.mod_mul, ← Nat.mod_mul] at L'
  have L'' := L' H180 ⟨i/180%7,by omega⟩ ⟨j/180%7,by omega⟩
  dsimp only at L''
  rw [← Nat.mod_mul, ← Nat.mod_mul] at L''
  have F := L'' H1260 ⟨i/1260%2,by omega⟩ ⟨j/1260%2,by omega⟩
  dsimp only at F
  rw [← Nat.mod_mul, ← Nat.mod_mul] at F
  exact F H2520

lemma exact_upper {m : ℕ} (hm : m ≠ 0) : (sigma 1 m : ℚ) ≤
    (∏ p ∈ m.primeFactors, (p:ℚ)/(p-1:ℚ))*m := by
  refine sigma_upper hm _ ?_
  intro p h
  have two : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have pos : (0:ℚ) < p-1 := by linarith
  constructor
  · rw [le_div_iff₀ pos]; linarith
  · field_simp
    linarith

lemma ratio {x y : ℕ} (hx : 2 ≤ x) (h : x ≤ y) :
    (y:ℚ)/(y-1:ℚ) ≤ (x:ℚ)/(x-1:ℚ) := by
  have a : (2:ℚ) ≤ x := by exact_mod_cast hx
  have b : (x:ℚ) ≤ y := by exact_mod_cast h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma precise {n r p q : ℕ} (hn : 4998 < n) (he : Even n)
    (pa : (n-1).primeFactors = {3,5,7,r}) (pb : (n+1).primeFactors = {p,q})
    (hr : 11 ≤ r) (hp : 11 ≤ p) (pq : p < q)
    (eq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) :
    (7:ℚ)/2 ≤ 35/16 * (r/((r:ℚ)-1)) + p/((p:ℚ)-1) * ((min q 107:ℕ)/(((min q 107:ℕ):ℚ)-1)) := by
  have a := exact_upper (m:=n-1) (by omega)
  have b := exact_upper (m:=n+1) (by omega)
  rw [pa, prod_insert (by simp; omega), prod_insert (by simp; omega),
    prod_insert (by simp; omega), prod_singleton] at a
  rw [pb, prod_insert (by simp; omega), prod_singleton] at b
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at a
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_add] at a b
  let L : ℚ := 35/16 * (r/((r:ℚ)-1))
  let R : ℚ := p/((p:ℚ)-1) * ((min q 107:ℕ)/(((min q 107:ℕ):ℚ)-1))
  have p' : (11:ℚ) ≤ p := by exact_mod_cast hp
  have r' : (11:ℚ) ≤ r := by exact_mod_cast hr
  have hc : 11 ≤ min q 107 := by omega
  have ll : 2 ≤ L := by
    have rr : 1 ≤ (r:ℚ)/(r-1:ℚ) := by rw [le_div_iff₀ (by linarith)]; linarith
    unfold L
    linarith
  have rr : R ≤ 2 := by
    have f := ratio (x:=11) (by decide) hp
    have g := ratio (x:=11) (by decide) hc
    have s := mul_le_mul f g (div_nonneg (by positivity)
      (by have : (11:ℚ) ≤ (min q 107 : ℕ) := (by exact_mod_cast hc); linarith)) (by norm_num)
    exact s.trans (by norm_num)
  have a1 : (sigma 1 (n-1):ℚ) ≤ L*(n-1:ℚ) := by
    unfold L
    linarith only [a]
  have b1 : (sigma 1 (n+1):ℚ) ≤ R*((n:ℚ)+1) := by
    refine b.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (ratio (by omega) (min_le_left _ _))
      (div_nonneg (by positivity) (by linarith))
  have low := sigma_double (by omega : 0<n) he
  rw [← eq] at low
  have lowQ : 7*(n:ℚ) ≤ 2*((sigma 1 (n-1):ℚ)+sigma 1 (n+1)) := by exact_mod_cast low
  change (7:ℚ)/2 ≤ L + R
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<n by positivity)
  linarith only [lowQ,a1,b1,ll,rr]

lemma factor_pair {B p q : ℕ} (hB : B ≠ 0) (pb : B.primeFactors = {p,q}) (h : p < q) :
    ∃ i j : ℕ, p^(i+1)*q^(j+1) = B := by
  have P : p ∈ B.primeFactors := by simp [pb]
  have Q : q ∈ B.primeFactors := by simp [pb]
  have hp := (Nat.prime_of_mem_primeFactors P).factorization_pos_of_dvd hB (Nat.dvd_of_mem_primeFactors P)
  have hq := (Nat.prime_of_mem_primeFactors Q).factorization_pos_of_dvd hB (Nat.dvd_of_mem_primeFactors Q)
  refine ⟨B.factorization p-1,B.factorization q-1,?_⟩
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hB).symm
  rw [pb, prod_insert (by simp; omega), prod_singleton, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]

set_option maxHeartbeats 1500000 in
lemma cycle_test : ∀ p ∈ Icc 11 106, Nat.Prime p →
    p^(12+1)%420 = p%420 ∧ p^(60+1)%11 = p%11 ∧ p^(60+1)%13 = p%13 := by
  decide +kernel

lemma sieve {A r p q : ℕ} (ha : A ≠ 0) (ha4 : A%4=1)
    (pa : A.primeFactors = {3,5,7,r}) (pb : (A+2).primeFactors = {p,q})
    (hr : r ∈ ({11,13,17,19} : Finset ℕ)) (hp : p ∈ ({11,13,17,19} : Finset ℕ))
    (pq : p < q) (rp : r ≠ p) (rq : r ≠ q)
    (weight : (7:ℚ)/2 ≤ 35/16 * (r/((r:ℚ)-1)) + p/((p:ℚ)-1) * ((min q 107:ℕ)/(((min q 107:ℕ):ℚ)-1))) :
    False := by
  have pbd : 11 ≤ p := by simp only [mem_insert, mem_singleton] at hp; omega
  have rbd : r ≤ 19 := by simp only [mem_insert, mem_singleton] at hr; omega
  have P := Nat.prime_of_mem_primeFactors (n:=A+2) (p:=p) (by simp [pb])
  have Q := Nat.prime_of_mem_primeFactors (n:=A+2) (p:=q) (by simp [pb])
  have ct : Nat.Prime (min q 107) := by
    rcases le_total q 107 with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; decide
  have pb' : p ≤ 19 := by simp only [mem_insert, mem_singleton] at hp; omega
  obtain ⟨qlt,F⟩ := squeeze r hr p hp rp (min q 107) (mem_Icc.mpr (by omega))
    (by omega) (by omega) ct weight
  rw [min_eq_left (show q ≤ 107 by omega)] at F
  obtain ⟨u,v,w⟩ := cycle_test p (mem_Icc.mpr (by omega)) P
  obtain ⟨u',v',w'⟩ := cycle_test q (mem_Icc.mpr (by omega)) Q
  obtain ⟨i,j,hb⟩ := factor_pair (by omega) pb pq
  have dm (x : ℕ) (hx : x ∈ ({3,5,7,r} : Finset ℕ)) : x ∣ A :=
    Nat.dvd_of_mem_primeFactors (by rw [pa]; exact hx)
  have h0 : (p^(i%12+1)*q^(j%12+1))%420 = 107 := by
    rw [product_period u u', hb]
    have := dm 3 (by simp)
    have := dm 5 (by simp)
    have := dm 7 (by simp)
    omega
  have dr := dm r (by simp)
  have h1 (e : r=11) : (p^(i%60+1)*q^(j%60+1))%11 = 2 := by
    rw [product_period v v', hb]
    subst r
    omega
  have h2 (e : r=13) : (p^(i%60+1)*q^(j%60+1))%13 = 2 := by
    rw [product_period w w', hb]
    subst r
    omega
  have G := F ⟨i%12,by omega⟩ ⟨j%12,by omega⟩ h0 ⟨i/12%5,by omega⟩ ⟨j/12%5,by omega⟩
  dsimp only at G
  rw [← Nat.mod_mul, ← Nat.mod_mul] at G
  obtain ⟨rfl,choice⟩ := G h1 h2
  exact exclude ha ha4 pa hb h0 (h1 rfl) choice

lemma odd_scale {n p : ℕ} (he : Even n) (hp : Nat.Prime p) (dv : p ∣ n)
    (ne : p ≠ 2) : 4*p ∣ 2*n := by
  have cop : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr (hp.odd_of_ne_two ne).not_two_dvd_nat
  have b := cop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) dv
  simpa only [← mul_assoc, show 2*2=4 by decide] using Nat.mul_dvd_mul_left 2 b

lemma center {n : ℕ} (hn : 4998<n) (he : Even n)
    (hx : (n-1).primeFactors.card≤4) (hy : (n+1).primeFactors.card≤4)
    (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    n%4 = 2 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ n → p=2 ∨ 23 ≤ p) ∧
    (3 ∣ n-1 ∨ 3 ∣ n+1) ∧ (5 ∣ n-1 ∨ 5 ∣ n+1) ∧ (7 ∣ n-1 ∨ 7 ∣ n+1) := by
  obtain ⟨a,b,c,d,hU⟩ := access hn he hx hy eq
  have W := cap4 _ a _ b c d
  obtain ⟨t,f,g⟩ := W.2 hU
  have get (d : ℕ) {A B : Finset ℕ}
      (h : d ∈ (n-1).primeFactors ∩ A ∨ d ∈ (n+1).primeFactors ∩ B) :
      d ∣ n-1 ∨ d ∣ n+1 :=
    h.imp (fun e => Nat.dvd_of_mem_primeFactors (mem_inter.mp e).1)
      (fun e => Nat.dvd_of_mem_primeFactors (mem_inter.mp e).1)
  refine ⟨?_,?_,get _ t,get _ f,get _ g⟩
  · have ev := even_iff_two_dvd.mp he
    by_contra ng
    have H := scale hn he hx hy eq W.1 (d:=8) (by omega)
    exact (by decide +kernel : ¬ 9998*(sigma 1 8:ℚ) ≤ 5000*8*(3677/1000)) H
  · intro p hp dv
    by_contra! h
    have T : ∀ p ∈ Icc 3 22, Nat.Prime p →
        ¬ 9998*(sigma 1 (4*p):ℚ) ≤ 5000*(4*(p:ℚ))*(3677/1000) := by decide +kernel
    have HH := scale hn he hx hy eq W.1 (odd_scale he hp dv h.1)
    push_cast at HH
    exact T p (mem_Icc.mpr (by have := hp.two_le; omega)) hp HH

lemma ordered {S : Finset ℕ} (c : S.card=2) : ∃ p q, p<q ∧ S={p,q} := by
  obtain ⟨p,q,d,rfl⟩ := card_eq_two.mp c
  rcases Nat.lt_or_gt_of_ne d with l|l
  · exact ⟨p,q,l,rfl⟩
  · exact ⟨q,p,l,by ext; simp [or_comm]⟩

set_option maxHeartbeats 1300000 in
/-- The smaller neighbour has four prime factors. A second neighbour
with just two would have to belong to one of the forbidden square classes. -/
lemma two_impossible {n : ℕ} (hn : 4998<n) (he : Even n)
    (hx : (n-1).primeFactors.card=4) (hy : (n+1).primeFactors.card=2) :
    sigma 1 (n-1)+sigma 1 (n+1) ≠ sigma 1 (2*n) := by
  intro eq
  have c4 := (center hn he hx.le (by omega) eq).1
  obtain ⟨a,b,c,d,hU⟩ := access hn he hx.le hy.le eq
  obtain ⟨⟨r,hr,u⟩,v⟩ := (cap2 _ a _ b c d).2 hU
  have ra : 11 ≤ r := by simp only [mem_insert, mem_singleton] at hr; omega
  have pa : (n-1).primeFactors = {3,5,7,r} := by
    refine Eq.trans (eq_of_subset_of_card_le inter_subset_left ?_).symm u
    rw [u,hx]
    simp [show 3≠r by omega, show 5≠r by omega, show 7≠r by omega]
  obtain ⟨p,q,pq,pb⟩ := ordered hy
  have P : p ∈ (n+1).primeFactors := by simp [pb]
  have Q : q ∈ (n+1).primeFactors := by simp [pb]
  have pr := Nat.prime_of_mem_primeFactors P
  have pp := Nat.dvd_of_mem_primeFactors P
  have qq := Nat.dvd_of_mem_primeFactors Q
  have h3 := Nat.dvd_of_mem_primeFactors (p:=3) (n:=n-1) (by simp [pa])
  have h5 := Nat.dvd_of_mem_primeFactors (p:=5) (n:=n-1) (by simp [pa])
  have h7 := Nat.dvd_of_mem_primeFactors (p:=7) (n:=n-1) (by simp [pa])
  have hR := Nat.dvd_of_mem_primeFactors (p:=r) (n:=n-1) (by simp [pa])
  have rne : r ≠ p ∧ r ≠ q := by
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> constructor <;> intro e <;> subst_vars <;> omega
  obtain ⟨t,ht⟩ := card_pos.mp v
  obtain ⟨tp,ts⟩ := mem_inter.mp ht
  rw [pb] at tp
  simp only [mem_insert, mem_singleton] at tp ts
  have pbd : p ≤ 19 := by omega
  have ev := even_iff_two_dvd.mp he
  have hp : p ∈ ({11,13,17,19} : Finset ℕ) := by
    by_contra h
    interval_cases p <;> first | contradiction | omega
  have pl : 11 ≤ p := by simp only [mem_insert, mem_singleton] at hp; omega
  have W := precise hn he pa pb ra pl pq eq
  have shift : n-1+2=n+1 := by omega
  exact sieve (A:=n-1) (p:=p) (q:=q) (r:=r) (by omega) (by omega) pa (by rwa [shift]) hr hp pq rne.1 rne.2 W

/-- Unconditional exclusion of the entire 4+at-most-2 range. -/
theorem at_least_three {n : ℕ} (hn : 4998<n) (he : Even n)
    (hx : (n-1).primeFactors.card=4) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    3 ≤ (n+1).primeFactors.card := by
  by_contra! h
  by_cases t : (n+1).primeFactors.card=2
  · exact two_impossible hn he hx t eq
  obtain ⟨a,b,c,d,hU⟩ := access hn he hx.le (show (n+1).primeFactors.card≤1 by omega) eq
  exact (cap1 _ a _ b c d).2 hU

/-- If the entire small triple were on the right, its square class
modulo 4,11,13 could not give 2 at either of the remaining primes. -/
lemma reverse_triple {B : ℕ} (hB : B ≠ 0) (f : B.primeFactors = {3,5,7})
    (c4 : B%4 = 3) (c11 : B%11 = 2) (c13 : B%13 = 2)
    (c : B%17 = 2 ∨ B%19 = 2) : False := by
  obtain ⟨z,hz,x,hx⟩ := square_part hB
  rw [f] at hz
  have check : ∀ z ∈ (({3,5,7} : Finset ℕ).powerset.image (fun s => ∏ i ∈ s, i)),
      (∃ a : Fin 4, (z*a.val^2)%4 = 3) →
      (∃ a : Fin 11, (z*a.val^2)%11 = 2) →
      (∃ a : Fin 13, (z*a.val^2)%13 = 2) →
      ((∃ a : Fin 17, (z*a.val^2)%17 = 2) ∨ (∃ a : Fin 19, (z*a.val^2)%19 = 2)) → False := by
    decide +kernel
  have witness (m r : ℕ) (hm : 0 < m) (hr : B%m=r) :
      ∃ a : Fin m, (z*a.val^2)%m=r := by
    refine ⟨⟨x%m,Nat.mod_lt _ hm⟩,?_⟩
    rw [← hr,hx]
    exact Nat.ModEq.mul_left z ((show x%m ≡ x [MOD m] from Nat.mod_mod x m).pow 2)
  exact check z hz (witness _ _ (by decide) c4) (witness _ _ (by decide) c11)
    (witness _ _ (by decide) c13) (c.imp (witness _ _ (by decide)) (witness _ _ (by decide)))

lemma no_triple {n : ℕ} (hn : 4998<n) (e4 : n%4=2) (hy : (n+1).primeFactors.card=3)
    (u : 3 ∈ (n+1).primeFactors) (v : 5 ∈ (n+1).primeFactors) (w : 7 ∈ (n+1).primeFactors)
    (d11 : 11 ∣ n-1) (d13 : 13 ∣ n-1) (ds : 17 ∣ n-1 ∨ 19 ∣ n-1) : False := by
  have P : (n+1).primeFactors = {3,5,7} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [hy]; decide)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have shift : n+1-2 = n-1 := by clear ds d11 d13; omega
  have res (m : ℕ) (hm : 2 < m) (dv : m ∣ n-1) : (n+1)%m = 2 := by
    rw [← shift] at dv
    have H := (Nat.modEq_iff_dvd' (show 2 ≤ n+1 by clear ds d11 d13; omega)).mpr dv
    exact (show (n+1)%m = 2%m from H.symm).trans (Nat.mod_eq_of_lt hm)
  exact reverse_triple (Nat.succ_ne_zero n) P (by clear ds d11 d13; omega) (res 11 (by decide) d11)
    (res 13 (by decide) d13) (ds.imp (res 17 (by decide)) (res 19 (by decide)))

set_option maxHeartbeats 1500000 in
lemma narrow {n : ℕ} (hn : 4998<n) (he : Even n)
    (hx : (n-1).primeFactors.card=4) (hy : (n+1).primeFactors.card=3)
    (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    15 ∣ n-1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ n → p=2 ∨ 29 ≤ p) := by
  obtain ⟨a,b,c,d,hU⟩ := access hn he hx.le hy.le eq
  have W := cap3 _ a _ b c d
  constructor
  · rcases (W.2 hU).1 with ⟨u,v⟩|⟨u,v,w,e,f,g⟩
    · have h3 := Nat.dvd_of_mem_primeFactors (mem_inter.mp u).1
      have h5 := Nat.dvd_of_mem_primeFactors (mem_inter.mp v).1
      omega
    · have h11 := Nat.dvd_of_mem_primeFactors (mem_inter.mp e).1
      have h13 := Nat.dvd_of_mem_primeFactors (mem_inter.mp f).1
      have e4 := (center hn he hx.le (by omega) eq).1
      exact False.elim (no_triple hn e4 hy (mem_inter.mp u).1 (mem_inter.mp v).1
        (mem_inter.mp w).1 h11 h13 (g.imp
          (fun h => Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1)
          (fun h => Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1)))
  · intro p hp dv
    by_contra! h
    have T : ∀ p ∈ Icc 3 28, Nat.Prime p →
        ¬ 9998*(sigma 1 (4*p):ℚ) ≤ 5000*(4*(p:ℚ))*(3622/1000) := by decide +kernel
    have HH := scale hn he hx.le hy.le eq W.1 (odd_scale he hp dv h.1)
    push_cast at HH
    exact T p (mem_Icc.mpr (by have := hp.two_le; omega)) hp HH

/-- Only the 15-divisible predecessor remains for a three-prime successor. -/
def H1 : Prop := ∀ n : ℕ, 4998 < n → Even n → (n-1).primeFactors.card = 4 →
  (n+1).primeFactors.card = 3 → n%4 = 2 → 15 ∣ n-1 → (7 ∣ n-1 ∨ 7 ∣ n+1) →
  (∀ p : ℕ, Nat.Prime p → p ∣ n → p=2 ∨ 29 ≤ p) →
  sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

/-- In the balanced case each of 3, 5 and 7 must divide one neighbour. -/
def H2 : Prop := ∀ n : ℕ, 4998 < n → Even n → (n-1).primeFactors.card = 4 →
  (n+1).primeFactors.card = 4 → n%4 = 2 → (3 ∣ n-1 ∨ 3 ∣ n+1) →
  (5 ∣ n-1 ∨ 5 ∣ n+1) → (7 ∣ n-1 ∨ 7 ∣ n+1) →
  (∀ p : ℕ, Nat.Prime p → p ∣ n → p=2 ∨ 23 ≤ p) →
  sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

/-- Larger successor supports. -/
def H3 : Prop := ∀ n : ℕ, 4998 < n → Even n → (n-1).primeFactors.card = 4 →
  5 ≤ (n+1).primeFactors.card →
  sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067730_R1_H1_R2.H1 := by
  intro h1 h2 h3 n hn he hx eq
  by_cases large : 5 ≤ (n+1).primeFactors.card
  · exact h3 n hn he hx large eq
  have h := at_least_three hn he hx eq
  obtain ⟨e4,p,a,b,c⟩ := center hn he hx.le (by omega) eq
  by_cases t : (n+1).primeFactors.card = 3
  · obtain ⟨d,r⟩ := narrow hn he hx t eq
    exact h1 n hn he hx t e4 d c r eq
  exact h2 n hn he hx (by omega) e4 a b c p eq

end OMA.R_oeis_a067730_R1_H1_R2_H1_R1
