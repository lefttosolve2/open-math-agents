import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1
-- Credit: @para1lel

/-!
If 8191 is absent, the known paths and a finite list of further possible
roots account for nearly the entire product. Partition the remaining roots
by the exponent of 41 in their successors and bound each geometric tail.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
namespace Force8191

/-- The bound on the product along a path starting at c. The first six
entries use known links. In particular 3301 is assigned to 13 rather than 127. -/
private def standard (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
private def initial (c k : ℕ) : ℚ := (1+1/(c : ℚ))*standard (k*c-1)
private def weight (c : ℕ) : ℚ :=
  if c = 3 then (1+1/3)*(1+1/5)
  else if c = 5 then 1+1/5
  else if c = 7 then (1+1/7)*((1+1/13)*initial 3301 8)
  else if c = 13 then (1+1/13)*initial 3301 8
  else if c = 127 then 1+1/127
  else if c = 163 then (1+1/163)*initial 1303 128
  else if c = 1303 then initial 1303 128
  else if c = 3301 then initial 3301 8
  else if c = 3361 then initial 3361 256
  else if c = 41983 then initial 41983 32
  else if c = 131071 then initial 131071 16
  else standard c

private def special : List ℕ := [3,5,7,13,127,163,1303,3301,3361,41983,131071]

private lemma ordinary (p : ℕ) (h : p ∉ special) : weight p = standard p := by
  simp only [special,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  unfold weight
  repeat' first | rw [if_neg (by tauto)]

private lemma weights {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ standard p := by
  by_cases h : p ∈ special
  · exact (by decide +kernel : ∀ c ∈ special, 1+1/(c:ℚ) ≤ weight c ∧ weight c ≤ standard c) p h
  rw [ordinary p h]
  exact ⟨one_add_le_B hp.two_le,le_rfl⟩

/-- A prime link from c to p has p+1=c*k. If c is the least eligible
factor and k is small, only 2 and 41 may divide k. -/
private def allowed (c k : ℕ) : Prop :=
  (c = 1303 ∧ k = 128) ∨ (c = 3301 ∧ k = 8) ∨ (c = 3361 ∧ k = 256) ∨
  (c = 41983 ∧ k = 32) ∨ (c = 131071 ∧ k = 16)

private def widths : List (ℕ × ℕ) := [(1303,128),(3301,8),(3361,256),(41983,32),(131071,16)]

private def divisors : List ℕ := [2,3,5,7,11,13,17,29,31,67,103,131,163]

private lemma composite {p : ℕ} (hp : p.Prime)
    (test : ∃ d ∈ divisors, d ∣ p ∧ 1 < d ∧ d < p) : False := by
  obtain ⟨d,_,dv,lo,hi⟩ := test
  rcases hp.eq_one_or_self_of_dvd d dv with rfl | rfl <;> omega

private lemma width {p c k : ℕ} (pp : p.Prime) (dv : c ∣ p+1)
    (small : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({41} : Finset ℕ) → r ∣ p+1 → c ≤ r)
    (pair : allowed c k) : k*c ≤ p+1 := by
  have tab : (c,k) ∈ widths := by
    simp only [widths,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    exact pair
  have bounds : 1303 ≤ c ∧ k ≤ 256 := by
    unfold allowed at pair
    omega
  obtain ⟨m,e⟩ := dv
  by_contra! lt
  rw [e,mul_comm k] at lt
  have low := Nat.lt_of_mul_lt_mul_left lt
  have mpos : m ≠ 0 := by rintro rfl; simp at e
  obtain ⟨a,b,hm⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 41) mpos (by
    intro r pr nr dr
    by_contra bad
    have := small r pr nr (by simpa using bad) (dr.trans (e.symm ▸ dvd_mul_left m c))
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero mpos) dr
    omega)
  have ha : a < 8 := by
    by_contra! big
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) big
    have := Nat.le_mul_of_pos_right (2^a) (show 0 < 41^b by positivity)
    omega
  have hb : b < 2 := by
    by_contra! big
    have high := Nat.pow_le_pow_right (by decide : 0 < 41) big
    have := Nat.le_mul_of_pos_left (41^b) (show 0 < 2^a by positivity)
    omega
  have trial : ∀ t ∈ widths, ∀ i < 8, ∀ j < 2, 2^i*41^j < t.2 →
      let v := t.1 * (2^i*41^j)-1
      ∃ d ∈ divisors, d ∣ v ∧ 1 < d ∧ d < v := by decide +kernel
  have h := trial (c,k) tab a ha b hb (hm ▸ low)
  rw [hm] at e
  dsimp only at h
  rw [←e,Nat.add_sub_cancel] at h
  exact composite pp h

private def smallPrimes : List ℕ := [3,5,7,13,127,163,1303,3301,3361]
private def roots : List ℕ := [3,7,127,163,3361,41983,53791,131071,524287,671743]

private def screened (v : ℕ) : Prop :=
  v < 8000000 → v ≠ 8191 → (v ≤ 5641 → v ∈ smallPrimes) → v ∉ roots →
  ∃ d ∈ divisors, d ∣ v ∧ 1 < d ∧ d < v

private instance (v : ℕ) : Decidable (screened v) := by unfold screened; infer_instance

private lemma root_large {p i j : ℕ} (hp : p.Prime) (neq : p ≠ 8191)
    (lo : p ≤ 5641 → p ∈ smallPrimes) (nr : p ∉ roots) (e : p+1 = 2^i * 41^j)
    (hj : j < 4) : 8000000 ≤ p := by
  by_contra! bad
  have hi : i < 23 := by
    by_contra! le
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have := Nat.le_mul_of_pos_right (2^i) (show 0 < 41^j by positivity)
    omega
  have cert : ∀ b < 4, ∀ a < 23, screened (2^a * 41^b-1) := by decide +kernel
  have h := cert j hj i hi
  rw [←e,Nat.add_sub_cancel] at h
  exact composite hp (h bad neq lo nr)

private def cost : ℕ → ℚ := fun j =>
  if j = 4 then 41^4 / ((41:ℚ)^4 - 3) else (↑(8000000:ℕ)+1) / (↑(8000000:ℕ)-3)

private lemma leftover (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ T, ∃ i j : ℕ, p+1 = 2^i * 41^j)
    (large : ∀ p ∈ T, ∀ i j : ℕ, p+1 = 2^i * 41^j → j < 4 → 8000000 ≤ p) :
    ∏ p ∈ T, weight p ≤ ∏ j ∈ range 5, cost j := by
  choose! A B eq using form
  let f := fun p => min (B p) 4
  have link : ∀ p ∈ T, f p ∈ range 5 := fun p _ => mem_range.mpr (by dsimp [f]; omega)
  apply le_trans (b := ∏ p ∈ T, standard p)
  · apply prod_le_prod _ (fun p hp => (weights (hT p hp).1).2)
    exact fun p hp => (by positivity : 0 ≤ (1+1/(p:ℚ))).trans (weights (hT p hp).1).1
  rw [←prod_fiberwise_of_maps_to (g := f) (t := range 5) link]
  apply prod_le_prod
  · intro j _
    exact prod_nonneg fun p hp => B_nonneg (le_trans (by decide : 1 ≤ 2)
      (hT p (mem_filter.mp hp).1).1.two_le)
  intro j hj
  let Q := T.filter (fun p => f p = j)
  by_cases h : j = 4
  · rw [cost,if_pos h]
    apply zleaf_bound (z := 41) (by decide) 4 (by decide)
    intro p hp
    obtain ⟨pt,hf⟩ := mem_filter.mp hp
    have e := eq p pt
    refine ⟨A p,B p,?_,by dsimp [f] at hf; omega,e⟩
    by_contra! neg
    rw [show A p = 0 by omega,pow_zero,one_mul] at e
    have odd := (hT p pt).1.odd_of_ne_two (hT p pt).2
    have : Odd ((41:ℕ)^(B p)) := (show Odd (41:ℕ) by decide).pow
    rw [←e] at this
    rw [Nat.odd_iff] at odd this
    omega
  rw [cost,if_neg h]
  have same (p : ℕ) (hp : p ∈ Q) : p+1 = 2^(A p) * 41^j := by
    obtain ⟨pt,hf⟩ := mem_filter.mp hp
    dsimp [f] at hf
    rw [eq p pt,show B p = j by omega]
  apply tail_bound Q.card Q 8000000 rfl (by decide)
  · exact fun p hp => large p (mem_filter.mp hp).1 _ _ (same p hp) (by rw [mem_range] at hj; omega)
  intro p hp q hq lt
  have ap : A p < A q := by
    by_contra! bad
    have k := Nat.mul_le_mul_right (41^j) (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
    rw [←same p hp,←same q hq] at k
    omega
  have k := Nat.mul_le_mul_right (41^j) (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show A p+1 ≤ A q from ap))
  rw [←same q hq,pow_succ',mul_assoc,←same p hp] at k
  omega

private lemma root_bound (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({41} : Finset ℕ))
    (missing : 8191 ∉ L) (low : ∀ p ∈ L, p ≤ 5641 → p ∈ smallPrimes) :
    ∏ p ∈ L, weight p ≤ (199999 / 100000 : ℚ) := by
  let T := L \ roots.toFinset
  have sub (p) (hp : p ∈ T) := (mem_sdiff.mp hp).1
  have hr (p) (hp : p ∈ T) : p ∉ roots := fun h =>
    (mem_sdiff.mp hp).2 (List.mem_toFinset.mpr h)
  have left := leftover T (fun p hp => hL p (sub p hp))
    (fun p hp => two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc n2 d => mem_singleton.mp (form p (sub p hp) c hc n2 d)))
    (fun p hp i j e hj => root_large (hL p (sub p hp)).1
      (fun he => missing (he ▸ sub p hp)) (low p (sub p hp)) (hr p hp) e hj)
  have pos (p : ℕ) (hp : p ∈ L) : 0 ≤ weight p :=
    (by positivity : 0 ≤ 1+1/(p:ℚ)).trans (weights (hL p hp).1).1
  have rp : ∀ p ∈ roots.toFinset, (1 : ℚ) ≤ weight p := by decide +kernel
  have rr : ∏ p ∈ L ∩ roots.toFinset, weight p ≤ ∏ p ∈ roots.toFinset, weight p := by
    apply prod_le_prod_of_subset_of_one_le inter_subset_right
    · exact fun p hp => pos p (mem_inter.mp hp).1
    · exact fun p hp _ => rp p hp
  rw [←prod_inter_mul_prod_sdiff L roots.toFinset]
  refine (mul_le_mul rr left (prod_nonneg (fun p hp => pos p (sub p hp)))
    (prod_nonneg (fun p hp => zero_le_one.trans (rp p hp)))).trans ?_
  decide +kernel

private lemma weighted_link {p c k : ℕ} (pp : p.Prime) (dv : c ∣ p+1)
    (small : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({41} : Finset ℕ) → r ∣ p+1 → c ≤ r)
    (pair : allowed c k) (eq : weight c = initial c k) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have h := width pp dv small pair
  have lo : 2 ≤ k*c-1 := by
    unfold allowed at pair
    rcases pair with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  rw [eq,initial]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (weights pp).2.trans (B_anti lo (by omega))

private lemma abundance {P : Finset ℕ} {a e : ℕ} (ha : 64 ≤ a) (he : 6 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+41^e)*(∏ p∈P,(p+1)) = 2^(a+1)*41^e*∏ p∈P,p)
    (five : 5 ∣ 2^a+1) (m13 : 13 ∈ P) (m1303 : 1303 ∈ P) (m3301 : 3301 ∈ P)
    (missing : 8191 ∉ P) (low : ∀ p ∈ P, p ≤ 5641 → p ∈ smallPrimes) : False := by
  have key := prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 41)
  obtain ⟨_,seed,unique,used,_,_,_,_⟩ := facts hP key E
  have m5 := seed 5 (by norm_num) (by decide) (by decide) five
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({41} : Finset ℕ) → r ∣ p+1 → c ≤ r) →
      weight c ≠ standard c → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hp c _ dv small nonstd
    have sp : c ∈ special := by_contra fun h => nonstd (ordinary c h)
    simp only [special,List.mem_cons,List.not_mem_nil,or_false] at sp
    rcases sp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) p hp 5 m5 dv (by decide)
      subst p
      exact le_rfl
    · exact (used 5 (by norm_num) (by decide) (by decide) five p hp dv).elim
    · have eq := unique 7 (by norm_num) (by decide) (by decide) p hp 13 m13 dv (by decide)
      subst p
      exact le_rfl
    · have eq := unique 13 (by norm_num) (by decide) (by decide) p hp 3301 m3301 dv (by decide)
      subst p
      exact le_rfl
    · have eq := unique 127 (by norm_num) (by decide) (by decide) p hp 3301 m3301 dv (by decide)
      subst p
      exact (by decide : ¬127 ≤ (13:ℕ))
        (small 13 (by norm_num) (by decide) (by decide) (by decide)) |>.elim
    · have eq := unique 163 (by norm_num) (by decide) (by decide) p hp 1303 m1303 dv (by decide)
      subst p
      exact le_rfl
    · exact weighted_link (k:=128) (hP p hp).1 dv small (by unfold allowed; decide) rfl
    · exact weighted_link (k:=8) (hP p hp).1 dv small (by unfold allowed; decide) rfl
    · exact weighted_link (k:=256) (hP p hp).1 dv small (by unfold allowed; decide) rfl
    · exact weighted_link (k:=32) (hP p hp).1 dv small (by unfold allowed; decide) rfl
    · exact weighted_link (k:=16) (hP p hp).1 dv small (by unfold allowed; decide) rfl
  obtain ⟨L,sub,form,h⟩ := master_gen hP key (by positivity) E weight
    (fun p hp => weights (hP p hp).1) step
  have total := root_bound L (fun p hp => hP p (sub hp)) form
    (fun hm => missing (sub hm)) (fun p hp => low p (sub hp))
  have smallBinary : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^64 := by
    gcongr
    norm_num
  have smallOdd : ((↑(1+41^e:ℕ):ℚ)/↑(41^e:ℕ)) ≤ 1+1/(41:ℚ)^6 := by
    push_cast
    rw [add_comm,add_div,div_self (by positivity)]
    gcongr
    norm_num
  have nonneg : 0 ≤ ∏ q ∈ L, weight q := prod_nonneg fun q hq =>
    (by positivity : 0 ≤ 1+1/(q:ℚ)).trans (weights (hP q (sub hq)).1).1
  have hle := mul_le_mul (mul_le_mul smallBinary smallOdd (by positivity) (by positivity))
    total nonneg (by positivity)
  exact (by norm_num : ¬(2:ℚ) ≤ (1+1/(2:ℚ)^64)*(1+1/(41:ℚ)^6)*(199999/100000)) (h.trans hle)

end Force8191

open Force8191

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn hs ha a64 de h13 _ _ h1303 h3301 _ low
  by_contra missing
  obtain ⟨h41n,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hp : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h41n,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hp (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he : 6 ≤ n.factorization 41 := le_trans (by decide : 6 ≤ 1048576)
    (Nat.le_of_dvd ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' h41n) de)
  refine abundance a64 he hP E (five_dvd_two_pow_add_one ha) ?_ ?_ ?_ ?_ ?_
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
      ⟨by norm_num,h13,hn.2.ne'⟩⟩,by decide⟩
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
      ⟨by norm_num,h1303,hn.2.ne'⟩⟩,by decide⟩
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
      ⟨by norm_num,h3301,hn.2.ne'⟩⟩,by decide⟩
  · intro h
    exact missing (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1))
  · intro p h le
    obtain ⟨pe,n41⟩ := mem_filter.mp h
    obtain ⟨n2,x⟩ := mem_erase.mp pe
    exact low p (Nat.prime_of_mem_primeFactors x) (Nat.dvd_of_mem_primeFactors x) le n2
      (by simpa only [mem_singleton] using n41)
