import OMAReductions.R_oeis_a391906_R1

/-! # Completed prime rows and growth of their convergent numerators

Each Euclidean block gives an exact update for the convergent numerator.
Its logarithm differs from the log denominator sum by at most log 2 per
block, plus the bounded initial correction. The average log denominator
diverges. A length estimate for each block also controls the ratio of
successive row endpoints.
-/

namespace A391906Prefix
open OMA.S_oeis_a391906
open scoped List

def primeRow (q : ℕ) : List ℕ :=
  ((List.range q).filter Nat.Prime).flatMap (quotients q)

noncomputable def rowEnd (j : ℕ) : ℕ :=
  (coefficientsThrough (Nat.nth Nat.Prime j)).length

theorem coefficients_succ (b : ℕ) :
    coefficientsThrough (b+1) = coefficientsThrough b ++
      (if Nat.Prime (b+1) then primeRow (b+1) else []) := by
  unfold coefficientsThrough primeRow
  rw [List.range_succ (n := b+1),List.filter_append,List.flatMap_append]
  by_cases hp : (b+1).Prime <;> simp [hp]

theorem coefficients_prefix {x y : ℕ} (h : x ≤ y) :
    coefficientsThrough x <+: coefficientsThrough y := by
  induction y, h using Nat.le_induction with
  | base => exact ⟨[],List.append_nil _⟩
  | succ n _ ih =>
    rw [coefficients_succ]
    exact ih.trans ⟨_,rfl⟩

theorem positive_quotients (q p : ℕ) (h : p ≤ q) (d : ℕ) (hd : d ∈ quotients q p) : 0 < d := by
  induction p using Nat.strong_induction_on generalizing q d with
  | h p ih =>
    rw [quotients] at hd
    split at hd
    · simp at hd
    · rename_i hp
      rcases List.mem_cons.mp hd with rfl|hg
      · exact Nat.div_pos h (Nat.pos_of_ne_zero hp)
      · have hm := Nat.mod_lt q (Nat.pos_of_ne_zero hp)
        exact ih _ hm _ hm.le _ hg

theorem coefficients_positive {b c : ℕ} (hc : c ∈ coefficientsThrough b) : 0 < c := by
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hc
  obtain ⟨p,hp,hd⟩ := List.mem_flatMap.mp hq
  exact positive_quotients q p (List.mem_range.mp (List.mem_filter.mp hp).1).le c hd

private theorem primeRow_nonempty {q : ℕ} (hq : 2 < q) : 0 < (primeRow q).length := by
  apply List.length_pos_iff_exists_mem.mpr
  refine ⟨q/2,List.mem_flatMap.mpr ⟨2, List.mem_filter.mpr ⟨List.mem_range.mpr hq,by decide⟩, ?_⟩⟩
  rw [quotients]
  simp

theorem rowEnd_strictMono : StrictMono rowEnd := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hnext : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  obtain ⟨b, hb⟩ : ∃ b, Nat.nth Nat.Prime (n+1) = b+1 := ⟨_,(Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hp : (Nat.nth Nat.Prime (n+1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n+1)
  have htwo : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime n := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.zero_le n)
  rw [Nat.nth_prime_zero_eq_two] at htwo
  rw [hb] at hnext hp
  have hprefix := (coefficients_prefix (show Nat.nth Nat.Prime n ≤ b by omega)).length_le
  have hpos := primeRow_nonempty (q:=b+1) (by omega)
  dsimp [rowEnd]
  rw [hb,coefficients_succ,if_pos hp,List.length_append]
  omega

theorem cutoff_sufficient (n : ℕ) : n ≤ rowEnd n := rowEnd_strictMono.id_le n

/-- The declared cutoff gives exactly the same prefix as any later prime-row cutoff. -/
theorem prefix_stable {n j : ℕ} (h : n ≤ j) :
    (coefficientsThrough (Nat.nth Nat.Prime j)).take n =
      (coefficientsThrough (Nat.nth Nat.Prime n)).take n := by
  obtain ⟨tail,ht⟩ := coefficients_prefix (Nat.nth_monotone Nat.infinite_setOfPred_prime h)
  rw [← ht]
  exact List.take_append_of_le_length (cutoff_sufficient n)

private theorem numerator_prefix {u v : List ℕ} (H : u <+: v)
    (pos : ∀ d ∈ v, 0 < d) : convergentNumerator u ≤ convergentNumerator v := by
  obtain ⟨tail,rfl⟩ := H
  let step := fun (s : ℕ × ℕ) (c : ℕ) => (s.2,c*s.2+s.1)
  have grow (l : List ℕ) (h : ∀ d ∈ l, 0 < d) (s : ℕ × ℕ) :
      s.2 ≤ (l.foldl step s).2 := by
    induction l generalizing s with
    | nil => rfl
    | cons d l ih =>
      have hd := h d (by simp)
      have hle := Nat.mul_le_mul_right s.2 hd
      refine le_trans (b := (step s d).2) ?_ (ih (fun e he => h e (by simp [he])) (step s d))
      dsimp [step]
      omega
  unfold convergentNumerator
  rw [List.foldl_append]
  exact grow tail (fun d hd => pos d (List.mem_append_right _ hd)) _

theorem a_monotone : Monotone a := by
  intro m n h
  unfold a
  rw [← prefix_stable h]
  exact numerator_prefix (List.take_prefix_take_left h) (fun _ hd =>
    coefficients_positive (List.mem_of_mem_take hd))

/-- At the exact length of a row prefix, the registered term is the whole folded numerator. -/
theorem row_endpoint (j : ℕ) :
    a (rowEnd j) = convergentNumerator (coefficientsThrough (Nat.nth Nat.Prime j)) := by
  have hp := coefficients_prefix (Nat.nth_monotone Nat.infinite_setOfPred_prime (cutoff_sufficient j))
  obtain ⟨tail, ht⟩ := hp
  unfold a
  rw [← ht]
  unfold rowEnd
  rw [List.take_append_of_le_length (le_refl _),List.take_of_length_le (le_refl _)]

end A391906Prefix

namespace A391906Prefix
open OMA.S_oeis_a391906

def digitStep (s : ℕ × ℕ) (d : ℕ) := (s.2, d*s.2+s.1)

theorem block_value (q p : ℕ) (u v : ℕ) :
    Nat.gcd q p * ((quotients q p).foldl digitStep (u,v)).2 = q*v + p*u := by
  induction p using Nat.strong_induction_on generalizing q u v with
  | h p ih =>
    rw [quotients]
    split
    · rename_i hp
      subst p
      simp
    · rename_i hp
      simp only [List.foldl_cons,digitStep]
      have hm := Nat.mod_lt q (Nat.pos_of_ne_zero hp)
      have he := ih (q%p) hm p v (q/p*v+u)
      rw [show Nat.gcd q p = Nat.gcd p (q%p) from (Nat.gcd_comm q p).trans ((Nat.gcd_rec p q).trans (Nat.gcd_comm _ _))] 
      rw [he]
      calc
        p * (q/p*v+u) + (q%p)*v = (p*(q/p) + q%p)*v + p*u := by ring
        _ = q*v+p*u := by rw [Nat.div_add_mod]

theorem fold_ordered (L : List ℕ) (hL : ∀ d ∈ L, 0 < d) (s : ℕ × ℕ) (hs : s.1 ≤ s.2) :
    (L.foldl digitStep s).1 ≤ (L.foldl digitStep s).2 := by
  induction L generalizing s with
  | nil => exact hs
  | cons d L ih =>
    apply ih (fun x hx => hL x (by simp [hx]))
    have hd := hL d (by simp)
    have hle := Nat.mul_le_mul_right s.2 hd
    dsimp [digitStep]
    omega

theorem block_bounds {q p u v : ℕ} (hcop : q.Coprime p) (hp : p ≤ q) (hu : u ≤ v) :
    q*v ≤ ((quotients q p).foldl digitStep (u,v)).2 ∧
      ((quotients q p).foldl digitStep (u,v)).2 ≤ 2*q*v := by
  have he := block_value q p u v
  rw [hcop.gcd_eq_one, one_mul] at he
  have hmul := Nat.mul_le_mul hp hu
  rw [Nat.mul_assoc]
  omega

end A391906Prefix

namespace A391906Prefix
open OMA.S_oeis_a391906

/-- Every two positive digits at least double the current second coordinate. -/
theorem fold_length_growth :
    ∀ (L : List ℕ), (∀ d ∈ L, 0 < d) → ∀ s : ℕ × ℕ,
      2^(L.length / 2) * s.2 ≤ (L.foldl digitStep s).2
  | [], _, s => by simp
  | [d], hd, s => by
    have hp := Nat.mul_le_mul_right s.2 (hd d (by simp))
    simp [digitStep] at *
    omega
  | d :: e :: L, h, s => by
    let next := digitStep (digitStep s d) e
    have h₁ := Nat.mul_le_mul_right s.2 (h d (by simp))
    have h₂ := Nat.mul_le_mul_right (d*s.2+s.1) (h e (by simp))
    have hg : 2*s.2 ≤ next.2 := by dsimp [next,digitStep]; omega
    have htail := fold_length_growth L (fun c hc => h c (by simp [hc])) next
    change 2^((L.length+1+1)/2) * s.2 ≤ (L.foldl digitStep next).2
    calc
      _ = 2^(L.length/2) * (2*s.2) := by
        rw [show (L.length+1+1)/2 = L.length/2+1 by omega,pow_succ]
        ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hg).trans htail

theorem block_length_le {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (hcop : q.Coprime p) :
    (quotients q p).length ≤ 2*Nat.log2 q+1 := by
  have h := fold_length_growth (quotients q p) (positive_quotients q p hp) (0,1)
  have hval := block_value q p 0 1
  simp [hcop.gcd_eq_one] at hval
  simp only [mul_one, hval] at h
  have hl := (Nat.le_log2 hq.ne').mpr h
  omega

end A391906Prefix

namespace A391906Prefix
open OMA.S_oeis_a391906

private theorem through_const {x y : ℕ} (h : x ≤ y)
    (hn : ∀ r, x < r → r ≤ y → ¬r.Prime) : coefficientsThrough y = coefficientsThrough x := by
  induction y, h using Nat.le_induction with
  | base => rfl
  | succ n hle ih =>
    rw [coefficients_succ,if_neg (hn _ (by omega) le_rfl),List.append_nil]
    exact ih (fun r hl hr => hn r hl (by omega))

theorem next_row (j : ℕ) :
    coefficientsThrough (Nat.nth Nat.Prime (j+1)) =
      coefficientsThrough (Nat.nth Nat.Prime j) ++ primeRow (Nat.nth Nat.Prime (j+1)) := by
  let prime := Nat.nth Nat.Prime
  have hmono : StrictMono prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnext : prime j < prime (j+1) := hmono (by omega)
  obtain ⟨b,hb⟩ : ∃ b, prime (j+1) = b+1 := ⟨_,(Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hn : (b+1).Prime := hb ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j+1)
  have hx : coefficientsThrough b = coefficientsThrough (prime j) := by
    refine through_const (by omega) ?_
    intro r hl hr hp
    obtain ⟨i,hi⟩ := Nat.subset_range_nth (p:=Nat.Prime) hp
    change prime i = r at hi
    have hij : j < i := hmono.lt_iff_lt.mp (by omega)
    have hin : i < j+1 := hmono.lt_iff_lt.mp (by omega)
    omega
  change coefficientsThrough (prime (j+1)) = coefficientsThrough (prime j) ++ _
  rw [show Nat.nth Nat.Prime (j+1) = b+1 from hb,hb,coefficients_succ,if_pos hn,hx]

theorem primeRow_length {q : ℕ} (hprime : q.Prime) :
    Nat.count Nat.Prime q ≤ (primeRow q).length ∧
      (primeRow q).length ≤ Nat.count Nat.Prime q * (2*Nat.log2 q+1) := by
  let digits := quotients q
  have walk (l : List ℕ) (h : ∀ p ∈ l, p.Prime ∧ p < q) :
      l.length ≤ (l.flatMap digits).length ∧
      (l.flatMap digits).length ≤ l.length * (2*Nat.log2 q+1) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨hp,hpq⟩ := h p (by simp)
      obtain ⟨hlo,hhi⟩ := ih (fun x hx => h x (by simp [hx]))
      have hb := block_length_le hprime.pos hpq.le ((Nat.coprime_primes hprime hp).mpr hpq.ne')
      have hpos : 0 < (digits p).length := by
        dsimp [digits]
        rw [quotients, dif_neg hp.ne_zero]
        simp
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      rw [Nat.add_mul, Nat.one_mul]
      change _ ≤ (digits p).length + _ ∧ _
      change (digits p).length ≤ _ at hb
      omega
  have := walk ((List.range q).filter Nat.Prime) (by
    intro p hp
    exact ⟨of_decide_eq_true (List.mem_filter.mp hp).2,List.mem_range.mp (List.mem_filter.mp hp).1⟩)
  simpa only [primeRow,Nat.count,List.countP_eq_length_filter,digits] using this

theorem row_increment_bounds (j : ℕ) :
    rowEnd j + (j+1) ≤ rowEnd (j+1) ∧
    rowEnd (j+1) ≤ rowEnd j + (j+1)*(2*Nat.log2 (Nat.nth Nat.Prime (j+1))+1) := by
  obtain ⟨hlo,hhi⟩ := primeRow_length (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j+1))
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hlo hhi
  dsimp [rowEnd]
  rw [next_row,List.length_append]
  exact ⟨Nat.add_le_add_left hlo _,Nat.add_le_add_left hhi _⟩

theorem quadratic_row_lower (j : ℕ) : j*(j+1) ≤ 2*rowEnd j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (row_increment_bounds j).1
    nlinarith

end A391906Prefix

namespace A391906Prefix
open OMA.S_oeis_a391906
open scoped List

/-- Each pair lists the denominator first and the numerator second. -/
def primePairs (b : ℕ) : List (ℕ × ℕ) :=
  ((List.range (b+1)).filter Nat.Prime).flatMap fun q =>
    ((List.range q).filter Nat.Prime).map (fun p => (q,p))

def blockDigits (s : List (ℕ × ℕ)) : List ℕ :=
  s.flatMap (fun i => quotients i.1 i.2)

def denominatorProduct (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.fst).prod

theorem all_digits (b : ℕ) : blockDigits (primePairs b) = coefficientsThrough b := by
  simp [blockDigits,primePairs,coefficientsThrough,List.flatMap_assoc,List.flatMap_map]

theorem pair_valid {i : ℕ × ℕ} {b : ℕ} (hi : i ∈ primePairs b) : i.1.Coprime i.2 ∧ i.2 ≤ i.1 := by
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  have hqp : q.Prime := of_decide_eq_true (List.mem_filter.mp hq).2
  have hpp : p.Prime := of_decide_eq_true (List.mem_filter.mp hp).2
  have hlt := List.mem_range.mp (List.mem_filter.mp hp).1
  exact ⟨(Nat.coprime_primes hqp hpp).mpr hlt.ne',hlt.le⟩

theorem block_list_bounds (s : List (ℕ × ℕ))
    (valid : ∀ i ∈ s, i.1.Coprime i.2 ∧ i.2 ≤ i.1) (state : ℕ × ℕ) (hs : state.1 ≤ state.2) :
    denominatorProduct s * state.2 ≤ ((blockDigits s).foldl digitStep state).2 ∧
      ((blockDigits s).foldl digitStep state).2 ≤
        2^s.length * denominatorProduct s * state.2 := by
  induction s generalizing state with
  | nil => simp [blockDigits, denominatorProduct]
  | cons i s ih =>
    obtain ⟨hc,hp⟩ := valid i (by simp)
    let next := (quotients i.1 i.2).foldl digitStep state
    have stepBounds : i.1*state.2 ≤ next.2 ∧ next.2 ≤ 2*i.1*state.2 := block_bounds hc hp hs
    have nextOrder : next.1 ≤ next.2 := fold_ordered _ (positive_quotients _ _ hp) _ hs
    obtain ⟨hli,hui⟩ := ih (fun j hj => valid j (by simp [hj])) next nextOrder
    have hlow := (Nat.mul_le_mul_left (denominatorProduct s) stepBounds.1).trans hli
    have hhigh := hui.trans (Nat.mul_le_mul_left (2^s.length*denominatorProduct s) stepBounds.2)
    simp only [blockDigits,List.flatMap_cons,List.foldl_append]
    change denominatorProduct (i::s)*state.2 ≤ _ ∧ _ ≤ _
    simpa only [denominatorProduct, List.map_cons,List.prod_cons,List.length_cons,pow_succ,
      blockDigits,next,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using And.intro hlow hhigh

private theorem starts_with {b : ℕ} (hb : 3 ≤ b) : ∃ tail, primePairs b = (3,2)::tail := by
  induction b, hb using Nat.le_induction with
  | base => exact ⟨[], by decide⟩
  | succ b _ ih =>
    obtain ⟨tail,h⟩ := ih
    have hstep : primePairs (b+1) = primePairs b ++
        (([b+1].filter Nat.Prime).flatMap fun q => ((List.range q).filter Nat.Prime).map (fun p => (q,p))) := by
      unfold primePairs
      rw [List.range_succ (n:=b+1),List.filter_append,List.flatMap_append]
    rw [hstep,h]
    exact ⟨_,rfl⟩

/-- Each full block can increase the product estimate by at most one binary digit.
The initial pair 2/3 contributes numerator 2 and denominator 3. -/
theorem row_product_bounds {j : ℕ} (hj : 1 ≤ j) :
    let pairs := primePairs (Nat.nth Nat.Prime j)
    denominatorProduct pairs ≤ 2*a (rowEnd j) ∧
      a (rowEnd j) ≤ 2^pairs.length*denominatorProduct pairs := by
  let b := Nat.nth Nat.Prime j
  have hb : 3 ≤ b := by
    simpa [b, Nat.nth_prime_one_eq_three] using
      (Nat.nth_monotone (p:=Nat.Prime) Nat.infinite_setOfPred_prime hj)
  obtain ⟨tail,ht⟩ := starts_with hb
  have hv (i : ℕ × ℕ) (hi : i ∈ tail) := pair_valid (b:=b)
    (show i ∈ primePairs b by rw [ht]; simp [hi])
  have htail := block_list_bounds tail hv (1,2) (by decide)
  have q0 : quotients 1 0 = [] := by rw [quotients]; simp
  have q1 : quotients 2 1 = [2] := by rw [quotients]; norm_num [q0]
  have q2 : quotients 3 2 = [1,2] := by rw [quotients]; norm_num [q1]
  have hinit : (quotients 3 2).foldl digitStep (1,0) = (1,2) := by rw [q2]; decide
  have hconv : a (rowEnd j) = ((blockDigits tail).foldl digitStep (1,2)).2 := by
    rw [row_endpoint]
    change convergentNumerator (coefficientsThrough b) = _
    rw [←all_digits,ht]
    unfold convergentNumerator blockDigits
    rw [List.flatMap_cons, List.foldl_append]
    exact congrArg (fun st => (tail.flatMap (fun i => quotients i.1 i.2) |>.foldl digitStep st).2) hinit
  change denominatorProduct (primePairs b) ≤ 2*a (rowEnd j) ∧
    a (rowEnd j) ≤ 2^(primePairs b).length * denominatorProduct (primePairs b)
  rw [ht,hconv]
  obtain ⟨hl,hu⟩ := htail
  change denominatorProduct tail*2 ≤ _ at hl
  change _ ≤ 2^tail.length*denominatorProduct tail*2 at hu
  simp only [denominatorProduct,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
  change 3*denominatorProduct tail ≤ _ ∧ _ ≤ 2^tail.length*2*(3*denominatorProduct tail)
  constructor
  · omega
  · exact hu.trans (by nlinarith [Nat.zero_le (2^tail.length*denominatorProduct tail)])

end A391906Prefix

namespace A391906Prefix

theorem primePairs_count (b : ℕ) : (primePairs b).length = (Nat.count Nat.Prime (b+1)).choose 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    have hstep : primePairs (b+1) = primePairs b ++
        (([b+1].filter Nat.Prime).flatMap fun q => ((List.range q).filter Nat.Prime).map (fun p => (q,p))) := by
      unfold primePairs
      rw [List.range_succ (n:=b+1),List.filter_append,List.flatMap_append]
    rw [hstep,List.length_append,ih,Nat.count_succ (p:=Nat.Prime) (n:=b+1)]
    by_cases hp : (b+1).Prime
    · simp only [hp,decide_true,List.filter_cons_of_pos,List.filter_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_map,if_true]
      rw [Nat.choose_succ_succ]
      simp [Nat.count,List.countP_eq_length_filter,add_comm]
    · simp [hp]

theorem endpoint_pair_count (j : ℕ) :
    (primePairs (Nat.nth Nat.Prime j)).length = (j+1).choose 2 := by
  rw [primePairs_count,Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]

end A391906Prefix

namespace A391906Prefix
open OMA.S_oeis_a391906

/-- Sum of the logs of complete-block denominators, counted once per block. -/
noncomputable def denominatorLogSum (s : List (ℕ × ℕ)) : ℝ :=
  (s.map (fun i => Real.log i.1)).sum

private theorem prod_pos (s : List (ℕ × ℕ)) (h : ∀ i ∈ s, 0 < i.1) :
    0 < denominatorProduct s := by
  induction s with
  | nil => simp [denominatorProduct]
  | cons i s ih => exact Nat.mul_pos (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem log_denominatorProduct (s : List (ℕ × ℕ)) (h : ∀ i ∈ s, 0 < i.1) :
    Real.log (denominatorProduct s) = denominatorLogSum s := by
  induction s with
  | nil => simp [denominatorLogSum,denominatorProduct]
  | cons i s ih =>
    have hs := fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi : 0 < i.1 := h i (by simp)
    have htail := prod_pos s hs
    change Real.log ((i.1 * denominatorProduct s : ℕ) : ℝ) =
      Real.log (i.1 : ℝ) + denominatorLogSum s
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih hs]

private theorem den_pos_primePairs {b : ℕ} {i : ℕ × ℕ} (hi : i ∈ primePairs b) : 0 < i.1 := by
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  exact (of_decide_eq_true (List.mem_filter.mp hq).2 : q.Prime).pos

/-- At the end of a row, each completed block costs at most log 2 in the upper
estimate. The initial numerator state (1, 0) has already been handled in
row_product_bounds, and costs at most log 2 in the lower estimate. -/
theorem row_log_bounds {j : ℕ} (hj : 1 ≤ j) :
    let pairs := primePairs (Nat.nth Nat.Prime j)
    denominatorLogSum pairs - Real.log 2 ≤ Real.log (a (rowEnd j)) ∧
      Real.log (a (rowEnd j)) ≤ denominatorLogSum pairs + (pairs.length : ℝ) * Real.log 2 := by
  let pairs := primePairs (Nat.nth Nat.Prime j)
  have hpos : ∀ i ∈ pairs, 0 < i.1 := fun _ hi => den_pos_primePairs hi
  have hD := prod_pos pairs hpos
  have hlog := log_denominatorProduct pairs hpos
  obtain ⟨h₁,h₂⟩ := row_product_bounds hj
  change denominatorProduct pairs ≤ 2*a (rowEnd j) at h₁
  change a (rowEnd j) ≤ 2^pairs.length*denominatorProduct pairs at h₂
  have ha : 0 < a (rowEnd j) := by omega
  have hl : (denominatorProduct pairs : ℝ) ≤ 2 * (a (rowEnd j) : ℝ) := by exact_mod_cast h₁
  have hu : (a (rowEnd j) : ℝ) ≤ 2^pairs.length * (denominatorProduct pairs : ℝ) := by exact_mod_cast h₂
  have hlo := Real.log_le_log (by exact_mod_cast hD) hl
  have hhi := Real.log_le_log (by exact_mod_cast ha) hu
  rw [hlog, Real.log_mul (by norm_num) (by positivity)] at hlo
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog] at hhi
  exact ⟨by linarith, by linarith⟩

end A391906Prefix

namespace A391906Squeeze

/-- A coarse polynomial bound suffices to make the logarithm of the next
prime negligible compared with its rank. -/
theorem nth_prime_next_le_fourth {j : ℕ} (hj : 10 ≤ j) :
    Nat.nth Nat.Prime (j+1) ≤ j^4 := by
  let x : ℝ := j
  have hx : (10:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hj
  have hx0 : 0 < x := by linarith
  have hx4 : 1 < x^4 := one_lt_pow₀ (by linarith) (by decide)
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : Real.log (x^4) ≤ 4*x := by
    rw [Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hx0]
  have hsum : Real.log (x^4+1) ≤ 1+4*x := by
    calc
      _ ≤ Real.log (2*x^4) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (x^4) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := add_le_add hlog2' hl
  have hx2 : 100 ≤ x^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ x-10) (by linarith : 0 ≤ x+10)]
  have hx4' : 100*x^2 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sq_nonneg x)]
  have hlow : x+1 < (x^4 * Real.log 2 - Real.log (x^4+1)) / Real.log (x^4) := by
    apply (lt_div_iff₀ (Real.log_pos hx4)).2
    have hleft := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ x+1)
    have hright := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ x^4)
    nlinarith [sq_nonneg (x-2)]
  have hpi := Chebyshev.pi_ge (j^4)
  push_cast at hpi
  have hpi' : (j:ℝ)+1 < (j^4).primeCounting := hlow.trans_le hpi
  have hnat : j+1 < (j^4).primeCounting := by exact_mod_cast hpi'
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p:=Nat.Prime) hnat)

/-- Explicit comparison used in the row-increment estimate. -/
theorem log2_nth_prime_next_le {j : ℕ} (hj : 10 ≤ j) :
    (Nat.log2 (Nat.nth Nat.Prime (j+1)) : ℝ) ≤ (4*Real.log (j:ℝ)) / Real.log 2 := by
  calc
    _ ≤ Real.logb 2 (Nat.nth Nat.Prime (j+1)) := Real.log2_le_logb _
    _ ≤ Real.log ((j:ℝ)^4) / Real.log 2 := by
      unfold Real.logb
      apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      apply Real.log_le_log
      · exact_mod_cast (Nat.prime_nth_prime (j+1)).pos
      · exact_mod_cast nth_prime_next_le_fourth hj
    _ = _ := by rw [Real.log_pow]; norm_num

end A391906Squeeze

namespace A391906Squeeze

open Filter
open scoped Topology


open OMA.S_oeis_a391906 A391906Prefix

theorem numerator_one : a 1 = 1 := by
  have h : 1 ≤ (coefficientsThrough (Nat.nth Nat.Prime 1)).length := cutoff_sufficient 1
  unfold a
  cases he : coefficientsThrough (Nat.nth Nat.Prime 1) with
  | nil => rw [he] at h; simp at h
  | cons d t => simp [convergentNumerator]

theorem numerator_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  have h := a_monotone hn
  rw [numerator_one] at h
  exact h

theorem log_numerator_monotone : Monotone (fun n => Real.log (a n : ℝ)) := by
  intro m n hmn
  by_cases hm : m=0
  · subst m
    have hz : a 0 = 0 := rfl
    simp only [hz, Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [hz]
    · apply Real.log_nonneg
      exact_mod_cast numerator_pos hn
  · apply Real.log_le_log
    · exact_mod_cast numerator_pos (Nat.one_le_iff_ne_zero.2 hm)
    · exact_mod_cast a_monotone hmn

end A391906Squeeze

namespace A391906Squeeze

open OMA.S_oeis_a391906 A391906Prefix Filter
open scoped Topology

private theorem relative_step {x u v b : ℝ} (hx : 0 < x) (hu : 0 < u) (hb : 0 ≤ b)
    (hrow : x*(x+1) ≤ 2*u) (hinc : v ≤ u+(x+1)*(2*b+1)) :
    v/u ≤ 1+(4*b+2)/x := by
  have hi := mul_le_mul_of_nonneg_right hinc hx.le
  have hr := mul_le_mul_of_nonneg_right hrow (by linarith : 0 ≤ 2*b+1)
  field_simp
  nlinarith only [hi,hr]

/-- Explicit row-end loss in terms of the rank j, using a coarse bound on the next prime. -/
theorem row_ratio_upper {j : ℕ} (hj : 10 ≤ j) :
    (rowEnd (j+1):ℝ)/(rowEnd j:ℝ) ≤ 1 + (16/Real.log 2)*(Real.log (j:ℝ)/j) + 2*(1/(j:ℝ)) := by
  have h0 : 0 < j := by omega
  have hj' : (0:ℝ) < j := by exact_mod_cast h0
  have hend : (0:ℝ) < rowEnd j := by exact_mod_cast h0.trans_le (rowEnd_strictMono.id_le j)
  have hrow : (j:ℝ)*(j+1) ≤ 2*(rowEnd j:ℝ) := by exact_mod_cast quadratic_row_lower j
  let b := (Nat.log2 (Nat.nth Nat.Prime (j+1)) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hinc : (rowEnd (j+1):ℝ) ≤ (rowEnd j:ℝ) + (j+1)*(2*b+1) := by
    dsimp [b]
    exact_mod_cast (row_increment_bounds j).2
  calc
    _ ≤ 1 + (4*b+2)/(j:ℝ) := relative_step hj' hend hb hrow hinc
    _ ≤ 1 + (4*((4*Real.log (j:ℝ))/Real.log 2)+2)/(j:ℝ) := by
      gcongr
      exact log2_nth_prime_next_le hj
    _ = _ := by ring

theorem row_end_ratio :
    Tendsto (fun j => (rowEnd (j+1):ℝ)/(rowEnd j:ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun j : ℕ => Real.log (j:ℝ)/j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hinv : Tendsto (fun j : ℕ => 1/(j:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hupper : Tendsto (fun j : ℕ => 1+(16/Real.log 2)*(Real.log (j:ℝ)/j)+2*(1/(j:ℝ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hlog.const_mul (16/Real.log 2))).add (hinv.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have hpos : (0:ℝ) < rowEnd j := by exact_mod_cast hj.trans_le (rowEnd_strictMono.id_le j)
    exact (one_le_div hpos).2 (by exact_mod_cast rowEnd_strictMono.monotone (Nat.le_succ j))
  · exact (eventually_ge_atTop 10).mono (fun _ hj => row_ratio_upper hj)

end A391906Squeeze

namespace A391906Average

open A391906Prefix Filter
open scoped Topology

noncomputable def endpointPairs (j : ℕ) := primePairs (Nat.nth Nat.Prime j)
noncomputable def logMass (j : ℕ) : ℝ := denominatorLogSum (endpointPairs j)
noncomputable def pairMass (j : ℕ) : ℝ := (endpointPairs j).length

private theorem log_sum_append (u v : List (ℕ × ℕ)) :
    denominatorLogSum (u++v) = denominatorLogSum u + denominatorLogSum v := by
  simp [denominatorLogSum]

private theorem log_sum_nonneg (u : List (ℕ × ℕ)) : 0 ≤ denominatorLogSum u := by
  induction u with
  | nil => simp [denominatorLogSum]
  | cons i u ih => exact add_nonneg (Real.log_natCast_nonneg _) ih

theorem grow_after {K : ℕ} {R : ℝ} (hk : 1 ≤ K) (hR : R ≤ Real.log K) (b : ℕ) (hb : K ≤ b) :
    R * (primePairs b).length ≤ denominatorLogSum (primePairs b) + R * (primePairs K).length := by
  induction b, hb using Nat.le_induction with
  | base => linarith [log_sum_nonneg (primePairs K)]
  | succ b hb ih =>
    let row := (([b+1].filter Nat.Prime).flatMap fun q =>
      ((List.range q).filter Nat.Prime).map (fun p => (q,p)))
    have hstep : primePairs (b+1) = primePairs b ++ row := by
      unfold primePairs row
      rw [List.range_succ (n:=b+1), List.filter_append, List.flatMap_append]
    have hq : R ≤ Real.log ((b+1 : ℕ):ℝ) := hR.trans (Real.log_le_log
      (by exact_mod_cast hk) (by exact_mod_cast (show K ≤ b+1 by omega)))
    have hEach : ∀ i ∈ row, R ≤ Real.log (i.1:ℝ) := by
      intro i hi
      obtain ⟨q,hq',hp⟩ := List.mem_flatMap.1 hi
      have heq := List.mem_singleton.1 (List.mem_filter.1 hq').1
      obtain ⟨p,_,rfl⟩ := List.mem_map.1 hp
      simpa [heq] using hq
    have row_le (w : List (ℕ × ℕ)) (hw : ∀ i ∈ w, R ≤ Real.log (i.1:ℝ)) :
        R*w.length ≤ denominatorLogSum w := by
      induction w with
      | nil => simp [denominatorLogSum]
      | cons i w ih =>
        have H := hw i (by simp)
        have T := ih (fun e he => hw e (by simp [he]))
        change R * ((w.length+1 : ℕ):ℝ) ≤ Real.log (i.1:ℝ) + denominatorLogSum w
        push_cast
        linarith
    rw [hstep,List.length_append,log_sum_append,Nat.cast_add]
    linarith [row_le row hEach]

theorem pairMass_tendsto : Tendsto pairMass atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards with j
  unfold pairMass endpointPairs
  rw [endpoint_pair_count, Nat.choose_succ_succ]
  exact_mod_cast (show j ≤ j.choose 1 + j.choose 2 by simp)

theorem average_log_denominator : Tendsto (fun j => logMass j / pairMass j) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  let R := 2*(max C 0)+1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K,hKpos,hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ R ≤ Real.log (K:ℝ) := by
    have he := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨K,hK⟩ := eventually_atTop.1 (he (Ici_mem_atTop R))
    exact ⟨K+1, by omega,hK _ (by omega)⟩
  let W : ℝ := (primePairs K).length
  filter_upwards [pairMass_tendsto (Ioi_mem_atTop (2*W)), eventually_ge_atTop K] with j hcount hj
  have hhb : K ≤ Nat.nth Nat.Prime j := hj.trans (Nat.le_add_right j 2 |>.trans (Nat.add_two_le_nth_prime j))
  have H : R * pairMass j ≤ logMass j + R*W := grow_after hKpos hK _ hhb
  have hw : 0 ≤ W := Nat.cast_nonneg _
  have hpm : 0 < pairMass j := by change 2*W < pairMass j at hcount; linarith
  apply (le_div_iff₀ hpm).2
  have hhalf : C ≤ R/2 := by dsimp [R]; linarith [le_max_left C 0]
  have hsmall := mul_le_mul_of_nonneg_right hhalf hpm.le
  have hW : 2*W < pairMass j := hcount
  nlinarith [mul_nonneg hR.le (sub_nonneg.2 hW.le)]

end A391906Average

namespace A391906LocalReduction

open Filter A391906Prefix A391906Average OMA.S_oeis_a391906
open scoped Topology

private theorem log_mass_tendsto : Tendsto logMass atTop atTop := by
  apply tendsto_atTop_mono' _ _ pairMass_tendsto
  filter_upwards [average_log_denominator (Ici_mem_atTop 1), pairMass_tendsto (Ioi_mem_atTop 0)]
    with j h hj
  exact (one_le_div (show 0 < pairMass j from hj)).1 h

/-- The logarithm comparison follows from the per-block error bound and divergence of the mean
log denominator. No assumption on the Euclidean algorithm's mean cost is used. -/
theorem deterministic_comparison :
    Tendsto (fun j => Real.log (a (rowEnd j) : ℝ) / logMass j) atTop (𝓝 1) := by
  have hinv : Tendsto (fun j => pairMass j / logMass j) atTop (𝓝 0) := by
    have H := average_log_denominator.inv_tendsto_atTop
    change Tendsto (fun j => (logMass j / pairMass j)⁻¹) atTop (𝓝 0) at H
    simpa only [inv_div] using H
  have herr₁ : Tendsto (fun j => 1-Real.log 2 / logMass j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop log_mass_tendsto)
        : Tendsto (fun j => 1-Real.log 2/logMass j) atTop (𝓝 (1-0)))
  have herr₂ : Tendsto (fun j => 1+(pairMass j/logMass j)*Real.log 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hinv.mul_const (Real.log 2))
        : Tendsto (fun j => 1+(pairMass j/logMass j)*Real.log 2) atTop (𝓝 (1+0*Real.log 2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' herr₁ herr₂
  · filter_upwards [eventually_ge_atTop 1, log_mass_tendsto (Ioi_mem_atTop 0)] with j hj hpos
    obtain ⟨h₁,_⟩ := row_log_bounds hj
    change logMass j - Real.log 2 ≤ Real.log (a (rowEnd j):ℝ) at h₁
    change 0 < logMass j at hpos
    apply (le_div_iff₀ hpos).2
    rwa [sub_mul,one_mul,div_mul_cancel₀ _ hpos.ne']
  · filter_upwards [eventually_ge_atTop 1, log_mass_tendsto (Ioi_mem_atTop 0)] with j hj hpos
    obtain ⟨_,h₂⟩ := row_log_bounds hj
    change Real.log (a (rowEnd j):ℝ) ≤ logMass j + pairMass j * Real.log 2 at h₂
    change 0 < logMass j at hpos
    apply (div_le_iff₀ hpos).2
    rwa [add_mul,one_mul,mul_right_comm (pairMass j/logMass j),div_mul_cancel₀ _ hpos.ne']

end A391906LocalReduction

theorem OMA.solution : OMA.R_oeis_a391906_R1.H3 := by
  exact ⟨A391906Prefix.rowEnd_strictMono, A391906Squeeze.log_numerator_monotone,
    fun n hn => A391906Squeeze.numerator_pos hn, A391906Squeeze.row_end_ratio,
    A391906LocalReduction.deterministic_comparison⟩
