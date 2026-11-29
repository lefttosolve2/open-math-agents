import OMAStatements.S_oeis_a287132

open OMA.S_oeis_a287132

private def E (m i j : ℤ) : Bool :=
  if |i|+|j| ≤ m ∧ (|i| ≤ 1 ∨ |j| ≤ 1) then true else false

private def O (m i j : ℤ) : Bool :=
  if (|i|+|j| ≤ m ∧ (i=0 ∨ j=0)) ∨ (|i|=1 ∧ |j|=1)
  then false else true

private def evolve (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (245 : ℕ).testBit ((f i j).toNat + 2 * ((f (i+1) j).toNat + (f (i-1) j).toNat +
    (f i (j+1)).toNat + (f i (j-1)).toNat))

private theorem abs_prev {i : ℤ} (hi : 0 ≤ i) :
    |i-1| = if i=0 then 1 else i-1 := by
  split
  · rename_i h
    simp [h]
  · exact abs_of_nonneg (by omega)

set_option maxHeartbeats 1600000 in
private theorem evolve_E_pos (m i j : ℤ) (hm : 3 ≤ m) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    evolve (E m) i j = O m i j := by
  simp only [evolve,E,O,abs_prev hi,abs_prev hj,abs_of_nonneg hi,abs_of_nonneg hj,
    abs_of_nonneg (show 0 ≤ i+1 by omega),abs_of_nonneg (show 0 ≤ j+1 by omega)]
  split_ifs <;> first | decide +kernel | omega

set_option maxHeartbeats 1600000 in
private theorem evolve_O_pos (m i j : ℤ) (hm : 3 ≤ m) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    evolve (O m) i j = E (m+1) i j := by
  simp only [evolve,E,O,abs_prev hi,abs_prev hj,abs_of_nonneg hi,abs_of_nonneg hj,
    abs_of_nonneg (show 0 ≤ i+1 by omega),abs_of_nonneg (show 0 ≤ j+1 by omega)]
  split_ifs <;> first | decide +kernel | omega

private theorem evolve_flip_left {f : ℤ → ℤ → Bool}
    (h : ∀ i j, f (-i) j = f i j) (i j : ℤ) :
    evolve f (-i) j = evolve f i j := by
  unfold evolve
  rw [show -i+1 = -(i-1) by omega, show -i-1 = -(i+1) by omega]
  simp only [h]
  congr 1
  ring

private theorem evolve_flip_right {f : ℤ → ℤ → Bool}
    (h : ∀ i j, f i (-j) = f i j) (i j : ℤ) :
    evolve f i (-j) = evolve f i j := by
  unfold evolve
  rw [show -j+1 = -(j-1) by omega, show -j-1 = -(j+1) by omega]
  simp only [h]
  congr 1
  ring

private theorem extend {f g : ℤ → ℤ → Bool}
    (fl : ∀ i j, f (-i) j = f i j) (fr : ∀ i j, f i (-j) = f i j)
    (gl : ∀ i j, g (-i) j = g i j) (gr : ∀ i j, g i (-j) = g i j)
    (h : ∀ i j, 0 ≤ i → 0 ≤ j → evolve f i j = g i j) :
    ∀ i j, evolve f i j = g i j := by
  intro i j
  have hr : ∀ i, 0 ≤ i → evolve f i j = g i j := by
    intro i hi
    by_cases hj : 0 ≤ j
    · exact h i j hi hj
    · simpa only [evolve_flip_right fr, gr] using h i (-j) hi (by omega)
  by_cases hi : 0 ≤ i
  · exact hr i hi
  · simpa only [evolve_flip_left fl, gl] using hr (-i) (by omega)

private theorem evolve_E (m i j : ℤ) (hm : 3 ≤ m) :
    evolve (E m) i j = O m i j :=
  extend (by intros; simp [E]) (by intros; simp [E])
    (by intros; simp [O]) (by intros; simp [O]) (fun i j => evolve_E_pos m i j hm) i j

private theorem evolve_O (m i j : ℤ) (hm : 3 ≤ m) :
    evolve (O m) i j = E (m+1) i j :=
  extend (by intros; simp [O]) (by intros; simp [O])
    (by intros; simp [E]) (by intros; simp [E]) (fun i j => evolve_O_pos m i j hm) i j

private theorem cell_flip_left (n : ℕ) : ∀ i j, cell 245 n (-i) j = cell 245 n i j := by
  induction n with
  | zero => intro i j; simp [cell]
  | succ n ih => exact evolve_flip_left ih

private theorem cell_flip_right (n : ℕ) : ∀ i j, cell 245 n i (-j) = cell 245 n i j := by
  induction n with
  | zero => intro i j; simp [cell]
  | succ n ih => exact evolve_flip_right ih

private theorem abs_neighbors (i : ℤ) : |i| ≤ |i+1|+1 ∧ |i| ≤ |i-1|+1 := by
  constructor
  · have h := abs_add_le (i+1) (-1)
    rw [show i+1 + -1 = i by omega] at h
    simpa using h
  · have h := abs_add_le (i-1) 1
    rw [show i-1+1=i by omega] at h
    simpa using h

private theorem outside (n : ℕ) (i j : ℤ)
    (h : (n : ℤ) < |i| ∨ (n : ℤ) < |j|) :
    cell 245 n i j = if n%2=0 then false else true := by
  induction n generalizing i j with
  | zero =>
    have hn : ¬ (i=0 ∧ j=0) := by rintro ⟨rfl,rfl⟩; simp at h
    simp [cell,hn]
  | succ n ih =>
    have hi := abs_neighbors i
    have hj := abs_neighbors j
    have h0 : (n : ℤ) < |i| ∨ (n : ℤ) < |j| := by omega
    have h1 : (n : ℤ) < |i+1| ∨ (n : ℤ) < |j| := by omega
    have h2 : (n : ℤ) < |i-1| ∨ (n : ℤ) < |j| := by omega
    have h3 : (n : ℤ) < |i| ∨ (n : ℤ) < |j+1| := by omega
    have h4 : (n : ℤ) < |i| ∨ (n : ℤ) < |j-1| := by omega
    simp only [cell, ih i j h0, ih (i+1) j h1, ih (i-1) j h2,
      ih i (j+1) h3, ih i (j-1) h4]
    by_cases hp : n%2=0
    · have hq : (n+1)%2 ≠ 0 := by omega
      simp only [hp,hq,if_pos,if_false]
      decide +kernel
    · have hq : (n+1)%2 = 0 := by omega
      simp only [hp,hq,if_false,if_pos]
      decide +kernel

set_option maxHeartbeats 1600000 in
private theorem base_cell_pos (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    cell 245 6 i j = E 3 i j := by
  by_cases hi6 : i ≤ 6
  · by_cases hj6 : j ≤ 6
    · interval_cases i <;> interval_cases j <;> decide +kernel
    · rw [outside 6 i j (Or.inr (by rw [abs_of_nonneg hj]; omega))]
      simp [E,abs_of_nonneg hi,abs_of_nonneg hj,show ¬ i+j ≤ 3 by omega]
  · rw [outside 6 i j (Or.inl (by rw [abs_of_nonneg hi]; omega))]
    simp [E,abs_of_nonneg hi,abs_of_nonneg hj,show ¬ i+j ≤ 3 by omega]

private theorem base_cell (i j : ℤ) : cell 245 6 i j = E 3 i j := by
  have h : ∀ j, 0 ≤ j → cell 245 6 i j = E 3 i j := by
    intro j hj
    by_cases hi : 0 ≤ i
    · exact base_cell_pos i j hi hj
    · simpa only [cell_flip_left,E,abs_neg] using base_cell_pos (-i) j (by omega) hj
  by_cases hj : 0 ≤ j
  · exact h j hj
  · simpa only [cell_flip_right,E,abs_neg] using h (-j) (by omega)

private theorem even_cell (m : ℕ) (hm : 3 ≤ m) :
    cell 245 (2*m) = E (m : ℤ) := by
  induction m, hm using Nat.le_induction with
  | base => exact funext fun i => funext (base_cell i)
  | succ m hm ih =>
    have ho : cell 245 (2*m+1) = O (m : ℤ) := by
      funext i j
      change evolve (cell 245 (2*m)) i j = _
      rw [ih]
      exact evolve_E _ _ _ (by omega)
    funext i j
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    change evolve (cell 245 (2*m+1)) i j = _
    rw [ho]
    simpa only [Nat.cast_succ] using evolve_O (m : ℤ) i j (by omega)

private theorem odd_cell (m : ℕ) (hm : 3 ≤ m) :
    cell 245 (2*m+1) = O (m : ℤ) := by
  funext i j
  change evolve (cell 245 (2*m)) i j = _
  rw [even_cell m hm]
  exact evolve_E _ _ _ (by omega)
 
private theorem front_two (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n+1), if k=0 ∨ k=1 then (2:ℤ)^(n-k) else 0) =
      2^n+2^(n-1) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [add_comm]

private theorem sum_full (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (2:ℤ)^(n-k)) = 2^(n+1)-1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, pow_succ (2:ℤ) (n+1)]
    ring

private theorem a_even (n : ℕ) (hn : 5 < n) (he : Even n) :
    a n = 3*(2:ℤ)^(n-1) := by
  obtain ⟨m,hm⟩ := he
  have hnm : n = 2*m := by omega
  have hm3 : 3 ≤ m := by omega
  have hc : cell 245 n = E (m : ℤ) := hnm.symm ▸ even_cell m hm3
  have hd (k : ℕ) : E (m : ℤ) k k = if k=0 ∨ k=1 then true else false := by
    unfold E
    simp only [abs_of_nonneg (Int.natCast_nonneg _), or_self]
    split_ifs <;> first | rfl | omega
  unfold a
  rw [hc]
  simp_rw [hd]
  have ht : ∑ k ∈ Finset.range (n+1), (if (if k=0 ∨ k=1 then true else false)
      then (2:ℤ)^(n-k) else 0) = ∑ k ∈ Finset.range (n+1), (if k=0 ∨ k=1 then (2:ℤ)^(n-k) else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k=0 ∨ k=1 <;> simp [h]
  rw [ht]
  rw [front_two n (by omega)]
  have hp : (2:ℤ)^n = 2^(n-1)*2 := by conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [hp]
  ring

private theorem a_odd (n : ℕ) (hn : 5 < n) (ho : Odd n) :
    a n = (2:ℤ)^(n-1)-1 := by
  obtain ⟨m,hm⟩ := ho
  have hm3 : 3 ≤ m := by omega
  have hc : cell 245 n = O (m : ℤ) := hm.symm ▸ odd_cell m hm3
  have hd (k : ℕ) : O (m : ℤ) k k = if k=0 ∨ k=1 then false else true := by
    unfold O
    simp only [abs_of_nonneg (Int.natCast_nonneg _), or_self, and_self]
    split_ifs <;> first | rfl | omega
  have ht : a n + (∑ k ∈ Finset.range (n+1), if k=0 ∨ k=1 then (2:ℤ)^(n-k) else 0) =
      ∑ k ∈ Finset.range (n+1), (2:ℤ)^(n-k) := by
    unfold a
    rw [hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hd]
    by_cases h : k=0 ∨ k=1 <;> simp [h]
  rw [front_two n (by omega),sum_full,pow_succ (2:ℤ) n] at ht
  have hp : (2:ℤ)^n = 2^(n-1)*2 := by conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [hp] at ht
  omega

private theorem recurrence (n : ℕ) (hn : 9 < n) :
    a n - 5*a (n-2) + 4*a (n-4) = 0 := by
  have hp1 : (2:ℤ)^(n-1) = 4*2^(n-2-1) := by
    rw [show n-1 = (n-2-1)+2 by omega,pow_add]
    ring
  have hp2 : (2:ℤ)^(n-2-1) = 4*2^(n-4-1) := by
    rw [show n-2-1 = (n-4-1)+2 by omega,pow_add]
    ring
  rcases Nat.even_or_odd n with he | ho
  · have hmod := Nat.even_iff.mp he
    rw [a_even n (by omega) he, a_even (n-2) (by omega) (Nat.even_iff.mpr (by omega)),
      a_even (n-4) (by omega) (Nat.even_iff.mpr (by omega)), hp1,hp2]
    ring
  · have hmod := Nat.odd_iff.mp ho
    rw [a_odd n (by omega) ho, a_odd (n-2) (by omega) (Nat.odd_iff.mpr (by omega)),
      a_odd (n-4) (by omega) (Nat.odd_iff.mpr (by omega)), hp1,hp2]
    ring

open PowerSeries

private theorem init0 : a 0 = 1 := by decide +kernel
private theorem init1 : a 1 = 1 := by decide +kernel
private theorem init2 : a 2 = 0 := by decide +kernel
private theorem init3 : a 3 = 7 := by decide +kernel
private theorem init4 : a 4 = 24 := by decide +kernel
private theorem init5 : a 5 = 31 := by decide +kernel
private theorem init6 : a 6 = 96 := by have h := a_even 6 (by decide) (by decide); norm_num at h; exact h
private theorem init7 : a 7 = 63 := by have h := a_odd 7 (by decide) (by decide); norm_num at h; exact h
private theorem init8 : a 8 = 384 := by have h := a_even 8 (by decide) (by decide); norm_num at h; exact h
private theorem init9 : a 9 = 255 := by have h := a_odd 9 (by decide) (by decide); norm_num at h; exact h

private theorem series_eq :
    mk (fun n => (a n : ℚ)) * ((1-X)*(1+X)*(1-2*X)*(1+2*X) : PowerSeries ℚ) =
      1 + X - 5*X^2 + 2*X^3 + 28*X^4 - 24*X^6 - 64*X^7 + 64*X^9 := by
  have den : ((1-X)*(1+X)*(1-2*X)*(1+2*X) : PowerSeries ℚ) =
      1 - C (5 : ℚ)*X^2 + C (4 : ℚ)*X^4 := by
    rw [map_ofNat C 5,map_ofNat C 4]
    ring
  have num : (1 + X - 5*X^2 + 2*X^3 + 28*X^4 - 24*X^6 - 64*X^7 + 64*X^9 : PowerSeries ℚ) =
      C (1 : ℚ)*X^0+C (1 : ℚ)*X^1+C (-5 : ℚ)*X^2+C (2 : ℚ)*X^3+
        C (28 : ℚ)*X^4+C (-24 : ℚ)*X^6+C (-64 : ℚ)*X^7+C (64 : ℚ)*X^9 := by
    simp only [map_one,map_neg,map_ofNat]
    ring
  rw [den,num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_sub,mul_add,mul_one,map_sub,map_add,coeff_mul_X_pow',coeff_mk,coeff_C]
  have coeff_mul_cast (n : ℕ) (z : ℚ) (k : ℕ) :
      coeff n (mk (fun i => (a i : ℚ)) * C z * X^k) =
        if k≤n then (a (n-k) : ℚ)*z else 0 := by
    rw [coeff_mul_X_pow']
    simp only [coeff_mul_C,coeff_mk]
  simp only [← mul_assoc,coeff_mul_cast]
  by_cases hn : n ≤ 9
  · interval_cases n <;> norm_num [init0,init1,init2,init3,init4,init5,init6,init7,init8,init9]
  · have h2 : 2 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have hdiff : ∀ k≤9, n-k ≠ 0 := by omega
    simp (disch := omega) only [if_pos h2, if_pos h4, hdiff, if_false, if_pos, add_zero]
    have hh := recurrence n (by omega)
    exact_mod_cast (by linarith only [hh] : a n-a (n-2)*5+a (n-4)*4=0)

theorem OMA.solution : type_of% @OMA.S_oeis_a287132.main := by
  refine ⟨series_eq,?_,?_⟩
  · intro n hn he
    exact_mod_cast a_even n hn he
  · intro n hn ho
    exact_mod_cast a_odd n hn ho