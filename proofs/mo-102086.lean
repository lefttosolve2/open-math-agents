import OMAStatements.S_mo_102086
import Mathlib

/-! Proof.
* Generating function. For words `w, w'` at distance `d`,
  `Σ_c x^{dist(c,w)} y^{dist(c,w')} = (1 + (q-1)xy)^{L-d} (x + y + (q-2)xy)^d`, factoring the sum
  over the coordinates (`Fintype.prod_sum`): an agreeing coordinate contributes `1 + (q-1)xy`, a
  differing one `y + x + (q-2)xy`. Expanding both powers with the binomial theorem and summing the
  coefficients of `x^a y^b` with `a, b ≤ r` gives `#(B(w) ∩ B(w')) = intersectionVolume q L r d`;
  `w' = w` gives the ball size `ballVolume`, and the coefficient of `x^d y^d` gives the number of
  words at distance `d`, `shellSize`.
* Moments. With `a_w(s) = [no center of s lies in B(w)]`, `cov = N - Σ_w a_w`;
  `Σ_s a_w = (N - V)^D` and `Σ_s a_w a_{w'} = (N - |B(w) ∪ B(w')|)^D = (N - 2V + I(d))^D`
  (`Fintype.piFinset`). Grouping pairs `(w, w')` by distance and simplifying gives the mean
  `N (1 - miss^D)` and the variance formula. -/

namespace OMA.P_mo_102086
open OMA.S_mo_102086 Finset Polynomial

abbrev R := Polynomial (Polynomial ℕ)
noncomputable def xv : R := C X
noncomputable def yv : R := X

/-- Sum of the coefficients of `x^a y^b` over `a, b ≤ r`. -/
noncomputable def Φ (r : ℕ) (P : R) : ℕ :=
  ∑ b ∈ range (r + 1), ∑ a ∈ range (r + 1), (P.coeff b).coeff a

lemma Φ_add (r : ℕ) (P Q : R) : Φ r (P + Q) = Φ r P + Φ r Q := by
  simp [Φ, coeff_add, sum_add_distrib]

lemma Φ_zero (r : ℕ) : Φ r 0 = 0 := by simp [Φ]

lemma Φ_sum {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → R) :
    Φ r (∑ i ∈ s, f i) = ∑ i ∈ s, Φ r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Φ_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Φ_add, ih]

lemma mon_eq (k a b : ℕ) : (k : R) * xv ^ a * yv ^ b = C ((k : Polynomial ℕ) * X ^ a) * X ^ b := by
  simp [xv, yv, map_mul, map_pow, map_natCast]

lemma Φ_mon (r k a b : ℕ) :
    Φ r ((k : R) * xv ^ a * yv ^ b) = if a ≤ r ∧ b ≤ r then k else 0 := by
  rw [mon_eq]
  unfold Φ
  simp only [coeff_C_mul_X_pow]
  have h1 : ∀ b' a', ((if b' = b then (k : Polynomial ℕ) * X ^ a else 0).coeff a') =
      if b' = b then (if a' = a then k else 0) else 0 := by
    intro b' a'
    split_ifs with h h' <;> simp_all [coeff_natCast_mul, coeff_X_pow]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases ha : a ≤ r <;> by_cases hb : b ≤ r <;> simp [ha, hb, Nat.lt_succ_iff]

variable {q L : ℕ} [NeZero q]

lemma pow_dist (z : R) (c w : Word q L) :
    ∏ i, (if c i ≠ w i then z else 1) = z ^ hammingDist c w := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  rfl

lemma card_compl_one (u : Fin q) : ((univ : Finset (Fin q)) \ {u}).card = q - 1 := by
  rw [card_sdiff]; simp

lemma coord_sum (u v : Fin q) :
    ∑ a : Fin q, (if a ≠ u then xv else 1) * (if a ≠ v then yv else 1) =
      if u = v then 1 + ((q - 1 : ℕ) : R) * (xv * yv)
      else yv + xv + ((q - 2 : ℕ) : R) * (xv * yv) := by
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ u)]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    have : ∀ a ∈ (univ : Finset (Fin q)) \ {u},
        (if a ≠ u then xv else 1) * (if a ≠ u then yv else 1) = xv * yv := by
      intro a ha
      have : a ≠ u := by simpa using ha
      simp [this]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, card_compl_one]
    simp
  · rw [if_neg huv]
    have hv : v ∈ (univ : Finset (Fin q)) \ {u} := by simpa using Ne.symm huv
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hv]
    have : ∀ a ∈ ((univ : Finset (Fin q)) \ {u}) \ {v},
        (if a ≠ u then xv else 1) * (if a ≠ v then yv else 1) = xv * yv := by
      intro a ha
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at ha
      simp [ha.1, ha.2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have hc : (((univ : Finset (Fin q)) \ {u}) \ {v}).card = q - 2 := by
      rw [card_sdiff, card_compl_one]
      have : ({v} : Finset (Fin q)) ∩ (univ \ {u}) = {v} := by
        ext a; simp only [mem_inter, mem_singleton, mem_sdiff, mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, Ne.symm huv⟩
      rw [this, card_singleton]; omega
    rw [hc]
    simp only [ne_eq, not_true_eq_false, if_false, Ne.symm huv, not_false_eq_true, if_true, huv]
    ring

lemma gf_eq (w w' : Word q L) :
    ∑ c : Word q L, xv ^ hammingDist c w * yv ^ hammingDist c w' =
      (1 + ((q - 1 : ℕ) : R) * (xv * yv)) ^ (L - hammingDist w w') *
        (yv + xv + ((q - 2 : ℕ) : R) * (xv * yv)) ^ hammingDist w w' := by
  have h1 : ∀ c : Word q L, xv ^ hammingDist c w * yv ^ hammingDist c w' =
      ∏ i, ((if c i ≠ w i then xv else 1) * (if c i ≠ w' i then yv else 1)) := by
    intro c; rw [prod_mul_distrib, pow_dist, pow_dist]
  rw [sum_congr rfl (fun c _ => h1 c)]
  rw [← Fintype.prod_sum (fun i a => (if a ≠ w i then xv else 1) * (if a ≠ w' i then yv else 1))]
  rw [prod_congr rfl (fun i _ => coord_sum (w i) (w' i)), prod_ite, prod_const, prod_const]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
    (fun i => w i = w' i)
  have hd : (univ.filter fun i => ¬ w i = w' i).card = hammingDist w w' := rfl
  rw [hd]
  congr 2
  simp only [card_univ, Fintype.card_fin] at hcard
  omega

lemma A_expand (m : ℕ) : (1 + ((q - 1 : ℕ) : R) * (xv * yv)) ^ m =
    ∑ e ∈ range (m + 1), ((m.choose e * (q - 1) ^ e : ℕ) : R) * xv ^ e * yv ^ e := by
  have h := _root_.add_pow (((q - 1 : ℕ) : R) * (xv * yv)) (1 : R) m
  rw [add_comm, h]
  refine sum_congr rfl fun e _ => ?_
  push_cast; ring

lemma B_expand (d : ℕ) : (yv + xv + ((q - 2 : ℕ) : R) * (xv * yv)) ^ d =
    ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
      ((d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) : ℕ) : R) *
        xv ^ (d - i) * yv ^ (d - j) := by
  have h := _root_.add_pow yv (xv + ((q - 2 : ℕ) : R) * (xv * yv)) d
  rw [add_assoc, h]
  refine sum_congr rfl fun i hi => ?_
  have h' := _root_.add_pow xv (((q - 2 : ℕ) : R) * (xv * yv)) (d - i)
  rw [h', mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hi' : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
  have hj' : j ≤ d - i := by simpa [Nat.lt_succ_iff] using hj
  have h1 : xv ^ (d - i) = xv ^ j * xv ^ (d - i - j) := by rw [← pow_add]; congr 1; omega
  have h2 : yv ^ (d - j) = yv ^ i * yv ^ (d - i - j) := by rw [← pow_add]; congr 1; omega
  rw [h1, h2]
  push_cast; ring

lemma Φ_gf (r : ℕ) (w w' : Word q L) :
    Φ r (∑ c : Word q L, xv ^ hammingDist c w * yv ^ hammingDist c w') =
      (univ.filter fun c : Word q L => hammingDist c w ≤ r ∧ hammingDist c w' ≤ r).card := by
  rw [Φ_sum, card_filter]
  refine sum_congr rfl fun c _ => ?_
  have := Φ_mon r 1 (hammingDist c w) (hammingDist c w')
  rw [Nat.cast_one, one_mul] at this
  rw [this]

lemma inner_e (m d r i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (b : ℕ) :
    ∑ e ∈ range (m + 1),
      (if e + (d - i) ≤ r ∧ e + (d - j) ≤ r then m.choose e * (q - 1) ^ e * b else 0) =
      if d - min i j ≤ r then b * ballVolume q m (r - (d - min i j)) else 0 := by
  by_cases hc : d - min i j ≤ r
  · rw [if_pos hc, ballVolume, mul_sum, ← sum_filter]
    have hf : (range (m + 1)).filter (fun e => e + (d - i) ≤ r ∧ e + (d - j) ≤ r) =
        range (min m (r - (d - min i j)) + 1) := by
      ext e; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have : e ≤ m := by omega
        have : e ≤ r - (d - min i j) := by
          rcases le_total i j with h | h
          · rw [min_eq_left h]; omega
          · rw [min_eq_right h]; omega
        omega
      · intro h
        have hm : e ≤ m := by omega
        have hr : e ≤ r - (d - min i j) := by omega
        refine ⟨by omega, ?_, ?_⟩ <;>
        · rcases le_total i j with h' | h'
          · rw [min_eq_left h'] at hr hc; omega
          · rw [min_eq_right h'] at hr hc; omega
    rw [hf]
    refine sum_congr rfl fun e _ => ?_
    simp only [shellSize]; ring
  · rw [if_neg hc]
    refine sum_eq_zero fun e _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hc
    rcases le_total i j with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

lemma Φ_AB (r m d : ℕ) :
    Φ r ((1 + ((q - 1 : ℕ) : R) * (xv * yv)) ^ m * (yv + xv + ((q - 2 : ℕ) : R) * (xv * yv)) ^ d) =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
        if d - min i j ≤ r then
          d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) *
            ballVolume q m (r - (d - min i j))
        else 0 := by
  rw [A_expand, B_expand, sum_mul, Φ_sum]
  have hterm : ∀ e ∈ range (m + 1),
      Φ r (((m.choose e * (q - 1) ^ e : ℕ) : R) * xv ^ e * yv ^ e *
        ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
          ((d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) : ℕ) : R) *
            xv ^ (d - i) * yv ^ (d - j)) =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1),
        (if e + (d - i) ≤ r ∧ e + (d - j) ≤ r then
          m.choose e * (q - 1) ^ e * (d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j))
        else 0) := by
    intro e _
    rw [mul_sum, Φ_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Φ_sum]
    refine sum_congr rfl fun j _ => ?_
    have : ((m.choose e * (q - 1) ^ e : ℕ) : R) * xv ^ e * yv ^ e *
        (((d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) : ℕ) : R) *
          xv ^ (d - i) * yv ^ (d - j)) =
        ((m.choose e * (q - 1) ^ e * (d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j)) : ℕ) : R)
          * xv ^ (e + (d - i)) * yv ^ (e + (d - j)) := by
      push_cast; ring
    rw [this, Φ_mon]
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hi' : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
  have hj' : j ≤ d := by have := mem_range.mp hj; omega
  rw [inner_e m d r i j hi' hj']

lemma inter_count (r : ℕ) (w w' : Word q L) :
    (univ.filter fun c : Word q L => hammingDist c w ≤ r ∧ hammingDist c w' ≤ r).card =
      intersectionVolume q L r (hammingDist w w') := by
  rw [← Φ_gf, gf_eq, Φ_AB]
  rfl

/-- The coefficient of `x^d y^d`. -/
noncomputable def Ψ (d : ℕ) (P : R) : ℕ := (P.coeff d).coeff d

lemma Ψ_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → R) :
    Ψ d (∑ i ∈ s, f i) = ∑ i ∈ s, Ψ d (f i) := by
  simp [Ψ, finset_sum_coeff]

lemma Ψ_mon (d k a b : ℕ) :
    Ψ d ((k : R) * xv ^ a * yv ^ b) = if a = d ∧ b = d then k else 0 := by
  rw [mon_eq]
  unfold Ψ
  rw [coeff_C_mul_X_pow]
  by_cases hb : d = b
  · subst hb
    rw [if_pos rfl, coeff_natCast_mul, coeff_X_pow]
    by_cases ha : a = d
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  · rw [if_neg hb, if_neg (fun h => hb h.2.symm)]
    simp

lemma shell_count (w : Word q L) (d : ℕ) :
    (univ.filter fun w' : Word q L => hammingDist w w' = d).card = shellSize q L d := by
  have h := gf_eq w w
  rw [hammingDist_self, Nat.sub_zero, pow_zero, mul_one, A_expand] at h
  have h2 := congrArg (Ψ d) h
  rw [Ψ_sum, Ψ_sum] at h2
  have hl : ∀ c : Word q L, Ψ d (xv ^ hammingDist c w * yv ^ hammingDist c w) =
      if hammingDist w c = d then 1 else 0 := by
    intro c
    have := Ψ_mon d 1 (hammingDist c w) (hammingDist c w)
    rw [Nat.cast_one, one_mul] at this
    rw [this, hammingDist_comm]; simp only [and_self]
  rw [sum_congr rfl (fun c _ => hl c)] at h2
  simp only [Ψ_mon, and_self] at h2
  rw [card_filter, h2, Finset.sum_ite_eq', shellSize]
  split_ifs with hd
  · rfl
  · rw [mem_range, not_lt] at hd
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

lemma ball_count (r : ℕ) (w : Word q L) :
    (univ.filter fun c : Word q L => hammingDist c w ≤ r).card = ballVolume q L r := by
  have h := inter_count r w w
  simp only [and_self, hammingDist_self] at h
  rw [h]
  simp [intersectionVolume]

/-! ### The probabilistic part -/

section Prob
variable (r D : ℕ)

/-- `w` is missed by every center of `s`. -/
noncomputable def a (w : Word q L) (s : Sample q L D) : ℚ :=
  if ∀ i, ¬ hammingDist (s i) w ≤ r then 1 else 0

omit [NeZero q] in
lemma card_word : Fintype.card (Word q L) = q ^ L := by simp [Fintype.card_fun]

lemma card_sample : Fintype.card (Sample q L D) = (q ^ L) ^ D := by simp [Fintype.card_fun]

lemma card_pi (T : Finset (Word q L)) :
    (univ.filter fun s : Sample q L D => ∀ i, s i ∈ T).card = T.card ^ D := by
  have : (univ.filter fun s : Sample q L D => ∀ i, s i ∈ T) = Fintype.piFinset fun _ => T := by
    ext s; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

lemma ball_le (w : Word q L) : ballVolume q L r ≤ q ^ L := by
  rw [← ball_count r w, ← card_word]; exact card_le_univ _

lemma cov_eq (s : Sample q L D) :
    (coveredSize r s : ℚ) = ((q ^ L : ℕ) : ℚ) - ∑ w, a r D w s := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Word q L)))
    (fun w => ∃ i, hammingDist (s i) w ≤ r)
  rw [card_univ, card_word] at h
  have h2 : ∑ w, a r D w s =
      ((univ.filter fun w : Word q L => ¬ ∃ i, hammingDist (s i) w ≤ r).card : ℚ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun w _ => ?_
    unfold a; simp only [not_exists]
  rw [h2, coveredSize]
  have h3 : ((univ.filter fun w => ∃ i, hammingDist (s i) w ≤ r).card : ℚ) +
      ((univ.filter fun w : Word q L => ¬ ∃ i, hammingDist (s i) w ≤ r).card : ℚ) =
        ((q ^ L : ℕ) : ℚ) := by exact_mod_cast h
  linarith

lemma sum_a (w : Word q L) :
    ∑ s, a r D w s = (((q ^ L : ℕ) : ℚ) - ballVolume q L r) ^ D := by
  have h : ∑ s, a r D w s = ((univ.filter fun s : Sample q L D =>
      ∀ i, s i ∈ (univ.filter fun c : Word q L => ¬ hammingDist c w ≤ r)).card : ℚ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun s _ => ?_
    unfold a; simp only [mem_filter, mem_univ, true_and]
  rw [h, card_pi]
  have hc : (univ.filter fun c : Word q L => ¬ hammingDist c w ≤ r).card = q ^ L - ballVolume q L r := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Word q L)))
      (fun c => hammingDist c w ≤ r)
    rw [card_univ, card_word, ball_count] at this; omega
  rw [hc, Nat.cast_pow, Nat.cast_sub (ball_le r w)]

lemma sum_aa (w w' : Word q L) :
    ∑ s, a r D w s * a r D w' s = (((q ^ L : ℕ) : ℚ) - 2 * ballVolume q L r +
      intersectionVolume q L r (hammingDist w w')) ^ D := by
  set T := univ.filter fun c : Word q L => ¬ hammingDist c w ≤ r ∧ ¬ hammingDist c w' ≤ r
  have h : ∑ s, a r D w s * a r D w' s =
      ((univ.filter fun s : Sample q L D => ∀ i, s i ∈ T).card : ℚ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun s _ => ?_
    unfold a
    simp only [T, mem_filter, mem_univ, true_and]
    by_cases h1 : ∀ i, ¬ hammingDist (s i) w ≤ r <;> by_cases h2 : ∀ i, ¬ hammingDist (s i) w' ≤ r
    · rw [if_pos h1, if_pos h2, if_pos (fun i => ⟨h1 i, h2 i⟩)]; norm_num
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 fun i => (h i).2)]; norm_num
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 fun i => (h i).1)]; norm_num
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 fun i => (h i).1)]; norm_num
  rw [h, card_pi]
  have hU := card_union_add_card_inter (univ.filter fun c : Word q L => hammingDist c w ≤ r)
    (univ.filter fun c : Word q L => hammingDist c w' ≤ r)
  rw [← filter_or, ← filter_and, ball_count, ball_count, inter_count] at hU
  have hN := card_filter_add_card_filter_not (s := (univ : Finset (Word q L)))
    (fun c => hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)
  rw [card_univ, card_word] at hN
  have hT : (univ.filter fun c : Word q L => ¬ (hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)) = T := by
    ext c; simp [T, not_or]
  rw [hT] at hN
  have hq : (T.card : ℚ) = ((q ^ L : ℕ) : ℚ) - 2 * ballVolume q L r +
      intersectionVolume q L r (hammingDist w w') := by
    have e1 : (T.card : ℚ) + ((univ.filter fun c : Word q L =>
        hammingDist c w ≤ r ∨ hammingDist c w' ≤ r).card : ℚ) = ((q ^ L : ℕ) : ℚ) := by
      rw [add_comm]; exact_mod_cast hN
    have e2 : ((univ.filter fun c : Word q L => hammingDist c w ≤ r ∨ hammingDist c w' ≤ r).card : ℚ)
        + intersectionVolume q L r (hammingDist w w') = ballVolume q L r + ballVolume q L r := by
      exact_mod_cast hU
    linarith
  rw [Nat.cast_pow, hq]

lemma group (w : Word q L) (F : ℕ → ℚ) :
    ∑ w', F (hammingDist w w') = ∑ d ∈ range (L + 1), (shellSize q L d : ℚ) * F d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w' : Word q L => hammingDist w w')
    (t := range (L + 1)) (fun w' _ => mem_range.mpr (Nat.lt_succ_of_le (by
      have := hammingDist_le_card_fintype (x := w) (y := w'); simpa using this)))]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl (fun w' hw' => by rw [(mem_filter.mp hw').2]), sum_const, nsmul_eq_mul,
    shell_count]

end Prob

theorem result : type_of% @OMA.S_mo_102086.main := by
  intro q L r D hq
  haveI : NeZero q := ⟨hq.ne'⟩
  dsimp only
  set Nq : ℚ := ((q ^ L : ℕ) : ℚ) with hNq
  set Vq : ℚ := ((ballVolume q L r : ℕ) : ℚ) with hVq
  set T : ℚ := ∑ d ∈ range (L + 1),
    (shellSize q L d : ℚ) * (Nq - 2 * Vq + intersectionVolume q L r d) ^ D with hT
  have hN0 : Nq ≠ 0 := by rw [hNq]; exact_mod_cast (pow_pos hq L).ne'
  have hcs : ((Fintype.card (Sample q L D) : ℕ) : ℚ) = Nq ^ D := by
    rw [card_sample, hNq]; push_cast; ring
  have hcw : ((Fintype.card (Word q L) : ℕ) : ℚ) = Nq := by rw [card_word]
  have P1 : ∑ s : Sample q L D, ∑ w, a r D w s = Nq * (Nq - Vq) ^ D := by
    rw [sum_comm]
    simp_rw [sum_a]
    rw [sum_const, card_univ, nsmul_eq_mul, hcw]
  have P2 : ∑ s : Sample q L D, ∑ w, ∑ w', a r D w s * a r D w' s = Nq * T := by
    rw [sum_comm]
    have : ∀ w : Word q L, ∑ s : Sample q L D, ∑ w', a r D w s * a r D w' s = T := by
      intro w
      rw [sum_comm]
      simp_rw [sum_aa]
      rw [group w (fun d => (Nq - 2 * Vq + intersectionVolume q L r d) ^ D)]
    rw [sum_congr rfl fun w _ => this w, sum_const, card_univ, nsmul_eq_mul, hcw]
  have hS1 : ∑ s : Sample q L D, (coveredSize r s : ℚ) = Nq * Nq ^ D - Nq * (Nq - Vq) ^ D := by
    simp_rw [cov_eq]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcs, P1]
    ring
  have hsq : ∀ s : Sample q L D, (coveredSize r s : ℚ) ^ 2 =
      Nq ^ 2 - 2 * Nq * ∑ w, a r D w s + ∑ w, ∑ w', a r D w s * a r D w' s := by
    intro s
    rw [cov_eq]
    have e : ∀ X : ℚ, (Nq - X) ^ 2 = Nq ^ 2 - 2 * Nq * X + X * X := fun X => by ring
    rw [e, sum_mul_sum]
  have hS2 : ∑ s : Sample q L D, (coveredSize r s : ℚ) ^ 2 =
      Nq ^ 2 * Nq ^ D - 2 * Nq * (Nq * (Nq - Vq) ^ D) + Nq * T := by
    simp_rw [hsq]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcs, ← mul_sum, P1,
      P2]
    ring
  have hmean : meanCoverage q L r D = Nq * (1 - (1 - Vq / Nq) ^ D) := by
    unfold meanCoverage uniformAverage
    rw [hS1, hcs]
    have hND : Nq ^ D ≠ 0 := pow_ne_zero _ hN0
    rw [show 1 - Vq / Nq = (Nq - Vq) / Nq by field_simp, div_pow]
    field_simp
  refine ⟨hmean, ?_⟩
  unfold varianceCoverage uniformAverage
  rw [hmean]
  set μ : ℚ := Nq * (1 - (1 - Vq / Nq) ^ D) with hμ
  have hexp : ∀ s : Sample q L D, ((coveredSize r s : ℚ) - μ) ^ 2 =
      (coveredSize r s : ℚ) ^ 2 - 2 * μ * (coveredSize r s : ℚ) + μ ^ 2 := fun s => by ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcs, ← mul_sum, hS1,
    hS2]
  have hTs : ∑ d ∈ range (L + 1), (shellSize q L d : ℚ) *
      (1 - (2 * Vq - (intersectionVolume q L r d : ℚ)) / Nq) ^ D = T / Nq ^ D := by
    rw [hT, sum_div]
    refine sum_congr rfl fun d _ => ?_
    rw [show 1 - (2 * Vq - (intersectionVolume q L r d : ℚ)) / Nq =
      (Nq - 2 * Vq + intersectionVolume q L r d) / Nq by field_simp; ring, div_pow, mul_div_assoc]
  rw [hTs, hμ, show 1 - Vq / Nq = (Nq - Vq) / Nq by field_simp, div_pow, div_pow,
    show 2 * D = D + D by ring, pow_add, pow_add]
  have hND : Nq ^ D ≠ 0 := pow_ne_zero _ hN0
  field_simp
  ring

end OMA.P_mo_102086

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := OMA.P_mo_102086.result
