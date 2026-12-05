import OMAReductions.R_oeis_a345079_R1

open Polynomial OMA.S_oeis_a345079

noncomputable def OMA.ofL : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * OMA.ofL l

def OMA.addL : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: r => (a + b) :: OMA.addL l r

def OMA.mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, r => OMA.addL (r.map (a * ·)) (0 :: OMA.mulL l r)

def OMA.expL (p : ℕ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: l => a :: (List.replicate (p - 1) 0 ++ OMA.expL p l)

theorem OMA.ofL_add (l r : List ℤ) : OMA.ofL (OMA.addL l r) = OMA.ofL l + OMA.ofL r := by
  induction l generalizing r with
  | nil => simp [OMA.addL, OMA.ofL]
  | cons a l ih =>
    cases r with
    | nil => simp [OMA.addL, OMA.ofL]
    | cons b r =>
      simp only [OMA.addL, OMA.ofL, ih, map_add]
      ring

theorem OMA.ofL_smul (a : ℤ) (r : List ℤ) : OMA.ofL (r.map (a * ·)) = C a * OMA.ofL r := by
  induction r with
  | nil => simp [OMA.ofL]
  | cons b r ih =>
    simp only [List.map_cons, OMA.ofL, ih, map_mul]
    ring

theorem OMA.ofL_mul (l r : List ℤ) : OMA.ofL (OMA.mulL l r) = OMA.ofL l * OMA.ofL r := by
  induction l with
  | nil => simp [OMA.mulL, OMA.ofL]
  | cons a l ih =>
    simp only [OMA.mulL, OMA.ofL_add, OMA.ofL_smul, OMA.ofL, ih, map_zero, zero_add]
    ring

theorem OMA.ofL_zeros (n : ℕ) (l : List ℤ) :
    OMA.ofL (List.replicate n 0 ++ l) = X ^ n * OMA.ofL l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, OMA.ofL, ih, map_zero, zero_add, pow_succ]
    ring

theorem OMA.ofL_exp (p : ℕ) (hp : 0 < p) (l : List ℤ) :
    OMA.ofL (OMA.expL p l) = expand ℤ p (OMA.ofL l) := by
  induction l with
  | nil => simp [OMA.expL, OMA.ofL]
  | cons a l ih =>
    cases l with
    | nil => simp [OMA.expL, OMA.ofL]
    | cons b r =>
      have e : OMA.expL p (a :: b :: r) =
          a :: (List.replicate (p - 1) 0 ++ OMA.expL p (b :: r)) := rfl
      rw [e, OMA.ofL, OMA.ofL_zeros, ih]
      conv_rhs => rw [OMA.ofL]
      rw [map_add, map_mul, expand_C, expand_X, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hp]

theorem OMA.ofL_coeff (l : List ℤ) (k : ℕ) : (OMA.ofL l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [OMA.ofL]
  | cons a l ih =>
    cases k with
    | zero => simp only [OMA.ofL, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero,
        List.getD_cons_zero]
    | succ k =>
      simp only [OMA.ofL, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, List.getD_cons_succ]
      exact ih k

theorem OMA.step (n m p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ n) (e : m = n * p) (A B : List ℤ)
    (hA : cyclotomic n ℤ = OMA.ofL A) (h : OMA.mulL B A = OMA.expL p A) :
    cyclotomic m ℤ = OMA.ofL B := by
  have h1 := cyclotomic_expand_eq_cyclotomic_mul hp hn ℤ
  rw [hA, ← OMA.ofL_exp p hp.pos, ← h, OMA.ofL_mul, ← e] at h1
  have h0 : OMA.ofL A ≠ 0 := hA ▸ cyclotomic_ne_zero n ℤ
  exact (mul_right_cancel₀ h0 h1).symm

theorem OMA.base (p : ℕ) (hp : p.Prime) (A : List ℤ)
    (h : OMA.ofL A = ∑ i ∈ Finset.range p, X ^ i) : cyclotomic p ℤ = OMA.ofL A := by
  have : Fact p.Prime := ⟨hp⟩
  rw [h, cyclotomic_prime]

theorem OMA.spread (n d : ℕ) (L : List ℤ) (h : cyclotomic n ℤ = OMA.ofL L)
    (hd : n.totient = d) (M m : ℤ) (i j : ℕ) (hi : i < d + 1) (hj : j < d + 1)
    (hM : ∀ k < d + 1, L.getD k 0 ≤ M) (hm : ∀ k < d + 1, m ≤ L.getD k 0)
    (ei : L.getD i 0 = M) (ej : L.getD j 0 = m) : a n = M - m := by
  have hdeg : (cyclotomic n ℤ).natDegree = d := by rw [natDegree_cyclotomic, hd]
  have c : ∀ k, (cyclotomic n ℤ).coeff k = L.getD k 0 := fun k => by rw [h, OMA.ofL_coeff]
  unfold a
  congr 1
  · refine le_antisymm (Finset.sup'_le _ _ fun k hk => ?_) ?_
    · rw [c]
      rw [Finset.mem_range, hdeg] at hk
      exact hM k hk
    · refine Finset.le_sup'_of_le _ (b := i) (Finset.mem_range.2 (by rw [hdeg]; exact hi)) ?_
      rw [c, ei]
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun k hk => ?_)
    · refine Finset.inf'_le_of_le _ (b := j) (Finset.mem_range.2 (by rw [hdeg]; exact hj)) ?_
      rw [c, ej]
    · rw [c]
      rw [Finset.mem_range, hdeg] at hk
      exact hm k hk

theorem OMA.c5 : cyclotomic 5 ℤ = OMA.ofL [1, 1, 1, 1, 1] := by
  refine OMA.base 5 (by norm_num) _ ?_
  simp only [OMA.ofL, Finset.sum_range_succ, Finset.sum_range_zero, map_one]
  ring

theorem OMA.c7 : cyclotomic 7 ℤ = OMA.ofL [1, 1, 1, 1, 1, 1, 1] := by
  refine OMA.base 7 (by norm_num) _ ?_
  simp only [OMA.ofL, Finset.sum_range_succ, Finset.sum_range_zero, map_one]
  ring

theorem OMA.c15 : cyclotomic 15 ℤ = OMA.ofL [1, -1, 0, 1, -1, 1, 0, -1, 1] :=
  OMA.step 5 15 3 (by norm_num) (by norm_num) (by norm_num) _ _ OMA.c5 (by decide +kernel)

theorem OMA.c35 : cyclotomic 35 ℤ =
    OMA.ofL [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1] :=
  OMA.step 7 35 5 (by norm_num) (by norm_num) (by norm_num) _ _ OMA.c7 (by decide +kernel)

def OMA.L105 : List ℤ := [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]

def OMA.L455 : List ℤ := [1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -2, -2, -2, -2, -1, -1, -1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 1, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1, -1, -1, -2, -1, -1, -1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -2, -1, -2, -1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, -1, -1, -1, -2, -1, -1, -1, 0, 0, -1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 1, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, -1, -1, -1, -2, -2, -2, -2, -1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
theorem OMA.c105 : cyclotomic 105 ℤ = OMA.ofL OMA.L105 :=
  OMA.step 15 105 7 (by norm_num) (by norm_num) (by norm_num) _ _ OMA.c15 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem OMA.c455 : cyclotomic 455 ℤ = OMA.ofL OMA.L455 :=
  OMA.step 35 455 13 (by norm_num) (by norm_num) (by norm_num) _ _ OMA.c35 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · refine ⟨2, by norm_num, ?_⟩
    have h : cyclotomic 2 ℤ = OMA.ofL [1, 1] := by
      rw [cyclotomic_two]
      simp only [OMA.ofL, map_one]
      ring
    rw [OMA.spread 2 1 _ h Nat.totient_two 1 1 0 0 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) rfl rfl]
    norm_num
  · refine ⟨4, by norm_num, ?_⟩
    have h : cyclotomic 4 ℤ = OMA.ofL [1, 0, 1] := by
      have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h
      rw [h]
      simp only [OMA.ofL, map_one, map_zero]
      ring
    rw [OMA.spread 4 2 _ h (by decide) 1 0 0 1 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) rfl rfl]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    have h : cyclotomic 1 ℤ = OMA.ofL [-1, 1] := by
      rw [cyclotomic_one]
      simp only [OMA.ofL, map_one, map_neg]
      ring
    rw [OMA.spread 1 1 _ h Nat.totient_one 1 (-1) 1 0 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) rfl rfl]
    norm_num
  · refine ⟨105, by norm_num, ?_⟩
    rw [OMA.spread 105 48 _ OMA.c105 (by decide +kernel) 1 (-2) 0 7 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    norm_num
  · refine ⟨455, by norm_num, ?_⟩
    rw [OMA.spread 455 288 _ OMA.c455 (by
        rw [show 455 = 35 * 13 by norm_num, Nat.totient_mul (by norm_num),
          show 35 = 5 * 7 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
          Nat.totient_prime (by norm_num)])
      2 (-2) 91 78 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    norm_num
