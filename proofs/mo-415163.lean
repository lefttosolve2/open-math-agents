import OMAStatements.S_mo_415163

open Finset Finset.Nat
open OMA.S_mo_415163

private noncomputable abbrev C := Ring.multichoose (R := ℝ)
private noncomputable abbrev D := Ring.choose (R := ℝ)

private lemma choose_neg_eq (x : ℝ) (n : ℕ) :
    D (-x) n = (-1 : ℝ)^n * C x n := by
  change Ring.choose (-x) n = _
  rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma falling_add (x y : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, D x p.1 * D y p.2) = D (x + y) n :=
  (Ring.add_choose_eq n (Commute.all x y)).symm

private lemma rising_add (x y : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, C x p.1 * C y p.2) = C (x+y) n := by
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
  calc
    _ = ∑ p ∈ antidiagonal n, D (-x) p.1 * D (-y) p.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [choose_neg_eq, choose_neg_eq, ← mem_antidiagonal.mp hp, pow_add]
      ring
    _ = D (-(x+y)) n := by rw [falling_add, neg_add]
    _ = _ := choose_neg_eq _ _

private lemma rising_sum (x : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, C x p.2) = C (x+1) n := by
  simpa only [C, Ring.multichoose_one, one_mul, add_comm (1 : ℝ) x]
    using rising_add 1 x n

private lemma rising_weight (x : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, ((p.1 : ℝ)+1) * C x p.2) = C (x+2) n := by
  simpa only [C, Ring.multichoose_two, add_comm (2 : ℝ) x]
    using rising_add 2 x n

private lemma rising_moment (x : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, (p.1 : ℝ) * C x p.2) = C (x+2) n - C (x+1) n := by
  rw [← rising_weight, ← rising_sum (x := x) (n := n), ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

private lemma rising_shift (x : ℝ) (n : ℕ) : x * C (x+1) n = (x+n) * C x n := by
  have h (z : ℝ) : (n.factorial : ℝ) * C z n = (ascPochhammer ℝ n).eval z := by
    simpa only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer z n
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
    (n.factorial : ℝ) ≠ 0)
  calc
    _ = x * ((n.factorial : ℝ) * C (x+1) n) := by ring
    _ = (ascPochhammer ℝ (n+1)).eval x := by
      rw [h, ascPochhammer_succ_left]
      simp
    _ = (n.factorial : ℝ) * ((x+n) * C x n) := by
      rw [ascPochhammer_succ_eval, ← h]
      ring

private lemma regroup (t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ pz ∈ antidiagonal t, ∑ rq ∈ antidiagonal pz.2, ∑ uv ∈ antidiagonal pz.1,
      f uv.1 uv.2 rq.1 rq.2) =
    ∑ ab ∈ antidiagonal t, ∑ ur ∈ antidiagonal ab.1, ∑ vq ∈ antidiagonal ab.2,
      f ur.1 vq.1 ur.2 vq.2 := by
  calc
    _ = ∑ z ∈ (antidiagonal t).sigma (fun pz =>
        (antidiagonal pz.2).sigma (fun _ => antidiagonal pz.1)),
        f z.2.2.1 z.2.2.2 z.2.1.1 z.2.1.2 := by
      simp only [sum_sigma']
    _ = ∑ z ∈ (antidiagonal t).sigma (fun ab =>
        (antidiagonal ab.1).sigma (fun _ => antidiagonal ab.2)),
        f z.2.1.1 z.2.2.1 z.2.1.2 z.2.2.2 := by
      refine sum_nbij' (fun z => ⟨(z.2.2.1+z.2.1.1, z.2.2.2+z.2.1.2),
          ⟨(z.2.2.1,z.2.1.1), (z.2.2.2,z.2.1.2)⟩⟩)
        (fun z => ⟨(z.2.1.1+z.2.2.1, z.2.1.2+z.2.2.2),
          ⟨(z.2.1.2,z.2.2.2), (z.2.1.1,z.2.2.1)⟩⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨⟨p,z⟩, ⟨⟨r,q⟩,⟨u,v⟩⟩⟩ hz
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz ⊢
        obtain ⟨h₀, h₁, h₂⟩ := hz
        exact ⟨by omega, trivial, trivial⟩
      · rintro ⟨⟨a,b⟩, ⟨⟨u,r⟩,⟨v,q⟩⟩⟩ hz
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz ⊢
        obtain ⟨h₀, h₁, h₂⟩ := hz
        exact ⟨by omega, trivial, trivial⟩
      · rintro ⟨⟨p,z⟩, ⟨⟨r,q⟩,⟨u,v⟩⟩⟩ hz
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz
        obtain ⟨_, h, h'⟩ := hz
        subst z
        subst p
        rfl
      · rintro ⟨⟨a,b⟩, ⟨⟨u,r⟩,⟨v,q⟩⟩⟩ hz
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz
        obtain ⟨_, h, h'⟩ := hz
        subst a
        subst b
        rfl
      · intros
        rfl
    _ = _ := by simp only [sum_sigma']

private lemma coefficient_regrouped (x y : ℝ) (t : ℕ) :
    diagonalCoeff x y t =
    ∑ ab ∈ antidiagonal t, ∑ ur ∈ antidiagonal ab.1, ∑ vq ∈ antidiagonal ab.2,
      (((ur.1 : ℝ) + (vq.1 : ℝ) + 1) * C (x+y) ur.2 * D (x+y) vq.2 *
        (-1 : ℝ)^vq.1) /
      (((t : ℝ)+1) * C (x+y+1) (ur.1+ur.2) * D (x+y-1) (vq.1+vq.2)) := by
  rw [← regroup t (fun u v r q =>
    (((u : ℝ) + (v : ℝ) + 1) * C (x+y) r * D (x+y) q * (-1 : ℝ)^v) /
      (((t : ℝ)+1) * C (x+y+1) (u+r) * D (x+y-1) (v+q)))]
  unfold diagonalCoeff
  refine sum_congr rfl fun pz _ => sum_congr rfl fun rq _ => ?_
  conv_rhs => rw [← sum_antidiagonal_swap, sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  rw [rising_add, falling_add]
  simp only [sum_const, card_antidiagonal, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have hp := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))
  have hcast : ((pz.1-k : ℕ) : ℝ) + (k : ℝ) = (pz.1 : ℝ) := by
    exact_mod_cast hp
  simp only [Prod.swap, hcast, C, D]

private lemma weighted_numerator (s : ℝ) (a b : ℕ) :
    (∑ ur ∈ antidiagonal a, ∑ vq ∈ antidiagonal b,
      (((ur.1 : ℝ)+1) + (vq.1 : ℝ)) * C s ur.2 * C (-s) vq.2) =
      C (s+2) a * C (-s+1) b +
      C (s+1) a * (C (-s+2) b - C (-s+1) b) := by
  calc
    _ = ∑ ur ∈ antidiagonal a,
      (((ur.1 : ℝ)+1) * C s ur.2 * C (-s+1) b +
        C s ur.2 * (C (-s+2) b - C (-s+1) b)) := by
      refine sum_congr rfl fun ur _ => ?_
      rw [← rising_moment, ← rising_sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun vq _ => by ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, rising_weight, rising_sum]

private lemma block (s : ℝ) (t a b : ℕ)
    (ha : C (s+1) a ≠ 0) (hb : C (-s+1) b ≠ 0)
    (hplus : s+1 ≠ 0) (hminus : -s+1 ≠ 0) :
    (∑ ur ∈ antidiagonal a, ∑ vq ∈ antidiagonal b,
      (((ur.1 : ℝ) + (vq.1 : ℝ) + 1) * C s ur.2 * D s vq.2 *
        (-1 : ℝ)^vq.1) /
      (((t : ℝ)+1) * C (s+1) (ur.1+ur.2) * D (s-1) (vq.1+vq.2))) =
      (1 + (a : ℝ)/(s+1) + (b : ℝ)/(-s+1)) / ((t : ℝ)+1) := by
  have ht : (t : ℝ)+1 ≠ 0 := by positivity
  have hsigned (k : ℕ) : D s k = (-1 : ℝ)^k * C (-s) k := by
    simpa only [neg_neg] using choose_neg_eq (-s) k
  have hsigned' (k : ℕ) : D (s-1) k = (-1 : ℝ)^k * C (-s+1) k := by
    rw [← choose_neg_eq]
    congr 1
    ring
  calc
    _ = ∑ ur ∈ antidiagonal a, ∑ vq ∈ antidiagonal b,
      ((((ur.1 : ℝ)+1) + (vq.1 : ℝ)) * C s ur.2 * C (-s) vq.2) /
      (((t : ℝ)+1) * C (s+1) a * C (-s+1) b) := by
      refine sum_congr rfl fun ur hur => sum_congr rfl fun vq hvq => ?_
      have hv := mem_antidiagonal.mp hvq
      rw [mem_antidiagonal.mp hur, ← hv, hsigned, hsigned', pow_add]
      have hsign : (-1 : ℝ)^vq.1 * (-1 : ℝ)^vq.2 ≠ 0 := by
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
      rw [hv]
      field_simp
      ring
    _ = _ := by
      simp_rw [← sum_div]
      rw [weighted_numerator]
      have hA := rising_shift (s+1) a
      have hB := rising_shift (-s+1) b
      rw [show s+1+1 = s+2 by ring] at hA
      rw [show -s+1+1 = -s+2 by ring] at hB
      rw [show C (s+2) a = (s+1+(a : ℝ)) * C (s+1) a / (s+1) from
        (eq_div_iff hplus).mpr (by simpa only [mul_comm (C (s+2) a)] using hA)]
      rw [show C (-s+2) b = (-s+1+(b : ℝ)) * C (-s+1) b / (-s+1) from
        (eq_div_iff hminus).mpr (by simpa only [mul_comm (C (-s+2) b)] using hB)]
      field_simp
      ring

private lemma average (s : ℝ) (t : ℕ) (hplus : s+1 ≠ 0) (hminus : -s+1 ≠ 0) :
    (∑ ab ∈ antidiagonal t,
      (1 + (ab.1 : ℝ)/(s+1) + (ab.2 : ℝ)/(-s+1)) / ((t : ℝ)+1)) =
    (t : ℝ)+1 - (t : ℝ)*s^2/(s^2-1) := by
  have ht : (t : ℝ)+1 ≠ 0 := by positivity
  have hprod : s^2-1 ≠ 0 := by
    have h := mul_ne_zero hplus hminus
    rw [show s^2-1 = -((s+1)*(-s+1)) by ring]
    exact neg_ne_zero.mpr h
  have hc : (∑ _ab ∈ antidiagonal t, (1 : ℝ)) = (t : ℝ)+1 := by
    simp [card_antidiagonal]
  have hswap : (∑ ab ∈ antidiagonal t, (ab.2 : ℝ)) =
      ∑ ab ∈ antidiagonal t, (ab.1 : ℝ) :=
    sum_antidiagonal_swap (f := fun p => (p.1 : ℝ))
  have hsum : (∑ ab ∈ antidiagonal t, (ab.1 : ℝ)) = ((t : ℝ)+1)*t/2 := by
    have hpair : (∑ ab ∈ antidiagonal t, (ab.1 : ℝ)) +
        (∑ ab ∈ antidiagonal t, (ab.2 : ℝ)) = ((t : ℝ)+1)*t := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ab ∈ antidiagonal t, (t : ℝ) := by
          refine sum_congr rfl fun ab hab => ?_
          exact_mod_cast mem_antidiagonal.mp hab
        _ = _ := by simp [card_antidiagonal, nsmul_eq_mul]
    rw [hswap] at hpair
    linarith
  rw [← sum_div, sum_add_distrib, sum_add_distrib, hc]
  rw [show (∑ ab ∈ antidiagonal t, (ab.1 : ℝ)/(s+1)) =
    (((t : ℝ)+1)*t/2)/(s+1) by rw [← sum_div, hsum]]
  rw [show (∑ ab ∈ antidiagonal t, (ab.2 : ℝ)/(-s+1)) =
    (((t : ℝ)+1)*t/2)/(-s+1) by rw [← sum_div, hswap, hsum]]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_415163.main := by
  intro x y hr hf t
  have hplus : x+y+1 ≠ 0 := by simpa [Ring.multichoose_one_right] using hr 1
  have hminus : -(x+y)+1 ≠ 0 := by
    have h : x+y-1 ≠ 0 := by simpa [Ring.choose_one_right] using hf 1
    rw [show -(x+y)+1 = -(x+y-1) by ring]
    exact neg_ne_zero.mpr h
  have hfall (b : ℕ) : C (-(x+y)+1) b ≠ 0 := by
    intro hb
    have hneg := choose_neg_eq (-(x+y)+1) b
    rw [hb, mul_zero, show -(-(x+y)+1) = x+y-1 by ring] at hneg
    exact hf b hneg
  rw [coefficient_regrouped, ← average (x+y) t hplus hminus]
  exact sum_congr rfl fun ab _ =>
    block (x+y) t ab.1 ab.2 (hr _) (hfall _) hplus hminus
