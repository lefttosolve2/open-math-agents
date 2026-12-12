import OMAStatements.S_mo_153682
import Mathlib

/-!
Part 1 (and the first half of part 4): look at the largest value M of d_i * deg(γ_i).  If it were
attained at a single index, the coefficient of X^M in the sum would be a_i * lc(γ_i)^(d_i), which
is nonzero; so two indices attain it, and the divisibility statements are arithmetic of the
coprime parts of d_i, d_j.  Part 2: the curve X^(d_j/g) at i and c X^(d_i/g) at j with
a_i + a_j c^(d_j) = 0.  Part 3: every term of the monomial curve is a_i p_i^(d_i) X^D.  Part 4:
the curves (X, X^2, 0) and (X, X^2, X^3).
-/

open OMA.S_mo_153682 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_153682.main := by
  have hA : ∀ x y g x' y' : ℕ, 0 < g → x = g * x' → y = g * y' →
      x / g = x' ∧ y / g = y' ∧ max x y / g = max x' y' ∧ y' * x = x' * y := by
    intro x y g x' y' hg hx hy
    subst hx hy
    refine ⟨Nat.mul_div_cancel_left x' hg, Nat.mul_div_cancel_left y' hg, ?_, by ring⟩
    rcases le_total x' y' with h | h
    · rw [max_eq_right (Nat.mul_le_mul_left g h), max_eq_right h]
      exact Nat.mul_div_cancel_left y' hg
    · rw [max_eq_left (Nat.mul_le_mul_left g h), max_eq_left h]
      exact Nat.mul_div_cancel_left x' hg
  have hB : ∀ g x' y' m k S : ℕ, 0 < g → Nat.Coprime x' y' → 0 < g * x' * m →
      g * x' * m = g * y' * k → m ≤ S → k ≤ S →
      1 ≤ m ∧ 1 ≤ k ∧ y' ∣ m ∧ x' ∣ k ∧ max x' y' ≤ S ∧ (x' ≠ y' → 2 ≤ S) := by
    intro g x' y' m k S hg hcop hpos heq hm hk
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by
      rw [h, Nat.mul_zero] at hpos
      exact lt_irrefl 0 hpos)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by
      rw [heq, h, Nat.mul_zero] at hpos
      exact lt_irrefl 0 hpos)
    have h2 : x' * m = y' * k := by
      have h3 : g * (x' * m) = g * (y' * k) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact heq
      exact Nat.eq_of_mul_eq_mul_left hg h3
    have hy : y' ∣ m := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm ⟨k, h2⟩
    have hx : x' ∣ k := Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨m, h2.symm⟩
    have hy' : y' ≤ m := Nat.le_of_dvd hm1 hy
    have hx' : x' ≤ k := Nat.le_of_dvd hk1 hx
    refine ⟨hm1, hk1, hy, hx, max_le (hx'.trans hk) (hy'.trans hm), fun hne => ?_⟩
    by_contra hS
    obtain rfl : m = 1 := by omega
    obtain rfl : k = 1 := by omega
    rw [Nat.mul_one, Nat.mul_one] at h2
    exact hne h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n K _ a d γ ha hd hon hnc
    have key : ∃ i j : Fin n, i ≠ j ∧ 0 < d i * (γ i).natDegree ∧
        d i * (γ i).natDegree = d j * (γ j).natDegree := by
      obtain ⟨i1, hi1⟩ := hnc
      obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun i => d i * (γ i).natDegree) ⟨i1, Finset.mem_univ i1⟩
      have hmax' : ∀ j, d j * (γ j).natDegree ≤ d i0 * (γ i0).natDegree :=
        fun j => hmax j (Finset.mem_univ j)
      have hpos : 0 < d i0 * (γ i0).natDegree :=
        lt_of_lt_of_le (Nat.mul_pos (by have := hd i1; omega) hi1) (hmax' i1)
      by_cases h : ∃ j, j ≠ i0 ∧ d j * (γ j).natDegree = d i0 * (γ i0).natDegree
      · obtain ⟨j, hj, e⟩ := h
        exact ⟨i0, j, fun e' => hj e'.symm, hpos, e.symm⟩
      · exfalso
        have hne : γ i0 ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero, Nat.mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hon' : ∑ i, Polynomial.C (a i) * γ i ^ d i = 0 := hon
        have hco : ∑ i, (Polynomial.C (a i) * γ i ^ d i).coeff (d i0 * (γ i0).natDegree) = 0 := by
          rw [← Polynomial.finsetSum_coeff, hon', Polynomial.coeff_zero]
        have hoff : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i0 →
            (Polynomial.C (a j) * γ j ^ d j).coeff (d i0 * (γ i0).natDegree) = 0 := by
          intro j _ hj
          have hlt : d j * (γ j).natDegree < d i0 * (γ i0).natDegree :=
            lt_of_le_of_ne (hmax' j) (fun e => h ⟨j, hj, e⟩)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Polynomial.natDegree_pow]; exact hlt), mul_zero]
        rw [Finset.sum_eq_single i0 hoff (fun hh => absurd (Finset.mem_univ i0) hh),
          Polynomial.coeff_C_mul, ← Polynomial.natDegree_pow, Polynomial.coeff_natDegree,
          Polynomial.leadingCoeff_pow] at hco
        exact mul_ne_zero (ha i0) (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hne)) hco
    obtain ⟨i, j, hij, hpos, heq⟩ := key
    obtain ⟨x', hx⟩ := Nat.gcd_dvd_left (d i) (d j)
    obtain ⟨y', hy⟩ := Nat.gcd_dvd_right (d i) (d j)
    have hg : 0 < Nat.gcd (d i) (d j) := Nat.gcd_pos_of_pos_left _ (by have := hd i; omega)
    obtain ⟨e1, e2, e3, -⟩ := hA _ _ _ _ _ hg hx hy
    have hcop : Nat.Coprime x' y' := by
      have h := Nat.coprime_div_gcd_div_gcd hg
      rw [e1, e2] at h
      exact h
    have hSi : (γ i).natDegree ≤ curveDeg γ :=
      Finset.le_sup (f := fun i => (γ i).natDegree) (Finset.mem_univ i)
    have hSj : (γ j).natDegree ≤ curveDeg γ :=
      Finset.le_sup (f := fun i => (γ i).natDegree) (Finset.mem_univ j)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB _ x' y' _ _ _ hg hcop
      (by rw [← hx]; exact hpos) (by rw [← hx, ← hy]; exact heq) hSi hSj
    refine ⟨⟨i, j, hij, b1, b2, heq, ?_, ?_, ?_⟩, fun hinj => b6 (fun hxy => hij (hinj ?_))⟩
    · rw [e2]
      exact b3
    · rw [e1]
      exact b4
    · show max (d i) (d j) / Nat.gcd (d i) (d j) ≤ _
      rw [e3]
      exact b5
    · rw [hxy] at hx
      exact hx.trans hy.symm
  · intro n K _ _ a d ha hd i j hij
    obtain ⟨x', hx⟩ := Nat.gcd_dvd_left (d i) (d j)
    obtain ⟨y', hy⟩ := Nat.gcd_dvd_right (d i) (d j)
    have hg : 0 < Nat.gcd (d i) (d j) := Nat.gcd_pos_of_pos_left _ (by have := hd i; omega)
    obtain ⟨-, -, e3, e4⟩ := hA _ _ _ _ _ hg hx hy
    have hy1 : 1 ≤ y' := Nat.pos_of_ne_zero (fun h => by
      rw [h, Nat.mul_zero] at hy
      have := hd j
      omega)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-a i / a j)
      (show 0 < d j by have := hd j; omega)
    have hc' : a j * c ^ d j = -a i := by
      rw [hc, ← mul_div_assoc, mul_div_cancel_left₀ _ (ha j)]
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, zero_pow (show d j ≠ 0 by have := hd j; omega), mul_zero] at hc'
      exact ha i (neg_eq_zero.mp hc'.symm)
    obtain ⟨γ, hγi, hγj, hγk⟩ : ∃ γ : Fin n → Polynomial K, γ i = Polynomial.X ^ y' ∧
        γ j = Polynomial.C c * Polynomial.X ^ x' ∧ ∀ k, k ≠ i → k ≠ j → γ k = 0 :=
      ⟨fun k => if k = i then Polynomial.X ^ y' else
        if k = j then Polynomial.C c * Polynomial.X ^ x' else 0, if_pos rfl,
        by
          show (if j = i then Polynomial.X ^ y' else
            if j = j then Polynomial.C c * Polynomial.X ^ x' else 0) = _
          rw [if_neg hij.symm, if_pos rfl],
        by
          intro k h1 h2
          show (if k = i then Polynomial.X ^ y' else
            if k = j then Polynomial.C c * Polynomial.X ^ x' else 0) = _
          rw [if_neg h1, if_neg h2]⟩
    have s1 : (γ i).natDegree ≤ Finset.univ.sup (fun k => (γ k).natDegree) :=
      Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ i)
    have s2 : (γ j).natDegree ≤ Finset.univ.sup (fun k => (γ k).natDegree) :=
      Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ j)
    rw [hγi, Polynomial.natDegree_X_pow] at s1
    rw [hγj, Polynomial.natDegree_C_mul_X_pow _ _ hc0] at s2
    refine ⟨γ, ?_, ⟨i, ?_⟩, ?_⟩
    · show ∑ k, Polynomial.C (a k) * γ k ^ d k = 0
      have hoff : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ i ∧ k ≠ j →
          Polynomial.C (a k) * γ k ^ d k = 0 := by
        intro k _ hk
        rw [hγk k hk.1 hk.2, zero_pow (show d k ≠ 0 by have := hd k; omega), mul_zero]
      rw [Finset.sum_eq_add i j hij hoff (fun hh => absurd (Finset.mem_univ i) hh)
        (fun hh => absurd (Finset.mem_univ j) hh), hγi, hγj, ← pow_mul, mul_pow, ← pow_mul, e4,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, hc', ← add_mul, ← Polynomial.C_add,
        add_neg_cancel, Polynomial.C_0, zero_mul]
    · rw [hγi, Polynomial.natDegree_X_pow]
      exact hy1
    · show Finset.univ.sup (fun k => (γ k).natDegree) = max (d i) (d j) / Nat.gcd (d i) (d j)
      rw [e3]
      apply le_antisymm
      · refine Finset.sup_le (fun k _ => ?_)
        show (γ k).natDegree ≤ max x' y'
        by_cases h1 : k = i
        · rw [h1, hγi, Polynomial.natDegree_X_pow]
          exact le_max_right _ _
        · by_cases h2 : k = j
          · rw [h2, hγj, Polynomial.natDegree_C_mul_X_pow _ _ hc0]
            exact le_max_left _ _
          · rw [hγk k h1 h2, Polynomial.natDegree_zero]
            exact Nat.zero_le _
      · exact max_le s2 s1
  · intro n K _ a d D p hd hD hdvd hp hpne w γ
    have hp' : ∑ i, a i * p i ^ d i = 0 := hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ∑ i, Polynomial.C (a i) * (Polynomial.C (p i) * Polynomial.X ^ (D / d i)) ^ d i = 0
      have hterm : ∀ i, Polynomial.C (a i) * (Polynomial.C (p i) * Polynomial.X ^ (D / d i)) ^ d i
          = Polynomial.C (a i * p i ^ d i) * Polynomial.X ^ D := by
        intro i
        rw [mul_pow, ← pow_mul, Nat.div_mul_cancel (hdvd i), ← Polynomial.C_pow, ← mul_assoc,
          ← Polynomial.C_mul]
      have hsum : ∑ i, Polynomial.C (a i) * (Polynomial.C (p i) * Polynomial.X ^ (D / d i)) ^ d i
          = ∑ i, Polynomial.C (a i * p i ^ d i) * Polynomial.X ^ D :=
        Finset.sum_congr rfl (fun i _ => hterm i)
      have hC : ∑ i, Polynomial.C (a i * p i ^ d i) = Polynomial.C (∑ i, a i * p i ^ d i) :=
        (map_sum Polynomial.C _ _).symm
      rw [hsum, ← Finset.sum_mul, hC, hp', Polynomial.C_0, zero_mul]
    · obtain ⟨i, hi⟩ := hpne
      refine ⟨i, ?_⟩
      show 1 ≤ (Polynomial.C (p i) * Polynomial.X ^ (D / d i)).natDegree
      rw [Polynomial.natDegree_C_mul_X_pow _ _ hi]
      exact Nat.div_pos (Nat.le_of_dvd hD (hdvd i)) (by have := hd i; omega)
    · show Finset.univ.sup (fun i => (γ i).natDegree) ≤ Finset.univ.sup w
      refine Finset.sup_le (fun i _ => ?_)
      show (Polynomial.C (p i) * Polynomial.X ^ (D / d i)).natDegree ≤ Finset.univ.sup w
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (p i) (D / d i))
        (Finset.le_sup (f := w) (Finset.mem_univ i))
    · intro i
      show 2 * (D / d i) ≤ D
      calc 2 * (D / d i) ≤ d i * (D / d i) := Nat.mul_le_mul_right _ (hd i)
        _ = D := Nat.mul_div_cancel' (hdvd i)
    · intro t
      show ∑ i, a i * ((Polynomial.C (p i) * Polynomial.X ^ (D / d i)).eval t) ^ d i = 0
      have hterm : ∀ i, a i * ((Polynomial.C (p i) * Polynomial.X ^ (D / d i)).eval t) ^ d i
          = a i * p i ^ d i * t ^ D := by
        intro i
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_pow, ← pow_mul, Nat.div_mul_cancel (hdvd i), mul_assoc]
      have hsum : ∑ i, a i * ((Polynomial.C (p i) * Polynomial.X ^ (D / d i)).eval t) ^ d i
          = ∑ i, a i * p i ^ d i * t ^ D :=
        Finset.sum_congr rfl (fun i _ => hterm i)
      rw [hsum, ← Finset.sum_mul, hp', zero_mul]
    · intro i₀ h
      show D / d i₀ = 1
      rw [h]
      exact Nat.div_self hD
  · intro d
    have hd2 : ∀ i : Fin 3, 2 ≤ (if i = 0 then 6 else if i = 1 then 3 else 2 : ℕ) := by decide
    have hinj : ∀ i j : Fin 3, (if i = 0 then 6 else if i = 1 then 3 else 2 : ℕ) =
        (if j = 0 then 6 else if j = 1 then 3 else 2) → i = j := by decide
    refine ⟨?_, ?_, ?_⟩
    · intro K _ a γ ha hon hnc
      have hd : ∀ i, 2 ≤ d i := hd2
      have key : ∃ i j : Fin 3, i ≠ j ∧ 0 < d i * (γ i).natDegree ∧
          d i * (γ i).natDegree = d j * (γ j).natDegree := by
        obtain ⟨i1, hi1⟩ := hnc
        obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ
          (fun i => d i * (γ i).natDegree) ⟨i1, Finset.mem_univ i1⟩
        have hmax' : ∀ j, d j * (γ j).natDegree ≤ d i0 * (γ i0).natDegree :=
          fun j => hmax j (Finset.mem_univ j)
        have hpos : 0 < d i0 * (γ i0).natDegree :=
          lt_of_lt_of_le (Nat.mul_pos (by have := hd i1; omega) hi1) (hmax' i1)
        by_cases h : ∃ j, j ≠ i0 ∧ d j * (γ j).natDegree = d i0 * (γ i0).natDegree
        · obtain ⟨j, hj, e⟩ := h
          exact ⟨i0, j, fun e' => hj e'.symm, hpos, e.symm⟩
        · exfalso
          have hne : γ i0 ≠ 0 := by
            intro h0
            rw [h0, Polynomial.natDegree_zero, Nat.mul_zero] at hpos
            exact lt_irrefl 0 hpos
          have hon' : ∑ i, Polynomial.C (a i) * γ i ^ d i = 0 := hon
          have hco : ∑ i, (Polynomial.C (a i) * γ i ^ d i).coeff (d i0 * (γ i0).natDegree)
              = 0 := by
            rw [← Polynomial.finsetSum_coeff, hon', Polynomial.coeff_zero]
          have hoff : ∀ j ∈ (Finset.univ : Finset (Fin 3)), j ≠ i0 →
              (Polynomial.C (a j) * γ j ^ d j).coeff (d i0 * (γ i0).natDegree) = 0 := by
            intro j _ hj
            have hlt : d j * (γ j).natDegree < d i0 * (γ i0).natDegree :=
              lt_of_le_of_ne (hmax' j) (fun e => h ⟨j, hj, e⟩)
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [Polynomial.natDegree_pow]; exact hlt), mul_zero]
          rw [Finset.sum_eq_single i0 hoff (fun hh => absurd (Finset.mem_univ i0) hh),
            Polynomial.coeff_C_mul, ← Polynomial.natDegree_pow, Polynomial.coeff_natDegree,
            Polynomial.leadingCoeff_pow] at hco
          exact mul_ne_zero (ha i0) (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hne)) hco
      obtain ⟨i, j, hij, hpos, heq⟩ := key
      obtain ⟨x', hx⟩ := Nat.gcd_dvd_left (d i) (d j)
      obtain ⟨y', hy⟩ := Nat.gcd_dvd_right (d i) (d j)
      have hg : 0 < Nat.gcd (d i) (d j) := Nat.gcd_pos_of_pos_left _ (by have := hd i; omega)
      obtain ⟨e1, e2, -, -⟩ := hA _ _ _ _ _ hg hx hy
      have hcop : Nat.Coprime x' y' := by
        have h := Nat.coprime_div_gcd_div_gcd hg
        rw [e1, e2] at h
        exact h
      have hSi : (γ i).natDegree ≤ curveDeg γ :=
        Finset.le_sup (f := fun i => (γ i).natDegree) (Finset.mem_univ i)
      have hSj : (γ j).natDegree ≤ curveDeg γ :=
        Finset.le_sup (f := fun i => (γ i).natDegree) (Finset.mem_univ j)
      obtain ⟨-, -, -, -, -, b6⟩ := hB _ x' y' _ _ _ hg hcop
        (by rw [← hx]; exact hpos) (by rw [← hx, ← hy]; exact heq) hSi hSj
      refine b6 (fun hxy => hij (hinj i j ?_))
      rw [hxy] at hx
      exact hx.trans hy.symm
    · intro a₃ a
      obtain ⟨γ, h0, h1, h2⟩ : ∃ γ : Fin 3 → Polynomial ℚ, γ 0 = Polynomial.X ∧
          γ 1 = Polynomial.X ^ 2 ∧ γ 2 = 0 :=
        ⟨fun i => if i = 0 then Polynomial.X else if i = 1 then Polynomial.X ^ 2 else 0,
          rfl, rfl, rfl⟩
      have n0 : (γ 0).natDegree = 1 := by
        rw [h0]
        exact Polynomial.natDegree_X
      have n1 : (γ 1).natDegree = 2 := by
        rw [h1]
        exact Polynomial.natDegree_X_pow 2
      have n2 : (γ 2).natDegree = 0 := by
        rw [h2]
        exact Polynomial.natDegree_zero
      have s : (γ 1).natDegree ≤ Finset.univ.sup (fun i : Fin 3 => (γ i).natDegree) :=
        Finset.le_sup (f := fun i : Fin 3 => (γ i).natDegree) (Finset.mem_univ 1)
      refine ⟨γ, ?_, ⟨0, le_of_eq n0.symm⟩, ?_⟩
      · show ∑ i : Fin 3, Polynomial.C (a i) * γ i ^ d i = 0
        rw [Fin.sum_univ_three, h0, h1, h2]
        show Polynomial.C (1 : ℚ) * Polynomial.X ^ 6 +
          Polynomial.C (-1 : ℚ) * (Polynomial.X ^ 2) ^ 3 + Polynomial.C a₃ * 0 ^ 2 = 0
        rw [Polynomial.C_neg, Polynomial.C_1]
        ring
      · show Finset.univ.sup (fun i : Fin 3 => (γ i).natDegree) = 2
        apply le_antisymm
        · refine Finset.sup_le (fun i _ => ?_)
          fin_cases i
          · show (γ 0).natDegree ≤ 2
            rw [n0]
            omega
          · show (γ 1).natDegree ≤ 2
            exact le_of_eq n1
          · show (γ 2).natDegree ≤ 2
            rw [n2]
            omega
        · rw [n1] at s
          exact s
    · intro a p w γ
      have d0 : d 0 = 6 := rfl
      have d1 : d 1 = 3 := rfl
      have d2 : d 2 = 2 := rfl
      have q0 : 6 / d 0 = 1 := (congrArg (fun t : ℕ => 6 / t) d0).trans (by decide)
      have q1 : 6 / d 1 = 2 := (congrArg (fun t : ℕ => 6 / t) d1).trans (by decide)
      have q2 : 6 / d 2 = 3 := (congrArg (fun t : ℕ => 6 / t) d2).trans (by decide)
      have g0 : γ 0 = Polynomial.C (1 : ℚ) * Polynomial.X ^ 1 := by
        show Polynomial.C (1 : ℚ) * Polynomial.X ^ (6 / d 0) =
          Polynomial.C (1 : ℚ) * Polynomial.X ^ 1
        rw [q0]
      have g1 : γ 1 = Polynomial.C (1 : ℚ) * Polynomial.X ^ 2 := by
        show Polynomial.C (1 : ℚ) * Polynomial.X ^ (6 / d 1) =
          Polynomial.C (1 : ℚ) * Polynomial.X ^ 2
        rw [q1]
      have g2 : γ 2 = Polynomial.C (1 : ℚ) * Polynomial.X ^ 3 := by
        show Polynomial.C (1 : ℚ) * Polynomial.X ^ (6 / d 2) =
          Polynomial.C (1 : ℚ) * Polynomial.X ^ 3
        rw [q2]
      have n0 : (γ 0).natDegree = 1 := by
        rw [g0]
        exact Polynomial.natDegree_C_mul_X_pow 1 (1 : ℚ) one_ne_zero
      have n1 : (γ 1).natDegree = 2 := by
        rw [g1]
        exact Polynomial.natDegree_C_mul_X_pow 2 (1 : ℚ) one_ne_zero
      have n2 : (γ 2).natDegree = 3 := by
        rw [g2]
        exact Polynomial.natDegree_C_mul_X_pow 3 (1 : ℚ) one_ne_zero
      have s : (γ 2).natDegree ≤ Finset.univ.sup (fun i : Fin 3 => (γ i).natDegree) :=
        Finset.le_sup (f := fun i : Fin 3 => (γ i).natDegree) (Finset.mem_univ 2)
      refine ⟨?_, ?_, ?_⟩
      · show ∑ i : Fin 3, Polynomial.C (a i) * γ i ^ d i = 0
        rw [Fin.sum_univ_three, g0, g1, g2]
        show Polynomial.C (1 : ℚ) * (Polynomial.C (1 : ℚ) * Polynomial.X ^ 1) ^ 6 +
          Polynomial.C (1 : ℚ) * (Polynomial.C (1 : ℚ) * Polynomial.X ^ 2) ^ 3 +
          Polynomial.C (-2 : ℚ) * (Polynomial.C (1 : ℚ) * Polynomial.X ^ 3) ^ 2 = 0
        have h2 : Polynomial.C (-2 : ℚ) = -(1 : Polynomial ℚ) + -1 := by
          rw [show (-2 : ℚ) = -1 + -1 by norm_num, Polynomial.C_add, Polynomial.C_neg,
            Polynomial.C_1]
        rw [h2, Polynomial.C_1]
        ring
      · intro i
        fin_cases i
        · show 1 ≤ (γ 0).natDegree
          exact le_of_eq n0.symm
        · show 1 ≤ (γ 1).natDegree
          rw [n1]
          omega
        · show 1 ≤ (γ 2).natDegree
          rw [n2]
          omega
      · show Finset.univ.sup (fun i : Fin 3 => (γ i).natDegree) = 3
        apply le_antisymm
        · refine Finset.sup_le (fun i _ => ?_)
          fin_cases i
          · show (γ 0).natDegree ≤ 3
            rw [n0]
            omega
          · show (γ 1).natDegree ≤ 3
            rw [n1]
            omega
          · show (γ 2).natDegree ≤ 3
            exact le_of_eq n2
        · rw [n2] at s
          exact s
