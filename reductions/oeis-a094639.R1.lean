import OMAStatements.S_oeis_a094639

-- Reduction oeis-a094639.R1
-- Credit: @dywsy21

namespace OMA.R_oeis_a094639_R1

open Polynomial
open OMA.S_oeis_a094639

-- The two prime witnesses can be different. Put t = floor(sqrt(n/2)).
-- At the first prime the binomial sum has no roots over extensions of degree <= t.
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ (p r : ℕ) (_hp : Fact p.Prime), p = 2 * r + 1 ∧ n ≤ r ∧
    ∀ z : AlgebraicClosure (ZMod p),
      (∑ k ∈ Finset.range (n + 1), ((r + 1).choose (k + 1) :
          AlgebraicClosure (ZMod p)) ^ 2 * z ^ k) = 0 →
      ∀ d : ℕ, 0 < d → z ^ (p ^ d) = z → Nat.sqrt (n / 2) < d

-- At the second prime some root has Frobenius orbit of size at least n - t.
-- Here p need only exceed n+1, so the last coefficients may vanish.
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ (p r : ℕ) (_hp : Fact p.Prime), p = 2 * r + 1 ∧ n < 2 * r ∧
    ∃ z : AlgebraicClosure (ZMod p),
      (∑ k ∈ Finset.range (n + 1), ((r + 1).choose (k + 1) :
          AlgebraicClosure (ZMod p)) ^ 2 * z ^ k) = 0 ∧
      ∀ d : ℕ, 0 < d → z ^ (p ^ d) = z → n ≤ d + Nat.sqrt (n / 2)

lemma catalan_step (k : ℕ) :
    (k + 1 + 1) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  rw [succ_mul_catalan_eq_centralBinom, Nat.succ_mul_centralBinom_succ,
    ← succ_mul_catalan_eq_centralBinom]
  simp only [Nat.succ_eq_add_one]
  ring

-- Use a signed identity before squaring. The recurrence still works when k > r.
lemma catalan_cast {K : Type*} [Field K] {p r : ℕ} [CharP K p]
    (hp : p = 2 * r + 1) {k : ℕ} (hk : k + 1 < p) :
    (catalan k : K) = 2 * (-4 : K) ^ k * ((r + 1).choose (k + 1) : K) := by
  have hr : 2 * (r : K) + 1 = 0 := by
    have h : ((2 * r + 1 : ℕ) : K) = 0 := hp ▸ CharP.cast_eq_zero K p
    push_cast at h
    exact h
  induction k with
  | zero =>
    rw [catalan_zero, Nat.choose_one_right]
    push_cast
    linear_combination -hr
  | succ k ih =>
    have hc : ((r + 1).choose (k + 1 + 1) : K) * (k + 1 + 1 : K) =
        ((r + 1).choose (k + 1) : K) * ((r : K) - k) := by
      by_cases hkr : k ≤ r
      · have h := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq (r + 1) (k + 1))
        rw [Nat.succ_sub_succ_eq_sub] at h
        push_cast [Nat.cast_sub hkr] at h
        exact h
      · rw [Nat.choose_eq_zero_of_lt (show r + 1 < k + 1 + 1 by omega),
          Nat.choose_eq_zero_of_lt (show r + 1 < k + 1 by omega)]
        simp
    have ha := congrArg (Nat.cast : ℕ → K) (catalan_step k)
    push_cast at ha
    have hne : (k + 1 + 1 : K) ≠ 0 := by
      have h : ((k + 1 + 1 : ℕ) : K) ≠ 0 :=
        (CharP.cast_eq_zero_iff K p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)
      push_cast at h
      exact h
    apply mul_left_cancel₀ hne
    rw [ha, ih (by omega), pow_succ]
    calc
      _ = (2 * (-4 : K) ^ k * -4) *
            (((r + 1).choose (k + 1) : K) * ((r : K) - k)) := by
        linear_combination (4 * (-4 : K) ^ k * ((r + 1).choose (k + 1) : K)) * hr
      _ = _ := by rw [← hc]; ring

-- The minimal polynomial gives a return time bounded by the degree of any
-- nonzero polynomial vanishing at x. Multiplication by 16 preserves this return.
lemma irreducible_period {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    {f : k[X]} (hf : Irreducible f) {x : K} (hx : aeval x f = 0) :
    x ^ (Nat.card k ^ f.natDegree) = x := by
  have hd := (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := f.natDegree)).mp dvd_rfl
  have hy := aeval_eq_zero_of_dvd_aeval_eq_zero hd hx
  rwa [map_sub, aeval_X_pow, aeval_X, sub_eq_zero] at hy

lemma root_period {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [Algebra.IsIntegral (ZMod p) K]
    {f : (ZMod p)[X]} (hf : f ≠ 0) {x : K} (hx : aeval x f = 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ f.natDegree ∧ (16 * x) ^ (p ^ d) = 16 * x := by
  have hi : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  have hy := irreducible_period (minpoly.irreducible hi) (minpoly.aeval (ZMod p) x)
  rw [Nat.card_eq_fintype_card, ZMod.card] at hy
  have hn (d : ℕ) : (16 : K) ^ (p ^ d) = 16 := by
    have h := congrArg (algebraMap (ZMod p) K)
      (ZMod.pow_card_pow (n := d) (16 : ZMod p))
    simpa only [map_pow, map_ofNat] using h
  refine ⟨_, minpoly.natDegree_pos hi, natDegree_le_of_dvd (minpoly.dvd _ _ hx) hf, ?_⟩
  rw [mul_pow, hy, hn]

lemma binomial_evaluation {p r n : ℕ} [Fact p.Prime] (hp : p = 2 * r + 1)
    (hn : n < 2 * r) (x : AlgebraicClosure (ZMod p)) :
    aeval x ((∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k).map
      (Int.castRingHom (ZMod p))) =
    4 * ∑ k ∈ Finset.range (n + 1), ((r + 1).choose (k + 1) :
        AlgebraicClosure (ZMod p)) ^ 2 * (16 * x) ^ k := by
  rw [Polynomial.map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range.mp hk
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_mul, aeval_C, aeval_X_pow]
  simp only [map_pow, map_natCast]
  rw [catalan_cast hp (show k + 1 < p by omega), mul_pow, mul_pow, mul_pow,
    ← pow_mul, mul_comm k 2, pow_mul, show (-4 : AlgebraicClosure (ZMod p)) ^ 2 = 16 by norm_num]
  ring

lemma integer_data (n : ℕ) :
    let F : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k
    F.coeff 0 = 1 ∧ F.natDegree = n ∧ F.leadingCoeff = (catalan n : ℤ) ^ 2 ∧
    F.map (Int.castRingHom ℚ) = catalanSqPoly n := by
  intro F
  have hc : F.coeff n = (catalan n : ℤ) ^ 2 := by
    simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
    simp
  have hcn : catalan n ≠ 0 := by
    have h := Nat.centralBinom_pos n
    rw [← succ_mul_catalan_eq_centralBinom] at h
    intro h0
    simp [h0] at h
  have hd : F.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_sum_le_of_forall_le
      exact fun i hi => (natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · rw [hc]
      exact pow_ne_zero 2 (by exact_mod_cast hcn)
  refine ⟨?_, hd, ?_, ?_⟩
  · simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
    simp [catalan_zero]
  · rwa [leadingCoeff, hd]
  · simp [F, catalanSqPoly, Polynomial.map_sum]

lemma good_leading {p n : ℕ} [hp : Fact p.Prime] (hn : 2 * n < p) :
    Int.castRingHom (ZMod p) ((catalan n : ℤ) ^ 2) ≠ 0 := by
  have h : (catalan n : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    intro hd
    apply hn.not_ge
    apply hp.out.dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
    exact dvd_mul_of_dvd_right hd _
  simpa using pow_ne_zero 2 h

lemma preserved_degree {F g : ℤ[X]} (hg : g ∣ F) {p : ℕ}
    (hl : Int.castRingHom (ZMod p) F.leadingCoeff ≠ 0) :
    (g.map (Int.castRingHom (ZMod p))).natDegree = g.natDegree := by
  apply natDegree_map_eq_iff.mpr
  exact Or.inl (ne_zero_of_dvd_ne_zero hl
    (_root_.map_dvd _ (leadingCoeff_dvd_leadingCoeff hg)))

lemma positive_factor {F g : ℤ[X]} (hF : F.IsPrimitive) (hg : g ∣ F) (hu : ¬ IsUnit g) :
    0 < g.natDegree := by
  by_contra! h
  apply hu
  have hc := eq_C_of_natDegree_le_zero h
  have hi := isPrimitive_of_dvd hF hg (g.coeff 0) (by rw [← hc])
  rw [hc]
  exact isUnit_C.mpr hi

lemma small_cases {F g h : ℤ[X]} (hF : F = g * h)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree)
    (hd : F.natDegree ∈ Finset.Icc 1 3) {p : ℕ} [Fact p.Prime]
    (hl : Int.castRingHom (ZMod p) F.leadingCoeff ≠ 0)
    (hroot : ∀ x, ¬ IsRoot (F.map (Int.castRingHom (ZMod p))) x) : False := by
  have hirr : Irreducible (F.map (Int.castRingHom (ZMod p))) :=
    irreducible_of_degree_le_three_of_not_isRoot
      (by rw [preserved_degree (dvd_refl F) hl]; exact hd) hroot
  have hgm := preserved_degree (show g ∣ F from ⟨h, hF⟩) hl
  have hhm := preserved_degree (show h ∣ F from ⟨g, hF.trans (mul_comm _ _)⟩) hl
  rcases hirr.isUnit_or_isUnit (show
      F.map (Int.castRingHom (ZMod p)) =
        g.map (Int.castRingHom (ZMod p)) * h.map (Int.castRingHom (ZMod p)) by rw [hF, Polynomial.map_mul]) with hu | hu
  · exact hg.ne' (hgm.symm.trans (natDegree_eq_zero_of_isUnit hu))
  · exact hh.ne' (hhm.symm.trans (natDegree_eq_zero_of_isUnit hu))

-- Any nonconstant divisor has a root at the first prime, where its degree
-- survives. H1 therefore gives a strict lower bound on its original degree.
lemma factor_lower_bound (h1 : H1) {n : ℕ} (hn : 4 ≤ n) {F g : ℤ[X]}
    (hF : F = ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k)
    (hg : g ∣ F) (hgpos : 0 < g.natDegree) : Nat.sqrt (n / 2) < g.natDegree := by
  obtain ⟨p, r, hp, hpr, hr, hs⟩ := h1 n hn
  have hl : Int.castRingHom (ZMod p) F.leadingCoeff ≠ 0 := by
    rw [hF, (integer_data n).2.2.1]
    exact good_leading (by omega)
  have hd := preserved_degree hg hl
  have hgp : 0 < (g.map (Int.castRingHom (ZMod p))).natDegree := by rwa [hd]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p))
    (g.map (Int.castRingHom (ZMod p))) (natDegree_pos_iff_degree_pos.mp hgp).ne'
  have hgn : g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hz
    simp [hz] at hgp
  obtain ⟨d, hdp, hdg, hdx⟩ := root_period hgn hx
  have he := aeval_eq_zero_of_dvd_aeval_eq_zero
    (Polynomial.map_dvd (Int.castRingHom (ZMod p)) hg) hx
  rw [hF, binomial_evaluation hpr (by omega)] at he
  have hfour : (4 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h : ((4 : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
      (CharP.cast_eq_zero_iff _ p 4).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    exact_mod_cast h
  exact lt_of_lt_of_le (hs _ ((mul_eq_zero.mp he).resolve_left hfour) d hdp hdx)
    (hdg.trans_eq hd)

-- The long orbit at the second prime is contained in the roots of one
-- factor. Its degree may drop, but the orbit still bounds it from below.
lemma factor_cover (h2 : H2) {n : ℕ} (hn : 4 ≤ n) {F g h : ℤ[X]}
    (hF : F = ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k)
    (h0 : F.coeff 0 = 1) (hgh : F = g * h) :
    n ≤ g.natDegree + Nat.sqrt (n / 2) ∨ n ≤ h.natDegree + Nat.sqrt (n / 2) := by
  obtain ⟨p, r, hp, hpr, hr, z, hz, hlarge⟩ := h2 n hn
  have htwo : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have ht : ((2 : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
      (CharP.cast_eq_zero_iff _ p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    exact_mod_cast ht
  have hu : (16 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [show (16 : AlgebraicClosure (ZMod p)) = 2 ^ 4 by norm_num]
    exact pow_ne_zero _ htwo
  let x := (16 : AlgebraicClosure (ZMod p))⁻¹ * z
  have hx : 16 * x = z := by
    dsimp [x]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have he : aeval x (F.map (Int.castRingHom (ZMod p))) = 0 := by
    rw [hF, binomial_evaluation hpr hr, hx, hz, mul_zero]
  have hne : F.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro heq
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff 0) heq
    simp [coeff_map, h0] at hc
  have bound (u : ℤ[X]) (hd : u ∣ F)
      (heval : aeval x (u.map (Int.castRingHom (ZMod p))) = 0) :
      n ≤ u.natDegree + Nat.sqrt (n / 2) := by
    have hnu := ne_zero_of_dvd_ne_zero hne (Polynomial.map_dvd _ hd)
    obtain ⟨d, hdpos, hdu, hdx⟩ := root_period hnu heval
    rw [hx] at hdx
    exact (hlarge d hdpos hdx).trans (Nat.add_le_add_right (hdu.trans natDegree_map_le) _)
  rw [hgh, Polynomial.map_mul, map_mul, mul_eq_zero] at he
  exact he.imp (bound g ⟨h, hgh⟩) (bound h ⟨g, hgh.trans (mul_comm _ _)⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094639.main := by
  intro h1 h2 n hn
  let F : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k
  have hdata := integer_data n
  change F.coeff 0 = 1 ∧ F.natDegree = n ∧ F.leadingCoeff = (catalan n : ℤ) ^ 2 ∧
    F.map (Int.castRingHom ℚ) = catalanSqPoly n at hdata
  obtain ⟨h0, hd, hl, hcast⟩ := hdata
  have hp : F.IsPrimitive := by
    intro a ha
    have h := (C_dvd_iff_dvd_coeff a F).mp ha 0
    rw [h0] at h
    exact isUnit_of_dvd_one h
  rw [← hcast, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp]
  refine ⟨fun hu => hn.ne' (hd.symm.trans (natDegree_eq_zero_of_isUnit hu)), ?_⟩
  intro g h hgh
  by_contra! hnu
  have hg : g ∣ F := ⟨h, hgh⟩
  have hh : h ∣ F := ⟨g, hgh.trans (mul_comm _ _)⟩
  have hgpos := positive_factor hp hg hnu.1
  have hhpos := positive_factor hp hh hnu.2
  have hsum : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul (ne_zero_of_dvd_ne_zero hp.ne_zero hg)
      (ne_zero_of_dvd_ne_zero hp.ne_zero hh), ← hgh, hd]
  by_cases hn4 : 4 ≤ n
  · have hgmin := factor_lower_bound h1 hn4 rfl hg hgpos
    have hhmin := factor_lower_bound h1 hn4 rfl hh hhpos
    have hcov := factor_cover h2 hn4 rfl h0 hgh
    omega
  have hle : F.natDegree ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr (by omega)
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
  · apply @small_cases F g h hgh hgpos hhpos hle 7 ⟨by decide⟩
    · rw [hl, catalan_two]
      decide
    · intro x
      simp only [F, Finset.sum_range_succ, Finset.sum_range_zero, catalan_zero,
        catalan_one, catalan_two, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_zero, Polynomial.map_C, Polynomial.map_X, IsRoot, eval_add, eval_mul,
        eval_C, eval_X, eval_pow, eval_zero]
      fin_cases x <;> decide
  · apply small_cases (p := 2) hgh hgpos hhpos hle
    · rw [hl, catalan_three]
      decide
    · intro x
      simp only [F, Finset.sum_range_succ, Finset.sum_range_zero, catalan_zero,
        catalan_one, catalan_two, catalan_three, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_zero, Polynomial.map_C, Polynomial.map_X, IsRoot,
        eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero]
      fin_cases x <;> decide

end OMA.R_oeis_a094639_R1
