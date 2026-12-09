import OMAStatements.S_mo_396787

namespace OMA.S_mo_396787_proof

open Polynomial Complex Filter Topology
open scoped ComplexConjugate

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.ofReal_pow, Complex.mul_conj']

private noncomputable def cayley (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * I) / (1 - (t : ℂ) * I)

private lemma one_sub_mul_I_ne_zero (t : ℝ) : (1 : ℂ) - (t : ℂ) * I ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

private lemma norm_cayley (t : ℝ) : ‖cayley t‖ = 1 := by
  unfold cayley
  rw [norm_div]
  have hconj : conj ((1 : ℂ) + (t : ℂ) * I) = 1 - (t : ℂ) * I := by
    simp [sub_eq_add_neg]
  have hnorm : ‖(1 : ℂ) + (t : ℂ) * I‖ = ‖(1 : ℂ) - (t : ℂ) * I‖ := by
    rw [← hconj, Complex.norm_conj]
  rw [hnorm]
  exact div_self (norm_ne_zero_iff.mpr (one_sub_mul_I_ne_zero t))

private lemma cayley_injective : Function.Injective cayley := by
  intro s t h
  unfold cayley at h
  have hs := one_sub_mul_I_ne_zero s
  have ht := one_sub_mul_I_ne_zero t
  rw [div_eq_div_iff hs ht] at h
  have hdiff : ((1 : ℂ) + (s : ℂ) * I) * (1 - (t : ℂ) * I) -
      ((1 : ℂ) + (t : ℂ) * I) * (1 - (s : ℂ) * I) = 0 := sub_eq_zero.mpr h
  have hfac : ((1 : ℂ) + (s : ℂ) * I) * (1 - (t : ℂ) * I) -
      ((1 : ℂ) + (t : ℂ) * I) * (1 - (s : ℂ) * I) = (2 * I) * ((s : ℂ) - (t : ℂ)) := by ring
  rw [hfac] at hdiff
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hst : (s : ℂ) - (t : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_left h2I
  exact Complex.ofReal_injective (sub_eq_zero.mp hst)

private lemma infinite_unit_circle : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  intro hfin
  haveI : Finite {z : ℂ | ‖z‖ = 1} := hfin.to_subtype
  let f : ℕ → {z : ℂ | ‖z‖ = 1} := fun n => ⟨cayley (n : ℝ), norm_cayley _⟩
  have hf : Function.Injective f := fun m n h => by
    have h' : cayley (m : ℝ) = cayley (n : ℝ) := congr_arg Subtype.val h
    exact Nat.cast_injective (cayley_injective h')
  haveI : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

private lemma poly_eq_of_eval_eq_on_circle {p q : ℂ[X]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → p.eval z = q.eval z) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (infinite_unit_circle.mono fun z hz => h z hz)

private lemma exists_unit_circle_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval z ≠ 0 := by
  by_contra! h
  exact hp (poly_eq_of_eval_eq_on_circle fun z hz => by simpa using h z hz)

private lemma continuous_eval_poly (R : ℂ[X]) : Continuous (fun z : ℂ => R.eval z) := by
  have heq : (fun z : ℂ => R.eval z) =
      fun z => ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * z ^ i := by
    funext z
    exact Polynomial.eval_eq_sum_range z
  rw [heq]
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_pow i)

private noncomputable def laurentEval (N : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * z ^ k

private noncomputable def laurentPoly (N : ℕ) (c : ℤ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (2 * N + 1), C (c ((j : ℤ) - (N : ℤ))) * X ^ j

private lemma natDegree_laurentPoly_le (N : ℕ) (c : ℤ → ℂ) :
    (laurentPoly N c).natDegree ≤ 2 * N := by
  unfold laurentPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma eval_laurentPoly (N : ℕ) (c : ℤ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (laurentPoly N c).eval z = z ^ N * laurentEval N c z := by
  unfold laurentPoly laurentEval
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - (N : ℤ)) (fun k : ℤ => (k + (N : ℤ)).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show z ^ N * (c ((j : ℤ) - (N : ℤ)) * z ^ ((j : ℤ) - (N : ℤ))) =
        c ((j : ℤ) - (N : ℤ)) * (z ^ (N : ℤ) * z ^ ((j : ℤ) - (N : ℤ))) by
          rw [zpow_natCast]; ring]
    rw [← zpow_add₀ hz]
    have hexp : (N : ℤ) + ((j : ℤ) - (N : ℤ)) = (j : ℤ) := by ring
    rw [hexp, zpow_natCast]

private noncomputable def conjReflect (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (p.map (starRingEnd ℂ)).reflect d

private lemma natDegree_conjReflect_le {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d) :
    (conjReflect d p).natDegree ≤ d := by
  unfold conjReflect
  exact Polynomial.natDegree_reflect_le.trans (max_le le_rfl (Polynomial.natDegree_map_le.trans hp))

private lemma conjReflect_mul {d₁ d₂ : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ d₁)
    (hq : q.natDegree ≤ d₂) :
    conjReflect (d₁ + d₂) (p * q) = conjReflect d₁ p * conjReflect d₂ q := by
  unfold conjReflect
  rw [Polynomial.map_mul,
    Polynomial.reflect_mul _ _ (Polynomial.natDegree_map_le.trans hp)
      (Polynomial.natDegree_map_le.trans hq)]

private lemma conjReflect_C (d : ℕ) (a : ℂ) :
    conjReflect d (C a) = C (conj a) * X ^ d := by
  unfold conjReflect
  rw [Polynomial.map_C, Polynomial.reflect_C]

private lemma conjReflect_X_sub_C (r : ℂ) :
    conjReflect 1 (X - C r) = 1 - C (conj r) * X := by
  ext i
  unfold conjReflect
  rw [Polynomial.coeff_reflect, Polynomial.coeff_map]
  rcases i with _ | _ | i
  · rw [Polynomial.revAt_zero]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  · rw [Polynomial.revAt_le le_rfl]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  · have hlt : 1 < i + 2 := by omega
    rw [Polynomial.revAt_eq_self_of_lt hlt]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]

private lemma conjReflect_one_sub_C_mul_X (w : ℂ) :
    conjReflect 1 (1 - C w * X) = X - C (conj w) := by
  ext i
  unfold conjReflect
  rw [Polynomial.coeff_reflect, Polynomial.coeff_map]
  rcases i with _ | _ | i
  · rw [Polynomial.revAt_zero]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  · rw [Polynomial.revAt_le le_rfl]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  · have hlt : 1 < i + 2 := by omega
    rw [Polynomial.revAt_eq_self_of_lt hlt]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]

private lemma eval_conjReflect_on_circle {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (conjReflect d p).eval z = z ^ d * conj (p.eval z) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hdeg1 : (conjReflect d p).natDegree < d + 1 :=
    Nat.lt_succ_of_le (natDegree_conjReflect_le hp)
  have hdeg2 : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  rw [Polynomial.eval_eq_sum_range' hdeg1, Polynomial.eval_eq_sum_range' hdeg2]
  rw [map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun i => (conjReflect d p).coeff i * z ^ i) (d + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub]
  unfold conjReflect
  rw [Polynomial.coeff_reflect, Polynomial.coeff_map,
    Polynomial.revAt_le (Nat.sub_le d j), Nat.sub_sub_self hjd]
  rw [map_mul, map_pow, ← Complex.inv_eq_conj hz]
  rw [show z ^ d * (conj (p.coeff j) * (z⁻¹) ^ j) =
      conj (p.coeff j) * (z ^ d * (z⁻¹) ^ j) by ring]
  congr 1
  rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero j hz0), ← pow_add,
    Nat.sub_add_cancel hjd]

private lemma conjReflect_laurentPoly_eq_self (N : ℕ) (c : ℤ → ℂ)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → (laurentEval N c z).im = 0) :
    conjReflect (2 * N) (laurentPoly N c) = laurentPoly N c := by
  apply poly_eq_of_eval_eq_on_circle
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  rw [eval_conjReflect_on_circle (natDegree_laurentPoly_le N c) hz,
    eval_laurentPoly N c hz0, map_mul, map_pow, ← Complex.inv_eq_conj hz,
    Complex.conj_eq_iff_im.mpr (hreal z hz)]
  rw [show z ^ (2 * N) * ((z⁻¹) ^ N * laurentEval N c z) =
      (z ^ N * (z ^ N * (z⁻¹) ^ N)) * laurentEval N c z by rw [two_mul, pow_add]; ring]
  rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]

private lemma conjReflect_multiset_prod_X_sub_C (s : Multiset ℂ) :
    conjReflect s.card (s.map (fun r => X - C r)).prod =
      (s.map (fun r => 1 - C (conj r) * X)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [conjReflect]
  | cons a t ih =>
    rw [Multiset.card_cons, add_comm, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons]
    have h1 : (X - C a).natDegree ≤ 1 := (Polynomial.natDegree_X_sub_C a).le
    have h2 : (t.map (fun r => X - C r)).prod.natDegree ≤ t.card :=
      (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card t).le
    rw [conjReflect_mul h1 h2, conjReflect_X_sub_C, ih]

private lemma conjReflect_eq_prod_roots {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d) :
    conjReflect d p =
      C (conj p.leadingCoeff) * X ^ (d - p.natDegree) *
        (p.roots.map (fun r => 1 - C (conj r) * X)).prod := by
  by_cases hp0 : p = 0
  · simp [hp0, conjReflect]
  · have hfac : p = C p.leadingCoeff * (p.roots.map (fun r => X - C r)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hd : d = (d - p.natDegree) + p.roots.card := by omega
    have h1 : (C p.leadingCoeff).natDegree ≤ d - p.natDegree := by simp
    have h2 : (p.roots.map (fun r => X - C r)).prod.natDegree ≤ p.roots.card :=
      (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card p.roots).le
    have hstep : conjReflect d p =
        conjReflect ((d - p.natDegree) + p.roots.card)
          (C p.leadingCoeff * (p.roots.map (fun r => X - C r)).prod) :=
      (congrArg (fun k => conjReflect k p) hd).trans (congrArg (conjReflect _) hfac)
    rw [hstep, conjReflect_mul h1 h2, conjReflect_C, conjReflect_multiset_prod_X_sub_C]

private lemma one_sub_C_mul_X_ne_zero (w : ℂ) : (1 : ℂ[X]) - C w * X ≠ 0 := by
  intro h
  have h0 := congr_arg (Polynomial.eval 0) h
  simp at h0

private lemma natDegree_one_sub_C_mul_X_le (w : ℂ) :
    ((1 : ℂ[X]) - C w * X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)

private lemma roots_one_sub_C_mul_X (w : ℂ) :
    ((1 : ℂ[X]) - C w * X).roots = if w = 0 then 0 else {w⁻¹} := by
  split_ifs with hw
  · simp [hw]
  · have heq : (1 : ℂ[X]) - C w * X = C (-w) * (X - C w⁻¹) := by
      have h1 : C (-w) * C w⁻¹ = (-1 : ℂ[X]) := by
        rw [← map_mul, neg_mul, mul_inv_cancel₀ hw, map_neg, map_one]
      rw [mul_sub, h1, map_neg]
      ring
    rw [heq, Polynomial.roots_C_mul _ (neg_ne_zero.mpr hw), Polynomial.roots_X_sub_C]

private lemma multiset_prod_one_sub_ne_zero (s : Multiset ℂ) :
    (s.map (fun w => (1 : ℂ[X]) - C w * X)).prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (one_sub_C_mul_X_ne_zero w) ih

private lemma roots_multiset_prod_one_sub (s : Multiset ℂ) :
    ((s.map (fun w => (1 : ℂ[X]) - C w * X)).prod).roots =
      (s.filter (· ≠ 0)).map Inv.inv := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.roots_mul (mul_ne_zero (one_sub_C_mul_X_ne_zero w)
        (multiset_prod_one_sub_ne_zero t)),
      roots_one_sub_C_mul_X, ih]
    by_cases hw : w = 0
    · simp [hw]
    · simp [hw, Multiset.singleton_add]

private noncomputable def invConj (z : ℂ) : ℂ := (conj z)⁻¹

private lemma invConj_involutive : Function.Involutive invConj := by
  intro z
  unfold invConj
  rw [Complex.conj_inv, Complex.conj_conj, inv_inv]

private lemma invConj_injective : Function.Injective invConj :=
  invConj_involutive.injective

private lemma invConj_eq_zero_iff (z : ℂ) : invConj z = 0 ↔ z = 0 := by
  simp [invConj]

private lemma norm_invConj (z : ℂ) : ‖invConj z‖ = ‖z‖⁻¹ := by
  simp [invConj, Complex.norm_conj]

private lemma invConj_eq_self_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : invConj ζ = ζ := by
  simp [invConj, ← Complex.inv_eq_conj hζ]

private lemma roots_conjReflect {d : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ d) :
    (conjReflect d p).roots =
      Multiset.replicate (d - p.natDegree) 0 + (p.roots.filter (· ≠ 0)).map invConj := by
  classical
  rw [conjReflect_eq_prod_roots hp]
  have hlc : conj p.leadingCoeff ≠ 0 := by
    simpa using Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hX : (X : ℂ[X]) ^ (d - p.natDegree) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hmap : p.roots.map (fun r => (1 : ℂ[X]) - C (conj r) * X) =
      (p.roots.map (starRingEnd ℂ)).map (fun w => (1 : ℂ[X]) - C w * X) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  have hprod_ne : ((p.roots.map (starRingEnd ℂ)).map (fun w => (1 : ℂ[X]) - C w * X)).prod ≠ 0 :=
    multiset_prod_one_sub_ne_zero _
  rw [mul_assoc, Polynomial.roots_C_mul _ hlc,
    Polynomial.roots_mul (mul_ne_zero hX hprod_ne),
    Polynomial.roots_X_pow, Multiset.nsmul_singleton,
    roots_multiset_prod_one_sub]
  congr 1
  rw [Multiset.filter_map, Multiset.map_map]
  have hfilt : p.roots.filter ((· ≠ 0) ∘ (starRingEnd ℂ)) = p.roots.filter (· ≠ 0) := by
    refine Multiset.filter_congr fun x _ => ?_
    simp
  rw [hfilt]
  rfl

private lemma even_rootMultiplicity_on_circle (N : ℕ) (c : ℤ → ℂ)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → (laurentEval N c z).im = 0 ∧ 0 ≤ (laurentEval N c z).re)
    (hP : laurentPoly N c ≠ 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Even ((laurentPoly N c).rootMultiplicity ζ) := by
  set P := laurentPoly N c
  set m := P.rootMultiplicity ζ
  set R := P /ₘ (X - C ζ) ^ m
  have hfact : (X - C ζ) ^ m * R = P := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P ζ
  have hRne : R.eval ζ ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero ζ hP
  by_contra hnot
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ
    exact zero_ne_one hζ
  let z : ℝ → ℂ := fun t => ζ * cayley t
  have hz_norm : ∀ t : ℝ, ‖z t‖ = 1 := fun t => by
    simp [z, hζ, norm_cayley]
  have hz_ne : ∀ t : ℝ, z t ≠ 0 := fun t => by
    intro h
    have hn := hz_norm t
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hz0 : z 0 = ζ := by
    simp [z, cayley]
  have hz_sub : ∀ t : ℝ, z t - ζ = (t : ℂ) * (2 * I * ζ / (1 - (t : ℂ) * I)) := fun t => by
    have hden := one_sub_mul_I_ne_zero t
    simp only [z, cayley]
    apply mul_right_cancel₀ hden
    rw [sub_mul, mul_assoc ζ, div_mul_cancel₀ _ hden,
      mul_assoc (t : ℂ), div_mul_cancel₀ _ hden]
    ring
  let g : ℝ → ℂ := fun t => (z t)⁻¹ ^ N * (2 * I * ζ / (1 - (t : ℂ) * I)) ^ m * R.eval (z t)
  have hg_eq : ∀ t : ℝ, laurentEval N c (z t) = ((t ^ m : ℝ) : ℂ) * g t := fun t => by
    have h1 : (z t) ^ N * laurentEval N c (z t) = P.eval (z t) :=
      (eval_laurentPoly N c (hz_ne t)).symm
    have h2 : P.eval (z t) = (z t - ζ) ^ m * R.eval (z t) := by
      rw [← hfact, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have h3 : (z t) ^ N * laurentEval N c (z t) =
        ((t ^ m : ℝ) : ℂ) * ((2 * I * ζ / (1 - (t : ℂ) * I)) ^ m * R.eval (z t)) := by
      rw [h1, h2, hz_sub t, mul_pow, Complex.ofReal_pow, mul_assoc]
    calc laurentEval N c (z t)
        = (z t)⁻¹ ^ N * ((z t) ^ N * laurentEval N c (z t)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hz_ne t), one_pow, one_mul]
      _ = ((t ^ m : ℝ) : ℂ) * g t := by
          rw [h3]
          dsimp only [g]
          ring
  have hg0_ne : g 0 ≠ 0 := by
    dsimp only [g]
    rw [hz0]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, div_one]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hζ0))
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hζ0)))
      hRne
  have hden_cont : Continuous (fun t : ℝ => (1 : ℂ) - (t : ℂ) * I) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hz_cont : Continuous z :=
    continuous_const.mul
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div
        hden_cont one_sub_mul_I_ne_zero)
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => (z t)⁻¹ ^ N) 0 :=
      (hz_cont.continuousAt.inv₀ (by rw [hz0]; exact hζ0)).pow N
    have h2 : ContinuousAt (fun t : ℝ => (2 * I * ζ / (1 - (t : ℂ) * I)) ^ m) 0 :=
      ((continuous_const.div hden_cont one_sub_mul_I_ne_zero).pow m).continuousAt
    have h3 : ContinuousAt (fun t : ℝ => R.eval (z t)) 0 :=
      ((continuous_eval_poly R).comp hz_cont).continuousAt
    exact (h1.mul h2).mul h3
  have hg_im : ∀ t : ℝ, t ≠ 0 → (g t).im = 0 := fun t ht => by
    have h := (hp (z t) (hz_norm t)).1
    rw [hg_eq t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m ht)
  have hg_re_pos : ∀ t : ℝ, 0 < t → 0 ≤ (g t).re := fun t ht => by
    have h := (hp (z t) (hz_norm t)).2
    rw [hg_eq t, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    exact nonneg_of_mul_nonneg_right h (pow_pos ht m)
  have hg_re_neg : ∀ t : ℝ, t < 0 → (g t).re ≤ 0 := fun t ht => by
    have h := (hp (z t) (hz_norm t)).2
    rw [hg_eq t, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    obtain ⟨k, hk⟩ := hm_odd
    have htm : t ^ m < 0 := by
      rw [hk, pow_succ, pow_mul]
      exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_neg ht) k) ht
    nlinarith
  have hcont := Metric.continuousAt_iff.mp hg_cont
  by_cases him : (g 0).im = 0
  · have hre_ne : (g 0).re ≠ 0 := fun hre => hg0_ne (Complex.ext hre him)
    rcases lt_or_gt_of_ne hre_ne with hre_neg | hre_pos
    · obtain ⟨δ, hδ, hδg⟩ := hcont (-(g 0).re) (neg_pos.mpr hre_neg)
      have ht : dist (δ / 2) (0 : ℝ) < δ := by
        rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
        linarith
      have hlt := hδg ht
      rw [Complex.dist_eq] at hlt
      have h1 := Complex.abs_re_le_norm (g (δ / 2) - g 0)
      rw [Complex.sub_re] at h1
      have h2 : 0 ≤ (g (δ / 2)).re := hg_re_pos (δ / 2) (half_pos hδ)
      have h3 : -(g 0).re ≤ |(g (δ / 2)).re - (g 0).re| :=
        le_trans (by linarith) (le_abs_self _)
      linarith
    · obtain ⟨δ, hδ, hδg⟩ := hcont (g 0).re hre_pos
      have ht : dist (-(δ / 2)) (0 : ℝ) < δ := by
        rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
        linarith
      have hlt := hδg ht
      rw [Complex.dist_eq] at hlt
      have h1 := Complex.abs_re_le_norm (g (-(δ / 2)) - g 0)
      rw [Complex.sub_re] at h1
      have h2 : (g (-(δ / 2))).re ≤ 0 := hg_re_neg (-(δ / 2)) (neg_lt_zero.mpr (half_pos hδ))
      have h3 : (g 0).re ≤ |(g (-(δ / 2))).re - (g 0).re| :=
        le_trans (by linarith) (neg_le_abs _)
      linarith
  · obtain ⟨δ, hδ, hδg⟩ := hcont |(g 0).im| (abs_pos.mpr him)
    have ht : dist (δ / 2) (0 : ℝ) < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hlt := hδg ht
    rw [Complex.dist_eq] at hlt
    have h1 := Complex.abs_im_le_norm (g (δ / 2) - g 0)
    rw [Complex.sub_im, hg_im (δ / 2) (half_pos hδ).ne', zero_sub, abs_neg] at h1
    linarith

private lemma count_sum_replicate {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℕ) (x : α) :
    (∑ a ∈ s, Multiset.replicate (g a) a).count x = if x ∈ s then g x else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases hxa : x = a
    · subst hxa
      simp [hat]
    · have hax : a ≠ x := Ne.symm hxa
      simp [hxa, hax]

private lemma fin_prod_split {M : Type*} [CommMonoid M] {N : ℕ} (L : List ℂ) (hL : L.length ≤ N)
    (F : ℂ → M) (c : M) :
    (∏ i : Fin N, if h : (i : ℕ) < L.length then F (L[i.1]'h) else c) =
      (L.map F).prod * c ^ (N - L.length) := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if h : k < L.length then F (L[k]'h) else c) N]
  rw [← Finset.prod_range_mul_prod_Ico _ hL]
  congr 1
  · rw [Finset.prod_range]
    have heq : (∏ i : Fin L.length, if h : (i : ℕ) < L.length then F (L[i.1]'h) else c) =
        ∏ i : Fin L.length, F L[i.1] :=
      Finset.prod_congr rfl fun i _ => dif_pos i.isLt
    rw [heq, Fin.prod_univ_fun_getElem]
  · have heq : (∏ k ∈ Finset.Ico L.length N, if h : k < L.length then F (L[k]'h) else c) =
        ∏ _k ∈ Finset.Ico L.length N, c :=
      Finset.prod_congr rfl fun k hk => dif_neg (not_lt.mpr (Finset.mem_Ico.mp hk).1)
    rw [heq, Finset.prod_const, Nat.card_Ico]

private noncomputable def outerPoly (N : ℕ) (c₀ : ℝ) (w : Fin N → ℂ) : ℂ[X] :=
  C (c₀ : ℂ) * ∏ i : Fin N, (1 - C (w i) * X)

private lemma natDegree_finset_prod_one_sub_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    (∏ i ∈ s, ((1 : ℂ[X]) - C (w i) * X)).natDegree ≤ s.card := by
  have h1 : (∏ i ∈ s, ((1 : ℂ[X]) - C (w i) * X)).natDegree ≤
      ∑ i ∈ s, ((1 : ℂ[X]) - C (w i) * X).natDegree :=
    Polynomial.natDegree_prod_le s (fun i => (1 : ℂ[X]) - C (w i) * X)
  have h2 : ∑ i ∈ s, ((1 : ℂ[X]) - C (w i) * X).natDegree ≤ ∑ _i ∈ s, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => natDegree_one_sub_C_mul_X_le (w i)
  have h3 : (∑ _i ∈ s, (1 : ℕ)) = s.card := by simp
  exact h1.trans (h2.trans h3.le)

private lemma natDegree_outerPoly_le (N : ℕ) (c₀ : ℝ) (w : Fin N → ℂ) :
    (outerPoly N c₀ w).natDegree ≤ N := by
  unfold outerPoly
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  simpa using natDegree_finset_prod_one_sub_le Finset.univ w

private lemma eval_zero_outerPoly (N : ℕ) (c₀ : ℝ) (w : Fin N → ℂ) :
    (outerPoly N c₀ w).eval 0 = (c₀ : ℂ) := by
  unfold outerPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp

private lemma conjReflect_finset_prod_one_sub {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    conjReflect s.card (∏ i ∈ s, ((1 : ℂ[X]) - C (w i) * X)) =
      ∏ i ∈ s, (X - C (conj (w i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [conjReflect]
  | insert a t hat ih =>
    rw [Finset.card_insert_of_notMem hat, add_comm, Finset.prod_insert hat,
      Finset.prod_insert hat]
    rw [conjReflect_mul (natDegree_one_sub_C_mul_X_le (w a))
      (natDegree_finset_prod_one_sub_le t w),
      conjReflect_one_sub_C_mul_X, ih]

private lemma conjReflect_outerPoly (N : ℕ) (c₀ : ℝ) (w : Fin N → ℂ) :
    conjReflect N (outerPoly N c₀ w) =
      C (c₀ : ℂ) * ∏ i : Fin N, (X - C (conj (w i))) := by
  unfold outerPoly
  have h0 : (C (c₀ : ℂ)).natDegree ≤ 0 := by simp
  have hN : (∏ i : Fin N, ((1 : ℂ[X]) - C (w i) * X)).natDegree ≤ N := by
    simpa using natDegree_finset_prod_one_sub_le Finset.univ w
  have hstep : conjReflect N (C (c₀ : ℂ) * ∏ i : Fin N, ((1 : ℂ[X]) - C (w i) * X)) =
      conjReflect (0 + N) (C (c₀ : ℂ) * ∏ i : Fin N, ((1 : ℂ[X]) - C (w i) * X)) :=
    congrArg (fun k => conjReflect k _) (zero_add N).symm
  rw [hstep, conjReflect_mul h0 hN, conjReflect_C, pow_zero, mul_one, Complex.conj_ofReal]
  congr 1
  have hcard : N = (Finset.univ : Finset (Fin N)).card := by simp
  exact (congrArg (fun k => conjReflect k _) hcard).trans
    (conjReflect_finset_prod_one_sub Finset.univ w)

private lemma outerPoly_exists (N : ℕ) (c : ℤ → ℂ)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → (laurentEval N c z).im = 0 ∧ 0 ≤ (laurentEval N c z).re) :
    ∃ (c₀ : ℝ) (w : Fin N → ℂ),
      0 ≤ c₀ ∧ (∀ i : Fin N, ‖w i‖ ≤ 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → laurentEval N c z = ((‖(outerPoly N c₀ w).eval z‖ ^ 2 : ℝ) : ℂ) := by
  classical
  set P := laurentPoly N c
  by_cases hP0 : P = 0
  · refine ⟨0, fun _ => 0, le_rfl, fun _ => by simp, fun z hz => ?_⟩
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact zero_ne_one hz
    have hev : z ^ N * laurentEval N c z = 0 := by
      rw [← eval_laurentPoly N c hz0]
      change P.eval z = 0
      rw [hP0, Polynomial.eval_zero]
    have hL0 : laurentEval N c z = 0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero N hz0)
    rw [hL0]
    unfold outerPoly
    simp
  · have hPdeg : P.natDegree ≤ 2 * N := natDegree_laurentPoly_le N c
    have hself : conjReflect (2 * N) P = P :=
      conjReflect_laurentPoly_eq_self N c fun z hz => (hp z hz).1
    have hroots_symm : P.roots =
        Multiset.replicate (2 * N - P.natDegree) 0 + (P.roots.filter (· ≠ 0)).map invConj := by
      have h := roots_conjReflect hP0 hPdeg
      rwa [hself] at h
    have hcount0 : P.roots.count 0 = 2 * N - P.natDegree := by
      have h := congr_arg (Multiset.count 0) hroots_symm
      rw [Multiset.count_add, Multiset.count_replicate_self] at h
      have hnotmem : (0 : ℂ) ∉ (P.roots.filter (· ≠ 0)).map invConj := by
        rw [Multiset.mem_map]
        rintro ⟨r, hr, hrz⟩
        rw [Multiset.mem_filter] at hr
        exact hr.2 ((invConj_eq_zero_iff r).mp hrz)
      rw [Multiset.count_eq_zero_of_notMem hnotmem, add_zero] at h
      exact h
    have hcount_ne : ∀ r : ℂ, r ≠ 0 → P.roots.count r = P.roots.count (invConj r) := fun r hr => by
      have h := congr_arg (Multiset.count r) hroots_symm
      rw [Multiset.count_add, Multiset.count_replicate, if_neg hr.symm, zero_add] at h
      have hmap : ((P.roots.filter (· ≠ 0)).map invConj).count r =
          (P.roots.filter (· ≠ 0)).count (invConj r) := by
        conv_lhs => rw [← invConj_involutive r]
        exact Multiset.count_map_eq_count' invConj _ invConj_injective (invConj r)
      rw [hmap, Multiset.count_filter, if_pos (mt (invConj_eq_zero_iff r).mp hr)] at h
      exact h
    let S_0 := P.roots.filter (fun r => r = 0)
    let S_in := P.roots.filter (fun r => r ≠ 0 ∧ ‖r‖ < 1)
    let S_on := P.roots.filter (fun r => ‖r‖ = 1)
    let S_out := P.roots.filter (fun r => 1 < ‖r‖)
    have hS0_eq : S_0 = Multiset.replicate (2 * N - P.natDegree) 0 := by
      ext x
      simp only [S_0, Multiset.count_filter, Multiset.count_replicate]
      by_cases hx : x = 0
      · subst hx
        simp [hcount0]
      · simp [hx, Ne.symm hx]
    have hSin_eq : S_in = S_out.map invConj := by
      ext x
      have hmap : (S_out.map invConj).count x = S_out.count (invConj x) := by
        conv_lhs => rw [← invConj_involutive x]
        exact Multiset.count_map_eq_count' invConj _ invConj_injective (invConj x)
      rw [hmap]
      simp only [S_in, S_out, Multiset.count_filter]
      by_cases hx0 : x = 0
      · subst hx0
        simp [invConj]
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hiff : ‖x‖ < 1 ↔ 1 < ‖invConj x‖ := by
          rw [norm_invConj, inv_eq_one_div, lt_div_iff₀ hpos, one_mul]
        by_cases hlt : ‖x‖ < 1
        · rw [if_pos ⟨hx0, hlt⟩, if_pos (hiff.mp hlt), hcount_ne x hx0]
        · rw [if_neg (fun h => hlt h.2), if_neg (mt hiff.mpr hlt)]
    let S_on_half : Multiset ℂ :=
      ∑ ζ ∈ S_on.toFinset, Multiset.replicate (S_on.count ζ / 2) ζ
    have hSon_half_add : S_on_half + S_on_half = S_on := by
      ext x
      rw [Multiset.count_add, count_sum_replicate]
      by_cases hx : x ∈ S_on.toFinset
      · rw [if_pos hx]
        have hxmem : x ∈ S_on := Multiset.mem_toFinset.mp hx
        have hxnorm : ‖x‖ = 1 := (Multiset.mem_filter.mp hxmem).2
        have hcnt : S_on.count x = P.rootMultiplicity x := by
          dsimp only [S_on]
          rw [Multiset.count_filter, if_pos hxnorm, Polynomial.count_roots]
        have heven : Even (S_on.count x) := by
          rw [hcnt]
          exact even_rootMultiplicity_on_circle N c hp hP0 hxnorm
        obtain ⟨k, hk⟩ := heven
        omega
      · rw [if_neg hx, add_zero]
        have hnot : x ∉ S_on := fun h => hx (Multiset.mem_toFinset.mpr h)
        exact (Multiset.count_eq_zero_of_notMem hnot).symm
    have hSon_half_map : S_on_half.map invConj = S_on_half := by
      have hcongr : S_on_half.map invConj = S_on_half.map id := by
        refine Multiset.map_congr rfl fun ζ hζ => ?_
        have hmem : ζ ∈ S_on := by
          rw [← hSon_half_add]
          exact Multiset.mem_add.mpr (Or.inl hζ)
        exact invConj_eq_self_of_norm_eq_one (Multiset.mem_filter.mp hmem).2
      rw [hcongr, Multiset.map_id]
    have hpart : P.roots = S_0 + S_in + S_on + S_out := by
      ext x
      simp only [Multiset.count_add, S_0, S_in, S_on, S_out, Multiset.count_filter]
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
        · simp [hx0, hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
        · simp [hx0, heq]
        · simp [hx0, hgt, ne_of_gt hgt, not_lt.mpr hgt.le]
    let S : Multiset ℂ := S_out + S_on_half
    have hS_norm : ∀ r ∈ S, 1 ≤ ‖r‖ := by
      intro r hr
      rcases Multiset.mem_add.mp hr with hr1 | hr2
      · exact (Multiset.mem_filter.mp hr1).2.le
      · have hmem : r ∈ S_on := by
          rw [← hSon_half_add]
          exact Multiset.mem_add.mpr (Or.inl hr2)
        exact (Multiset.mem_filter.mp hmem).2.ge
    have hS_roots : S + S_0 + S.map invConj = P.roots := by
      rw [hpart]
      have hmapS : S.map invConj = S_in + S_on_half := by
        dsimp only [S]
        rw [Multiset.map_add, ← hSin_eq, hSon_half_map]
      rw [hmapS, ← hSon_half_add]
      dsimp only [S]
      abel
    have hcard_eq : P.natDegree = (2 * N - P.natDegree) + 2 * S.card := by
      have h1 : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
      have h2 := congr_arg Multiset.card hS_roots
      rw [Multiset.card_add, Multiset.card_add, Multiset.card_map, hS0_eq,
        Multiset.card_replicate, h1] at h2
      omega
    have hScard_le : S.card ≤ N := by omega
    have hS0_card : 2 * N - P.natDegree = N - S.card := by omega
    obtain ⟨L, hL⟩ := Quotient.exists_rep S
    have hL_coe : (L : Multiset ℂ) = S := hL
    have hLlen : L.length = S.card := by
      rw [← hL_coe]
      rfl
    have hL_le : L.length ≤ N := hLlen ▸ hScard_le
    let w : Fin N → ℂ := fun i => if h : (i : ℕ) < L.length then (L[i.1]'h)⁻¹ else 0
    have hw_norm : ∀ i : Fin N, ‖w i‖ ≤ 1 := by
      intro i
      dsimp only [w]
      split_ifs with hi
      · have hmem : L[i.1]'hi ∈ S := by
          rw [← hL_coe, Multiset.mem_coe]
          exact List.getElem_mem hi
        have hge : 1 ≤ ‖L[i.1]'hi‖ := hS_norm _ hmem
        rw [norm_inv, inv_eq_one_div]
        exact (div_le_one (lt_of_lt_of_le zero_lt_one hge)).mpr hge
      · simp
    let q₀ : ℂ[X] := ∏ i : Fin N, ((1 : ℂ[X]) - C (w i) * X)
    have hq₀_eq : q₀ = (S.map (fun r => (1 : ℂ[X]) - C r⁻¹ * X)).prod := by
      have hstep : q₀ = ∏ i : Fin N,
          if h : (i : ℕ) < L.length then (1 : ℂ[X]) - C (L[i.1]'h)⁻¹ * X else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [w]
        split_ifs with hi
        · rfl
        · simp
      rw [hstep, fin_prod_split L hL_le (fun r => (1 : ℂ[X]) - C r⁻¹ * X) (1 : ℂ[X]),
        one_pow, mul_one, ← hL_coe, Multiset.map_coe, Multiset.prod_coe]
    have hq₀_ne : q₀ ≠ 0 := by
      rw [hq₀_eq]
      have hmap : S.map (fun r => (1 : ℂ[X]) - C r⁻¹ * X) =
          (S.map Inv.inv).map (fun u => (1 : ℂ[X]) - C u * X) := by
        rw [Multiset.map_map]; rfl
      rw [hmap]
      exact multiset_prod_one_sub_ne_zero _
    have hq₀_deg : q₀.natDegree ≤ N := by
      simpa using natDegree_finset_prod_one_sub_le Finset.univ w
    have hq₀_roots : q₀.roots = S := by
      rw [hq₀_eq]
      have hmap : S.map (fun r => (1 : ℂ[X]) - C r⁻¹ * X) =
          (S.map Inv.inv).map (fun u => (1 : ℂ[X]) - C u * X) := by
        rw [Multiset.map_map]; rfl
      rw [hmap, roots_multiset_prod_one_sub]
      have hfilt : (S.map Inv.inv).filter (· ≠ 0) = S.map Inv.inv := by
        rw [Multiset.filter_eq_self]
        intro u hu
        rcases Multiset.mem_map.mp hu with ⟨r, hr, rfl⟩
        have hr0 : r ≠ 0 := by
          intro h
          have hn := hS_norm r hr
          rw [h, norm_zero] at hn
          linarith
        exact inv_ne_zero hr0
      rw [hfilt, Multiset.map_map]
      have hid : (Inv.inv ∘ Inv.inv : ℂ → ℂ) = id := funext inv_inv
      rw [hid, Multiset.map_id]
    have hcr_eq : conjReflect N q₀ =
        ((S.map invConj).map (fun r => X - C r)).prod * X ^ (N - S.card) := by
      have h1 : conjReflect N q₀ = ∏ i : Fin N, (X - C (conj (w i))) := by
        simpa [q₀] using conjReflect_finset_prod_one_sub Finset.univ w
      rw [h1]
      have hstep : (∏ i : Fin N, (X - C (conj (w i)))) =
          ∏ i : Fin N, if h : (i : ℕ) < L.length then X - C (invConj (L[i.1]'h)) else X := by
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [w]
        split_ifs with hi
        · rw [Complex.conj_inv]; rfl
        · simp
      rw [hstep, fin_prod_split L hL_le (fun r => X - C (invConj r)) (X : ℂ[X]),
        hLlen, ← hL_coe, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe]
      rfl
    have hcr_prod_ne : ((S.map invConj).map (fun r => X - C r)).prod ≠ 0 := by
      intro h
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
      rcases h with ⟨r, -, hr⟩
      exact Polynomial.X_sub_C_ne_zero r hr
    have hcr_ne : conjReflect N q₀ ≠ 0 := by
      rw [hcr_eq]
      exact mul_ne_zero hcr_prod_ne (pow_ne_zero _ Polynomial.X_ne_zero)
    have hcr_roots : (conjReflect N q₀).roots = S.map invConj + S_0 := by
      rw [hcr_eq]
      rw [Polynomial.roots_mul (mul_ne_zero hcr_prod_ne (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_X_pow,
        Multiset.nsmul_singleton, hS0_eq, hS0_card]
    let Q := q₀ * conjReflect N q₀
    have hQ0 : Q ≠ 0 := mul_ne_zero hq₀_ne hcr_ne
    have hQ_roots : Q.roots = P.roots := by
      dsimp only [Q]
      rw [Polynomial.roots_mul hQ0, hq₀_roots, hcr_roots, ← hS_roots]
      abel
    let α : ℂ := P.leadingCoeff / Q.leadingCoeff
    have hPQ : P = C α * Q := by
      have hP_fac : P = C P.leadingCoeff * (P.roots.map (fun r => X - C r)).prod :=
        (IsAlgClosed.splits P).eq_prod_roots
      have hQ_fac : Q = C Q.leadingCoeff * (Q.roots.map (fun r => X - C r)).prod :=
        (IsAlgClosed.splits Q).eq_prod_roots
      calc P = C P.leadingCoeff * (P.roots.map (fun r => X - C r)).prod := hP_fac
        _ = C (α * Q.leadingCoeff) * (Q.roots.map (fun r => X - C r)).prod := by
            dsimp only [α]
            rw [hQ_roots, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hQ0)]
        _ = C α * (C Q.leadingCoeff * (Q.roots.map (fun r => X - C r)).prod) := by
            rw [map_mul, mul_assoc]
        _ = C α * Q := by rw [← hQ_fac]
    obtain ⟨z₀, hz₀_norm, hq₀z₀⟩ := exists_unit_circle_eval_ne_zero hq₀_ne
    have hz₀_ne : z₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz₀_norm
      exact zero_ne_one hz₀_norm
    have hα_rel : laurentEval N c z₀ = α * ((‖q₀.eval z₀‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : z₀ ^ N * laurentEval N c z₀ = (C α * Q).eval z₀ := by
        rw [← hPQ, eval_laurentPoly N c hz₀_ne]
      have h2 : (C α * Q).eval z₀ = z₀ ^ N * (α * ((‖q₀.eval z₀‖ ^ 2 : ℝ) : ℂ)) := by
        dsimp only [Q]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
          eval_conjReflect_on_circle hq₀_deg hz₀_norm, ofReal_norm_sq]
        ring
      exact mul_left_cancel₀ (pow_ne_zero N hz₀_ne) (h1.trans h2)
    have hr_pos : 0 < ‖q₀.eval z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq₀z₀)
    have hα_im : α.im = 0 := by
      have h := (hp z₀ hz₀_norm).1
      rw [hα_rel, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hr_pos.ne'
    have hα_re : 0 ≤ α.re := by
      have h := (hp z₀ hz₀_norm).2
      rw [hα_rel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
      exact nonneg_of_mul_nonneg_left h hr_pos
    let c₀ : ℝ := Real.sqrt α.re
    have hc₀_nonneg : 0 ≤ c₀ := Real.sqrt_nonneg _
    have hα_eq : α = (c₀ : ℂ) * (c₀ : ℂ) := by
      have hre : α = (α.re : ℂ) := Complex.ext rfl (by simp [hα_im])
      rw [hre, ← Complex.ofReal_mul, ← sq]
      dsimp only [c₀]
      rw [Real.sq_sqrt hα_re]
    refine ⟨c₀, w, hc₀_nonneg, hw_norm, fun z hz => ?_⟩
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact zero_ne_one hz
    have h1 : z ^ N * laurentEval N c z = (C α * Q).eval z := by
      rw [← hPQ, eval_laurentPoly N c hz0]
    have h2 : (C α * Q).eval z = z ^ N * ((‖(outerPoly N c₀ w).eval z‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
        eval_conjReflect_on_circle hq₀_deg hz]
      unfold outerPoly
      rw [ofReal_norm_sq, Polynomial.eval_mul, Polynomial.eval_C, map_mul, Complex.conj_ofReal]
      change α * (q₀.eval z * (z ^ N * conj (q₀.eval z))) =
        z ^ N * (((c₀ : ℂ) * q₀.eval z) * ((c₀ : ℂ) * conj (q₀.eval z)))
      rw [hα_eq]
      ring
    exact mul_left_cancel₀ (pow_ne_zero N hz0) (h1.trans h2)

private lemma outerPoly_roots_eq (N : ℕ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (w : Fin N → ℂ) :
    (outerPoly N c₀ w).roots = ((Finset.univ.val.map w).filter (· ≠ 0)).map Inv.inv := by
  classical
  unfold outerPoly
  have hc0 : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  rw [Polynomial.roots_C_mul _ hc0]
  have hprod : (∏ i : Fin N, ((1 : ℂ[X]) - C (w i) * X)) =
      ((Finset.univ.val.map w).map (fun u => (1 : ℂ[X]) - C u * X)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, roots_multiset_prod_one_sub]

private lemma conjReflect_outerPoly_roots_eq (N : ℕ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (w : Fin N → ℂ) :
    (conjReflect N (outerPoly N c₀ w)).roots = (Finset.univ.val.map w).map (starRingEnd ℂ) := by
  rw [conjReflect_outerPoly]
  have hc0 : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  rw [Polynomial.roots_C_mul _ hc0]
  have hprod : (∏ i : Fin N, (X - C (conj (w i)))) =
      (((Finset.univ.val.map w).map (starRingEnd ℂ)).map (fun r => X - C r)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

private lemma outerPoly_unique (N : ℕ) {c₁ c₂ : ℝ} {w₁ w₂ : Fin N → ℂ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hw₁ : ∀ i : Fin N, ‖w₁ i‖ ≤ 1) (hw₂ : ∀ i : Fin N, ‖w₂ i‖ ≤ 1)
    (heq : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(outerPoly N c₁ w₁).eval z‖ ^ 2 = ‖(outerPoly N c₂ w₂).eval z‖ ^ 2) :
    outerPoly N c₁ w₁ = outerPoly N c₂ w₂ := by
  classical
  set q₁ := outerPoly N c₁ w₁
  set q₂ := outerPoly N c₂ w₂
  by_cases h1 : c₁ = 0
  · have hq₁ : q₁ = 0 := by simp [q₁, outerPoly, h1]
    have hq₂ : q₂ = 0 := by
      apply poly_eq_of_eval_eq_on_circle
      intro z hz
      have h := heq z hz
      rw [hq₁, Polynomial.eval_zero, norm_zero, zero_pow two_ne_zero] at h
      have hn : ‖q₂.eval z‖ = 0 := sq_eq_zero_iff.mp h.symm
      rw [norm_eq_zero.mp hn, Polynomial.eval_zero]
    rw [hq₁, hq₂]
  · by_cases h2 : c₂ = 0
    · have hq₂ : q₂ = 0 := by simp [q₂, outerPoly, h2]
      have hq₁ : q₁ = 0 := by
        apply poly_eq_of_eval_eq_on_circle
        intro z hz
        have h := heq z hz
        rw [hq₂, Polynomial.eval_zero, norm_zero, zero_pow two_ne_zero] at h
        have hn : ‖q₁.eval z‖ = 0 := sq_eq_zero_iff.mp h
        rw [norm_eq_zero.mp hn, Polynomial.eval_zero]
      rw [hq₁, hq₂]
    · have hq₁_ne : q₁ ≠ 0 := by
        intro h
        have h0 := congr_arg (Polynomial.eval 0) h
        rw [eval_zero_outerPoly, Polynomial.eval_zero] at h0
        exact h1 (Complex.ofReal_eq_zero.mp h0)
      have hq₂_ne : q₂ ≠ 0 := by
        intro h
        have h0 := congr_arg (Polynomial.eval 0) h
        rw [eval_zero_outerPoly, Polynomial.eval_zero] at h0
        exact h2 (Complex.ofReal_eq_zero.mp h0)
      have hcr₁_ne : conjReflect N q₁ ≠ 0 := by
        rw [conjReflect_outerPoly]
        refine mul_ne_zero (mt Polynomial.C_eq_zero.mp (Complex.ofReal_ne_zero.mpr h1)) ?_
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact Polynomial.X_sub_C_ne_zero _
      have hcr₂_ne : conjReflect N q₂ ≠ 0 := by
        rw [conjReflect_outerPoly]
        refine mul_ne_zero (mt Polynomial.C_eq_zero.mp (Complex.ofReal_ne_zero.mpr h2)) ?_
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact Polynomial.X_sub_C_ne_zero _
      have hprod_eq : q₁ * conjReflect N q₁ = q₂ * conjReflect N q₂ := by
        apply poly_eq_of_eval_eq_on_circle
        intro z hz
        rw [Polynomial.eval_mul, Polynomial.eval_mul,
          eval_conjReflect_on_circle (natDegree_outerPoly_le N c₁ w₁) hz,
          eval_conjReflect_on_circle (natDegree_outerPoly_le N c₂ w₂) hz]
        rw [show q₁.eval z * (z ^ N * conj (q₁.eval z)) = z ^ N * (q₁.eval z * conj (q₁.eval z)) by
              ring,
          show q₂.eval z * (z ^ N * conj (q₂.eval z)) = z ^ N * (q₂.eval z * conj (q₂.eval z)) by
              ring,
          ← ofReal_norm_sq, ← ofReal_norm_sq, heq z hz]
      have hroots_sum : q₁.roots + (conjReflect N q₁).roots =
          q₂.roots + (conjReflect N q₂).roots := by
        rw [← Polynomial.roots_mul (mul_ne_zero hq₁_ne hcr₁_ne),
          ← Polynomial.roots_mul (mul_ne_zero hq₂_ne hcr₂_ne), hprod_eq]
      have hq_norm_ge : ∀ (c₀ : ℝ) (hc₀ : c₀ ≠ 0) (w : Fin N → ℂ),
          (∀ i, ‖w i‖ ≤ 1) → ∀ r ∈ (outerPoly N c₀ w).roots, 1 ≤ ‖r‖ := by
        intro c₀ hc₀ w hw r hr
        rw [outerPoly_roots_eq N hc₀ w, Multiset.mem_map] at hr
        obtain ⟨u, hu, rfl⟩ := hr
        rw [Multiset.mem_filter, Multiset.mem_map] at hu
        obtain ⟨⟨i, -, rfl⟩, hwi0⟩ := hu
        rw [norm_inv, inv_eq_one_div]
        exact one_le_one_div (norm_pos_iff.mpr hwi0) (hw i)
      have hcr_norm_le : ∀ (c₀ : ℝ) (hc₀ : c₀ ≠ 0) (w : Fin N → ℂ),
          (∀ i, ‖w i‖ ≤ 1) → ∀ r ∈ (conjReflect N (outerPoly N c₀ w)).roots, ‖r‖ ≤ 1 := by
        intro c₀ hc₀ w hw r hr
        rw [conjReflect_outerPoly_roots_eq N hc₀ w, Multiset.mem_map] at hr
        obtain ⟨u, hu, rfl⟩ := hr
        rw [Multiset.mem_map] at hu
        obtain ⟨i, -, rfl⟩ := hu
        rw [Complex.norm_conj]
        exact hw i
      have hcount_circle : ∀ (c₀ : ℝ) (hc₀ : c₀ ≠ 0) (w : Fin N → ℂ) (r : ℂ),
          ‖r‖ = 1 → (outerPoly N c₀ w).roots.count r =
            (conjReflect N (outerPoly N c₀ w)).roots.count r := by
        intro c₀ hc₀ w r hr
        rw [outerPoly_roots_eq N hc₀ w, conjReflect_outerPoly_roots_eq N hc₀ w]
        have hr0 : r ≠ 0 := by
          intro h; rw [h, norm_zero] at hr; exact zero_ne_one hr
        have h1' : (((Finset.univ.val.map w).filter (· ≠ 0)).map Inv.inv).count r =
            ((Finset.univ.val.map w).filter (· ≠ 0)).count r⁻¹ := by
          conv_lhs => rw [← inv_inv r]
          exact Multiset.count_map_eq_count' Inv.inv _
            (Function.Involutive.injective (fun z : ℂ => inv_inv z)) r⁻¹
        have h2' : ((Finset.univ.val.map w).map (starRingEnd ℂ)).count r =
            (Finset.univ.val.map w).count (conj r) := by
          conv_lhs => rw [← Complex.conj_conj r]
          exact Multiset.count_map_eq_count' (starRingEnd ℂ) _
            (Function.Involutive.injective (fun z : ℂ => Complex.conj_conj z)) (conj r)
        rw [h1', h2', Multiset.count_filter, if_pos (inv_ne_zero hr0), Complex.inv_eq_conj hr]
      have hroots_eq : q₁.roots = q₂.roots := by
        ext r
        have hsum := congr_arg (Multiset.count r) hroots_sum
        rw [Multiset.count_add, Multiset.count_add] at hsum
        rcases lt_trichotomy ‖r‖ 1 with hlt | hnorm1 | hgt
        · have hc1 : q₁.roots.count r = 0 :=
            Multiset.count_eq_zero_of_notMem fun h => not_lt.mpr (hq_norm_ge c₁ h1 w₁ hw₁ r h) hlt
          have hc2 : q₂.roots.count r = 0 :=
            Multiset.count_eq_zero_of_notMem fun h => not_lt.mpr (hq_norm_ge c₂ h2 w₂ hw₂ r h) hlt
          rw [hc1, hc2]
        · have hc1 : (conjReflect N q₁).roots.count r = q₁.roots.count r :=
            (hcount_circle c₁ h1 w₁ r hnorm1).symm
          have hc2 : (conjReflect N q₂).roots.count r = q₂.roots.count r :=
            (hcount_circle c₂ h2 w₂ r hnorm1).symm
          rw [hc1, hc2] at hsum
          omega
        · have hc1 : (conjReflect N q₁).roots.count r = 0 :=
            Multiset.count_eq_zero_of_notMem fun h => not_lt.mpr (hcr_norm_le c₁ h1 w₁ hw₁ r h) hgt
          have hc2 : (conjReflect N q₂).roots.count r = 0 :=
            Multiset.count_eq_zero_of_notMem fun h => not_lt.mpr (hcr_norm_le c₂ h2 w₂ hw₂ r h) hgt
          rw [hc1, hc2, add_zero, add_zero] at hsum
          exact hsum
      let P₀ : ℂ[X] := (q₁.roots.map (fun r => X - C r)).prod
      have hq₁_fac : q₁ = C q₁.leadingCoeff * P₀ := (IsAlgClosed.splits q₁).eq_prod_roots
      have hq₂_fac : q₂ = C q₂.leadingCoeff * P₀ := by
        simpa only [P₀, ← hroots_eq] using (IsAlgClosed.splits q₂).eq_prod_roots
      have hP₀_eval0 : P₀.eval 0 ≠ 0 := by
        intro h0
        have hzero : (0 : ℂ) = q₁.eval 0 := by
          rw [hq₁_fac, Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero]
        rw [eval_zero_outerPoly] at hzero
        exact h1 (Complex.ofReal_eq_zero.mp hzero.symm)
      have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
      have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm h2)
      let lam : ℝ := c₂ / c₁
      have hlam_pos : 0 < lam := div_pos hc₂_pos hc₁_pos
      have hlc_rel : (lam : ℂ) * q₁.leadingCoeff = q₂.leadingCoeff := by
        have h1' : q₁.leadingCoeff * P₀.eval 0 = (c₁ : ℂ) := by
          have hev : q₁.eval 0 = (c₁ : ℂ) := eval_zero_outerPoly N c₁ w₁
          rw [← hev]
          conv_rhs => rw [hq₁_fac]
          rw [Polynomial.eval_mul, Polynomial.eval_C]
        have h2' : q₂.leadingCoeff * P₀.eval 0 = (c₂ : ℂ) := by
          have hev : q₂.eval 0 = (c₂ : ℂ) := eval_zero_outerPoly N c₂ w₂
          rw [← hev]
          conv_rhs => rw [hq₂_fac]
          rw [Polynomial.eval_mul, Polynomial.eval_C]
        apply mul_right_cancel₀ hP₀_eval0
        rw [mul_assoc, h1', h2']
        dsimp only [lam]
        rw [Complex.ofReal_div]
        exact div_mul_cancel₀ (c₂ : ℂ) (Complex.ofReal_ne_zero.mpr h1)
      have hq₂_eq : q₂ = C (lam : ℂ) * q₁ := by
        rw [hq₁_fac, hq₂_fac, ← mul_assoc, ← map_mul, hlc_rel]
      obtain ⟨z₀, hz₀_norm, hq₁z₀⟩ := exists_unit_circle_eval_ne_zero hq₁_ne
      have hnorm_eq : ‖q₁.eval z₀‖ ^ 2 = lam ^ 2 * ‖q₁.eval z₀‖ ^ 2 := by
        have h := heq z₀ hz₀_norm
        rw [hq₂_eq, Polynomial.eval_mul, Polynomial.eval_C, norm_mul,
          Complex.norm_of_nonneg hlam_pos.le, mul_pow] at h
        exact h
      have hpos_sq : 0 < ‖q₁.eval z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq₁z₀)
      have hlam_sq : lam ^ 2 = 1 := by nlinarith
      have hlam1 : lam = 1 := by nlinarith
      rw [hq₂_eq, hlam1, Complex.ofReal_one, map_one, one_mul]

private lemma sum_roots_of_unity_zpow {M : ℕ} (hM : M ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    {k : ℤ} (hk1 : -((M : ℤ) - 1) ≤ k) (hk2 : k ≤ (M : ℤ) - 1) :
    ∑ m ∈ Finset.range M, (ζ ^ m) ^ k = if k = 0 then (M : ℂ) else 0 := by
  have hpow : ∀ m : ℕ, (ζ ^ m) ^ k = (ζ ^ k) ^ m := fun m => by
    rw [← zpow_natCast ζ m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  simp_rw [hpow]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    set w := ζ ^ k
    have hwM : w ^ M = 1 := by
      dsimp only [w]
      rw [← zpow_natCast (ζ ^ k) M, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow]
    have hw1 : w ≠ 1 := by
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · set n := (-k).toNat
        have hn0 : n ≠ 0 := by omega
        have hnM : n < M := by omega
        have hkn : k = -(n : ℤ) := by omega
        intro hw
        apply hζ.pow_ne_one_of_pos_of_lt hn0 hnM
        have hinv : (ζ ^ n)⁻¹ = 1 := by
          simpa [w, hkn, zpow_neg, zpow_natCast] using hw
        exact inv_eq_one.mp hinv
      · set n := k.toNat
        have hn0 : n ≠ 0 := by omega
        have hnM : n < M := by omega
        have hkn : k = (n : ℤ) := by omega
        dsimp only [w]
        rw [hkn, zpow_natCast]
        exact hζ.pow_ne_one_of_pos_of_lt hn0 hnM
    have hgs : (∑ m ∈ Finset.range M, w ^ m) * (w - 1) = 0 := by
      rw [geom_sum_mul, hwM, sub_self]
    exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hw1)

private lemma parseval_coeff_zero_le (N : ℕ) (c : ℤ → ℂ) (b : Fin (N + 1) → ℂ)
    (hfac : ∀ z : ℂ, ‖z‖ = 1 →
      laurentEval N c z = ((‖∑ j : Fin (N + 1), b j * z ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ)) :
    ‖b 0‖ ^ 2 ≤ (c 0).re := by
  let M : ℕ := 2 * N + 1
  have hM0 : M ≠ 0 := Nat.succ_ne_zero _
  have hM_eq : (M : ℤ) = 2 * (N : ℤ) + 1 := by
    dsimp only [M]
    push_cast
    ring
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM0
  have hζ_norm : ‖ζ‖ = 1 := hζ.norm'_eq_one hM0
  have hsum_eq : ∑ m ∈ Finset.range M, laurentEval N c (ζ ^ m) =
      ∑ m ∈ Finset.range M, ((‖∑ j : Fin (N + 1), b j * (ζ ^ m) ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun m _ => hfac (ζ ^ m) (by rw [norm_pow, hζ_norm, one_pow])
  have hLHS : ∑ m ∈ Finset.range M, laurentEval N c (ζ ^ m) = c 0 * (M : ℂ) := by
    unfold laurentEval
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ m ∈ Finset.range M, c k * (ζ ^ m) ^ k = if k = 0 then c 0 * (M : ℂ) else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Finset.mul_sum,
        sum_roots_of_unity_zpow hM0 hζ (by omega) (by omega)]
      split_ifs with h0
      · rw [h0]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro k _ hk; rw [if_neg hk]
    · intro h0; exfalso; apply h0; rw [Finset.mem_Icc]; omega
  have hRHS : ∑ m ∈ Finset.range M,
        ((‖∑ j : Fin (N + 1), b j * (ζ ^ m) ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j : Fin (N + 1), ((‖b j‖ ^ 2 : ℝ) : ℂ)) * (M : ℂ) := by
    have hexpand : ∀ m ∈ Finset.range M,
        ((‖∑ j : Fin (N + 1), b j * (ζ ^ m) ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin (N + 1), ∑ l : Fin (N + 1),
            (b j * conj (b l)) * (ζ ^ m) ^ ((j : ℤ) - (l : ℤ)) := by
      intro m _
      have hm_norm : ‖ζ ^ m‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
      have hm_ne : ζ ^ m ≠ 0 := by
        intro h; rw [h, norm_zero] at hm_norm; exact zero_ne_one hm_norm
      rw [ofReal_norm_sq, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, ← Complex.inv_eq_conj hm_norm, inv_pow,
        zpow_sub₀ hm_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin (N + 1),
        ∑ m ∈ Finset.range M, (b j * conj (b l)) * (ζ ^ m) ^ ((j : ℤ) - (l : ℤ)) =
          if l = j then ((‖b j‖ ^ 2 : ℝ) : ℂ) * (M : ℂ) else 0 := by
      intro l
      have hj := j.isLt
      have hl := l.isLt
      rw [← Finset.mul_sum,
        sum_roots_of_unity_zpow hM0 hζ (by omega) (by omega)]
      by_cases hlj : l = j
      · subst hlj
        rw [sub_self, if_pos rfl, if_pos rfl, ofReal_norm_sq]
      · have hne : (j : ℤ) - (l : ℤ) ≠ 0 := by
          intro h
          apply hlj
          exact Fin.ext (by omega)
        rw [if_neg hne, if_neg hlj, mul_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; rw [if_neg hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hLHS, hRHS] at hsum_eq
  have hc0_eq : c 0 = ∑ j : Fin (N + 1), ((‖b j‖ ^ 2 : ℝ) : ℂ) :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr hM0) hsum_eq
  have hre : (c 0).re = ∑ j : Fin (N + 1), ‖b j‖ ^ 2 := by
    have h := congr_arg Complex.re hc0_eq
    simpa only [Complex.re_sum, Complex.ofReal_re] using h
  rw [hre]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖b j‖) (Finset.mem_univ (0 : Fin (N + 1)))

private noncomputable def outerCoeffs (N : ℕ) (p : ℝ × (Fin N → ℂ)) : Fin (N + 1) → ℂ :=
  fun k => (outerPoly N p.1 p.2).coeff (k : ℕ)

private lemma eval_outerCoeffs (N : ℕ) (p : ℝ × (Fin N → ℂ)) (z : ℂ) :
    ∑ k : Fin (N + 1), outerCoeffs N p k * z ^ (k : ℕ) = (outerPoly N p.1 p.2).eval z := by
  unfold outerCoeffs
  rw [Fin.sum_univ_eq_sum_range (fun k => (outerPoly N p.1 p.2).coeff k * z ^ k) (N + 1)]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_outerPoly_le N p.1 p.2)) z).symm

private lemma continuous_coeff_finset_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ[X])
    (hf : ∀ i ∈ s, ∀ n : ℕ, Continuous (fun a => (f i a).coeff n)) :
    ∀ n : ℕ, Continuous (fun a => (∏ i ∈ s, f i a).coeff n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert i t hit ih =>
    intro n
    simp_rw [Finset.prod_insert hit, Polynomial.coeff_mul]
    refine continuous_finset_sum _ fun x _ => ?_
    exact (hf i (Finset.mem_insert_self i t) x.1).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) x.2)

private lemma continuous_outerCoeffs (N : ℕ) : Continuous (outerCoeffs N) := by
  refine continuous_pi fun k => ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ n : ℕ,
      Continuous (fun p : ℝ × (Fin N → ℂ) => ((1 : ℂ[X]) - C (p.2 i) * X).coeff n) := by
    intro i _ n
    rcases n with _ | _ | n
    · have h0 : (fun p : ℝ × (Fin N → ℂ) => ((1 : ℂ[X]) - C (p.2 i) * X).coeff 0) = fun _ => 1 := by
        funext p
        simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      rw [h0]
      exact continuous_const
    · have h1' : (fun p : ℝ × (Fin N → ℂ) => ((1 : ℂ[X]) - C (p.2 i) * X).coeff 1) =
          fun p => -(p.2 i) := by
        funext p
        simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      rw [h1']
      exact ((continuous_apply i).comp continuous_snd).neg
    · have hzero : (fun p : ℝ × (Fin N → ℂ) => ((1 : ℂ[X]) - C (p.2 i) * X).coeff (n + 2)) =
          fun _ => 0 := by
        funext p
        simp [Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      rw [hzero]
      exact continuous_const
  have hprod := continuous_coeff_finset_prod Finset.univ
    (fun (i : Fin N) (p : ℝ × (Fin N → ℂ)) => (1 : ℂ[X]) - C (p.2 i) * X) h1 (k : ℕ)
  have heq : (fun p : ℝ × (Fin N → ℂ) => outerCoeffs N p k) =
      fun p => (p.1 : ℂ) * (∏ i : Fin N, ((1 : ℂ[X]) - C (p.2 i) * X)).coeff (k : ℕ) := by
    funext p
    simp [outerCoeffs, outerPoly, Polynomial.coeff_C_mul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp continuous_fst).mul hprod

theorem main_proof (X : Type*) [TopologicalSpace X] [CompactSpace X] (N : ℕ)
    (c : ℤ → C(X, ℂ))
    (hc : ∀ (x : X) (z : ℂ), ‖z‖ = 1 →
      let p := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k x * z ^ k
      p.im = 0 ∧ 0 ≤ p.re) :
    ∃ b : ℤ → C(X, ℂ),
      ∀ (x : X) (z : ℂ), ‖z‖ = 1 →
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k x * z ^ k) =
          ((‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b k x * z ^ k‖ ^ 2 : ℝ) : ℂ) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => ContinuousMap.const X 0, fun x => IsEmpty.elim hX x⟩
  · have hf0 : Continuous (fun x : X => (c 0 x).re) :=
      Complex.continuous_re.comp (c 0).continuous
    obtain ⟨x_max, -, hx_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hf0.continuousOn
    let M : ℝ := Real.sqrt (max ((c 0 x_max).re) 0)
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    have hM_bound : ∀ x : X, (c 0 x).re ≤ M ^ 2 := fun x => by
      have h1 : (c 0 x).re ≤ (c 0 x_max).re := hx_max (Set.mem_univ x)
      have h2 : (c 0 x_max).re ≤ max ((c 0 x_max).re) 0 := le_max_left _ _
      dsimp only [M]
      rw [Real.sq_sqrt (le_max_right _ _)]
      exact h1.trans h2
    have hpt : ∀ x : X, ∃ (c₀ : ℝ) (w : Fin N → ℂ),
        0 ≤ c₀ ∧ (∀ i : Fin N, ‖w i‖ ≤ 1) ∧
        ∀ z : ℂ, ‖z‖ = 1 →
          laurentEval N (fun k => c k x) z = ((‖(outerPoly N c₀ w).eval z‖ ^ 2 : ℝ) : ℂ) :=
      fun x => outerPoly_exists N (fun k => c k x) (hc x)
    choose c₀ w hc₀_nonneg hw_norm hfac using hpt
    let B : X → (Fin (N + 1) → ℂ) := fun x => outerCoeffs N (c₀ x, w x)
    have hc₀_le : ∀ x : X, c₀ x ≤ M := fun x => by
      have hpar := parseval_coeff_zero_le N (fun k => c k x) (B x) fun z hz => by
        rw [eval_outerCoeffs]
        exact hfac x z hz
      have hB0 : B x 0 = (c₀ x : ℂ) := by
        dsimp only [B, outerCoeffs]
        rw [Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero, eval_zero_outerPoly]
      rw [hB0, Complex.norm_of_nonneg (hc₀_nonneg x)] at hpar
      have hsq : (c₀ x) ^ 2 ≤ M ^ 2 := hpar.trans (hM_bound x)
      nlinarith [hc₀_nonneg x]
    let K : Set (ℝ × (Fin N → ℂ)) :=
      Set.Icc (0 : ℝ) M ×ˢ Set.pi Set.univ (fun _ : Fin N => Metric.closedBall (0 : ℂ) 1)
    have hK_compact : IsCompact K :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1)
    let S : Set (Fin (N + 1) → ℂ) := outerCoeffs N '' K
    have hS_compact : IsCompact S := hK_compact.image (continuous_outerCoeffs N)
    have hB_mem : ∀ x : X, B x ∈ S := fun x =>
      ⟨(c₀ x, w x), ⟨⟨hc₀_nonneg x, hc₀_le x⟩, fun i _ => by
        rw [mem_closedBall_zero_iff]
        exact hw_norm x i⟩, rfl⟩
    have hB_cont : Continuous B := by
      rw [continuous_iff_continuousAt]
      intro x₀
      refine hS_compact.tendsto_nhds_of_unique_mapClusterPt
        (Filter.Eventually.of_forall hB_mem) fun y hyS hcl => ?_
      rcases hyS with ⟨⟨r, u⟩, ⟨⟨hr0, -⟩, hu⟩, rfl⟩
      have hu_norm : ∀ i : Fin N, ‖u i‖ ≤ 1 := fun i => by
        have h := hu i (Set.mem_univ i)
        rwa [mem_closedBall_zero_iff] at h
      have hpoly_eq : outerPoly N r u = outerPoly N (c₀ x₀) (w x₀) := by
        refine outerPoly_unique N hr0 (hc₀_nonneg x₀) hu_norm (hw_norm x₀) fun z hz => ?_
        let Ez : (Fin (N + 1) → ℂ) → ℂ := fun v =>
          ((‖∑ k : Fin (N + 1), v k * z ^ (k : ℕ)‖ ^ 2 : ℝ) : ℂ)
        have hEz_cont : Continuous Ez :=
          Complex.continuous_ofReal.comp
            ((continuous_norm.comp
              (continuous_finset_sum _ fun k _ =>
                (continuous_apply k).mul continuous_const)).pow 2)
        have hcl_E : MapClusterPt (Ez (outerCoeffs N (r, u))) (𝓝 x₀) (Ez ∘ B) :=
          hcl.continuousAt_comp hEz_cont.continuousAt
        let Lz : X → ℂ := fun x => laurentEval N (fun k => c k x) z
        have hLz_cont : Continuous Lz :=
          continuous_finset_sum _ fun k _ => (c k).continuous.mul continuous_const
        have hcomp_eq : Ez ∘ B = Lz := by
          funext x
          dsimp only [Function.comp, Ez, Lz, B]
          rw [eval_outerCoeffs]
          exact (hfac x z hz).symm
        have h_tendsto : Filter.Tendsto (Ez ∘ B) (𝓝 x₀) (𝓝 (Lz x₀)) := by
          rw [hcomp_eq]
          exact hLz_cont.continuousAt
        have hval_eq : Ez (outerCoeffs N (r, u)) = Lz x₀ :=
          eq_of_nhds_neBot (hcl_E.clusterPt.mono h_tendsto).neBot
        dsimp only [Ez, Lz] at hval_eq
        rw [eval_outerCoeffs, hfac x₀ z hz] at hval_eq
        exact Complex.ofReal_injective hval_eq
      funext k
      dsimp only [B, outerCoeffs]
      rw [hpoly_eq]
    let b : ℤ → C(X, ℂ) := fun k =>
      if h : 0 ≤ k ∧ k ≤ (N : ℤ) then
        let idx : Fin (N + 1) := ⟨k.toNat, by omega⟩
        ⟨fun x => B x idx, (continuous_apply idx).comp hB_cont⟩
      else
        ContinuousMap.const X 0
    refine ⟨b, fun x z hz => ?_⟩
    have hsum_b : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b k x * z ^ k) =
        (outerPoly N (c₀ x) (w x)).eval z := by
      have hsub : Finset.Icc (0 : ℤ) (N : ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      have hzero : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), k ∉ Finset.Icc (0 : ℤ) (N : ℤ) →
          b k x * z ^ k = 0 := by
        intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        have hneg : ¬ (0 ≤ k ∧ k ≤ (N : ℤ)) := hnot
        simp [b, hneg]
      rw [← Finset.sum_subset hsub hzero,
        Polynomial.eval_eq_sum_range'
          (Nat.lt_succ_of_le (natDegree_outerPoly_le N (c₀ x) (w x))) z]
      refine Finset.sum_nbij' Int.toNat (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      · intro j _
        exact Int.toNat_natCast j
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hmem : 0 ≤ k ∧ k ≤ (N : ℤ) := hk
        have hb : b k x = (outerPoly N (c₀ x) (w x)).coeff k.toNat := by
          dsimp only [b]
          rw [dif_pos hmem]
          rfl
        rw [hb]
        congr 1
        rw [← zpow_natCast z k.toNat, Int.toNat_of_nonneg hk.1]
    rw [hsum_b]
    exact hfac x z hz

theorem main_upstream (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (N : ℕ) (c : OMA.S_mo_396787.laurentExponents N → C(X, ℂ))
    (hc : ∀ (x : X) (z : Circle),
      0 ≤ (OMA.S_mo_396787.evalLaurent c x z).re ∧
        (OMA.S_mo_396787.evalLaurent c x z).im = 0) :
    ∃ (M : ℕ) (d : OMA.S_mo_396787.laurentExponents M → C(X, ℂ)),
      ∀ (x : X) (z : Circle),
        OMA.S_mo_396787.evalLaurent c x z =
          Complex.ofReal (‖OMA.S_mo_396787.evalLaurent d x z‖ ^ 2) := by
  let c' : ℤ → C(X, ℂ) := fun k =>
    if h : k ∈ OMA.S_mo_396787.laurentExponents N then c ⟨k, h⟩ else ContinuousMap.const X 0
  have heval_c : ∀ (x : X) (z : Circle),
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c' k x * (z : ℂ) ^ k =
        OMA.S_mo_396787.evalLaurent c x z := fun x z => by
    unfold OMA.S_mo_396787.evalLaurent
    change ∑ k ∈ OMA.S_mo_396787.laurentExponents N, c' k x * (z : ℂ) ^ k = _
    rw [← Finset.sum_coe_sort (OMA.S_mo_396787.laurentExponents N)
      (fun k => c' k x * (z : ℂ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c', k.2]
  obtain ⟨b, hb⟩ := main_proof X N c' fun x z hz => by
    let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    have h := hc x zc
    rw [← heval_c x zc] at h
    exact ⟨h.2, h.1⟩
  refine ⟨N, fun k => b k.1, fun x z => ?_⟩
  have hbz : OMA.S_mo_396787.evalLaurent (fun k : OMA.S_mo_396787.laurentExponents N => b k.1) x z =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b k x * (z : ℂ) ^ k := by
    unfold OMA.S_mo_396787.evalLaurent
    exact Finset.sum_coe_sort (OMA.S_mo_396787.laurentExponents N) (fun k => b k x * (z : ℂ) ^ k)
  rw [← heval_c x z, hbz]
  exact hb x (z : ℂ) (by simpa using Circle.norm_coe z)

end OMA.S_mo_396787_proof

theorem OMA.solution : type_of% @OMA.S_mo_396787.main :=
  OMA.S_mo_396787_proof.main_upstream
