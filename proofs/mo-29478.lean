import OMAStatements.S_mo_29478

/-!
# Trigonometry related to Rogers–Ramanujan identities

Disproof at `n = 4, k = 3, j = 1` (`nk + 1 = 13`):
Let `T = 2 cos(2π/13)`. Then `T` is a root of the monic polynomial
`P(X) = X^6 + X^5 - 5 X^4 - 4 X^3 + 6 X^2 + 3 X - 1 ∈ ℚ[X]`, which is
irreducible over `ℚ` (its reduction mod 2 is `X^6 + X^5 + X^4 + X + 1`,
irreducible over `ZMod 2`).

Expressing `x_1 = x_3 = a(4, 3, 1)`, `x_2 = a(4, 3, 2)`, and `target(4, 3, 1)`
as elements of the field `K = AdjoinRoot P` via the injective embedding
`ev₁ : K →+* ℝ` sending `root P ↦ T`, any identity
`target = outerProd x P_list / outerProd x Q_list` pulls back to `K`.
Evaluating at a second real root `T' ∈ [-3/4, -7/10]` of `P` (obtained by IVT)
gives `0 < x_i' < 1` for all `i`, so every factor `1 ± ∏ x_{i_k}'` is strictly
positive, contradicting `target' < 0`.
-/
namespace OMA.P_mo_29478

open Polynomial

private noncomputable def PZ : ℤ[X] :=
  X ^ 6 + X ^ 5 - C 5 * X ^ 4 - C 4 * X ^ 3 + C 6 * X ^ 2 + C 3 * X - 1

private noncomputable def PQ : ℚ[X] :=
  PZ.map (algebraMap ℤ ℚ)

private noncomputable def P2 : (ZMod 2)[X] :=
  X ^ 6 + X ^ 5 + X ^ 4 + X + 1

private theorem PZ_monic : PZ.Monic := by
  unfold PZ
  monicity!

private theorem PZ_map_ZMod2 : PZ.map (Int.castRingHom (ZMod 2)) = P2 := by
  unfold PZ P2
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  have h5 : ((Int.castRingHom (ZMod 2)) 5 : ZMod 2) = 1 := by decide
  have h4 : ((Int.castRingHom (ZMod 2)) 4 : ZMod 2) = 0 := by decide
  have h6 : ((Int.castRingHom (ZMod 2)) 6 : ZMod 2) = 0 := by decide
  have h3 : ((Int.castRingHom (ZMod 2)) 3 : ZMod 2) = 1 := by decide
  rw [h5, h4, h6, h3]
  have hsub : ∀ p q : (ZMod 2)[X], p - q = p + q := fun p q => by
    rw [sub_eq_add_neg]
    congr 1
    exact (CharTwo.neg_eq q)
  simp only [map_zero, map_one, zero_mul, one_mul, hsub, add_zero]

private theorem zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem P2_eval_ne_zero (c : ZMod 2) : P2.eval c ≠ 0 := by
  have h0 : P2.eval 0 ≠ 0 := by unfold P2; simp
  have h1 : P2.eval 1 ≠ 0 := by unfold P2; simp; decide
  fin_cases c
  · exact h0
  · exact h1

private theorem P2_natDegree : P2.natDegree = 6 := by
  unfold P2; compute_degree!

private theorem P2_ne_zero : P2 ≠ 0 := by
  intro h; have := P2_natDegree; rw [h, natDegree_zero] at this; omega

private theorem ZMod2_eq_add_X (q : (ZMod 2)[X]) (hd : q.natDegree = 2)
    (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 ≠ 0) : q = X ^ 2 + X + 1 := by
  have hq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C]
  have hc2 : q.coeff 2 = 1 := zmod2_eq_one_of_ne_zero _ <| by
    have hq0 : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hd; omega
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
    rwa [leadingCoeff, hd] at hlc
  have hc0 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ <| by
    have : q.eval 0 = q.coeff 0 := by rw [hq]; simp
    rwa [← this]
  have hc1 : q.coeff 1 = 1 := zmod2_eq_one_of_ne_zero _ <| by
    have : q.eval 1 = q.coeff 2 + q.coeff 1 + q.coeff 0 := by rw [hq]; simp
    rw [this, hc2, hc0] at h1
    intro h; rw [h] at h1; exact h1 (by decide)
  rw [hq, hc2, hc1, hc0]; simp

private theorem ZMod2_eq_deg3 (q : (ZMod 2)[X]) (hd : q.natDegree = 3)
    (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 ≠ 0) :
    q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
  have hq : q = C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C]
  have hc3 : q.coeff 3 = 1 := zmod2_eq_one_of_ne_zero _ <| by
    have hq0 : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hd; omega
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
    rwa [leadingCoeff, hd] at hlc
  have hc0 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ <| by
    have : q.eval 0 = q.coeff 0 := by rw [hq]; simp
    rwa [← this]
  have hsum : q.coeff 3 + q.coeff 2 + q.coeff 1 + q.coeff 0 ≠ 0 := by
    have : q.eval 1 = q.coeff 3 + q.coeff 2 + q.coeff 1 + q.coeff 0 := by rw [hq]; simp
    rwa [← this]
  rw [hc3, hc0] at hsum
  generalize h2 : q.coeff 2 = c2 at hsum ⊢
  generalize h1' : q.coeff 1 = c1 at hsum ⊢
  fin_cases c2 <;> fin_cases c1
  · exact absurd (by decide) hsum
  · left
    have hc2 : q.coeff 2 = 0 := h2
    have hc1 : q.coeff 1 = 1 := h1'
    rw [hq, hc3, hc2, hc1, hc0]; simp
  · right
    have hc2 : q.coeff 2 = 1 := h2
    have hc1 : q.coeff 1 = 0 := h1'
    rw [hq, hc3, hc2, hc1, hc0]; simp
  · exact absurd (by decide) hsum

private theorem P2_not_dvd_low (q : (ZMod 2)[X]) (hd1 : 1 ≤ q.natDegree) (hd3 : q.natDegree ≤ 3)
    (hdvd : q ∣ P2) : False := by
  have h0 : q.eval 0 ≠ 0 := fun h => P2_eval_ne_zero 0 (by rcases hdvd with ⟨r, hr⟩; simp [hr, h])
  have h1 : q.eval 1 ≠ 0 := fun h => P2_eval_ne_zero 1 (by rcases hdvd with ⟨r, hr⟩; simp [hr, h])
  interval_cases hq : q.natDegree
  · -- degree 1
    have hqf : q = C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n; rcases n with _ | _ | n
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [coeff_X, coeff_C]
    have hc1 : q.coeff 1 = 1 := zmod2_eq_one_of_ne_zero _ <| by
      have hq0 : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hq; omega
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      rwa [leadingCoeff, hq] at hlc
    have hc0 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ <| by
      have : q.eval 0 = q.coeff 0 := by rw [hqf]; simp
      rwa [← this]
    apply h1; rw [hqf, hc1, hc0]; simp; decide
  · -- degree 2
    have hqe := ZMod2_eq_add_X q hq h0 h1
    rw [hqe] at hdvd
    have hid : P2 = (X ^ 2 + X + 1) * X ^ 4 + (X + 1) := by
      unfold P2; ring
    have hdvd2 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ (X + 1) := by
      rcases hdvd with ⟨r, hr⟩
      refine ⟨r - X ^ 4, ?_⟩
      have : (X ^ 2 + X + 1) * r = (X ^ 2 + X + 1) * X ^ 4 + (X + 1) := by rw [← hr, hid]
      linear_combination -this
    have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      intro h; have := congrArg (eval 0) h; simp at this
    have hle := natDegree_le_of_dvd hdvd2 hne
    have d1 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    have d2 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    omega
  · -- degree 3
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    rcases ZMod2_eq_deg3 q hq h0 h1 with rfl | rfl
    · have hid : P2 = (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) := by
        unfold P2
        calc X ^ 6 + X ^ 5 + X ^ 4 + X + 1
            = (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) - 2 * X ^ 3 - 2 * X ^ 2 := by ring
          _ = (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) := by rw [h2]; ring
      have hdvd2 : (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ (X ^ 2 + X + 1) := by
        rcases hdvd with ⟨r, hr⟩
        refine ⟨r - (X ^ 3 + X ^ 2), ?_⟩
        have : (X ^ 3 + X + 1) * r = (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) := by
          rw [← hr, hid]
        linear_combination -this
      have hne : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by
        intro h; have := congrArg (eval 0) h; simp at this
      have hle := natDegree_le_of_dvd hdvd2 hne
      have d1 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      have d2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      omega
    · have hid : P2 = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X) + 1 := by
        unfold P2
        calc X ^ 6 + X ^ 5 + X ^ 4 + X + 1
            = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X) + 1 - 2 * X ^ 3 := by ring
          _ = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X) + 1 := by rw [h2]; ring
      have hdvd2 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∣ 1 := by
        rcases hdvd with ⟨r, hr⟩
        refine ⟨r - (X ^ 3 + X), ?_⟩
        have : (X ^ 3 + X ^ 2 + 1) * r = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X) + 1 := by
          rw [← hr, hid]
        linear_combination -this
      have hle := natDegree_le_of_dvd hdvd2 one_ne_zero
      have d1 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      simp [d1] at hle

private theorem P2_irreducible : Irreducible P2 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [P2_natDegree] at this; omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => P2_ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => P2_ne_zero (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 6 := by
      rw [← natDegree_mul ha0 hb0, ← hab, P2_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h; apply ha0; rw [eq_C_of_natDegree_eq_zero ha, h, map_zero]))
    · by_cases hb : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hb]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h; apply hb0; rw [eq_C_of_natDegree_eq_zero hb, h, map_zero]))
      · exfalso
        by_cases hle : a.natDegree ≤ 3
        · exact P2_not_dvd_low a (by omega) hle ⟨b, hab⟩
        · exact P2_not_dvd_low b (by omega) (by omega) ⟨a, by rw [hab, mul_comm]⟩

private theorem PQ_irreducible : Irreducible PQ := by
  have hZ : Irreducible PZ :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) PZ PZ_monic
      (by rw [PZ_map_ZMod2]; exact P2_irreducible)
  exact (PZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ

private theorem PQ_eval_real (t : ℝ) :
    aeval t PQ = t ^ 6 + t ^ 5 - 5 * t ^ 4 - 4 * t ^ 3 + 6 * t ^ 2 + 3 * t - 1 := by
  unfold PQ PZ
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
    map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]

private theorem T1_root : aeval (2 * Real.cos (2 * Real.pi / 13)) PQ = 0 := by
  rw [PQ_eval_real]
  set α : ℝ := 2 * Real.pi / 13
  set T : ℝ := 2 * Real.cos α
  have hcos_rec : ∀ k : ℕ, 2 * Real.cos (((k : ℝ) + 2) * α) + 2 * Real.cos ((k : ℝ) * α) =
      T * (2 * Real.cos (((k : ℝ) + 1) * α)) := by
    intro k
    have ha := Real.cos_add (((k : ℝ) + 1) * α) α
    have hb := Real.cos_sub (((k : ℝ) + 1) * α) α
    have e1 : ((k : ℝ) + 1) * α + α = ((k : ℝ) + 2) * α := by ring
    have e2 : ((k : ℝ) + 1) * α - α = (k : ℝ) * α := by ring
    rw [e1] at ha; rw [e2] at hb
    have hT : T = 2 * Real.cos α := rfl
    rw [hT]; linarith
  have hcos2 : 2 * Real.cos (2 * α) = T ^ 2 - 2 := by
    have := Real.cos_two_mul α
    have hT : T = 2 * Real.cos α := rfl
    rw [hT]; linarith
  have hcos3 : 2 * Real.cos (3 * α) = T ^ 3 - 3 * T := by
    have r1 := hcos_rec 1; norm_num at r1
    have hT : T = 2 * Real.cos α := rfl
    linear_combination r1 + T * hcos2 + hT
  have hcos4 : 2 * Real.cos (4 * α) = T ^ 4 - 4 * T ^ 2 + 2 := by
    have r2 := hcos_rec 2; norm_num at r2
    linear_combination r2 + T * hcos3 - hcos2
  have hcos5 : 2 * Real.cos (5 * α) = T ^ 5 - 5 * T ^ 3 + 5 * T := by
    have r3 := hcos_rec 3; norm_num at r3
    linear_combination r3 + T * hcos4 - hcos3
  have hcos6 : 2 * Real.cos (6 * α) = T ^ 6 - 6 * T ^ 4 + 9 * T ^ 2 - 2 := by
    have r4 := hcos_rec 4; norm_num at r4
    linear_combination r4 + T * hcos5 - hcos4
  have hsum :
      1 + 2 * Real.cos α + 2 * Real.cos (2 * α) + 2 * Real.cos (3 * α) +
        2 * Real.cos (4 * α) + 2 * Real.cos (5 * α) + 2 * Real.cos (6 * α) = 0 := by
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [α]; positivity)
        (by dsimp only [α]; linarith [Real.pi_pos])
    have htel : ∀ k : ℕ, 2 * Real.sin (α / 2) * Real.cos ((k : ℝ) * α) =
        Real.sin (((k : ℝ) + 1 / 2) * α) - Real.sin (((k : ℝ) - 1 / 2) * α) := by
      intro k
      have h1 := Real.sin_add ((k : ℝ) * α) (α / 2)
      have h2 := Real.sin_sub ((k : ℝ) * α) (α / 2)
      have e1 : (k : ℝ) * α + α / 2 = ((k : ℝ) + 1 / 2) * α := by ring
      have e2 : (k : ℝ) * α - α / 2 = ((k : ℝ) - 1 / 2) * α := by ring
      rw [e1] at h1; rw [e2] at h2; linarith
    have t1 := htel 1; have t2 := htel 2; have t3 := htel 3
    have t4 := htel 4; have t5 := htel 5; have t6 := htel 6
    norm_num at t1 t2 t3 t4 t5 t6
    have h13 : (13 / 2 : ℝ) * α = Real.pi := by dsimp only [α]; ring
    have hsin13 : Real.sin ((13 / 2 : ℝ) * α) = 0 := by rw [h13, Real.sin_pi]
    have hprod : Real.sin (α / 2) *
        (1 + 2 * Real.cos α + 2 * Real.cos (2 * α) + 2 * Real.cos (3 * α) +
          2 * Real.cos (4 * α) + 2 * Real.cos (5 * α) + 2 * Real.cos (6 * α)) = 0 := by
      have hhalf : (1 / 2 : ℝ) * α = α / 2 := by ring
      rw [hhalf] at t1
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hsin_pos)
  linarith

private theorem exists_T2 :
    ∃ t : ℝ, (-3 / 4 : ℝ) ≤ t ∧ t ≤ (-7 / 10 : ℝ) ∧ aeval t PQ = 0 := by
  let f : ℝ → ℝ := fun t => t ^ 6 + t ^ 5 - 5 * t ^ 4 - 4 * t ^ 3 + 6 * t ^ 2 + 3 * t - 1
  have hf_cont : ContinuousOn f (Set.Icc (-3 / 4 : ℝ) (-7 / 10 : ℝ)) := by fun_prop
  have h1 : f (-7 / 10 : ℝ) < 0 := by dsimp only [f]; norm_num
  have h2 : 0 < f (-3 / 4 : ℝ) := by dsimp only [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-7 / 10 : ℝ)) (f (-3 / 4 : ℝ)) := ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (-3 / 4 : ℝ) ≤ -7 / 10) hf_cont hmem
  exact ⟨t, ht.1, ht.2, by rw [PQ_eval_real]; exact hft⟩

private theorem bracket_pos (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    0 < OMA.S_mo_29478.bracket 4 3 m := by
  unfold OMA.S_mo_29478.bracket
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hm : (m : ℝ) ≤ 12 := by exact_mod_cast hm2
    have hpi := Real.pi_pos
    push_cast
    nlinarith

private theorem cheb_ratios :
    let b := OMA.S_mo_29478.bracket 4 3
    let T := 2 * Real.cos (2 * Real.pi / 13)
    b 4 = T * b 2 ∧
    b 6 = (T ^ 2 - 1) * b 2 ∧
    b 5 = (T ^ 3 - 2 * T) * b 2 ∧
    b 3 = (T ^ 4 - 3 * T ^ 2 + 1) * b 2 := by
  intro b T
  set α : ℝ := 2 * Real.pi / 13
  have hb2 : b 2 = Real.sin α := by unfold b OMA.S_mo_29478.bracket; congr 1; dsimp only [α]; ring
  have hb4 : b 4 = Real.sin (2 * α) := by unfold b OMA.S_mo_29478.bracket; congr 1; dsimp only [α]; ring
  have hb6 : b 6 = Real.sin (3 * α) := by unfold b OMA.S_mo_29478.bracket; congr 1; dsimp only [α]; ring
  have hb5 : b 5 = Real.sin (4 * α) := by
    unfold b OMA.S_mo_29478.bracket
    push_cast
    have : Real.pi * 5 / (4 * 3 + 1) = Real.pi - 4 * α := by dsimp only [α]; ring
    rw [this, Real.sin_pi_sub]
  have hb3 : b 3 = Real.sin (5 * α) := by
    unfold b OMA.S_mo_29478.bracket
    push_cast
    have : Real.pi * 3 / (4 * 3 + 1) = Real.pi - 5 * α := by dsimp only [α]; ring
    rw [this, Real.sin_pi_sub]
  have hrec : ∀ k : ℕ, Real.sin ((k + 2 : ℝ) * α) + Real.sin ((k : ℝ) * α) =
      T * Real.sin ((k + 1 : ℝ) * α) := by
    intro k
    have h1 := Real.sin_add ((k + 1 : ℝ) * α) α
    have h2 := Real.sin_sub ((k + 1 : ℝ) * α) α
    have e1 : (k + 1 : ℝ) * α + α = (k + 2 : ℝ) * α := by ring
    have e2 : (k + 1 : ℝ) * α - α = (k : ℝ) * α := by ring
    rw [e1] at h1; rw [e2] at h2
    dsimp only [T]; linarith
  have h2 : Real.sin (2 * α) = T * Real.sin α := by
    have := Real.sin_two_mul α
    have hT : T = 2 * Real.cos α := rfl
    rw [hT]; linarith
  have h3 : Real.sin (3 * α) = (T ^ 2 - 1) * Real.sin α := by
    have r1 := hrec 1; norm_num at r1; linear_combination r1 + T * h2
  have h4 : Real.sin (4 * α) = (T ^ 3 - 2 * T) * Real.sin α := by
    have r2 := hrec 2; norm_num at r2; linear_combination r2 + T * h3 - h2
  have h5 : Real.sin (5 * α) = (T ^ 4 - 3 * T ^ 2 + 1) * Real.sin α := by
    have r3 := hrec 3; norm_num at r3; linear_combination r3 + T * h4 - h3
  exact ⟨by rw [hb4, hb2, h2], by rw [hb6, hb2, h3], by rw [hb5, hb2, h4], by rw [hb3, hb2, h5]⟩

private theorem a_target_formulas :
    let b := OMA.S_mo_29478.bracket 4 3
    let T := 2 * Real.cos (2 * Real.pi / 13)
    OMA.S_mo_29478.a b 4 3 1 = 1 / (T ^ 3 - 2 * T) ∧
    OMA.S_mo_29478.a b 4 3 2 = (T ^ 4 - 3 * T ^ 2 + 1) / (T * (T ^ 3 - 2 * T)) ∧
    OMA.S_mo_29478.a b 4 3 3 = 1 / (T ^ 3 - 2 * T) ∧
    OMA.S_mo_29478.target b 4 3 1 =
      1 - (T ^ 2 - 1) / ((T ^ 4 - 3 * T ^ 2 + 1) * (T ^ 3 - 2 * T)) := by
  intro b T
  have ⟨h4, h6, h5, h3⟩ := cheb_ratios
  change b 4 = T * b 2 at h4
  change b 6 = (T ^ 2 - 1) * b 2 at h6
  change b 5 = (T ^ 3 - 2 * T) * b 2 at h5
  change b 3 = (T ^ 4 - 3 * T ^ 2 + 1) * b 2 at h3
  have hp1 : b 1 ≠ 0 := ne_of_gt (bracket_pos 1 (by omega) (by omega))
  have hp2 : b 2 ≠ 0 := ne_of_gt (bracket_pos 2 (by omega) (by omega))
  have hp3 : b 3 ≠ 0 := ne_of_gt (bracket_pos 3 (by omega) (by omega))
  have hp4 : b 4 ≠ 0 := ne_of_gt (bracket_pos 4 (by omega) (by omega))
  have hp5 : b 5 ≠ 0 := ne_of_gt (bracket_pos 5 (by omega) (by omega))
  have hTne : T ≠ 0 := fun h => hp4 (by rw [h4, h, zero_mul])
  have hu4ne : T ^ 3 - 2 * T ≠ 0 := fun h => hp5 (by rw [h5, h, zero_mul])
  have hu5ne : T ^ 4 - 3 * T ^ 2 + 1 ≠ 0 := fun h => hp3 (by rw [h3, h, zero_mul])
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_29478.a OMA.S_mo_29478.sineFact
    norm_num [Finset.prod_range_succ]
    rw [h5]; field_simp
  · unfold OMA.S_mo_29478.a OMA.S_mo_29478.sineFact
    norm_num [Finset.prod_range_succ]
    rw [h3, h4, h5]; field_simp
  · unfold OMA.S_mo_29478.a OMA.S_mo_29478.sineFact
    norm_num [Finset.prod_range_succ]
    rw [h5]; field_simp
  · unfold OMA.S_mo_29478.target
    norm_num
    rw [h6, h3, h5]; field_simp

private def factorR {R : Type*} [CommRing R] {n : ℕ} (x : OMA.S_mo_29478.Idx n → R)
    (t : OMA.S_mo_29478.Factor n) : R :=
  let p := x t.2.1 * (t.2.2.map x).prod
  if t.1 then 1 + p else 1 - p

private def outerProdR {R : Type*} [CommRing R] {n : ℕ} (x : OMA.S_mo_29478.Idx n → R)
    (L : List (OMA.S_mo_29478.Factor n)) : R :=
  (L.map (factorR x)).prod

private theorem map_outerProdR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (x : OMA.S_mo_29478.Idx n → R) (L : List (OMA.S_mo_29478.Factor n)) :
    φ (outerProdR x L) = outerProdR (fun i => φ (x i)) L := by
  induction L with
  | nil => simp [outerProdR]
  | cons t ts ih =>
    change φ (factorR x t * outerProdR x ts) =
      factorR (fun i => φ (x i)) t * outerProdR (fun i => φ (x i)) ts
    rw [map_mul, ih]
    congr 1
    rcases t with ⟨sign, i, js⟩
    cases sign <;> simp [factorR, map_list_prod, Function.comp_def]

private theorem outerProd_pos {n : ℕ} (x : OMA.S_mo_29478.Idx n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i < 1) (L : List (OMA.S_mo_29478.Factor n)) :
    0 < outerProdR x L := by
  induction L with
  | nil => simp [outerProdR]
  | cons t ts ih =>
    simp only [outerProdR, List.map_cons, List.prod_cons]
    refine mul_pos ?_ ih
    rcases t with ⟨sign, i, js⟩
    have hprod : 0 < (js.map x).prod ∧ (js.map x).prod ≤ 1 := by
      induction js with
      | nil => simp
      | cons j js' ihj =>
        simp only [List.map_cons, List.prod_cons]
        have hj := hx j
        exact ⟨mul_pos hj.1 ihj.1, by nlinarith⟩
    have hi := hx i
    have hp : 0 < x i * (js.map x).prod ∧ x i * (js.map x).prod < 1 :=
      ⟨mul_pos hi.1 hprod.1, by nlinarith⟩
    cases sign <;> dsimp [factorR] <;> linarith

private theorem T2_bounds (T2 : ℝ) (hT2lo : (-3 / 4 : ℝ) ≤ T2) (hT2hi : T2 ≤ (-7 / 10 : ℝ)) :
    (0 < 1 / (T2 ^ 3 - 2 * T2) ∧ 1 / (T2 ^ 3 - 2 * T2) < 1) ∧
    (0 < (T2 ^ 4 - 3 * T2 ^ 2 + 1) / (T2 * (T2 ^ 3 - 2 * T2)) ∧
      (T2 ^ 4 - 3 * T2 ^ 2 + 1) / (T2 * (T2 ^ 3 - 2 * T2)) < 1) ∧
    1 - (T2 ^ 2 - 1) / ((T2 ^ 4 - 3 * T2 ^ 2 + 1) * (T2 ^ 3 - 2 * T2)) < 0 := by
  have hsq_lo : (49 / 100 : ℝ) ≤ T2 ^ 2 := by nlinarith
  have hsq_hi : T2 ^ 2 ≤ (9 / 16 : ℝ) := by nlinarith
  have hu4_gt : (1 : ℝ) < T2 ^ 3 - 2 * T2 := by
    have : T2 ^ 3 - 2 * T2 = T2 * (T2 ^ 2 - 2) := by ring
    nlinarith
  have hu4_lt : T2 ^ 3 - 2 * T2 ≤ (27 / 25 : ℝ) := by
    have : T2 ^ 3 - 2 * T2 = T2 * (T2 ^ 2 - 2) := by ring
    nlinarith
  have hu5_lo : (-38 / 100 : ℝ) < T2 ^ 4 - 3 * T2 ^ 2 + 1 := by
    have : T2 ^ 4 - 3 * T2 ^ 2 + 1 = (T2 ^ 2) ^ 2 - 3 * T2 ^ 2 + 1 := by ring
    nlinarith
  have hu5_hi : T2 ^ 4 - 3 * T2 ^ 2 + 1 < (-1 / 5 : ℝ) := by
    have : T2 ^ 4 - 3 * T2 ^ 2 + 1 = (T2 ^ 2) ^ 2 - 3 * T2 ^ 2 + 1 := by ring
    nlinarith
  refine ⟨⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hu4_gt⟩, ?_, ?_⟩
  · have hden_neg : T2 * (T2 ^ 3 - 2 * T2) < 0 := by nlinarith
    have hnum_gt_den : T2 * (T2 ^ 3 - 2 * T2) < T2 ^ 4 - 3 * T2 ^ 2 + 1 := by nlinarith
    exact ⟨div_pos_of_neg_of_neg (by linarith) hden_neg,
      (div_lt_one_of_neg hden_neg).mpr hnum_gt_den⟩
  · have hden_neg : (T2 ^ 4 - 3 * T2 ^ 2 + 1) * (T2 ^ 3 - 2 * T2) < 0 := by nlinarith
    have hnum_lt_den : T2 ^ 2 - 1 < (T2 ^ 4 - 3 * T2 ^ 2 + 1) * (T2 ^ 3 - 2 * T2) := by nlinarith
    have hdiv_gt : 1 < (T2 ^ 2 - 1) / ((T2 ^ 4 - 3 * T2 ^ 2 + 1) * (T2 ^ 3 - 2 * T2)) :=
      (one_lt_div_of_neg hden_neg).mpr hnum_lt_den
    linarith

theorem disproof_aux : ¬ (∀ (n k : ℕ), 2 ≤ n → 2 ≤ k → ∀ j : OMA.S_mo_29478.Idx n,
    let b := OMA.S_mo_29478.bracket n k
    let x := fun i : OMA.S_mo_29478.Idx n => OMA.S_mo_29478.a b n k i.val
    ∃ P Q : List (OMA.S_mo_29478.Factor n), OMA.S_mo_29478.outerProd x Q ≠ 0 ∧
      OMA.S_mo_29478.target b n k j.val =
        OMA.S_mo_29478.outerProd x P / OMA.S_mo_29478.outerProd x Q) := by
  intro h
  obtain ⟨P, Q, hQne, heq⟩ := h 4 3 (by omega) (by omega) ⟨1, by omega, by omega⟩
  have : Fact (Irreducible PQ) := ⟨PQ_irreducible⟩
  let K := AdjoinRoot PQ
  let r : K := AdjoinRoot.root PQ
  set T1 : ℝ := 2 * Real.cos (2 * Real.pi / 13)
  have hT1e : PQ.eval₂ (algebraMap ℚ ℝ) T1 = 0 := by simpa [aeval_def] using T1_root
  let ev1 : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) T1 hT1e
  have hev1_r : ev1 r = T1 := AdjoinRoot.lift_root hT1e
  obtain ⟨T2, hT2lo, hT2hi, hT2root⟩ := exists_T2
  have hT2e : PQ.eval₂ (algebraMap ℚ ℝ) T2 = 0 := by simpa [aeval_def] using hT2root
  let ev2 : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) T2 hT2e
  have hev2_r : ev2 r = T2 := AdjoinRoot.lift_root hT2e
  let u2K : K := r
  let u3K : K := r ^ 2 - 1
  let u4K : K := r ^ 3 - 2 * r
  let u5K : K := r ^ 4 - 3 * r ^ 2 + 1
  let xK : OMA.S_mo_29478.Idx 4 → K := fun i =>
    if i.val = 2 then u5K / (u2K * u4K) else 1 / u4K
  let targetK : K := 1 - u3K / (u5K * u4K)
  have ⟨hx1, hx2, hx3, htarg⟩ := a_target_formulas
  have hev1_x : ∀ i : OMA.S_mo_29478.Idx 4,
      ev1 (xK i) = OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val := by
    intro ⟨v, hv1, hv2⟩
    interval_cases v
    · simp only [xK, u4K, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_div₀, map_one, map_sub,
        map_pow, map_mul, map_ofNat, hev1_r]
      exact hx1.symm
    · simp only [xK, u2K, u4K, u5K, ↓reduceIte, map_div₀, map_add, map_sub, map_pow, map_mul,
        map_ofNat, map_one, hev1_r]
      exact hx2.symm
    · simp only [xK, u4K, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, map_div₀, map_one, map_sub,
        map_pow, map_mul, map_ofNat, hev1_r]
      exact hx3.symm
  have hev1_targ : ev1 targetK = OMA.S_mo_29478.target (OMA.S_mo_29478.bracket 4 3) 4 3 1 := by
    simp only [targetK, u3K, u4K, u5K, map_sub, map_one, map_div₀, map_add, map_pow, map_mul,
      map_ofNat, hev1_r]
    exact htarg.symm
  have hmulR : OMA.S_mo_29478.target (OMA.S_mo_29478.bracket 4 3) 4 3 1 *
      OMA.S_mo_29478.outerProd (fun i : OMA.S_mo_29478.Idx 4 =>
        OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) Q =
      OMA.S_mo_29478.outerProd (fun i : OMA.S_mo_29478.Idx 4 =>
        OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) P := by
    rw [heq, div_mul_cancel₀ _ hQne]
  have hmulK : targetK * outerProdR xK Q = outerProdR xK P := by
    apply RingHom.injective ev1
    rw [map_mul, hev1_targ, map_outerProdR, map_outerProdR]
    have hfun : (fun i => ev1 (xK i)) =
        (fun i : OMA.S_mo_29478.Idx 4 => OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) :=
      funext hev1_x
    rw [hfun]
    exact hmulR
  have hmul2 := congrArg ev2 hmulK
  rw [map_mul, map_outerProdR, map_outerProdR] at hmul2
  -- Now prove bounds at T2 ∈ [-3/4, -7/10]
  have ⟨hb1, hb2, hbt⟩ := T2_bounds T2 hT2lo hT2hi
  have hx2_bounds : ∀ i : OMA.S_mo_29478.Idx 4, 0 < ev2 (xK i) ∧ ev2 (xK i) < 1 := by
    intro ⟨v, hv1, hv2⟩
    interval_cases v
    · simp only [xK, u4K, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_div₀, map_one, map_sub,
        map_pow, map_mul, map_ofNat, hev2_r]
      exact hb1
    · simp only [xK, u2K, u4K, u5K, ↓reduceIte, map_div₀, map_add, map_sub, map_pow, map_mul,
        map_ofNat, map_one, hev2_r]
      exact hb2
    · simp only [xK, u4K, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, map_div₀, map_one, map_sub,
        map_pow, map_mul, map_ofNat, hev2_r]
      exact hb1
  have htarg2_neg : ev2 targetK < 0 := by
    simp only [targetK, u3K, u4K, u5K, map_sub, map_one, map_div₀, map_add, map_pow, map_mul,
      map_ofNat, hev2_r]
    exact hbt
  have hPpos : 0 < outerProdR (fun i => ev2 (xK i)) P := outerProd_pos _ hx2_bounds P
  have hQpos : 0 < outerProdR (fun i => ev2 (xK i)) Q := outerProd_pos _ hx2_bounds Q
  have hLHS_neg : ev2 targetK * outerProdR (fun i => ev2 (xK i)) Q < 0 :=
    mul_neg_of_neg_of_pos htarg2_neg hQpos
  linarith

end OMA.P_mo_29478

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) :=
  OMA.P_mo_29478.disproof_aux
