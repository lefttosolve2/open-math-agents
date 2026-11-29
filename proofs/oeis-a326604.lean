import OMAStatements.S_oeis_a326604
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Proof of OEIS A326604

We prove that if `A : PowerSeries ℚ` satisfies `(3 - X) * A = 1 + 2 * A.subst (X * A)`, then for
every `k = 3 * y + 1 ≠ 1` with all base-3 digits of `y` in `{0, 1}`, there exists `z : ℤ` with
`coeff k A = 9 * z + 6`.

The proof proceeds in four algebraic steps:
1. Strong induction shows `A` has integer coefficients, lifting to `A_int : PowerSeries ℤ`.
2. Reducing modulo 3 gives `A_int ≡ 1 + X (mod 3)`, so `A_int = 1 + X + 3 * B` for some
   `B : PowerSeries ℤ`, whose reduction `B_3 : PowerSeries (ZMod 3)` satisfies
   `B_3.subst (X + X ^ 2) = X ^ 2`.
3. In `PowerSeries (ZMod 3)`, the Cantor-3 series `C3` satisfies `C3 = (1 + X) * C3.subst (X ^ 3)`
   and `(1 - X) * C3.subst (X + X ^ 2) = 1`, yielding the closed form
   `B_3 = (1 + X) ^ 2 * C3.subst (X ^ 3) - 1 - 2 * X`.
4. Reading off `coeff (3 * y + 1) B_3 = 2` in `ZMod 3` gives `coeff k A_int = 9 * z + 6`.
-/

namespace OMA.A326604Proof

open PowerSeries

private lemma subst_one' {R : Type*} [CommRing R] {a : PowerSeries R} (ha : HasSubst a) :
    (1 : PowerSeries R).subst a = 1 := by
  rw [← coe_substAlgHom ha, map_one]

private lemma subst_ofNat' {R : Type*} [CommRing R] {a : PowerSeries R} (ha : HasSubst a)
    (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : PowerSeries R).subst a = OfNat.ofNat n := by
  rw [← coe_substAlgHom ha, map_ofNat]

private lemma map_subst' {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    {a : PowerSeries R} (ha : HasSubst a) (f : PowerSeries R) :
    PowerSeries.map h (f.subst a) = (PowerSeries.map h f).subst (PowerSeries.map h a) :=
  PowerSeries.map_subst (R := R) (S := S) (h := h) ha f

private lemma constantCoeff_subst_of_zero {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg : g.constantCoeff = 0) (f : PowerSeries R) :
    constantCoeff (f.subst g) = f.constantCoeff := by
  have h1 := constantCoeff_subst (HasSubst.of_constantCoeff_zero' hg) f
  change constantCoeff (f.subst g) = _ at h1
  rw [h1, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have hgd : constantCoeff (g ^ d) = 0 := by
      rw [map_pow, hg, zero_pow hd]
    change coeff d f • constantCoeff (g ^ d) = 0
    rw [hgd, smul_zero]

private lemma subst_left_injective {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : g.constantCoeff = 0) (hg1 : IsUnit (coeff 1 g)) {f₁ f₂ : PowerSeries R}
    (h : f₁.subst g = f₂.subst g) : f₁ = f₂ := by
  have h1 := congr_arg (PowerSeries.subst (g.substInvOfIsUnit hg1)) h
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' hg0) (.substInvOfIsUnit g hg1),
      subst_comp_subst_apply (.of_constantCoeff_zero' hg0) (.substInvOfIsUnit g hg1),
      subst_substInvOfIsUnit_right g hg0 hg1, X_subst, X_subst] at h1
  exact h1

private lemma exists_int_sum {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, ∃ z : ℤ, g i = z) : ∃ z : ℤ, ∑ i ∈ s, g i = z := by
  choose f hf using hg
  refine ⟨∑ i ∈ s.attach, f i.1 i.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (s := s)]
  exact Finset.sum_congr rfl fun i _ => hf i.1 i.2

private lemma coeff_pow_int (A : PowerSeries ℚ) (m : ℕ)
    (hA : ∀ j ≤ m, ∃ z : ℤ, coeff j A = z) :
    ∀ (d j : ℕ), j ≤ m → ∃ z : ℤ, coeff j (A ^ d) = z := by
  intro d
  induction d with
  | zero =>
    intro j _
    by_cases hj : j = 0
    · subst hj; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [coeff_one, hj]⟩
  | succ d ih =>
    intro j hj
    rw [pow_succ, coeff_mul]
    refine exists_int_sum _ _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨z1, hz1⟩ := ih p.1 (by omega)
    obtain ⟨z2, hz2⟩ := hA p.2 (by omega)
    exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩

private lemma coeff_subst_X_mul (A : PowerSeries ℚ) (hA0 : A.constantCoeff = 1) (n : ℕ) :
    coeff n (A.subst (X * A)) =
      coeff n A + ∑ d ∈ Finset.range n, coeff d A * coeff n ((X * A) ^ d) := by
  have hXA0 : (X * A).constantCoeff = 0 := by simp
  rw [coeff_subst' (.of_constantCoeff_zero' hXA0) A n]
  have hsupp : Function.support (fun d : ℕ => coeff d A • coeff n ((X * A) ^ d)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro d hd
    simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hd ⊢
    by_contra hle
    push Not at hle
    apply hd
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_range_succ, add_comm]
  congr 1
  rw [smul_eq_mul, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_pow, hA0, one_pow, mul_one]

private lemma exists_int_series (A : PowerSeries ℚ)
    (hA : (3 - X) * A = 1 + 2 * A.subst (X * A)) :
    ∃ A_int : PowerSeries ℤ,
      A_int.map (Int.castRingHom ℚ) = A ∧
      A_int.constantCoeff = 1 ∧
      (3 - X) * A_int = 1 + 2 * A_int.subst (X * A_int) := by
  have hXA0 : (X * A).constantCoeff = 0 := by simp
  have hA0 : A.constantCoeff = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hA
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, constantCoeff_X, sub_zero,
      constantCoeff_subst_of_zero hXA0 A] at h0
    linarith
  have hint : ∀ n : ℕ, ∃ z : ℤ, coeff n A = z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · exact ⟨1, by rw [coeff_zero_eq_constantCoeff, hA0]; norm_num⟩
      · have hn := congr_arg (PowerSeries.coeff (n + 1)) hA
        have h3X : coeff (n + 1) ((3 - X) * A) = 3 * coeff (n + 1) A - coeff n A := by
          rw [sub_mul, map_sub, coeff_succ_X_mul]
          have : coeff (n + 1) ((3 : PowerSeries ℚ) * A) = 3 * coeff (n + 1) A := by
            rw [show (3 : PowerSeries ℚ) = C 3 from rfl, coeff_C_mul]
          rw [this]
        have hrhs : coeff (n + 1) (1 + 2 * A.subst (X * A)) =
            2 * (coeff (n + 1) A +
              ∑ d ∈ Finset.range (n + 1), coeff d A * coeff (n + 1) ((X * A) ^ d)) := by
          rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
          rw [show (2 : PowerSeries ℚ) = C 2 from rfl, coeff_C_mul, coeff_subst_X_mul A hA0]
        rw [h3X, hrhs] at hn
        have hstep : coeff (n + 1) A = coeff n A +
            2 * ∑ d ∈ Finset.range (n + 1), coeff d A * coeff (n + 1) ((X * A) ^ d) := by
          linarith
        have hterm : ∀ d ∈ Finset.range (n + 1),
            ∃ z : ℤ, coeff d A * coeff (n + 1) ((X * A) ^ d) = z := by
          intro d hd
          rw [Finset.mem_range] at hd
          rcases d with _ | d
          · refine ⟨0, ?_⟩
            simp [coeff_one]
          · obtain ⟨z1, hz1⟩ := ih (d + 1) hd
            rw [mul_pow, coeff_X_pow_mul', if_pos (by omega), Nat.succ_sub_succ]
            have hpow := coeff_pow_int A n (fun j hj => ih j (by omega)) (d + 1) (n - d) (by omega)
            obtain ⟨z2, hz2⟩ := hpow
            exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
        choose f hf using hterm
        obtain ⟨zn, hzn⟩ := ih n (Nat.lt_succ_self n)
        refine ⟨zn + 2 * ∑ d ∈ (Finset.range (n + 1)).attach, f d.1 d.2, ?_⟩
        rw [hstep, hzn]
        push_cast
        rw [← Finset.sum_attach (s := Finset.range (n + 1))]
        congr 2
        refine Finset.sum_congr rfl ?_
        intro d _
        exact hf d.1 d.2
  choose a ha using hint
  let A_int : PowerSeries ℤ := PowerSeries.mk a
  have hmap : A_int.map (Int.castRingHom ℚ) = A := by
    ext n
    simp [A_int, ha n]
  have hAint0 : A_int.constantCoeff = 1 := by
    have h0 := congr_arg (PowerSeries.coeff 0) hmap
    rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff,
        hA0, eq_intCast] at h0
    exact_mod_cast h0
  have hXAint0 : (X * A_int).constantCoeff = 0 := by simp
  have hAint_eq : (3 - X) * A_int = 1 + 2 * A_int.subst (X * A_int) := by
    have hmap_subst : PowerSeries.map (Int.castRingHom ℚ) (A_int.subst (X * A_int)) =
        A.subst (X * A) := by
      rw [map_subst' (Int.castRingHom ℚ) (.of_constantCoeff_zero' hXAint0) A_int,
          map_mul, PowerSeries.map_X, hmap]
    have hcast : PowerSeries.map (Int.castRingHom ℚ) ((3 - X) * A_int) =
        PowerSeries.map (Int.castRingHom ℚ) (1 + 2 * A_int.subst (X * A_int)) := by
      rw [map_mul, map_sub, map_ofNat, PowerSeries.map_X, hmap,
          map_add, map_one, map_mul, map_ofNat, hmap_subst]
      exact hA
    ext n
    have hn := congr_arg (PowerSeries.coeff n) hcast
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast] at hn
    exact_mod_cast hn
  exact ⟨A_int, hmap, hAint0, hAint_eq⟩

private lemma three_eq_zero_zmod3 : (3 : PowerSeries (ZMod 3)) = 0 := by
  change C (3 : ZMod 3) = 0
  rw [show (3 : ZMod 3) = 0 by decide, map_zero]

private lemma exists_B_series (A_int : PowerSeries ℤ) (hA0 : A_int.constantCoeff = 1)
    (hA : (3 - X) * A_int = 1 + 2 * A_int.subst (X * A_int)) :
    ∃ B : PowerSeries ℤ,
      A_int = 1 + X + 3 * B ∧
      (B.map (Int.castRingHom (ZMod 3))).subst (X + X ^ 2 : PowerSeries (ZMod 3)) = X ^ 2 := by
  let A_3 : PowerSeries (ZMod 3) := A_int.map (Int.castRingHom (ZMod 3))
  have hXAint0 : (X * A_int).constantCoeff = 0 := by simp
  have hXA30 : (X * A_3).constantCoeff = 0 := by simp
  have hA30 : A_3.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (A_int.map (Int.castRingHom (ZMod 3))) = 1
    rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff, hA0, map_one]
  have hA3_eq : A_3.subst (X * A_3) = (1 + X : PowerSeries (ZMod 3)).subst (X * A_3) := by
    have hmap_subst : PowerSeries.map (Int.castRingHom (ZMod 3)) (A_int.subst (X * A_int)) =
        A_3.subst (X * A_3) := by
      rw [map_subst' (Int.castRingHom (ZMod 3)) (.of_constantCoeff_zero' hXAint0) A_int,
          map_mul, PowerSeries.map_X]
    have hred := congr_arg (PowerSeries.map (Int.castRingHom (ZMod 3))) hA
    rw [map_mul, map_sub, map_ofNat, PowerSeries.map_X,
        map_add, map_one, map_mul, map_ofNat, hmap_subst] at hred
    change (3 - X) * A_3 = 1 + 2 * A_3.subst (X * A_3) at hred
    rw [subst_add (.of_constantCoeff_zero' hXA30),
        subst_one' (.of_constantCoeff_zero' hXA30),
        subst_X (.of_constantCoeff_zero' hXA30)]
    have h3 : (3 : PowerSeries (ZMod 3)) = 0 := three_eq_zero_zmod3
    linear_combination hred + (A_3.subst (X * A_3) - A_3) * h3
  have hXA31 : IsUnit (coeff 1 (X * A_3)) := by
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hA30]
    exact isUnit_one
  have hA3 : A_3 = 1 + X := subst_left_injective hXA30 hXA31 hA3_eq
  have hdvd : ∀ n : ℕ, (3 : ℤ) ∣ coeff n A_int - coeff n (1 + X : PowerSeries ℤ) := by
    intro n
    have hn := congr_arg (PowerSeries.coeff n) hA3
    have h1X : coeff n (1 + X : PowerSeries (ZMod 3)) =
        ((coeff n (1 + X : PowerSeries ℤ) : ℤ) : ZMod 3) := by
      rcases n with _ | _ | n
      · simp
      · simp
      · simp [coeff_one, coeff_X]
    change coeff n (A_int.map (Int.castRingHom (ZMod 3))) = _ at hn
    rw [PowerSeries.coeff_map, eq_intCast, h1X] at hn
    have hsub : ((coeff n A_int - coeff n (1 + X : PowerSeries ℤ) : ℤ) : ZMod 3) = 0 := by
      push_cast; rw [hn, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hsub
  let B : PowerSeries ℤ := PowerSeries.mk fun n =>
    (coeff n A_int - coeff n (1 + X : PowerSeries ℤ)) / 3
  have hA_decomp : A_int = 1 + X + 3 * B := by
    ext n
    have hmul : coeff n ((3 : PowerSeries ℤ) * B) = 3 * coeff n B := by
      rw [show (3 : PowerSeries ℤ) = C 3 from rfl, coeff_C_mul]
    rw [map_add, hmul, coeff_mk]
    have h3 := Int.mul_ediv_cancel' (hdvd n)
    omega
  have hsubst_decomp : A_int.subst (X * A_int) =
      1 + X * A_int + 3 * B.subst (X * A_int) := by
    calc A_int.subst (X * A_int)
        = (1 + X + 3 * B).subst (X * A_int) := by rw [← hA_decomp]
      _ = 1 + X * A_int + 3 * B.subst (X * A_int) := by
          rw [subst_add (.of_constantCoeff_zero' hXAint0),
              subst_add (.of_constantCoeff_zero' hXAint0),
              subst_one' (.of_constantCoeff_zero' hXAint0),
              subst_X (.of_constantCoeff_zero' hXAint0),
              subst_mul (.of_constantCoeff_zero' hXAint0),
              subst_ofNat' (.of_constantCoeff_zero' hXAint0) 3]
  have h3_factor : 3 * (-X ^ 2 + 3 * B - 3 * X * B - 2 * B.subst (X * A_int)) = 0 := by
    linear_combination hA + 2 * hsubst_decomp - (3 - 3 * X) * hA_decomp
  have hB_eq : -X ^ 2 + 3 * B - 3 * X * B - 2 * B.subst (X * A_int) = 0 := by
    ext n
    have hn := congr_arg (PowerSeries.coeff n) h3_factor
    change coeff n (C (3 : ℤ) * (-X ^ 2 + 3 * B - 3 * X * B - 2 * B.subst (X * A_int))) =
      coeff n 0 at hn
    rw [coeff_C_mul, map_zero] at hn
    rw [map_zero]
    linarith
  have hB3_eq : (B.map (Int.castRingHom (ZMod 3))).subst (X + X ^ 2 : PowerSeries (ZMod 3)) =
      X ^ 2 := by
    have hXA_red : PowerSeries.map (Int.castRingHom (ZMod 3)) (X * A_int) = X + X ^ 2 := by
      rw [map_mul, PowerSeries.map_X]
      change X * A_3 = X + X ^ 2
      rw [hA3]; ring
    have hmap_subst : PowerSeries.map (Int.castRingHom (ZMod 3)) (B.subst (X * A_int)) =
        (B.map (Int.castRingHom (ZMod 3))).subst (X + X ^ 2 : PowerSeries (ZMod 3)) := by
      rw [map_subst' (Int.castRingHom (ZMod 3)) (.of_constantCoeff_zero' hXAint0) B, hXA_red]
    have hred := congr_arg (PowerSeries.map (Int.castRingHom (ZMod 3))) hB_eq
    rw [map_sub, map_sub, map_add, map_neg, map_pow, PowerSeries.map_X,
        map_mul, map_ofNat, map_mul, map_mul, map_ofNat, PowerSeries.map_X,
        map_mul, map_ofNat, hmap_subst, map_zero] at hred
    have h3 : (3 : PowerSeries (ZMod 3)) = 0 := three_eq_zero_zmod3
    linear_combination hred + (-(B.map (Int.castRingHom (ZMod 3))) +
      X * B.map (Int.castRingHom (ZMod 3)) +
      (B.map (Int.castRingHom (ZMod 3))).subst (X + X ^ 2 : PowerSeries (ZMod 3))) * h3
  exact ⟨B, hA_decomp, hB3_eq⟩

private noncomputable def C3 : PowerSeries (ZMod 3) :=
  PowerSeries.mk fun y => if ∀ d ∈ Nat.digits 3 y, d ≤ 1 then 1 else 0

private lemma C3_eq : C3 = (1 + X) * C3.subst (X ^ 3) := by
  ext n
  rw [add_mul, one_mul, map_add,
      coeff_subst_X_pow (R := ZMod 3) (S := ZMod 3) (k := 3) (by norm_num)]
  rcases n with _ | n
  · simp [C3]
  · rw [coeff_succ_X_mul,
        coeff_subst_X_pow (R := ZMod 3) (S := ZMod 3) (k := 3) (by norm_num)]
    have hdig : Nat.digits 3 (n + 1) = (n + 1) % 3 :: Nat.digits 3 ((n + 1) / 3) :=
      Nat.digits_def' (by norm_num) (Nat.succ_pos n)
    have hmod : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hd1 : 3 ∣ n + 1 := Nat.dvd_of_mod_eq_zero h0
      have hd2 : ¬ 3 ∣ n := by omega
      simp only [C3, coeff_mk, hdig, List.mem_cons, forall_eq_or_imp, h0, zero_le, true_and,
        if_pos hd1, if_neg hd2, Algebra.algebraMap_self, RingHom.id_apply, add_zero]
    · have hd1 : ¬ 3 ∣ n + 1 := by omega
      have hd2 : 3 ∣ n := by omega
      have hdiv : n / 3 = (n + 1) / 3 := by omega
      simp only [C3, coeff_mk, hdig, List.mem_cons, forall_eq_or_imp, h1, le_refl, true_and,
        if_neg hd1, if_pos hd2, hdiv, Algebra.algebraMap_self, RingHom.id_apply, zero_add]
    · have hd1 : ¬ 3 ∣ n + 1 := by omega
      have hd2 : ¬ 3 ∣ n := by omega
      simp only [C3, coeff_mk, hdig, List.mem_cons, forall_eq_or_imp, h2,
        show ¬ (2 ≤ 1) by omega, false_and, if_false, if_neg hd1, if_neg hd2, add_zero]

private lemma hasSubst_X_add_X_sq : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private lemma hasSubst_X_cube : HasSubst (X ^ 3 : PowerSeries (ZMod 3)) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private lemma frob_X_add_X_sq :
    ((X + X ^ 2 : PowerSeries (ZMod 3)) ^ 3) = (X + X ^ 2 : PowerSeries (ZMod 3)).subst (X ^ 3) := by
  rw [subst_add hasSubst_X_cube, subst_X hasSubst_X_cube, subst_pow hasSubst_X_cube,
      subst_X hasSubst_X_cube]
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := three_eq_zero_zmod3
  linear_combination (X ^ 4 + X ^ 5) * h3

private lemma one_sub_X_mul_C3_subst :
    (1 - X : PowerSeries (ZMod 3)) * C3.subst (X + X ^ 2) = 1 := by
  let P : PowerSeries (ZMod 3) := (1 - X) * C3.subst (X + X ^ 2)
  have hP_subst : P = P.subst (X ^ 3) := by
    have hC : C3.subst (X + X ^ 2 : PowerSeries (ZMod 3)) =
        (1 + X + X ^ 2) *
          PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3))
            (C3.subst (X + X ^ 2 : PowerSeries (ZMod 3))) := by
      conv_lhs => rw [C3_eq]
      rw [subst_mul hasSubst_X_add_X_sq, subst_add hasSubst_X_add_X_sq,
          subst_one' hasSubst_X_add_X_sq, subst_X hasSubst_X_add_X_sq,
          subst_comp_subst_apply hasSubst_X_cube hasSubst_X_add_X_sq,
          subst_pow hasSubst_X_add_X_sq, subst_X hasSubst_X_add_X_sq,
          frob_X_add_X_sq,
          ← subst_comp_subst_apply hasSubst_X_add_X_sq hasSubst_X_cube]
      ring
    have h1X : (1 - X : PowerSeries (ZMod 3)).subst (X ^ 3 : PowerSeries (ZMod 3)) =
        1 - X ^ 3 := by
      rw [subst_sub hasSubst_X_cube, subst_one' hasSubst_X_cube, subst_X hasSubst_X_cube]
    simp only [P]
    rw [subst_mul hasSubst_X_cube, h1X]
    conv_lhs => rw [hC]
    ring
  have hP0 : P.constantCoeff = 1 := by
    have h0 : (X + X ^ 2 : PowerSeries (ZMod 3)).constantCoeff = 0 := by simp
    simp only [P, map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul,
      constantCoeff_subst_of_zero h0 C3]
    simp [C3]
  have hP_eq : P = 1 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · rw [coeff_zero_eq_constantCoeff, hP0, map_one]
      · rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
        rw [hP_subst, coeff_subst_X_pow (R := ZMod 3) (S := ZMod 3) (k := 3) (by norm_num)]
        split_ifs with hd
        · have hlt : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
          have hne : (n + 1) / 3 ≠ 0 := by omega
          simp only [Algebra.algebraMap_self, RingHom.id_apply]
          rw [ih _ hlt, coeff_one, if_neg hne]
        · rfl
  exact hP_eq

private lemma closed_form_B3 {B_3 : PowerSeries (ZMod 3)}
    (hB3 : B_3.subst (X + X ^ 2 : PowerSeries (ZMod 3)) = X ^ 2) :
    B_3 = (1 + X) ^ 2 * C3.subst (X ^ 3) - 1 - 2 * X := by
  let F : PowerSeries (ZMod 3) := (1 + X) ^ 2 * C3.subst (X ^ 3) - 1 - 2 * X
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := three_eq_zero_zmod3
  have hC3_inv : (1 - X ^ 3 : PowerSeries (ZMod 3)) *
      PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3))
        (C3.subst (X ^ 3 : PowerSeries (ZMod 3))) = 1 := by
    have h1 := congr_arg
      (fun f : PowerSeries (ZMod 3) => PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) f)
      one_sub_X_mul_C3_subst
    rw [subst_mul hasSubst_X_cube, subst_sub hasSubst_X_cube,
        subst_one' hasSubst_X_cube, subst_X hasSubst_X_cube,
        subst_comp_subst_apply hasSubst_X_add_X_sq hasSubst_X_cube,
        ← frob_X_add_X_sq] at h1
    have h2 : PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3))
        (C3.subst (X ^ 3 : PowerSeries (ZMod 3))) = C3.subst ((X + X ^ 2) ^ 3) := by
      rw [subst_comp_subst_apply hasSubst_X_cube hasSubst_X_add_X_sq,
          subst_pow hasSubst_X_add_X_sq, subst_X hasSubst_X_add_X_sq]
    rw [h2]
    exact h1
  have hmain_term :
      (((1 + X : PowerSeries (ZMod 3)) ^ 2 * C3.subst (X ^ 3)).subst
        (X + X ^ 2 : PowerSeries (ZMod 3))) = 1 - X := by
    have hmul : (1 - X ^ 3) * (((1 + X : PowerSeries (ZMod 3)) ^ 2 *
        C3.subst (X ^ 3)).subst (X + X ^ 2 : PowerSeries (ZMod 3))) = (1 - X ^ 3) * (1 - X) := by
      rw [subst_mul hasSubst_X_add_X_sq, subst_pow hasSubst_X_add_X_sq,
          subst_add hasSubst_X_add_X_sq, subst_one' hasSubst_X_add_X_sq,
          subst_X hasSubst_X_add_X_sq]
      linear_combination (1 + X + X ^ 2 : PowerSeries (ZMod 3)) ^ 2 * hC3_inv +
        (X + X ^ 2 + X ^ 3) * h3
    have hunit : IsUnit (1 - X ^ 3 : PowerSeries (ZMod 3)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    exact hunit.mul_left_cancel hmul
  have hF_subst : F.subst (X + X ^ 2 : PowerSeries (ZMod 3)) = X ^ 2 := by
    simp only [F]
    rw [subst_sub hasSubst_X_add_X_sq, subst_sub hasSubst_X_add_X_sq,
        hmain_term, subst_one' hasSubst_X_add_X_sq,
        subst_mul hasSubst_X_add_X_sq, subst_ofNat' hasSubst_X_add_X_sq 2,
        subst_X hasSubst_X_add_X_sq]
    linear_combination (-X - X ^ 2) * h3
  have hg0 : (X + X ^ 2 : PowerSeries (ZMod 3)).constantCoeff = 0 := by simp
  have hg1 : IsUnit (coeff 1 (X + X ^ 2 : PowerSeries (ZMod 3))) := by
    rw [map_add, coeff_X, if_pos rfl, coeff_X_pow, if_neg (by norm_num), add_zero]
    exact isUnit_one
  exact subst_left_injective hg0 hg1 (hB3.trans hF_subst.symm)

theorem main_proof : ∀ A : PowerSeries ℚ, (3 - X) * A = 1 + 2 * PowerSeries.subst (X * A) A →
    ∀ k : ℕ, OMA.S_oeis_a326604.InA191107 k → k ≠ 1 →
      ∃ z : ℤ, PowerSeries.coeff k A = 9 * z + 6 := by
  intro A hA k hk hk1
  obtain ⟨y, rfl, hy⟩ := hk
  have hy_pos : 1 ≤ y := by omega
  obtain ⟨A_int, hA_map, hA_int0, hA_int⟩ := exists_int_series A hA
  obtain ⟨B, hA_decomp, hB3_eq⟩ := exists_B_series A_int hA_int0 hA_int
  have hB3_closed := closed_form_B3 hB3_eq
  have hcoeff_B3 : coeff (3 * y + 1) (B.map (Int.castRingHom (ZMod 3))) = 2 := by
    rw [hB3_closed]
    have hpoly : (1 + X : PowerSeries (ZMod 3)) ^ 2 * C3.subst (X ^ 3) =
        C3.subst (X ^ 3) + 2 * (X * C3.subst (X ^ 3)) + X ^ 2 * C3.subst (X ^ 3) := by ring
    rw [map_sub, map_sub, hpoly, map_add, map_add]
    have h1 : coeff (3 * y + 1) (1 : PowerSeries (ZMod 3)) = 0 := by
      rw [coeff_one, if_neg (by omega)]
    have h2 : coeff (3 * y + 1) (2 * X : PowerSeries (ZMod 3)) = 0 := by
      rw [show (2 : PowerSeries (ZMod 3)) = C 2 from rfl, coeff_C_mul, coeff_X, if_neg (by omega),
          mul_zero]
    have ht0 : coeff (3 * y + 1) (C3.subst (X ^ 3 : PowerSeries (ZMod 3))) = 0 := by
      rw [coeff_subst_X_pow (R := ZMod 3) (S := ZMod 3) (k := 3) (by norm_num), if_neg (by omega)]
    have ht1 : coeff (3 * y + 1) (2 * (X * C3.subst (X ^ 3 : PowerSeries (ZMod 3)))) = 2 := by
      rw [show (2 : PowerSeries (ZMod 3)) = C 2 from rfl, coeff_C_mul, coeff_succ_X_mul,
          coeff_subst_X_pow (R := ZMod 3) (S := ZMod 3) (k := 3) (by norm_num),
          if_pos (dvd_mul_right 3 y), Nat.mul_div_cancel_left y (by norm_num),
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [show coeff y C3 = 1 by rw [C3, coeff_mk, if_pos hy]]
      ring
    have ht2 : coeff (3 * y + 1) (X ^ 2 * C3.subst (X ^ 3 : PowerSeries (ZMod 3))) = 0 := by
      rw [coeff_X_pow_mul', if_pos (by omega),
          coeff_subst_X_pow (R := ZMod 3) (S := ZMod 3) (k := 3) (by norm_num), if_neg (by omega)]
    rw [ht0, ht1, ht2, h1, h2]
    ring
  have hB_mod : ((coeff (3 * y + 1) B - 2 : ℤ) : ZMod 3) = 0 := by
    push_cast
    have hcm : ((coeff (3 * y + 1) B : ℤ) : ZMod 3) = 2 := by
      simpa [PowerSeries.coeff_map] using hcoeff_B3
    rw [hcm, sub_self]
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hB_mod
  have hBk : coeff (3 * y + 1) B = 3 * z + 2 := by omega
  have hAint_k : coeff (3 * y + 1) A_int = 9 * z + 6 := by
    rw [hA_decomp, map_add, map_add, coeff_one, if_neg (by omega), coeff_X, if_neg (by omega),
        zero_add, zero_add, show (3 : PowerSeries ℤ) = C 3 from rfl, coeff_C_mul, hBk]
    ring
  refine ⟨z, ?_⟩
  rw [← hA_map, PowerSeries.coeff_map, eq_intCast, hAint_k]
  push_cast
  ring

end OMA.A326604Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a326604.main :=
  OMA.A326604Proof.main_proof
