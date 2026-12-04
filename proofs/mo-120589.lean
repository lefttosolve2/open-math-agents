import OMAStatements.S_mo_120589
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Defs

namespace OMA.P_mo_120589

open Polynomial

/-- Clear denominators of two polynomials in `ℚ[X]` to get integer polynomials `A, B ∈ ℤ[X]`
and a positive integer `D` with `A * f + B * g = C D` whenever `a * f_ℚ + b * g_ℚ = 1`. -/
private lemma exists_int_bezout {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ (A B : ℤ[X]) (D : ℕ), 0 < D ∧ A * f + B * g = C (D : ℤ) := by
  rcases hcop with ⟨a, b, hab⟩
  -- Common denominator D = (∏ i ∈ a.support, (a.coeff i).den) * (∏ i ∈ b.support, (b.coeff i).den)
  let D : ℕ := (∏ i ∈ a.support, (a.coeff i).den) * (∏ i ∈ b.support, (b.coeff i).den)
  have hDpos : 0 < D := by
    dsimp only [D]
    apply Nat.mul_pos <;> exact Finset.prod_pos fun _ _ => Rat.den_pos _
  have hDa : ∀ i : ℕ, ((D : ℚ) * a.coeff i).den = 1 := by
    intro i
    by_cases hi : i ∈ a.support
    · have hdvd : (a.coeff i).den ∣ D :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun k => (a.coeff k).den) hi) _
      rcases hdvd with ⟨q, hq⟩
      have hmul : (D : ℚ) * a.coeff i = (((q : ℤ) * (a.coeff i).num : ℤ) : ℚ) := by
        have hden : ((a.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero _)
        calc (D : ℚ) * a.coeff i
            = (((a.coeff i).den : ℚ) * (q : ℚ)) * ((a.coeff i).num / ((a.coeff i).den : ℚ)) := by
                rw [hq, Rat.num_div_den]; push_cast; rfl
          _ = (q : ℚ) * ((a.coeff i).num : ℚ) := by field_simp [hden]
          _ = (((q : ℤ) * (a.coeff i).num : ℤ) : ℚ) := by push_cast; rfl
      rw [hmul]
      exact Rat.den_intCast _
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      rfl
  have hDb : ∀ i : ℕ, ((D : ℚ) * b.coeff i).den = 1 := by
    intro i
    by_cases hi : i ∈ b.support
    · have hdvd : (b.coeff i).den ∣ D :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => (b.coeff k).den) hi) _
      rcases hdvd with ⟨q, hq⟩
      have hmul : (D : ℚ) * b.coeff i = (((q : ℤ) * (b.coeff i).num : ℤ) : ℚ) := by
        have hden : ((b.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero _)
        calc (D : ℚ) * b.coeff i
            = (((b.coeff i).den : ℚ) * (q : ℚ)) * ((b.coeff i).num / ((b.coeff i).den : ℚ)) := by
                rw [hq, Rat.num_div_den]; push_cast; rfl
          _ = (q : ℚ) * ((b.coeff i).num : ℚ) := by field_simp [hden]
          _ = (((q : ℤ) * (b.coeff i).num : ℤ) : ℚ) := by push_cast; rfl
      rw [hmul]
      exact Rat.den_intCast _
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      rfl
  let A : ℤ[X] := ∑ i ∈ a.support, monomial i ((D : ℚ) * a.coeff i).num
  let B : ℤ[X] := ∑ i ∈ b.support, monomial i ((D : ℚ) * b.coeff i).num
  have hAmap : A.map (Int.castRingHom ℚ) = C (D : ℚ) * a := by
    ext k
    simp only [A, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ a.support
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Int.coe_castRingHom]
        have := Rat.num_div_den ((D : ℚ) * a.coeff k)
        rw [hDa k, Nat.cast_one, div_one] at this
        exact this
      · intro j _ hjk; simp [hjk]
      · intro hk'; exact absurd hk hk'
    · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [hjk]
  have hBmap : B.map (Int.castRingHom ℚ) = C (D : ℚ) * b := by
    ext k
    simp only [B, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ b.support
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Int.coe_castRingHom]
        have := Rat.num_div_den ((D : ℚ) * b.coeff k)
        rw [hDb k, Nat.cast_one, div_one] at this
        exact this
      · intro j _ hjk; simp [hjk]
      · intro hk'; exact absurd hk hk'
    · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [hjk]
  refine ⟨A, B, D, hDpos, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hAmap, hBmap, Polynomial.map_C]
  calc C (D : ℚ) * a * f.map (Int.castRingHom ℚ) + C (D : ℚ) * b * g.map (Int.castRingHom ℚ)
      = C (D : ℚ) * (a * f.map (Int.castRingHom ℚ) + b * g.map (Int.castRingHom ℚ)) := by ring
    _ = C (D : ℚ) * 1 := by rw [hab]
    _ = C ((Int.castRingHom ℚ) (D : ℤ)) := by simp

theorem solution :
    ∀ f g : ℤ[X], Irreducible f → Irreducible g → ¬ Associated f g →
      {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  intro f g hf hg hna
  -- Case 1: f is constant (natDegree = 0)
  by_cases hf0 : f.natDegree = 0
  · have hf_eq : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    have hc_ne : f.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hf_eq; exact hf.ne_zero hf_eq
    have hsub : {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n} ⊆
        (Finset.Iic (f.coeff 0).natAbs : Set ℕ) := by
      rintro p ⟨_, n, hpf, _⟩
      rw [hf_eq, Polynomial.eval_C] at hpf
      have hdvd : p ∣ (f.coeff 0).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hpf
        simpa using this
      exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) hdvd))
    exact (Finset.finite_toSet _).subset hsub
  -- Case 2: g is constant (natDegree = 0)
  by_cases hg0 : g.natDegree = 0
  · have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hc_ne : g.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg_eq; exact hg.ne_zero hg_eq
    have hsub : {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n} ⊆
        (Finset.Iic (g.coeff 0).natAbs : Set ℕ) := by
      rintro p ⟨_, n, _, hpg⟩
      rw [hg_eq, Polynomial.eval_C] at hpg
      have hdvd : p ∣ (g.coeff 0).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hpg
        simpa using this
      exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) hdvd))
    exact (Finset.finite_toSet _).subset hsub
  -- Case 3: Both f and g have positive degree, hence are primitive and irreducible over ℚ!
  have prim_of_irred : ∀ h : ℤ[X], Irreducible h → h.natDegree ≠ 0 → h.IsPrimitive := by
    intro h hirr hdeg
    rw [Polynomial.isPrimitive_iff_content_eq_one]
    have hfac := (Polynomial.eq_C_content_mul_primPart h).symm
    rcases hirr.isUnit_or_isUnit hfac.symm with hCu | hpu
    · have hu : IsUnit h.content := Polynomial.isUnit_C.mp hCu
      rcases Int.isUnit_iff.mp hu with h1 | hm1
      · exact h1
      · exfalso
        have hnorm : normalize h.content = h.content := Polynomial.normalize_content
        rw [hm1] at hnorm
        have h1 : normalize (-1 : ℤ) = 1 := by decide
        rw [h1] at hnorm
        omega
    · exfalso
      have hdeg0 : h.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hpu
      rw [Polynomial.natDegree_primPart] at hdeg0
      exact hdeg hdeg0
  have hf_prim : f.IsPrimitive := prim_of_irred f hf hf0
  have hg_prim : g.IsPrimitive := prim_of_irred g hg hg0
  have hfQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf
  have hgQ : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_prim).mp hg
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
    apply EuclideanDomain.isCoprime_of_dvd
    · intro h0; exact hfQ.ne_zero h0.1
    · intro q hq _ hqf hqg
      have hqf' : Associated (f.map (Int.castRingHom ℚ)) q :=
        (hfQ.dvd_iff.mp hqf).resolve_left hq
      have hqg' : Associated (g.map (Int.castRingHom ℚ)) q :=
        (hgQ.dvd_iff.mp hqg).resolve_left hq
      have hfgQ : Associated (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) :=
        hqf'.trans hqg'.symm
      -- Since f, g are primitive in ℤ[X], associated over ℚ implies associated over ℤ!
      rcases hfgQ with ⟨u, hu⟩
      have hu_deg : (u : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      let c : ℚ := (u : ℚ[X]).coeff 0
      have hc : (u : ℚ[X]) = C c := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have hc_ne : c ≠ 0 := by
        intro h0; rw [h0, map_zero] at hc; exact u.ne_zero hc
      -- Write c = c.num / c.den: then c.den * g = c.num * f in ℤ[X]!
      have hmulZ : C (c.den : ℤ) * g = C c.num * f := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← hu, hc]
        have hrat : (c.den : ℚ) * c = c.num := by
          rw [mul_comm, Rat.mul_den_eq_num]
        calc C ((Int.castRingHom ℚ) (c.den : ℤ)) * (f.map (Int.castRingHom ℚ) * C c)
            = C ((c.den : ℚ) * c) * f.map (Int.castRingHom ℚ) := by
              rw [map_mul]; simp only [eq_intCast, Int.cast_natCast]; ring
          _ = C ((Int.castRingHom ℚ) c.num) * f.map (Int.castRingHom ℚ) := by simp [hrat]
      -- Take content on both sides: since f, g are primitive, content = 1, so |c.den| = |c.num|, hence c = ±1!
      have hcont := congrArg Polynomial.content hmulZ
      rw [Polynomial.content_C_mul, Polynomial.content_C_mul,
        hf_prim.content_eq_one, hg_prim.content_eq_one, mul_one, mul_one] at hcont
      have hnum_eq : c.num.natAbs = c.den := by
        have hnorm_abs : ∀ z : ℤ, (normalize z).natAbs = z.natAbs := by
          intro z
          rw [normalize_apply]
          rcases Int.units_eq_one_or (normUnit z) with h | h <;> simp [h]
        have h3 := congrArg Int.natAbs hcont
        rw [hnorm_abs, hnorm_abs, Int.natAbs_natCast] at h3
        exact h3.symm
      -- Since gcd(c.num.natAbs, c.den) = 1 and c.num.natAbs = c.den, c.den = 1 and c.num = ±1!
      have hcop_rat : c.num.natAbs.Coprime c.den := c.reduced
      rw [hnum_eq, Nat.coprime_self] at hcop_rat
      have hnum1 : c.num = 1 ∨ c.num = -1 := by
        have : c.num.natAbs = 1 := by omega
        omega
      apply hna
      rcases hnum1 with h1 | hm1
      · rw [hcop_rat, h1, Nat.cast_one, map_one, one_mul, one_mul] at hmulZ
        exact hmulZ ▸ Associated.refl f
      · rw [hcop_rat, hm1, Nat.cast_one, map_one, one_mul, map_neg, map_one, neg_one_mul] at hmulZ
        exact ⟨-1, by simp [← hmulZ]⟩
  obtain ⟨A, B, D, hDpos, hbez⟩ := exists_int_bezout hcop
  have hsub : {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n} ⊆
      (Finset.Iic D : Set ℕ) := by
    rintro p ⟨_, n, hpf, hpg⟩
    have hev := congrArg (Polynomial.eval n) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hpD : (p : ℤ) ∣ (D : ℤ) := by
      rw [← hev]
      exact dvd_add (dvd_mul_of_dvd_right hpf _) (dvd_mul_of_dvd_right hpg _)
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.le_of_dvd hDpos (Int.ofNat_dvd.mp hpD)))
  exact (Finset.finite_toSet _).subset hsub

end OMA.P_mo_120589

theorem OMA.solution : type_of% @OMA.S_mo_120589.main :=
  OMA.P_mo_120589.solution
