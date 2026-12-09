import OMAStatements.S_arxiv_2402_10829
import Mathlib


section AbsPart
open WithZero
open OMA.S_arxiv_2402_10829 (TotallyRamified)

namespace OMA.Aux2402

def le_exp_iff {γ : ℤᵐ⁰} (hγ : γ ≠ 0) (n : ℤ) : γ ≤ exp n ↔ log γ ≤ n := by
  conv_lhs => rw [← exp_log hγ]
  exact exp_le_exp

def exp_le_iff {γ : ℤᵐ⁰} (hγ : γ ≠ 0) (n : ℤ) : exp n ≤ γ ↔ n ≤ log γ := by
  conv_lhs => rw [← exp_log hγ]
  exact exp_le_exp

def lt_one_iff' {γ : ℤᵐ⁰} (hγ : γ ≠ 0) : γ < 1 ↔ log γ < 0 := by
  conv_lhs => rw [← exp_log hγ, ← exp_zero]
  exact exp_lt_exp

variable {R K D : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Ring D] [Nontrivial D] [Algebra K D]
  [Algebra R D] [IsScalarTower R K D]

def finrank_le_two_of_TR (v : Valuation D ℤᵐ⁰) (ϖ : R) (hϖ : Irreducible ϖ)
    (hv1 : ∀ r : R, v (algebraMap R D r) ≤ 1)
    (hvϖ : v (algebraMap R D ϖ) = exp (-2))
    (N : Submodule R D) (hN : N.FG) (hs : ∀ d, v d ≤ 1 → d ∈ N)
    (L : Type) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] (f : L →ₐ[K] D) (hTR : TotallyRamified R L) :
    Module.finrank K L ≤ 2 := by
  classical
  set w : Valuation L ℤᵐ⁰ := v.comap f.toRingHom with hwdef
  have hw : ∀ x, w x = v (f x) := fun x => rfl
  have fR : ∀ r : R, f (algebraMap R L r) = algebraMap R D r := fun r =>
    (f.restrictScalars R).commutes r
  have hw1 : ∀ r : R, w (algebraMap R L r) ≤ 1 := fun r => by rw [hw, fR]; exact hv1 r
  have hwϖ : w (algebraMap R L ϖ) = exp (-2) := by rw [hw, fR]; exact hvϖ
  -- the subalgebra of elements of value ≤ 1
  let A : Subalgebra R L :=
    { carrier := {x | w x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact mul_le_one' ha hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        exact le_trans (w.map_add a b) (max_le ha hb)
      algebraMap_mem' := fun r => hw1 r }
  have memA : ∀ x, x ∈ A ↔ w x ≤ 1 := fun x => Iff.rfl
  have Afg : A.toSubmodule.FG := by
    let fl : L →ₗ[R] D := (f.restrictScalars R).toLinearMap
    have hinj : Function.Injective fl := f.toRingHom.injective
    apply Submodule.fg_of_fg_map_injective fl hinj
    have hle : A.toSubmodule.map fl ≤ N := by
      rintro _ ⟨x, hx, rfl⟩
      exact hs _ hx
    exact Submodule.FG.of_le hN hle
  have int_iff : ∀ x : L, IsIntegral R x ↔ w x ≤ 1 := by
    intro x
    constructor
    · rintro ⟨p, hp, hpx⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨n, hnd⟩ : ∃ n, n = p.natDegree := ⟨_, rfl⟩
      have hsum := hp.as_sum
      rw [hsum] at hpx
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpx
      rw [← hnd] at hpx
      have hn : n ≠ 0 := by
        intro h0
        rw [h0] at hpx
        simp at hpx
      have hxpow : x ^ n = -∑ i ∈ Finset.range n, algebraMap R L (p.coeff i) * x ^ i :=
        eq_neg_of_add_eq_zero_left hpx
      have hle : w (x ^ n) ≤ w x ^ (n - 1) := by
        rw [hxpow, Valuation.map_neg]
        apply Valuation.map_sum_le
        intro i hi
        rw [map_mul, map_pow]
        calc w (algebraMap R L (p.coeff i)) * w x ^ i ≤ 1 * w x ^ i :=
              by gcongr; exact hw1 _
          _ = w x ^ i := one_mul _
          _ ≤ w x ^ (n - 1) := pow_le_pow_right₀ hgt.le (by simp at hi; omega)
      rw [map_pow] at hle
      have : w x ^ (n - 1) < w x ^ n := pow_lt_pow_right₀ hgt (by omega)
      exact absurd hle (not_le.mpr this)
    · intro hx
      exact IsIntegral.of_mem_of_fg A Afg x hx
  -- elements of value < 1 after subtracting an element of R
  have tr : ∀ x, w x ≤ 1 → ∃ a : R, w (x - algebraMap R L a) < 1 := by
    intro x hx
    obtain ⟨a, ha⟩ := hTR x ((int_iff x).mpr hx)
    refine ⟨a, ?_⟩
    rcases ha with h0 | hni
    · rw [h0, map_zero]; exact zero_lt_one
    · rw [int_iff, not_le, map_inv₀] at hni
      exact (one_lt_inv₀ (by
        rcases (zero_le' : (0:ℤᵐ⁰) ≤ w (x - algebraMap R L a)).lt_or_eq with h | h
        · exact h
        · rw [← h, inv_zero] at hni; exact absurd hni (not_lt.mpr zero_le')) ).mp hni
  have hϖL : (algebraMap R L ϖ) ≠ 0 := by
    intro h; rw [h, map_zero] at hwϖ; exact exp_ne_zero hwϖ.symm
  -- any element of value ≤ exp (-2) is ϖ times an element of A
  have divϖ : ∀ z, w z ≤ exp (-2) → ∃ e ∈ A, z = ϖ • e := by
    intro z hz
    refine ⟨(algebraMap R L ϖ)⁻¹ * z, ?_, ?_⟩
    · rw [memA, map_mul, map_inv₀, hwϖ]
      calc (exp (-2 : ℤ))⁻¹ * w z ≤ (exp (-2 : ℤ))⁻¹ * exp (-2) := by gcongr
        _ = 1 := inv_mul_cancel₀ exp_ne_zero
    · rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hϖL, one_mul]
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := hϖ.not_isUnit
  let y : L := if h : ∃ y : L, w y = exp (-1) then h.choose else 0
  have key : Subalgebra.toSubmodule A ≤ Submodule.span R {1, y} ⊔
      IsLocalRing.maximalIdeal R • Subalgebra.toSubmodule A := by
    intro x hx
    have hx' : w x ≤ 1 := hx
    obtain ⟨a, ha⟩ := tr x hx'
    have hspan1 : algebraMap R L a ∈ Submodule.span R ({1, y} : Set L) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hsm : ∀ e ∈ A, ϖ • e ∈ IsLocalRing.maximalIdeal R • Subalgebra.toSubmodule A :=
      fun e he => Submodule.smul_mem_smul hϖm he
    by_cases hz : x - algebraMap R L a = 0
    · have : x = algebraMap R L a := sub_eq_zero.mp hz
      rw [this]; exact Submodule.mem_sup_left hspan1
    have hzlog : log (w (x - algebraMap R L a)) ≤ -1 := by
      have := (lt_one_iff' ((Valuation.ne_zero_iff w).mpr hz)).mp ha
      omega
    by_cases hy : ∃ y : L, w y = exp (-1)
    · have hyy : w y = exp (-1) := by simp only [y, dif_pos hy]; exact hy.choose_spec
      have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hyy; exact exp_ne_zero hyy.symm
      set z := x - algebraMap R L a with hzdef
      have hz1 : w (z * y⁻¹) ≤ 1 := by
        rw [map_mul, map_inv₀, hyy]
        have : w z ≤ exp (-1) := (le_exp_iff ((Valuation.ne_zero_iff w).mpr hz) _).mpr hzlog
        calc w z * (exp (-1 : ℤ))⁻¹ ≤ exp (-1) * (exp (-1 : ℤ))⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ exp_ne_zero
      obtain ⟨a', ha'⟩ := tr _ hz1
      set z' := z * y⁻¹ - algebraMap R L a'
      have hz'le : w (z' * y) ≤ exp (-2) := by
        rw [map_mul, hyy]
        by_cases hz'0 : z' = 0
        · rw [hz'0, map_zero, zero_mul]; exact zero_le'
        have hl := (lt_one_iff' ((Valuation.ne_zero_iff w).mpr hz'0)).mp ha'
        have : w z' ≤ exp (-1) := (le_exp_iff ((Valuation.ne_zero_iff w).mpr hz'0) _).mpr (by omega)
        calc w z' * exp (-1) ≤ exp (-1) * exp (-1) := by gcongr
          _ = exp (-2) := by rw [← exp_add]; norm_num
      obtain ⟨e, he, hee⟩ := divϖ _ hz'le
      have hxeq : x = algebraMap R L a + a' • y + z' * y := by
        simp only [z', z, Algebra.smul_def]
        field_simp
        ring
      rw [hxeq, hee]
      apply Submodule.add_mem _ _ (Submodule.mem_sup_right (hsm e he))
      apply Submodule.mem_sup_left
      exact Submodule.add_mem _ hspan1 (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have hz2 : w (x - algebraMap R L a) ≤ exp (-2) := by
        rw [le_exp_iff ((Valuation.ne_zero_iff w).mpr hz)]
        by_contra hc
        apply hy
        refine ⟨x - algebraMap R L a, ?_⟩
        rw [← exp_log ((Valuation.ne_zero_iff w).mpr hz)]
        congr 1
        omega
      obtain ⟨e, he, hee⟩ := divϖ _ hz2
      have : x = algebraMap R L a + (x - algebraMap R L a) := by ring
      rw [this, hee]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hspan1)
        (Submodule.mem_sup_right (hsm e he))
  have jac : IsLocalRing.maximalIdeal R ≤ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hA : Subalgebra.toSubmodule A ≤ Submodule.span R {1, y} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot Afg jac key
  have htop : Submodule.span K ({1, y} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨n, hn⟩ : ∃ n : ℕ, log (w x) ≤ 2 * n := ⟨(log (w x)).toNat, by omega⟩
    have hmem : algebraMap R L (ϖ ^ n) * x ∈ A := by
      rw [memA, map_mul, map_pow, map_pow, hwϖ, ← exp_log ((Valuation.ne_zero_iff w).mpr hx0),
        ← WithZero.exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
      simp only [smul_neg, nsmul_eq_mul]
      push_cast
      omega
    have h1 := hA hmem
    have h2 : algebraMap R L (ϖ ^ n) * x ∈ Submodule.span K ({1, y} : Set L) :=
      Submodule.span_le_restrictScalars R K _ h1
    have hne : algebraMap R K (ϖ ^ n) ≠ 0 := by
      rw [map_ne_zero_iff _ (IsFractionRing.injective R K)]
      exact pow_ne_zero _ hϖ.ne_zero
    have h3 := Submodule.smul_mem _ (algebraMap R K (ϖ ^ n))⁻¹ h2
    rwa [Algebra.smul_def, IsScalarTower.algebraMap_apply R K L, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hne, map_one, one_mul] at h3
  calc Module.finrank K L = Module.finrank K (⊤ : Submodule K L) := finrank_top K L |>.symm
    _ = Module.finrank K (Submodule.span K ({1, y} : Set L)) := by rw [htop]
    _ ≤ 2 := by
      have := finrank_span_finset_le_card (R := K) ({1, y} : Finset L)
      simp only [Finset.coe_insert, Finset.coe_singleton] at this
      exact this.trans (Finset.card_le_two)
end OMA.Aux2402
end AbsPart

section TwPart
open WithZero Matrix
namespace OMA.Aux2402

def tw_mul {A : Type} [Ring A] (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a) (t : A)
    (ht : ∀ a, t * a = a * t) (hσt : σ t = t) (m00 m10 n00 n10 : A) :
    m10 * (σ n10 * t) + σ m00 * σ n00 = σ (m00 * n00 + σ m10 * t * n10) ∧
    m00 * (σ n10 * t) + σ m10 * t * σ n00 = σ (m10 * n00 + σ m00 * n10) * t := by
  simp only [map_add, map_mul, hσ, hσt]
  constructor
  · rw [← ht (σ n10), ← mul_assoc, add_comm]
  · rw [add_mul, mul_assoc (σ m10) t, ht (σ n00), ← mul_assoc]
    rw [← mul_assoc (σ m10), add_comm]

def tw_add {A : Type} [Ring A] (σ : A →+* A) (t : A) (m00 m10 n00 n10 : A) :
    σ m00 + σ n00 = σ (m00 + n00) ∧ σ m10 * t + σ n10 * t = σ (m10 + n10) * t := by
  simp only [map_add, add_mul, and_self]


def parity0 {a b : ℤᵐ⁰} (h : a ^ 2 = b ^ 2 * exp (-1 : ℤ)) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb] at h; simp at h; exact ⟨h, hb⟩
  have ha : a ≠ 0 := by
    intro h0; rw [h0] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact (mul_ne_zero (pow_ne_zero 2 hb) exp_ne_zero) h.symm
  have := congrArg log h
  rw [log_mul (pow_ne_zero 2 hb) exp_ne_zero, log_pow, log_pow, log_exp] at this
  simp at this; omega

def core {A : Type} [Ring A] (w : Valuation A ℤᵐ⁰) (x1 x2 y1 y2 : A) (a b c d : ℤᵐ⁰)
    (h1 : w x1 = a * c) (h2 : w x2 = b * exp (-1 : ℤ) * d) (h3 : w y1 = b * c)
    (h4 : w y2 = a * d) :
    max (w (x1 + x2) ^ 2) (w (y1 + y2) ^ 2 * exp (-1 : ℤ)) =
      max (a ^ 2) (b ^ 2 * exp (-1 : ℤ)) * max (c ^ 2) (d ^ 2 * exp (-1 : ℤ)) := by
  set ε : ℤᵐ⁰ := exp (-1 : ℤ) with hε
  have hεpos : 0 < ε := by rw [hε]; exact zero_lt_iff.mpr exp_ne_zero
  have sq_max : ∀ p q : ℤᵐ⁰, (max p q) ^ 2 = max (p ^ 2) (q ^ 2) := by
    intro p q
    rcases le_total p q with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]
  have lt_of_sq : ∀ p q : ℤᵐ⁰, p ^ 2 < q ^ 2 → p < q := fun p q h => lt_of_pow_lt_pow_left' 2 h
  have mx : ∀ p q : ℤᵐ⁰, max p q * ε = max (p * ε) (q * ε) := by
    intro p q
    rcases le_total p q with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul' h le_rfl)]
  apply le_antisymm
  · have e1 : w (x1 + x2) ^ 2 ≤ max (a ^ 2 * c ^ 2) (b ^ 2 * ε * (d ^ 2 * ε)) := by
      calc w (x1 + x2) ^ 2 ≤ (max (w x1) (w x2)) ^ 2 := pow_le_pow_left' (w.map_add _ _) 2
        _ = max (a ^ 2 * c ^ 2) (b ^ 2 * ε * (d ^ 2 * ε)) := by
          rw [sq_max, h1, h2]; congr 1 <;> (simp only [mul_pow, pow_two]; ac_rfl)
    have e2 : w (y1 + y2) ^ 2 * ε ≤ max (b ^ 2 * ε * c ^ 2) (a ^ 2 * (d ^ 2 * ε)) := by
      calc w (y1 + y2) ^ 2 * ε ≤ (max (w y1) (w y2)) ^ 2 * ε :=
            mul_le_mul_left (pow_le_pow_left' (w.map_add _ _) 2) _
        _ = max (b ^ 2 * ε * c ^ 2) (a ^ 2 * (d ^ 2 * ε)) := by
          rw [sq_max, h3, h4, mx]; congr 1 <;> (simp only [mul_pow, pow_two]; ac_rfl)
    refine max_le (e1.trans ?_) (e2.trans ?_)
    · exact max_le (mul_le_mul' (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
    · exact max_le (mul_le_mul' (le_max_right _ _) (le_max_left _ _))
        (mul_le_mul' (le_max_left _ _) (le_max_right _ _))
  · by_cases hab : a ^ 2 = b ^ 2 * ε
    · obtain ⟨ha, hb⟩ := parity0 hab
      simp [ha, hb]
    by_cases hcd : c ^ 2 = d ^ 2 * ε
    · obtain ⟨hc, hd⟩ := parity0 hcd
      simp [hc, hd]
    rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hcd with hcd | hcd
    · -- a² < b²ε, c² < d²ε : x2 dominates
      rw [max_eq_right hab.le, max_eq_right hcd.le]
      have hlt : w x1 < w x2 := by
        apply lt_of_sq
        rw [h1, h2]
        calc (a * c) ^ 2 = a ^ 2 * c ^ 2 := by simp only [mul_pow, pow_two]; ac_rfl
          _ ≤ a ^ 2 * (d ^ 2 * ε) := mul_le_mul_right hcd.le _
          _ < b ^ 2 * ε * (d ^ 2 * ε) := mul_lt_mul_of_pos_right hab (lt_of_le_of_lt zero_le' hcd)
          _ = (b * ε * d) ^ 2 := by simp only [mul_pow, pow_two]; ac_rfl
      rw [add_comm x1 x2, Valuation.map_add_eq_of_lt_left _ hlt, h2]
      refine le_trans (le_of_eq ?_) (le_max_left _ _); (simp only [mul_pow, pow_two]; ac_rfl)
    · -- a² < b²ε, d²ε < c² : y1 dominates
      rw [max_eq_right hab.le, max_eq_left hcd.le]
      have hlt : w y2 < w y1 := by
        apply lt_of_sq
        rw [h3, h4]
        have : a ^ 2 * (d ^ 2 * ε) < b ^ 2 * ε * c ^ 2 :=
          calc a ^ 2 * (d ^ 2 * ε) ≤ a ^ 2 * c ^ 2 := mul_le_mul_right hcd.le _
            _ < b ^ 2 * ε * c ^ 2 := mul_lt_mul_of_pos_right hab (lt_of_le_of_lt zero_le' hcd)
        have h' : (a * d) ^ 2 * ε < (b * c) ^ 2 * ε := by
          calc (a * d) ^ 2 * ε = a ^ 2 * (d ^ 2 * ε) := by simp only [mul_pow, pow_two]; ac_rfl
            _ < b ^ 2 * ε * c ^ 2 := this
            _ = (b * c) ^ 2 * ε := by simp only [mul_pow, pow_two]; ac_rfl
        exact lt_of_mul_lt_mul_right h' hεpos.le
      rw [Valuation.map_add_eq_of_lt_left _ hlt, h3]
      refine le_trans (le_of_eq ?_) (le_max_right _ _); (simp only [mul_pow, pow_two]; ac_rfl)
    · -- b²ε < a², c² < d²ε : y2 dominates
      rw [max_eq_left hab.le, max_eq_right hcd.le]
      have hlt : w y1 < w y2 := by
        apply lt_of_sq
        rw [h3, h4]
        have : b ^ 2 * ε * c ^ 2 < a ^ 2 * (d ^ 2 * ε) :=
          calc b ^ 2 * ε * c ^ 2 ≤ b ^ 2 * ε * (d ^ 2 * ε) := mul_le_mul_right hcd.le _
            _ < a ^ 2 * (d ^ 2 * ε) := mul_lt_mul_of_pos_right hab (lt_of_le_of_lt zero_le' hcd)
        have h' : (b * c) ^ 2 * ε < (a * d) ^ 2 * ε := by
          calc (b * c) ^ 2 * ε = b ^ 2 * ε * c ^ 2 := by simp only [mul_pow, pow_two]; ac_rfl
            _ < a ^ 2 * (d ^ 2 * ε) := this
            _ = (a * d) ^ 2 * ε := by simp only [mul_pow, pow_two]; ac_rfl
        exact lt_of_mul_lt_mul_right h' hεpos.le
      rw [add_comm y1 y2, Valuation.map_add_eq_of_lt_left _ hlt, h4]
      refine le_trans (le_of_eq ?_) (le_max_right _ _); (simp only [mul_pow, pow_two]; ac_rfl)
    · -- b²ε < a², d²ε < c² : x1 dominates
      rw [max_eq_left hab.le, max_eq_left hcd.le]
      have hlt : w x2 < w x1 := by
        apply lt_of_sq
        rw [h1, h2]
        calc (b * ε * d) ^ 2 = b ^ 2 * ε * (d ^ 2 * ε) := by simp only [mul_pow, pow_two]; ac_rfl
          _ ≤ b ^ 2 * ε * c ^ 2 := mul_le_mul_right hcd.le _
          _ < a ^ 2 * c ^ 2 := mul_lt_mul_of_pos_right hab (lt_of_le_of_lt zero_le' hcd)
          _ = (a * c) ^ 2 := by simp only [mul_pow, pow_two]; ac_rfl
      rw [Valuation.map_add_eq_of_lt_left _ hlt, h1]
      refine le_trans (le_of_eq ?_) (le_max_left _ _); (simp only [mul_pow, pow_two]; ac_rfl)


structure TD (K A : Type) [Field K] [Ring A] [Algebra K A] where
  σ : A →+* A
  σσ : ∀ a, σ (σ a) = a
  t : A
  ht : ∀ a, t * a = a * t
  σt : σ t = t
  σK : ∀ c : K, σ (algebraMap K A c) = algebraMap K A c
  w : Valuation A ℤᵐ⁰
  w0 : ∀ a, w a = 0 → a = 0
  wσ : ∀ a, w (σ a) = w a
  wt : w t = exp (-1 : ℤ)

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

noncomputable def TD.sub (q : TD K A) : Subalgebra K (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 1 1 = q.σ (M 0 0) ∧ M 0 1 = q.σ (M 1 0) * q.t}
  mul_mem' := by
    rintro M N ⟨h1, h2⟩ ⟨h3, h4⟩
    have key := tw_mul q.σ q.σσ q.t q.ht q.σt (M 0 0) (M 1 0) (N 0 0) (N 1 0)
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h1, h2, h3, h4]
      exact key.1
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h1, h2, h3, h4]
      exact key.2
  add_mem' := by
    rintro M N ⟨h1, h2⟩ ⟨h3, h4⟩
    have key := tw_add q.σ q.t (M 0 0) (M 1 0) (N 0 0) (N 1 0)
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_apply, Matrix.add_apply, h1, h3]; exact key.1
    · rw [Matrix.add_apply, Matrix.add_apply, h2, h4]; exact key.2
  algebraMap_mem' := by
    intro c
    refine ⟨?_, ?_⟩
    · rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, if_pos rfl,
        q.σK]
    · rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_neg (by decide),
        if_neg (by decide), map_zero, zero_mul]

def TD.mul00 (q : TD K A) (M N : q.sub) : (M * N).1 0 0 =
    M.1 0 0 * N.1 0 0 + q.σ (M.1 1 0) * q.t * N.1 1 0 := by
  show (M.1 * N.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, M.2.2]

def TD.mul10 (q : TD K A) (M N : q.sub) : (M * N).1 1 0 =
    M.1 1 0 * N.1 0 0 + q.σ (M.1 0 0) * N.1 1 0 := by
  show (M.1 * N.1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, M.2.1]

noncomputable def TD.val (q : TD K A) : Valuation q.sub ℤᵐ⁰ where
  toFun M := max (q.w (M.1 0 0) ^ 2) (q.w (M.1 1 0) ^ 2 * exp (-1 : ℤ))
  map_zero' := by
    have h0 : ∀ i j, (0 : q.sub).1 i j = 0 := fun _ _ => rfl
    simp [h0]
  map_one' := by
    have h0 : (1 : q.sub).1 0 0 = 1 := rfl
    have h1 : (1 : q.sub).1 1 0 = 0 := rfl
    simp [h0, h1]
  map_mul' M N := by
    rw [TD.mul00, TD.mul10]
    exact core q.w _ _ _ _ _ _ _ _ (map_mul _ _ _)
      (by rw [map_mul, map_mul, q.wσ, q.wt]) (map_mul _ _ _) (by rw [map_mul, q.wσ])
  map_add_le_max' M N := by
    have e0 : ∀ i j, (M + N).1 i j = M.1 i j + N.1 i j := fun _ _ => rfl
    rw [e0, e0]
    have sq : ∀ x y z : ℤᵐ⁰, x ≤ max y z → x ^ 2 ≤ max (y ^ 2) (z ^ 2) := by
      intro x y z h
      rcases le_total y z with h' | h'
      · rw [max_eq_right h'] at h; exact (pow_le_pow_left' h 2).trans (le_max_right _ _)
      · rw [max_eq_left h'] at h; exact (pow_le_pow_left' h 2).trans (le_max_left _ _)
    refine max_le ?_ ?_
    · refine (sq _ _ _ (q.w.map_add _ _)).trans ?_
      exact max_le_max (le_max_left _ _) (le_max_left _ _)
    · refine (mul_le_mul_left (sq _ _ _ (q.w.map_add _ _)) _).trans ?_
      rcases le_total (q.w (M.1 1 0) ^ 2) (q.w (N.1 1 0) ^ 2) with h | h
      · rw [max_eq_right h]; exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [max_eq_left h]; exact (le_max_right _ _).trans (le_max_left _ _)

def TD.ext_iff0 (q : TD K A) (M : q.sub) (h0 : M.1 0 0 = 0) (h1 : M.1 1 0 = 0) : M = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · show M.1 0 1 = 0; rw [M.2.2, h1]; simp
  · exact h1
  · show M.1 1 1 = 0; rw [M.2.1, h0]; simp

def TD.val_eq_zero (q : TD K A) (M : q.sub) (h : q.val M = 0) : M = 0 := by
  have h' : max (q.w (M.1 0 0) ^ 2) (q.w (M.1 1 0) ^ 2 * exp (-1 : ℤ)) = 0 := h
  have ha := le_zero_iff.mp ((le_max_left _ _).trans h'.le)
  have hb := le_zero_iff.mp ((le_max_right _ _).trans h'.le)
  apply TD.ext_iff0
  · exact q.w0 _ (pow_eq_zero_iff two_ne_zero |>.mp ha)
  · refine q.w0 _ (pow_eq_zero_iff two_ne_zero |>.mp ?_)
    exact (mul_eq_zero.mp hb).resolve_right exp_ne_zero

def TD.isDomain (q : TD K A) : IsDomain q.sub := by
  have : Nontrivial q.sub := ⟨0, 1, fun h => by
    have := congrArg q.val h
    rw [map_zero, map_one] at this; exact zero_ne_one this⟩
  have : NoZeroDivisors q.sub := ⟨fun {M N} h => by
    have := congrArg q.val h
    rw [map_mul, map_zero, mul_eq_zero] at this
    exact this.imp (q.val_eq_zero M) (q.val_eq_zero N)⟩
  exact NoZeroDivisors.to_isDomain _

noncomputable def TD.equiv {K A : Type} [Field K] [Ring A] [Algebra K A] (q : TD K A) :
    q.sub ≃ₗ[K] (A × A) where
  toFun M := (M.1 0 0, M.1 1 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨!![p.1, q.σ p.2 * q.t; p.2, q.σ p.1], ⟨rfl, rfl⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact M.2.2.symm
    · rfl
    · exact M.2.1.symm
  right_inv p := rfl

end OMA.Aux2402
end TwPart

section GenPart
open WithZero Matrix
open OMA.S_arxiv_2402_10829 (TotallyRamified)
namespace OMA.Aux2402

structure Su (R K E : Type) [CommRing R] [Field K] [Field E] [Algebra R K] [Algebra K E] where
  σ : E →+* E
  ω : E
  π1 : E →+ K
  π2 : E →+ K
  decomp : ∀ x, x = algebraMap K E (π1 x) + algebraMap K E (π2 x) * ω
  π1_ι : ∀ a b, π1 (algebraMap K E a + algebraMap K E b * ω) = a
  π2_ι : ∀ a b, π2 (algebraMap K E a + algebraMap K E b * ω) = b
  σι : ∀ a, σ (algebraMap K E a) = algebraMap K E a
  σω : σ ω = ω + 1
  two : (2 : E) = 0
  w : Valuation E ℤᵐ⁰
  w0 : ∀ x, w x = 0 → x = 0
  wσ : ∀ x, w (σ x) = w x
  c1 : E
  c3 : E
  σc1 : σ c1 = c1
  σc3 : σ c3 = c3
  form : ∀ a b c d : E, w (a ^ 2 + a * b + c1 * b ^ 2 + c3 * (c ^ 2 + c * d + c1 * d ^ 2)) =
    (max (max (w a) (w b)) (max (w c) (w d))) ^ 2
  ϖ : R
  hϖ : Irreducible ϖ
  wϖ : w (algebraMap K E (algebraMap R K ϖ)) = exp (-1 : ℤ)
  wR : ∀ r : R, w (algebraMap K E (algebraMap R K r)) ≤ 1
  Rw : ∀ x : K, w (algebraMap K E x) ≤ 1 → ∃ r : R, algebraMap R K r = x
  wπ1 : ∀ x, w (algebraMap K E (π1 x)) ≤ w x
  wπ2 : ∀ x, w (algebraMap K E (π2 x)) ≤ w x

section quat
variable {S : Type} [CommRing S] {c1 c3 : S}

def QN_mul (x y : QuaternionAlgebra S c1 1 c3) :
    ((x * y) * star (x * y)).re = (x * star x).re * (y * star y).re := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

def QN_formula (h2 : (2 : S) = 0) (a : QuaternionAlgebra S c1 1 c3) :
    (a * star a).re = a.re ^ 2 + a.re * a.imI + c1 * a.imI ^ 2 +
    c3 * (a.imJ ^ 2 + a.imJ * a.imK + c1 * a.imK ^ 2) := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  linear_combination (-(a.imI ^ 2 * c1) - a.imJ ^ 2 * c3 - a.imJ * a.imK * c3) * h2

noncomputable def qσ (s : S →+* S) (h1 : s c1 = c1) (h3 : s c3 = c3) :
    QuaternionAlgebra S c1 1 c3 →+* QuaternionAlgebra S c1 1 c3 where
  toFun a := ⟨s a.re, s a.imI, s a.imJ, s a.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_add, map_mul, map_sub, h1, h3]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def quat_center (h2 : (2 : S) = 0)
    (a : QuaternionAlgebra S c1 1 c3)
    (hi : (⟨0, 1, 0, 0⟩ : QuaternionAlgebra S c1 1 c3) * a = a * ⟨0, 1, 0, 0⟩)
    (hj : (⟨0, 0, 1, 0⟩ : QuaternionAlgebra S c1 1 c3) * a = a * ⟨0, 0, 1, 0⟩) :
    a = (a.re : QuaternionAlgebra S c1 1 c3) := by
  have ej := congrArg QuaternionAlgebra.imJ hi
  have ek := congrArg QuaternionAlgebra.imK hi
  have fj := congrArg QuaternionAlgebra.imJ hj
  simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at ej ek fj
  have y0 : a.imJ = 0 := by linear_combination (-1 : S) * ej + (c1 * a.imK) * h2
  have z0 : a.imK = 0 := by linear_combination ek - a.imJ * h2
  have x0 : a.imI = 0 := by linear_combination fj
  exact QuaternionAlgebra.ext rfl x0 y0 z0

end quat

variable {R K E : Type} [CommRing R] [Field K] [Field E] [Algebra R K] [Algebra K E]

abbrev Su.Q (u : Su R K E) := QuaternionAlgebra E u.c1 1 u.c3

def Su.σσ (u : Su R K E) (x : E) : u.σ (u.σ x) = x := by
  have h1 : u.σ x = algebraMap K E (u.π1 x) + algebraMap K E (u.π2 x) * (u.ω + 1) := by
    conv_lhs => rw [u.decomp x]
    rw [map_add, map_mul, u.σι, u.σι, u.σω]
  rw [h1, map_add, map_mul, u.σι, u.σι, map_add, map_one, u.σω]
  conv_rhs => rw [u.decomp x]
  linear_combination (algebraMap K E (u.π2 x)) * u.two

noncomputable def Su.σQ (u : Su R K E) : u.Q →+* u.Q := qσ u.σ u.σc1 u.σc3

def Su.σQ_coe (u : Su R K E) (e : E) : u.σQ (e : u.Q) = ((u.σ e : E) : u.Q) :=
  QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)

noncomputable def Su.wQ (u : Su R K E) : Valuation u.Q ℤᵐ⁰ where
  toFun a := max (max (u.w a.re) (u.w a.imI)) (max (u.w a.imJ) (u.w a.imK))
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    have key : ∀ a : u.Q, u.w (a * star a).re =
        (max (max (u.w a.re) (u.w a.imI)) (max (u.w a.imJ) (u.w a.imK))) ^ 2 := fun a => by
      rw [QN_formula u.two, u.form]
    have h := key (x * y)
    rw [QN_mul, map_mul, key, key, ← mul_pow] at h
    exact (pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp h.symm
  map_add_le_max' x y := by
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]
    have h := fun a b : E => u.w.map_add a b
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (h _ _).trans (max_le_max (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact (h _ _).trans (max_le_max (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact (h _ _).trans (max_le_max (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact (h _ _).trans (max_le_max (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)))

def Su.wQ_coe (u : Su R K E) (e : E) : u.wQ (e : u.Q) = u.w e := by
  show max (max (u.w e) (u.w 0)) (max (u.w 0) (u.w 0)) = u.w e
  simp

def Su.wQ_zero (u : Su R K E) (a : u.Q) (h : u.wQ a = 0) : a = 0 := by
  have h' : max (max (u.w a.re) (u.w a.imI)) (max (u.w a.imJ) (u.w a.imK)) = 0 := h
  have h1 := le_zero_iff.mp (((le_max_left _ _).trans (le_max_left _ _)).trans h'.le)
  have h2 := le_zero_iff.mp (((le_max_right _ _).trans (le_max_left _ _)).trans h'.le)
  have h3 := le_zero_iff.mp (((le_max_left _ _).trans (le_max_right _ _)).trans h'.le)
  have h4 := le_zero_iff.mp (((le_max_right _ _).trans (le_max_right _ _)).trans h'.le)
  exact QuaternionAlgebra.ext (u.w0 _ h1) (u.w0 _ h2) (u.w0 _ h3) (u.w0 _ h4)

def Su.algQ (u : Su R K E) (c : K) :
    algebraMap K u.Q c = ((algebraMap K E c : E) : u.Q) := rfl

noncomputable def Su.τ (u : Su R K E) : K := algebraMap R K u.ϖ

noncomputable def Su.td (u : Su R K E) : TD K u.Q where
  σ := u.σQ
  σσ a := QuaternionAlgebra.ext (u.σσ _) (u.σσ _) (u.σσ _) (u.σσ _)
  t := ((algebraMap K E u.τ : E) : u.Q)
  ht a := QuaternionAlgebra.coe_commutes _ _
  σt := by rw [u.σQ_coe, u.σι]
  σK c := by rw [u.algQ, u.σQ_coe, u.σι]
  w := u.wQ
  w0 := u.wQ_zero
  wσ a := by
    show max (max (u.w (u.σ a.re)) (u.w (u.σ a.imI))) (max (u.w (u.σ a.imJ)) (u.w (u.σ a.imK))) = _
    rw [u.wσ, u.wσ, u.wσ, u.wσ]; rfl
  wt := by rw [u.wQ_coe]; exact u.wϖ

abbrev Su.D (u : Su R K E) := ↥(u.td.sub)

def Su.val_mk (u : Su R K E) (a b : u.Q) :
    u.td.val (u.td.equiv.symm (a, b)) = max (u.wQ a ^ 2) (u.wQ b ^ 2 * exp (-1 : ℤ)) := rfl

noncomputable def Su.eqE (u : Su R K E) : E ≃ₗ[K] (K × K) where
  toFun x := (u.π1 x, u.π2 x)
  map_add' x y := by simp [map_add]
  map_smul' c x := by
    have h : c • x = algebraMap K E (c * u.π1 x) + algebraMap K E (c * u.π2 x) * u.ω := by
      rw [Algebra.smul_def]
      conv_lhs => rw [u.decomp x]
      rw [map_mul, map_mul]; ring
    rw [h]
    exact Prod.ext (u.π1_ι _ _) (u.π2_ι _ _)
  invFun p := algebraMap K E p.1 + algebraMap K E p.2 * u.ω
  left_inv x := (u.decomp x).symm
  right_inv p := Prod.ext (u.π1_ι _ _) (u.π2_ι _ _)

def Su.finE (u : Su R K E) : FiniteDimensional K E := Module.Finite.equiv u.eqE.symm

def Su.finD (u : Su R K E) : FiniteDimensional K u.D := by
  haveI := u.finE
  haveI : FiniteDimensional K u.Q := Module.Finite.trans E u.Q
  exact Module.Finite.equiv u.td.equiv.symm

def Su.rankD (u : Su R K E) : Module.finrank K u.D = 16 := by
  haveI := u.finE
  haveI : FiniteDimensional K u.Q := Module.Finite.trans E u.Q
  have hE : Module.finrank K E = 2 := by rw [LinearEquiv.finrank_eq u.eqE]; simp
  have hQ : Module.finrank K u.Q = 8 := by
    rw [← Module.finrank_mul_finrank K E u.Q, hE, QuaternionAlgebra.finrank_eq_four]
  rw [LinearEquiv.finrank_eq u.td.equiv, Module.finrank_prod, hQ]

def TD.center {E' : Type} [Ring E'] [Algebra K E'] (q : TD K E') (x : q.sub)
    (hx : ∀ y : q.sub, y * x = x * y) :
    (∀ a, a * x.1 0 0 = x.1 0 0 * a) ∧ (∀ a, q.σ a * x.1 1 0 = x.1 1 0 * a) ∧
      q.σ (x.1 0 0) = x.1 0 0 := by
  have m00 : ∀ a b : E', (q.equiv.symm (a, b)).1 0 0 = a := fun _ _ => rfl
  have m10 : ∀ a b : E', (q.equiv.symm (a, b)).1 1 0 = b := fun _ _ => rfl
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · have h := congrArg (fun M : q.sub => M.1 0 0) (hx (q.equiv.symm (a, 0)))
    simpa only [TD.mul00, m00, m10, map_zero, zero_mul, mul_zero, add_zero] using h
  · have h := congrArg (fun M : q.sub => M.1 1 0) (hx (q.equiv.symm (a, 0)))
    simpa only [TD.mul10, m00, m10, map_zero, zero_mul, mul_zero, add_zero, zero_add] using h
  · have h := congrArg (fun M : q.sub => M.1 1 0) (hx (q.equiv.symm (0, 1)))
    simp only [TD.mul10, m00, m10, map_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul,
      mul_one] at h
    exact h.symm

def TD.eq_alg {E' : Type} [Ring E'] [Algebra K E'] (q : TD K E') (x : q.sub) (c : K)
    (h0 : x.1 0 0 = algebraMap K E' c) (h1 : x.1 1 0 = 0) : algebraMap K q.sub c = x := by
  apply q.equiv.injective
  refine Prod.ext ?_ ?_
  · show (algebraMap K (Matrix (Fin 2) (Fin 2) E') c) 0 0 = x.1 0 0
    rw [h0, Matrix.algebraMap_matrix_apply, if_pos rfl]
  · show (algebraMap K (Matrix (Fin 2) (Fin 2) E') c) 1 0 = x.1 1 0
    rw [h1, Matrix.algebraMap_matrix_apply, if_neg (by decide)]

def kill10 {A : Type} [Ring A] (w b : A) (hw : w * b = b * w) (h : (w + 1) * b = b * w) :
    b = 0 := by
  rw [add_mul, one_mul, hw] at h
  exact left_eq_add.mp h.symm

def Su.fix_mem (u : Su R K E) (e : E) (h : u.σ e = e) : e = algebraMap K E (u.π1 e) := by
  have hd := u.decomp e
  have h1 : u.σ e = algebraMap K E (u.π1 e) + algebraMap K E (u.π2 e) * (u.ω + 1) := by
    conv_lhs => rw [hd]
    rw [map_add, map_mul, u.σι, u.σι, u.σω]
  have h0 : algebraMap K E (u.π2 e) = 0 := by
    linear_combination (-1 : E) * h1 + h + hd
  rw [h0, zero_mul, add_zero] at hd
  exact hd

def Su.central (u : Su R K E) : Algebra.IsCentral K u.D where
  out := by
    intro x hx
    rw [Subalgebra.mem_center_iff] at hx
    obtain ⟨e00, e10, f⟩ := u.td.center x hx
    have hb : x.1 1 0 = 0 := by
      have h := e10 ((u.ω : E) : u.Q)
      have hs : u.td.σ ((u.ω : E) : u.Q) = ((u.ω : E) : u.Q) + 1 := by
        show u.σQ _ = _
        rw [u.σQ_coe, u.σω, QuaternionAlgebra.coe_add, QuaternionAlgebra.coe_one]
      rw [hs] at h
      exact kill10 _ _ (QuaternionAlgebra.coe_commutes _ _) h
    have ha := quat_center u.two (x.1 0 0) (e00 _) (e00 _)
    have hre := u.fix_mem _ (congrArg QuaternionAlgebra.re f)
    refine Algebra.mem_bot.mpr ⟨u.π1 (x.1 0 0).re, u.td.eq_alg x _ ?_ hb⟩
    rw [u.algQ, ← hre]
    exact ha

/-- scalar plus scalar times j -/
def Su.val_alg (u : Su R K E) (x : K) :
    u.td.val (algebraMap K u.D x) = u.w (algebraMap K E x) ^ 2 := by
  have h : algebraMap K u.D x = u.td.equiv.symm (algebraMap K u.Q x, 0) :=
    u.td.eq_alg _ x rfl rfl
  rw [h, u.val_mk, u.algQ, u.wQ_coe]
  simp

variable [Algebra R E] [IsScalarTower R K E]

noncomputable def Su.NE (u : Su R K E) : Submodule R E :=
  (Submodule.span R {(1 : K)}).map
    ((u.eqE.symm.toLinearMap.comp (LinearMap.inl K K K)).restrictScalars R) ⊔
  (Submodule.span R {(1 : K)}).map
    ((u.eqE.symm.toLinearMap.comp (LinearMap.inr K K K)).restrictScalars R)

noncomputable def Su.cA (u : Su R K E) (i : Fin 4) : E →ₗ[R] u.Q where
  toFun e := ⟨if i = 0 then e else 0, if i = 1 then e else 0, if i = 2 then e else 0,
    if i = 3 then e else 0⟩
  map_add' x y := by fin_cases i <;> ext <;> simp
  map_smul' c x := by fin_cases i <;> ext <;> simp

noncomputable def Su.NQ (u : Su R K E) : Submodule R u.Q :=
  (u.NE.map (u.cA 0) ⊔ u.NE.map (u.cA 1)) ⊔ (u.NE.map (u.cA 2) ⊔ u.NE.map (u.cA 3))

noncomputable def Su.ND (u : Su R K E) : Submodule R u.D :=
  u.NQ.map ((u.td.equiv.symm.toLinearMap.comp (LinearMap.inl K u.Q u.Q)).restrictScalars R) ⊔
  u.NQ.map ((u.td.equiv.symm.toLinearMap.comp (LinearMap.inr K u.Q u.Q)).restrictScalars R)

def Su.ND_fg (u : Su R K E) : u.ND.FG := by
  have h1 : (Submodule.span R {(1 : K)}).FG := Submodule.fg_span (Set.finite_singleton _)
  have h2 : u.NE.FG := (h1.map _).sup (h1.map _)
  have h3 : u.NQ.FG := ((h2.map _).sup (h2.map _)).sup ((h2.map _).sup (h2.map _))
  exact (h3.map _).sup (h3.map _)

def Su.mem_NK (u : Su R K E) (x : K) (h : u.w (algebraMap K E x) ≤ 1) :
    x ∈ Submodule.span R {(1 : K)} := by
  obtain ⟨r, hr⟩ := u.Rw x h
  rw [← hr, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

def Su.mem_NE (u : Su R K E) (x : E) (h : u.w x ≤ 1) : x ∈ u.NE := by
  have hx : x = u.eqE.symm (u.π1 x, 0) + u.eqE.symm (0, u.π2 x) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact (u.eqE.symm_apply_apply x).symm
  rw [hx]
  exact Submodule.add_mem_sup
    (Submodule.mem_map_of_mem (f := (u.eqE.symm.toLinearMap.comp
      (LinearMap.inl K K K)).restrictScalars R) (u.mem_NK _ ((u.wπ1 x).trans h)))
    (Submodule.mem_map_of_mem (f := (u.eqE.symm.toLinearMap.comp
      (LinearMap.inr K K K)).restrictScalars R) (u.mem_NK _ ((u.wπ2 x).trans h)))

def Su.mem_NQ (u : Su R K E) (a : u.Q) (h : u.wQ a ≤ 1) : a ∈ u.NQ := by
  have h' : max (max (u.w a.re) (u.w a.imI)) (max (u.w a.imJ) (u.w a.imK)) ≤ 1 := h
  obtain ⟨h12, h34⟩ := max_le_iff.mp h'
  obtain ⟨h1, h2⟩ := max_le_iff.mp h12
  obtain ⟨h3, h4⟩ := max_le_iff.mp h34
  have ha : a = (u.cA 0 a.re + u.cA 1 a.imI) + (u.cA 2 a.imJ + u.cA 3 a.imK) := by
    ext <;> simp [Su.cA]
  rw [ha]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (Submodule.mem_map_of_mem (u.mem_NE _ h1))
      (Submodule.mem_map_of_mem (u.mem_NE _ h2)))
    (Submodule.add_mem_sup (Submodule.mem_map_of_mem (u.mem_NE _ h3))
      (Submodule.mem_map_of_mem (u.mem_NE _ h4)))

def sq_exp_le {g : ℤᵐ⁰} (h : g ^ 2 * exp (-1 : ℤ) ≤ 1) : g ≤ 1 := by
  by_cases h0 : g = 0
  · rw [h0]; exact zero_le'
  have hl := log_mul (pow_ne_zero 2 h0) (exp_ne_zero (a := (-1 : ℤ)))
  rw [log_pow, log_exp] at hl
  have h1 : g ^ 2 * exp (-1 : ℤ) ≤ exp (0 : ℤ) := h
  rw [le_exp_iff (mul_ne_zero (pow_ne_zero 2 h0) exp_ne_zero), hl] at h1
  have h2 : g ≤ exp (0 : ℤ) := (le_exp_iff h0 0).mpr (by simp at h1; omega)
  exact h2

def sq_le {g : ℤᵐ⁰} (h : g ^ 2 ≤ 1) : g ≤ 1 := by
  by_contra hc
  exact absurd h (not_le.mpr (one_lt_pow₀ (not_le.mp hc) two_ne_zero))

def Su.mem_ND (u : Su R K E) (d : u.D) (h : u.td.val d ≤ 1) : d ∈ u.ND := by
  have h' : max (u.wQ (d.1 0 0) ^ 2) (u.wQ (d.1 1 0) ^ 2 * exp (-1 : ℤ)) ≤ 1 := h
  obtain ⟨h1, h2⟩ := max_le_iff.mp h'
  have hd : d = u.td.equiv.symm (d.1 0 0, 0) + u.td.equiv.symm (0, d.1 1 0) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact (u.td.equiv.symm_apply_apply d).symm
  rw [hd]
  exact Submodule.add_mem_sup
    (Submodule.mem_map_of_mem (f := (u.td.equiv.symm.toLinearMap.comp
      (LinearMap.inl K u.Q u.Q)).restrictScalars R) (u.mem_NQ _ (sq_le h1)))
    (Submodule.mem_map_of_mem (f := (u.td.equiv.symm.toLinearMap.comp
      (LinearMap.inr K u.Q u.Q)).restrictScalars R) (u.mem_NQ _ (sq_exp_le h2)))

def Su.val_R (u : Su R K E) (r : R) : u.td.val (algebraMap R u.D r) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply R K u.D, u.val_alg]
  exact pow_le_one' (u.wR r) 2

def Su.val_ϖ (u : Su R K E) : u.td.val (algebraMap R u.D u.ϖ) = exp (-2 : ℤ) := by
  rw [IsScalarTower.algebraMap_apply R K u.D, u.val_alg, u.wϖ, ← WithZero.exp_nsmul]; rfl

def Su.right_fails (u : Su R K E) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
    (L : Type) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] (f : L →ₐ[K] u.D) (hTR : TotallyRamified R L) :
    Module.finrank K L ≤ 2 := by
  haveI := u.td.isDomain
  exact finrank_le_two_of_TR (R := R) (K := K) (D := u.D) u.td.val u.ϖ u.hϖ u.val_R u.val_ϖ u.ND
    u.ND_fg u.mem_ND L f hTR

end OMA.Aux2402
end GenPart

section LeftPart
open WithZero Polynomial
open OMA.S_arxiv_2402_10829 (TotallyRamified)
namespace OMA.Aux2402

def int_le {R L : Type} [CommRing R] [Field L] [Algebra R L] (w : Valuation L ℤᵐ⁰)
    (hw1 : ∀ r : R, w (algebraMap R L r) ≤ 1) (x : L) (hx : IsIntegral R x) : w x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨n, hnd⟩ : ∃ n, n = p.natDegree := ⟨_, rfl⟩
  have hsum := hp.as_sum
  rw [hsum] at hpx
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpx
  rw [← hnd] at hpx
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have hxpow : x ^ n = -∑ i ∈ Finset.range n, algebraMap R L (p.coeff i) * x ^ i :=
    eq_neg_of_add_eq_zero_left hpx
  have hle : w (x ^ n) ≤ w x ^ (n - 1) := by
    rw [hxpow, Valuation.map_neg]
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    calc w (algebraMap R L (p.coeff i)) * w x ^ i ≤ 1 * w x ^ i := by gcongr; exact hw1 _
      _ = w x ^ i := one_mul _
      _ ≤ w x ^ (n - 1) := pow_le_pow_right₀ hgt.le (by simp at hi; omega)
  rw [map_pow] at hle
  have : w x ^ (n - 1) < w x ^ n := pow_lt_pow_right₀ hgt (by omega)
  exact absurd hle (not_le.mpr this)

variable {R K E : Type} [CommRing R] [Field K] [Field E] [Algebra R K] [Algebra K E]

noncomputable abbrev Su.f (u : Su R K E) : K[X] := X ^ 2 - C u.τ

def Su.irr (u : Su R K E) : Irreducible u.f := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have h : u.w (algebraMap K E b) ^ 2 = 1 ^ 2 * exp (-1 : ℤ) := by
    rw [← map_pow, ← map_pow, hb, one_pow, one_mul]; exact u.wϖ
  exact one_ne_zero (parity0 h).2

noncomputable def Su.j (u : Su R K E) : u.D := u.td.equiv.symm (0, 1)

def Su.j_sq (u : Su R K E) : u.j * u.j = algebraMap K u.D u.τ := by
  symm
  apply u.td.eq_alg
  · rw [TD.mul00]
    show (0 : u.Q) * 0 + u.td.σ 1 * u.td.t * 1 = _
    rw [map_one, one_mul, mul_one, mul_zero, zero_add]; rfl
  · rw [TD.mul10]
    show (1 : u.Q) * 0 + u.td.σ 0 * 1 = 0
    rw [map_zero, mul_zero, zero_mul, add_zero]

noncomputable def Su.J (u : Su R K E) : AdjoinRoot u.f →ₐ[K] u.D :=
  Ideal.Quotient.liftₐ (Ideal.span {u.f}) (aeval u.j) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_sub, map_pow, aeval_X, aeval_C, pow_two, u.j_sq, sub_self, zero_mul])

def Su.J_mk (u : Su R K E) (p : K[X]) : u.J (AdjoinRoot.mk u.f p) = aeval u.j p := rfl

def Su.repr (u : Su R K E) (x : AdjoinRoot u.f) :
    ∃ a b : K, x = AdjoinRoot.mk u.f (C b * X + C a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hm : u.f.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdeg : (p %ₘ u.f).natDegree ≤ 1 := by
    have h1 := natDegree_modByMonic_lt p hm (by
      intro h; have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this; omega)
    rw [natDegree_X_pow_sub_C] at h1; omega
  obtain ⟨b, a, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  refine ⟨a, b, ?_⟩
  rw [← hab, AdjoinRoot.mk_eq_mk]
  exact ⟨p /ₘ u.f, by rw [sub_eq_iff_eq_add, add_comm]; exact (modByMonic_add_div p u.f).symm⟩

def Su.valJ (u : Su R K E) (a b : K) :
    u.td.val (u.J (AdjoinRoot.mk u.f (C b * X + C a))) =
      max (u.w (algebraMap K E a) ^ 2) (u.w (algebraMap K E b) ^ 2 * exp (-1 : ℤ)) := by
  have h : u.J (AdjoinRoot.mk u.f (C b * X + C a)) =
      u.td.equiv.symm (algebraMap K u.Q a, algebraMap K u.Q b) := by
    rw [u.J_mk, map_add, map_mul, aeval_C, aeval_C, aeval_X, ← Algebra.smul_def]
    apply u.td.equiv.injective
    rw [LinearEquiv.apply_symm_apply, map_add, map_smul]
    refine Prod.ext ?_ ?_
    · show b • (0 : u.Q) + algebraMap K u.Q a = _
      rw [smul_zero, zero_add]
    · show b • (1 : u.Q) + (0 : u.Q) = _
      rw [add_zero]; exact (Algebra.algebraMap_eq_smul_one b).symm
  rw [h, u.val_mk, u.algQ, u.algQ, u.wQ_coe, u.wQ_coe]

def Su.TR (u : Su R K E) [Fact (Irreducible u.f)] : TotallyRamified R (AdjoinRoot u.f) := by
  intro x hx
  let w : Valuation (AdjoinRoot u.f) ℤᵐ⁰ := u.td.val.comap (u.J : AdjoinRoot u.f →+* u.D)
  have hwmk : ∀ a b : K, w (AdjoinRoot.mk u.f (C b * X + C a)) =
      max (u.w (algebraMap K E a) ^ 2) (u.w (algebraMap K E b) ^ 2 * exp (-1 : ℤ)) := u.valJ
  have hR : ∀ r : R, algebraMap R (AdjoinRoot u.f) r =
      AdjoinRoot.mk u.f (C 0 * X + C (algebraMap R K r)) := fun r => by
    rw [C_0, zero_mul, zero_add]; rfl
  have hw1 : ∀ r : R, w (algebraMap R (AdjoinRoot u.f) r) ≤ 1 := fun r => by
    rw [hR, hwmk]
    refine max_le (pow_le_one' (u.wR r) 2) ?_
    simp
  have hwx := int_le w hw1 x hx
  obtain ⟨a, b, rfl⟩ := u.repr x
  rw [hwmk] at hwx
  obtain ⟨h1, h2⟩ := max_le_iff.mp hwx
  obtain ⟨r, hr⟩ := u.Rw a (sq_le h1)
  have hd : AdjoinRoot.mk u.f (C b * X + C a) - algebraMap R (AdjoinRoot u.f) r =
      AdjoinRoot.mk u.f (C b * X + C 0) := by
    rw [hR, hr, ← map_sub]; congr 1; simp
  refine ⟨r, ?_⟩
  rw [hd]
  set y := AdjoinRoot.mk u.f (C b * X + C 0) with hy
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  right
  intro hint
  have h3 := int_le w hw1 _ hint
  have hwy : w y = u.w (algebraMap K E b) ^ 2 * exp (-1 : ℤ) := by
    rw [hy, hwmk]; simp
  have h4 : w y ≠ 1 := fun h => by
    rw [hwy] at h
    have : (1 : ℤᵐ⁰) ^ 2 = u.w (algebraMap K E b) ^ 2 * exp (-1 : ℤ) := by rw [h, one_pow]
    exact one_ne_zero (parity0 this).1
  have h5 : w y ≤ 1 := by rw [hwy]; exact h2
  have h6 : w y * w y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
  have h7 : w y < 1 := lt_of_le_of_ne h5 h4
  have h8 : w y * w y⁻¹ < 1 := lt_of_le_of_lt (mul_le_mul' le_rfl h3) (by rw [mul_one]; exact h7)
  exact absurd h6 h8.ne

end OMA.Aux2402
end LeftPart
section PsPart
open PowerSeries

namespace OMA.Aux2402
variable {k : Type} [Field k]

def coeff_eq_of_smodeq {f g : k⟦X⟧} {n : ℕ}
    (h : f ≡ g [SMOD (Ideal.span {(X : k⟦X⟧)}) ^ n • (⊤ : Submodule k⟦X⟧ k⟦X⟧)])
    (i : ℕ) (hi : i < n) : coeff i f = coeff i g := by
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Ideal.span_singleton_pow] at h
  rw [Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have := congrArg (coeff i) hc
  rw [map_sub, coeff_X_pow_mul'] at this
  rw [if_neg (by omega)] at this
  exact sub_eq_zero.mp this

instance isAdicComplete_X : IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧ where
  haus' := by
    intro f hf
    rw [maximalIdeal_eq_span_X] at hf
    ext i
    have := coeff_eq_of_smodeq (hf (i+1)) i (by omega)
    simpa using this
  prec' := by
    intro f hf
    refine ⟨PowerSeries.mk fun i => coeff i (f (i+1)), ?_⟩
    intro n
    rw [maximalIdeal_eq_span_X] at hf ⊢
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Ideal.span_singleton_pow]
    rw [Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, coeff_mk, sub_eq_zero]
    rcases le_total (i+1) n with h | h
    · exact (coeff_eq_of_smodeq (hf h) i (by omega)).symm
    · exact coeff_eq_of_smodeq (hf h) i hi
end OMA.Aux2402
end PsPart
section LexPart
open HahnSeries

namespace OMA.Aux2402

abbrev G2 := Lex (ℤ × ℤ)

def lex_delta_lt (g : G2) (hg : 0 < g) : toLex ((0 : ℤ), (1 : ℤ)) < 2 • g := by
  obtain ⟨⟨g1, g2⟩, rfl⟩ : ∃ p : ℤ × ℤ, toLex p = g := ⟨ofLex g, rfl⟩
  have h0 : (0 : G2) = toLex ((0 : ℤ), (0 : ℤ)) := rfl
  rw [h0, Prod.Lex.toLex_lt_toLex] at hg
  have : 2 • toLex (g1, g2) = toLex (2 * g1, 2 * g2) := by
    rw [two_nsmul, two_mul, two_mul]; rfl
  rw [this, Prod.Lex.toLex_lt_toLex]
  omega

/-- first coordinate of a lex value -/
def fst2 (g : G2) : ℤ := (ofLex g).1

def fst2_add (g h : G2) : fst2 (g + h) = fst2 g + fst2 h := rfl
def fst2_neg (g : G2) : fst2 (-g) = - fst2 g := rfl

variable {F : Type} [Field F]

noncomputable def N0 (a b : HahnSeries G2 F) : HahnSeries G2 F :=
  a ^ 2 + a * b + single (-toLex ((0 : ℤ), (1 : ℤ))) 1 * b ^ 2

def N0_order (a b : HahnSeries G2 F) (h : a ≠ 0 ∨ b ≠ 0) :
    N0 a b ≠ 0 ∧ Even (fst2 (N0 a b).order) := by
  set δ : G2 := toLex ((0 : ℤ), (1 : ℤ))
  have hδ : 0 < δ := by
    show toLex ((0 : ℤ), (0 : ℤ)) < toLex ((0 : ℤ), (1 : ℤ))
    rw [Prod.Lex.toLex_lt_toLex]; omega
  have hs : (single (-δ) (1 : F)).orderTop = ((-δ : G2) : WithTop G2) := orderTop_single one_ne_zero
  have hsne : (single (-δ) (1 : F)) ≠ 0 := by simp
  -- generic: if x ≠ 0 and orderTop x = g then order x = g
  have ord_of : ∀ x : HahnSeries G2 F, ∀ g : G2, x.orderTop = g → x ≠ 0 ∧ x.order = g := by
    intro x g hx
    have hx0 : x ≠ 0 := by intro h0; rw [h0, orderTop_zero] at hx; exact WithTop.top_ne_coe hx
    refine ⟨hx0, ?_⟩
    rw [orderTop_of_ne_zero hx0] at hx
    rw [order_of_ne hx0]
    exact WithTop.coe_injective hx
  by_cases hb : b = 0
  · have ha : a ≠ 0 := h.resolve_right (by simpa using hb)
    have e : N0 a b = a ^ 2 := by simp [N0, hb]
    rw [e]
    refine ⟨pow_ne_zero _ ha, ?_⟩
    rw [pow_two, order_mul ha ha, fst2_add]; exact ⟨_, rfl⟩
  have hoa_b : b.orderTop = (b.order : WithTop G2) := by rw [orderTop_of_ne_zero hb, order_of_ne hb]
  by_cases ha : a = 0
  · have e : N0 a b = single (-δ) 1 * b ^ 2 := by simp [N0, ha, δ]
    rw [e]
    refine ⟨mul_ne_zero hsne (pow_ne_zero _ hb), ?_⟩
    rw [order_mul hsne (pow_ne_zero _ hb), pow_two, order_mul hb hb, order_single one_ne_zero,
      fst2_add, fst2_add, fst2_neg]
    exact ⟨fst2 b.order, by simp [fst2, δ]⟩
  have hoa : a.orderTop = (a.order : WithTop G2) := by rw [orderTop_of_ne_zero ha, order_of_ne ha]
  have e1 : (a ^ 2).orderTop = ((a.order + a.order : G2) : WithTop G2) := by
    rw [pow_two, orderTop_mul, hoa]; rfl
  have e2 : (a * b).orderTop = ((a.order + b.order : G2) : WithTop G2) := by
    rw [orderTop_mul, hoa, hoa_b]; rfl
  have e3 : (single (-δ) (1 : F) * b ^ 2).orderTop =
      ((-δ + (b.order + b.order) : G2) : WithTop G2) := by
    rw [orderTop_mul, pow_two, orderTop_mul, hs, hoa_b]; rfl
  rcases le_or_gt b.order a.order with hle | hlt
  · have h12 : ((-δ + (b.order + b.order) : G2) : WithTop G2) < (a ^ 2 + a * b).orderTop := by
      refine lt_of_lt_of_le ?_ min_orderTop_le_orderTop_add
      rw [e1, e2, lt_min_iff]
      constructor <;> refine WithTop.coe_lt_coe.mpr ?_
      · have : b.order + b.order ≤ a.order + a.order := add_le_add hle hle
        calc -δ + (b.order + b.order) < b.order + b.order := by
              rw [neg_add_lt_iff_lt_add]; exact lt_add_of_pos_left _ hδ
          _ ≤ _ := this
      · have : b.order + b.order ≤ a.order + b.order := add_le_add hle le_rfl
        calc -δ + (b.order + b.order) < b.order + b.order := by
              rw [neg_add_lt_iff_lt_add]; exact lt_add_of_pos_left _ hδ
          _ ≤ _ := this
    have := orderTop_add_eq_right (x := a ^ 2 + a * b) (y := single (-δ) (1 : F) * b ^ 2)
      (by rw [e3]; exact h12)
    rw [e3] at this
    obtain ⟨hne, hord⟩ := ord_of _ _ this
    refine ⟨hne, ?_⟩
    rw [show N0 a b = a ^ 2 + a * b + single (-δ) 1 * b ^ 2 from rfl, hord, fst2_add, fst2_add,
      fst2_neg]
    exact ⟨fst2 b.order, by simp [fst2, δ]⟩
  · have h1 : (a ^ 2).orderTop < (a * b).orderTop := by
      rw [e1, e2]; exact WithTop.coe_lt_coe.mpr (add_lt_add_of_le_of_lt le_rfl hlt)
    have h2 : (a ^ 2 + a * b).orderTop = ((a.order + a.order : G2) : WithTop G2) := by
      rw [orderTop_add_eq_left h1, e1]
    have h3 : (a ^ 2 + a * b).orderTop < (single (-δ) (1 : F) * b ^ 2).orderTop := by
      rw [h2, e3]; refine WithTop.coe_lt_coe.mpr ?_
      have hg := lex_delta_lt (b.order - a.order) (sub_pos.mpr hlt)
      rw [two_nsmul] at hg
      have : a.order + a.order + δ < b.order + b.order := by
        have := add_lt_add_left hg (a.order + a.order)
        convert this using 1 <;> abel
      calc a.order + a.order = (a.order + a.order + δ) - δ := by abel
        _ < (b.order + b.order) - δ := sub_lt_sub_right this _
        _ = -δ + (b.order + b.order) := by abel
    have := orderTop_add_eq_left h3
    rw [h2] at this
    obtain ⟨hne, hord⟩ := ord_of _ _ this
    refine ⟨hne, ?_⟩
    rw [show N0 a b = a ^ 2 + a * b + single (-δ) 1 * b ^ 2 from rfl, hord, fst2_add]
    exact ⟨_, rfl⟩


def add_ne_zero_of_order_ne {x y : HahnSeries G2 F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.order ≠ y.order) : x + y ≠ 0 := by
  have hx' : x.orderTop = x.order := by rw [orderTop_of_ne_zero hx, order_of_ne hx]
  have hy' : y.orderTop = y.order := by rw [orderTop_of_ne_zero hy, order_of_ne hy]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have := orderTop_add_eq_left (x := x) (y := y) (by rw [hx', hy']; exact WithTop.coe_lt_coe.mpr hlt)
    intro h0; rw [h0, orderTop_zero, hx'] at this; exact WithTop.top_ne_coe this
  · have := orderTop_add_eq_right (x := x) (y := y) (by rw [hx', hy']; exact WithTop.coe_lt_coe.mpr hlt)
    intro h0; rw [h0, orderTop_zero, hy'] at this; exact WithTop.top_ne_coe this

def Q4_ne (x0 x1 x2 x3 : HahnSeries G2 F) (h : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0) :
    N0 x0 x1 + single (toLex ((1 : ℤ), (0 : ℤ))) 1 * N0 x2 x3 ≠ 0 := by
  have hsne : (single (toLex ((1 : ℤ), (0 : ℤ))) (1 : F)) ≠ 0 := by simp
  by_cases h01 : x0 = 0 ∧ x1 = 0
  · have h23 : x2 ≠ 0 ∨ x3 ≠ 0 := by tauto
    have hN0 : N0 x0 x1 = 0 := by simp [N0, h01.1, h01.2]
    rw [hN0, zero_add]
    exact mul_ne_zero hsne (N0_order x2 x3 h23).1
  have h01' : x0 ≠ 0 ∨ x1 ≠ 0 := by tauto
  obtain ⟨hA, hAe⟩ := N0_order x0 x1 h01'
  by_cases h23 : x2 = 0 ∧ x3 = 0
  · have hN0 : N0 x2 x3 = 0 := by simp [N0, h23.1, h23.2]
    rw [hN0, mul_zero, add_zero]; exact hA
  have h23' : x2 ≠ 0 ∨ x3 ≠ 0 := by tauto
  obtain ⟨hB, hBe⟩ := N0_order x2 x3 h23'
  apply add_ne_zero_of_order_ne hA (mul_ne_zero hsne hB)
  intro heq
  rw [order_mul hsne hB, order_single one_ne_zero] at heq
  have := congrArg fst2 heq
  rw [fst2_add] at this
  have h1 : fst2 (toLex ((1 : ℤ), (0 : ℤ))) = 1 := rfl
  rw [h1] at this
  obtain ⟨r, hr⟩ := hAe
  obtain ⟨r', hr'⟩ := hBe
  omega

end OMA.Aux2402
end LexPart

section DevPart
open Polynomial

namespace OMA.Aux2402

noncomputable abbrev pF4 : (ZMod 2)[X] := X ^ 2 + X + 1

def pF4_irr : Irreducible pF4 := by
  have hdeg : pF4.natDegree = 2 := by
    unfold pF4; compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hdeg]; norm_num
  · intro x hx
    rw [IsRoot, pF4, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    revert hx; revert x; decide

instance : Fact (Irreducible pF4) := ⟨pF4_irr⟩

abbrev F4 := AdjoinRoot pF4

noncomputable instance : Field F4 := AdjoinRoot.instField

def pF4_monic : pF4.Monic := by unfold pF4; monicity!

def root_sq : (AdjoinRoot.root pF4) ^ 2 = AdjoinRoot.root pF4 + 1 := by
  have h := AdjoinRoot.eval₂_root pF4
  simp only [pF4, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  have h2 : (2 : F4) = 0 := by
    have := map_ofNat (algebraMap (ZMod 2) F4) 2
    rw [← this, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  linear_combination h - (AdjoinRoot.root pF4 + 1) * h2


def pF4_natDegree : pF4.natDegree = 2 := by unfold pF4; compute_degree!

noncomputable def bF4 : Module.Basis (Fin 2) (ZMod 2) F4 :=
  (AdjoinRoot.powerBasis' pF4_monic).basis.reindex (finCongr pF4_natDegree)

def bF4_apply (i : Fin 2) : bF4 i = (AdjoinRoot.root pF4) ^ (i : ℕ) := by
  rw [bF4, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

noncomputable def σF4 : F4 →+* F4 :=
  (AdjoinRoot.lift (algebraMap (ZMod 2) F4) (AdjoinRoot.root pF4 + 1) (by
    simp only [pF4, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    have h2 : (2 : F4) = 0 := by
      have := map_ofNat (algebraMap (ZMod 2) F4) 2
      rw [← this, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
    linear_combination root_sq + (2 * AdjoinRoot.root pF4 + 2) * h2))

def σF4_root : σF4 (AdjoinRoot.root pF4) = AdjoinRoot.root pF4 + 1 := by
  simp [σF4]

def σF4_alg (a : ZMod 2) : σF4 (algebraMap (ZMod 2) F4 a) = algebraMap (ZMod 2) F4 a := by
  simp [σF4]

variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- coefficientwise ring hom on Hahn series -/
noncomputable def lsMap {A B : Type} [Field A] [Field B] (f : A →+* B) :
    HahnSeries Γ A →+* HahnSeries Γ B where
  toFun x := x.map f
  map_one' := by ext n; by_cases h : n = 0 <;> simp [HahnSeries.coeff_one, h]
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] def lsMap_coeff {A B : Type} [Field A] [Field B] (f : A →+* B) (x : HahnSeries Γ A)
    (n : Γ) : (lsMap f x).coeff n = f (x.coeff n) := rfl

noncomputable def lsAdd {A B : Type} [Field A] [Field B] (f : A →+ B) :
    HahnSeries Γ A →+ HahnSeries Γ B where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] def lsAdd_coeff {A B : Type} [Field A] [Field B] (f : A →+ B) (x : HahnSeries Γ A)
    (n : Γ) : (lsAdd f x).coeff n = f (x.coeff n) := rfl

structure QD (k k' : Type) [Field k] [Field k'] where
  ι : k →+* k'
  ω : k'
  π1 : k' →+ k
  π2 : k' →+ k
  σ : k' →+* k'
  decomp : ∀ x, x = ι (π1 x) + ι (π2 x) * ω
  π1_ι : ∀ a b, π1 (ι a + ι b * ω) = a
  π2_ι : ∀ a b, π2 (ι a + ι b * ω) = b
  σι : ∀ a, σ (ι a) = ι a
  σω : σ ω = ω + 1

def coeff_mul_C {A : Type} [Field A] (x : HahnSeries Γ A) (w : A) (n : Γ) :
    (x * HahnSeries.C w).coeff n = x.coeff n * w := by
  rw [HahnSeries.C_apply, ← add_zero n, HahnSeries.coeff_mul_single_add, add_zero]

noncomputable def QD.lift (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {k k' : Type} [Field k] [Field k'] (q : QD k k') :
    QD (HahnSeries Γ k) (HahnSeries Γ k') where
  ι := lsMap q.ι
  ω := HahnSeries.C q.ω
  π1 := lsAdd q.π1
  π2 := lsAdd q.π2
  σ := lsMap q.σ
  decomp x := by
    ext n
    simp only [HahnSeries.coeff_add, coeff_mul_C, lsMap_coeff, lsAdd_coeff]
    exact q.decomp _
  π1_ι a b := by
    ext n
    simp only [lsAdd_coeff, HahnSeries.coeff_add, coeff_mul_C, lsMap_coeff]
    exact q.π1_ι _ _
  π2_ι a b := by
    ext n
    simp only [lsAdd_coeff, HahnSeries.coeff_add, coeff_mul_C, lsMap_coeff]
    exact q.π2_ι _ _
  σι a := by ext n; simp only [lsMap_coeff]; exact q.σι _
  σω := by
    ext n
    simp only [lsMap_coeff, HahnSeries.C_apply, HahnSeries.coeff_add, HahnSeries.coeff_single]
    by_cases h : n = 0
    · subst h; simp [q.σω]
    · simp [h, HahnSeries.coeff_one]


def F4_comb (a b : ZMod 2) : algebraMap (ZMod 2) F4 a + algebraMap (ZMod 2) F4 b *
    AdjoinRoot.root pF4 = a • bF4 0 + b • bF4 1 := by
  simp [bF4_apply, Algebra.smul_def]

noncomputable def qd0 : QD (ZMod 2) F4 where
  ι := algebraMap (ZMod 2) F4
  ω := AdjoinRoot.root pF4
  π1 := (bF4.coord 0).toAddMonoidHom
  π2 := (bF4.coord 1).toAddMonoidHom
  σ := σF4
  decomp x := by
    conv_lhs => rw [← bF4.sum_repr x]
    simp [Fin.sum_univ_two, bF4_apply, Algebra.smul_def]
  π1_ι a b := by
    rw [F4_comb]; simp
  π2_ι a b := by
    rw [F4_comb]; simp
  σι := σF4_alg
  σω := σF4_root


-- the tower: k = F2((G2)) carries u = single (0,1) and s = single (1,0); K = k((t))
abbrev kk := HahnSeries G2 (ZMod 2)
abbrev kk' := HahnSeries G2 F4
abbrev KK := LaurentSeries kk
abbrev EE := LaurentSeries kk'
noncomputable def qd2 : QD kk kk' := qd0.lift G2
noncomputable def qd3 : QD KK EE := qd2.lift ℤ

noncomputable instance : Algebra KK EE := qd3.ι.toAlgebra

noncomputable def c1E : EE := HahnSeries.C (HahnSeries.single (-toLex ((0 : ℤ), (1 : ℤ))) 1)
noncomputable def sE : EE := HahnSeries.C (HahnSeries.single (toLex ((1 : ℤ), (0 : ℤ))) 1)

def two_F4 : (2 : F4) = 0 := by
  have := map_ofNat (algebraMap (ZMod 2) F4) 2
  rw [← this, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

def two_HS {A : Type} [Field A] (h : (2 : A) = 0) : (2 : HahnSeries Γ A) = 0 := by
  rw [← map_ofNat (HahnSeries.C (Γ := Γ) (R := A)) 2, h, map_zero]

def two_EE : (2 : EE) = 0 := two_HS (two_HS two_F4)

end OMA.Aux2402
end DevPart

section GformPart
open HahnSeries LaurentSeries

namespace OMA.Aux2402

def exists_ps (F : Type) [Field F] (x : LaurentSeries F) (m : ℤ) (hm : x ≠ 0 → m ≤ x.order) :
    ∃ P : PowerSeries F, x = single m 1 * ofPowerSeries ℤ F P ∧
      (x ≠ 0 → x.order = m → PowerSeries.constantCoeff P ≠ 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], fun h => absurd hx h⟩
  have hk : 0 ≤ x.order - m := by have := hm hx; omega
  refine ⟨PowerSeries.X ^ (x.order - m).toNat * x.powerSeriesPart, ?_, ?_⟩
  · rw [map_mul, map_pow, ofPowerSeries_X, single_pow, ← mul_assoc, single_mul_single]
    simp only [nsmul_eq_mul, mul_one, one_pow]
    have : m + ((x.order - m).toNat : ℤ) = x.order := by omega
    rw [this, single_order_mul_powerSeriesPart]
  · intro _ hord
    have : (x.order - m).toNat = 0 := by omega
    rw [this, pow_zero, one_mul]
    have h0 := powerSeriesPart_coeff x 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    rw [h0]
    simp only [Nat.cast_zero, add_zero]
    exact fun h => hx (coeff_order_eq_zero.mp h)

def order_form (F : Type) [Field F] {n : ℕ} (c : Fin n → Fin n → F)
    (hc : ∀ x : Fin n → F, x ≠ 0 → ∑ i, ∑ j, c i j * x i * x j ≠ 0)
    (a : Fin n → LaurentSeries F) (m : ℤ) (hm : ∀ i, a i ≠ 0 → m ≤ (a i).order)
    (i0 : Fin n) (hi0 : a i0 ≠ 0) (hi0m : (a i0).order = m) :
    (∑ i, ∑ j, HahnSeries.C (c i j) * a i * a j) ≠ 0 ∧
      (∑ i, ∑ j, HahnSeries.C (c i j) * a i * a j).order = 2 * m := by
  choose P hP hP0 using fun i => exists_ps F (a i) m (hm i)
  set Q : PowerSeries F := ∑ i, ∑ j, PowerSeries.C (c i j) * P i * P j with hQ
  have hrepr : (∑ i, ∑ j, HahnSeries.C (c i j) * a i * a j) =
      single (2 * m) 1 * ofPowerSeries ℤ F Q := by
    have hs : (single (2 * m) (1 : F) : LaurentSeries F) = single m 1 * single m 1 := by
      rw [single_mul_single, one_mul, two_mul]
    rw [hs, hQ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP i, hP j, map_mul, map_mul, ofPowerSeries_C]
    ring
  have hQ0 : PowerSeries.constantCoeff Q ≠ 0 := by
    rw [hQ, map_sum]
    simp only [map_sum, map_mul, PowerSeries.constantCoeff_C]
    apply hc
    intro h
    exact hP0 i0 hi0 hi0m (congrFun h i0)
  have hQne : Q ≠ 0 := by intro h; rw [h, map_zero] at hQ0; exact hQ0 rfl
  have hofne : ofPowerSeries ℤ F Q ≠ 0 := by
    intro h; exact hQne (ofPowerSeries_injective (by rw [h, map_zero]))
  have hord0 : (ofPowerSeries ℤ F Q).order = 0 := by
    apply le_antisymm
    · apply order_le_of_coeff_ne_zero
      have := coeff_coe_powerSeries Q 0
      simp only [Nat.cast_zero] at this
      rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hQ0
    · by_contra hneg
      push Not at hneg
      apply coeff_order_eq_zero.not.mpr hofne
      rw [ofPowerSeries_apply] at hneg ⊢
      rw [embDomain_of_notMem_range]
      simp only [Nat.castOrderEmbedding_apply, Set.mem_range, not_exists]
      intro k hk
      omega
  have hsne : (single (2 * m) (1 : F) : LaurentSeries F) ≠ 0 := by simp
  refine ⟨by rw [hrepr]; exact mul_ne_zero hsne hofne, ?_⟩
  rw [hrepr, order_mul hsne hofne, order_single one_ne_zero, hord0, add_zero]

end OMA.Aux2402
end GformPart

section ValPart
open WithZero

namespace OMA.Aux2402

noncomputable def φ : WithTop ℤ → ℤᵐ⁰
  | ⊤ => 0
  | (n : ℤ) => exp (-n)

@[simp] def φ_top : φ ⊤ = 0 := rfl
@[simp] def φ_coe (n : ℤ) : φ n = exp (-n) := rfl

def φ_add (a b : WithTop ℤ) : φ (a + b) = φ a * φ b := by
  induction a with
  | top => simp
  | coe a =>
    induction b with
    | top => simp
    | coe b => rw [← WithTop.coe_add, φ_coe, φ_coe, φ_coe, ← exp_add]; congr 1; ring

def φ_le_iff (a b : WithTop ℤ) : φ a ≤ φ b ↔ b ≤ a := by
  induction a with
  | top => simp
  | coe a =>
    induction b with
    | top => simp
    | coe b => rw [φ_coe, φ_coe, exp_le_exp, WithTop.coe_le_coe]; omega

def φ_min (a b : WithTop ℤ) : φ (min a b) = max (φ a) (φ b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left ((φ_le_iff _ _).mpr h)]
  · rw [min_eq_right h, max_eq_right ((φ_le_iff _ _).mpr h)]

def φ_eq_zero (a : WithTop ℤ) : φ a = 0 ↔ a = ⊤ := by
  induction a with
  | top => simp
  | coe a => simp

variable {F : Type} [Field F]

/-- t-adic valuation of a Laurent series, value exp (-order) -/
noncomputable def wL : Valuation (LaurentSeries F) ℤᵐ⁰ where
  toFun x := φ x.orderTop
  map_zero' := by simp
  map_one' := by rw [HahnSeries.orderTop_one]; exact (φ_coe 0).trans (by simp)
  map_mul' x y := by rw [HahnSeries.orderTop_mul, φ_add]
  map_add_le_max' x y := by
    rw [← φ_min, φ_le_iff]
    exact HahnSeries.min_orderTop_le_orderTop_add

def wL_apply (x : LaurentSeries F) : wL x = φ x.orderTop := rfl

end OMA.Aux2402
end ValPart

section AParity
open HahnSeries WithZero
namespace OMA.Aux2402

noncomputable def ubar : kk' := single (-toLex ((0 : ℤ), (1 : ℤ))) 1
noncomputable def sbar : kk' := single (toLex ((1 : ℤ), (0 : ℤ))) 1

noncomputable def cM : Fin 4 → Fin 4 → kk' :=
  ![![1, 1, 0, 0], ![0, ubar, 0, 0], ![0, 0, sbar, sbar], ![0, 0, 0, sbar * ubar]]

def cM_form (x : Fin 4 → kk') : ∑ i, ∑ j, cM i j * x i * x j =
    N0 (x 0) (x 1) + sbar * N0 (x 2) (x 3) := by
  have hN : ∀ y z : kk', N0 y z = y ^ 2 + y * z + ubar * z ^ 2 := fun _ _ => rfl
  rw [hN, hN]
  simp only [Fin.sum_univ_four, cM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ, map_one, map_zero, map_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring

def cM_aniso (x : Fin 4 → kk') (hx : x ≠ 0) : ∑ i, ∑ j, cM i j * x i * x j ≠ 0 := by
  rw [cM_form]
  apply Q4_ne
  by_contra hc
  push Not at hc
  apply hx
  funext i
  fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

def form_key (x0 x1 x2 x3 : EE) : x0 ^ 2 + x0 * x1 + c1E * x1 ^ 2 + sE * (x2 ^ 2 + x2 * x3 + c1E * x3 ^ 2)
    = ∑ i, ∑ j, HahnSeries.C (cM i j) * ![x0, x1, x2, x3] i * ![x0, x1, x2, x3] j := by
  have h1 : c1E = HahnSeries.C ubar := rfl
  have h2 : sE = HahnSeries.C sbar := rfl
  rw [h1, h2]
  simp only [Fin.sum_univ_four, cM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ, map_one, map_zero, map_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring

def orderTop_lsMap {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {A B : Type} [Field A] [Field B] (f : A →+* B) (x : HahnSeries Γ A) :
    (lsMap f x).orderTop = x.orderTop := by
  apply le_antisymm
  · rw [le_orderTop_iff_forall]
    intro j hj
    have := coeff_eq_zero_of_lt_orderTop hj
    rw [lsMap_coeff] at this
    exact (map_eq_zero f).mp this
  · rw [le_orderTop_iff_forall]
    intro j hj
    rw [lsMap_coeff, coeff_eq_zero_of_lt_orderTop hj, map_zero]

noncomputable def σE : EE →+* EE := qd3.σ

def wL_σE (x : EE) : wL (σE x) = wL x := by
  rw [wL_apply, wL_apply]; exact congrArg φ (orderTop_lsMap _ x)

def lsMap_fix {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {A : Type} [Field A] (f : A →+* A) (x : HahnSeries Γ A)
    (h : ∀ n, f (x.coeff n) = x.coeff n) : lsMap f x = x := by
  ext n; exact h n

def σE_single_single (g : G2) (n : ℤ) :
    σE (single n (single g (1 : F4))) = single n (single g 1) := by
  apply lsMap_fix
  intro m
  rw [coeff_single]
  split_ifs
  · apply lsMap_fix
    intro m'
    rw [coeff_single]
    split_ifs
    · exact map_one _
    · exact map_zero _
  · exact map_zero _

def σE_c1E : σE c1E = c1E := by
  have := σE_single_single (-toLex ((0 : ℤ), (1 : ℤ))) 0
  simpa [c1E, HahnSeries.C_apply] using this

def σE_sE : σE sE = sE := by
  have := σE_single_single (toLex ((1 : ℤ), (0 : ℤ))) 0
  simpa [sE, HahnSeries.C_apply] using this


def wL_form (a b c d : EE) : wL (a ^ 2 + a * b + c1E * b ^ 2 + sE * (c ^ 2 + c * d + c1E * d ^ 2)) =
    (max (max (wL a) (wL b)) (max (wL c) (wL d))) ^ 2 := by
  classical
  rw [form_key]
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → EE, x = ![a, b, c, d] := ⟨_, rfl⟩
  have x0 : a = x 0 := by rw [hx]; rfl
  have x1 : b = x 1 := by rw [hx]; rfl
  have x2 : c = x 2 := by rw [hx]; rfl
  have x3 : d = x 3 := by rw [hx]; rfl
  rw [← hx, x0, x1, x2, x3]
  clear hx x0 x1 x2 x3
  have wM : ∀ g : ℤᵐ⁰, (∀ i, wL (x i) ≤ g) → (∃ i, wL (x i) = g) →
      max (max (wL (x 0)) (wL (x 1))) (max (wL (x 2)) (wL (x 3))) = g := by
    intro g hle ⟨i0, heq⟩
    apply le_antisymm
    · exact max_le (max_le (hle 0) (hle 1)) (max_le (hle 2) (hle 3))
    · rw [← heq]
      fin_cases i0
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases ha : x = 0
  · have hz : ∀ i, x i = 0 := fun i => by rw [ha]; rfl
    rw [wM 0 (fun i => by rw [hz i, map_zero]) ⟨0, by rw [hz 0, map_zero]⟩]
    simp [hz]
  have hne : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    apply ha; funext i; simpa using hc (Finset.mem_univ i)
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ (fun i => (x i).order) hne
  have hi0' : x i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
  have hm : ∀ i, x i ≠ 0 → (x i0).order ≤ (x i).order := fun i hi =>
    hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨hQ, hQo⟩ := order_form kk' cM cM_aniso x (x i0).order hm i0 hi0' rfl
  have hot : ∀ y : EE, y ≠ 0 → wL y = exp (-y.order) := fun y hy => by
    rw [wL_apply, HahnSeries.orderTop_of_ne_zero hy, ← HahnSeries.order_of_ne hy]; rfl
  rw [wM (exp (-(x i0).order)) (fun i => by
    by_cases hi : x i = 0
    · rw [hi, map_zero]; exact zero_le'
    · rw [hot _ hi, exp_le_exp]; have := hm i hi; omega) ⟨i0, hot _ hi0'⟩, hot _ hQ, hQo,
    ← WithZero.exp_nsmul]
  congr 1; simp

abbrev RR := PowerSeries kk

def wL_ι (x : KK) : wL (qd3.ι x) = wL x := by
  rw [wL_apply, wL_apply]; exact congrArg φ (orderTop_lsMap _ x)

def wL_ps (r : RR) : wL (algebraMap RR KK r) ≤ 1 := by
  have h : (0 : WithTop ℤ) ≤ (algebraMap RR KK r).orderTop := by
    rw [le_orderTop_iff_forall]
    intro j hj
    have hj' : j < 0 := by exact_mod_cast hj
    show (ofPowerSeries ℤ kk r).coeff j = 0
    rw [ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    simp at hn
    omega
  rw [wL_apply]
  exact ((φ_le_iff _ 0).mpr h).trans (by rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, φ_coe]; simp)

def ps_of_wL (x : KK) (h : wL x ≤ 1) : ∃ r : RR, algebraMap RR KK r = x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  have hm : x ≠ 0 → (0 : ℤ) ≤ x.order := by
    intro _
    rw [wL_apply, HahnSeries.orderTop_of_ne_zero hx, ← HahnSeries.order_of_ne hx, φ_coe,
      ← exp_zero, exp_le_exp] at h
    omega
  obtain ⟨P, hP, -⟩ := exists_ps kk x 0 hm
  refine ⟨P, ?_⟩
  rw [hP]
  show ofPowerSeries ℤ kk P = _
  rw [show (single (0 : ℤ) (1 : kk) : LaurentSeries kk) = 1 from rfl, one_mul]

def wL_X : wL (algebraMap RR KK PowerSeries.X) = exp (-1 : ℤ) := by
  have : algebraMap RR KK PowerSeries.X = single 1 1 := ofPowerSeries_X
  rw [this, wL_apply, HahnSeries.orderTop_single one_ne_zero]; rfl

def wL_zero (x : EE) (h : wL x = 0) : x = 0 := by
  rw [wL_apply, φ_eq_zero] at h
  exact HahnSeries.orderTop_eq_top.mp h

def wL_map_le {A B : Type} [Field A] [Field B] (f : A →+ B) (x : LaurentSeries A) :
    wL (lsAdd f x : LaurentSeries B) ≤ wL x := by
  rw [wL_apply, wL_apply, φ_le_iff, le_orderTop_iff_forall]
  intro j hj
  rw [lsAdd_coeff, coeff_eq_zero_of_lt_orderTop hj, map_zero]

noncomputable instance algRE : Algebra RR EE := ((algebraMap KK EE).comp (algebraMap RR KK)).toAlgebra
instance towE : IsScalarTower RR KK EE := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable def su : Su RR KK EE where
  σ := qd3.σ
  ω := qd3.ω
  π1 := qd3.π1
  π2 := qd3.π2
  decomp := qd3.decomp
  π1_ι := qd3.π1_ι
  π2_ι := qd3.π2_ι
  σι := qd3.σι
  σω := qd3.σω
  two := two_EE
  w := wL
  w0 := wL_zero
  wσ := wL_σE
  c1 := c1E
  c3 := sE
  σc1 := σE_c1E
  σc3 := σE_sE
  form := wL_form
  ϖ := PowerSeries.X
  hϖ := PowerSeries.X_prime.irreducible
  wϖ := (wL_ι _).trans wL_X
  wR r := (wL_ι _).trans_le (wL_ps r)
  Rw x h := ps_of_wL x ((wL_ι x).symm.trans_le h)
  wπ1 x := (wL_ι _).trans_le (wL_map_le _ x)
  wπ2 x := (wL_ι _).trans_le (wL_map_le _ x)

end OMA.Aux2402
end AParity

section FinalPart
open Polynomial
namespace OMA.Aux2402

variable {R K E : Type} [CommRing R] [Field K] [Field E] [Algebra R K] [Algebra K E]

def Su.char (u : Su R K E) : CharP K 2 := by
  have h2 : (2 : K) = 0 := by
    apply (algebraMap K E).injective
    rw [map_ofNat, map_zero]; exact u.two
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2

def Su.pi (u : Su R K E) [Fact (Irreducible u.f)] : IsPurelyInseparable K (AdjoinRoot u.f) := by
  haveI := u.char
  haveI : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [isPurelyInseparable_iff_pow_mem K 2]
  intro x
  obtain ⟨a, b, rfl⟩ := u.repr x
  refine ⟨1, a ^ 2 + b ^ 2 * u.τ, ?_⟩
  show AdjoinRoot.mk u.f (C (a ^ 2 + b ^ 2 * u.τ)) = _
  rw [pow_one, ← map_pow, AdjoinRoot.mk_eq_mk]
  refine ⟨- C b ^ 2, ?_⟩
  have h2 : (2 : K[X]) = 0 := by
    rw [← map_ofNat C 2, CharTwo.two_eq_zero, C_0]
  simp only [map_add, map_mul, map_pow]
  linear_combination (- (C a * C b * X)) * h2

def Su.rankL (u : Su R K E) [Fact (Irreducible u.f)] :
    FiniteDimensional K (AdjoinRoot u.f) ∧ Module.finrank K (AdjoinRoot u.f) = 2 := by
  have h := (AdjoinRoot.powerBasis u.irr.ne_zero)
  refine ⟨(AdjoinRoot.powerBasis u.irr.ne_zero).finite, ?_⟩
  rw [(AdjoinRoot.powerBasis u.irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_pow_sub_C]

def Su.contra (u : Su R K E) [Algebra R E] [IsScalarTower R K E] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsFractionRing R K] : ¬ (type_of% @OMA.S_arxiv_2402_10829.main) := by
  intro h
  haveI := u.char
  haveI := u.td.isDomain
  haveI := u.finD
  haveI := u.central
  letI : DivisionRing u.D := divisionRingOfFiniteDimensional K u.D
  haveI : Fact (Irreducible u.f) := ⟨u.irr⟩
  have h1 := h 2 R K u.D 2 two_pos u.rankD
  obtain ⟨L, i1, i2, i3, i4, f, hfin, hrank, -, -, hTR⟩ := h1.mp
    ⟨AdjoinRoot u.f, inferInstance, inferInstance, inferInstance, inferInstance, u.J,
      u.rankL.1, by rw [u.rankL.2]; norm_num, u.pi, u.TR⟩
  have h2 := u.right_fails L f hTR
  rw [u.rankD] at hrank
  nlinarith

end OMA.Aux2402
end FinalPart

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_10829.main) := OMA.Aux2402.su.contra
