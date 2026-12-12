import OMAStatements.S_mo_503717
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow 503717

We disprove that $(A^+, (\varpi) A^+)$ is always topologically universally adhesive for an algebra
$A$ topologically of finite type over a $\varpi$-adically complete rank-one valuation ring
$(V, \varpi)$, even when $A$ is a $\varpi$-torsion-free reduced integral domain representing a
smooth one-dimensional affinoid disc:

1. Take the Archimedean (rank-one) dyadic value group $\Gamma = \mathbb{Z}[1/2] \le \mathbb{Q}$,
   the Hahn series field $K = \mathbb{Q}((t^{\Gamma}))$, its $\varpi$-adically complete rank-one
   valuation ring $V = \{f \in K \mid v(f) \ge 0\}$, and the pseudo-uniformizer $\varpi = t^1$.
2. Inside the Tate disc algebra
   $B = \{\sum_{n \ge 0} b_n X^n \in K[[X]] \mid v(b_n) + n/3 \to +\infty\}$ of radius
   $|\varpi|^{1/3}$, take the $\varpi$-adically complete subalgebra
   $A = \{b \in B \mid \forall n,\, v(b_n) + \lfloor n/3 \rfloor \ge 0\} \cong
   V\langle X, Y \rangle / (\varpi Y - X^3)$, which is topologically of finite type over $V$ (via
   $X \mapsto X$, $Y \mapsto \varpi^{-1} X^3$) with localization $A[1/\varpi] \cong B$.
3. By multiplicativity of the Gauss valuation $w(b) = \min_n (v(b_n) + n/3)$ on $B$, every element
   $g$ of the integral closure $B^+$ of $A$ in $B$ satisfies $w(g) \ge 0$; in particular
   $v(g_0) \ge 0$, and $v(g_1) > -1/3$ whenever $g_1 \ne 0$ because $-1/3 \notin \mathbb{Z}[1/2]$.
   Meanwhile, for every dyadic $q \in [0, 1/3)$, the element $z_q = t^{-q} X$ lies in $B^+$ (as
   $z_q^3 = t^{1 - 3q} Y \in A$) and satisfies $\varpi z_q = t^{1 - q} X \in X B^+$.
4. Thus the $(\varpi)$-torsion submodule of the cyclic $B^+$-module $M = B^+ / X B^+$ contains
   $[z_q]$ for all dyadic $q \in [0, 1/3)$, yet cannot be finitely generated over $B^+$ because any
   finite family of generators has $X^1$-coefficients bounded below in valuation by some
   $\mu > -1/3$, excluding $[z_q]$ whenever $-1/3 < -q < \mu$. Hence $(A^+, (\varpi) A^+)$ is not
   adhesive, so not universally adhesive and not topologically universally adhesive.
-/

namespace Mo503717

open OMA.S_mo_503717

/-! ### Section 1: The dyadic value group `Γ = ℤ[1/2] ≤ ℚ` and approximation of `1/3` -/

/-- The additive subgroup `ℤ[1/2] = {m / 2^k | k ∈ ℕ, m ∈ ℤ} ≤ ℚ`. -/
def dyadicSubgroup : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ (k : ℕ) (m : ℤ), q = (m : ℚ) / (2 : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
    refine ⟨k₁ + k₂, m₁ * (2 : ℤ) ^ k₂ + m₂ * (2 : ℤ) ^ k₁, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨k, m, rfl⟩
    exact ⟨k, -m, by push_cast; ring⟩

abbrev Γ : Type := dyadicSubgroup

instance instIsOrderedAddMonoidGamma : IsOrderedAddMonoid Γ where
  add_le_add_left _ _ hab c := add_le_add_left (α := ℚ) hab (c : ℚ)

lemma gamma_ofNat_mem (n : ℕ) : (n : ℚ) ∈ dyadicSubgroup :=
  ⟨0, (n : ℤ), by simp⟩

lemma gamma_ofInt_mem (z : ℤ) : (z : ℚ) ∈ dyadicSubgroup :=
  ⟨0, z, by simp⟩

def gammaNat (n : ℕ) : Γ := ⟨(n : ℚ), gamma_ofNat_mem n⟩

def gammaInt (z : ℤ) : Γ := ⟨(z : ℚ), gamma_ofInt_mem z⟩

lemma gammaNat_coe (n : ℕ) : ((gammaNat n : Γ) : ℚ) = (n : ℚ) := rfl

lemma gammaNat_zero : gammaNat 0 = 0 := Subtype.ext (by simp [gammaNat])

lemma gammaNat_add (m n : ℕ) : gammaNat (m + n) = gammaNat m + gammaNat n :=
  Subtype.ext (by simp [gammaNat, Nat.cast_add])

lemma dyadic_ne_neg_third (q : Γ) : (q : ℚ) ≠ -(1 / 3 : ℚ) := by
  rcases q with ⟨_, k, m, rfl⟩
  intro h
  have h2 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  have hq : (3 * m : ℚ) = -((2 : ℚ) ^ k) := by
    field_simp [h2] at h
    linarith
  have hz : (3 : ℤ) * m = -((2 : ℤ) ^ k) := by exact_mod_cast hq
  have hm_neg : m ≤ 0 := by
    have : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    linarith
  have hnat_eq : 2 ^ k = 3 * (-m).toNat := by
    have h1 : ((2 ^ k : ℕ) : ℤ) = (3 : ℤ) * ((-m).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by linarith)]; push_cast; linarith
    exact_mod_cast h1
  have hnat : 3 ∣ 2 ^ k := ⟨(-m).toNat, hnat_eq⟩
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hnat
  omega

lemma exists_dyadic_approx_third {μ : ℚ} (hμ : -(1 / 3 : ℚ) < μ) :
    ∃ q : Γ, (0 : ℚ) ≤ (q : ℚ) ∧ (q : ℚ) < (1 / 3 : ℚ) ∧ -(q : ℚ) < μ := by
  have hpos : (0 : ℚ) < μ + 1 / 3 := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℚ) / (2 : ℚ) ^ k < μ + 1 / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ + 1 / 3))
    refine ⟨N, ?_⟩
    have hNlt : (N : ℚ) < (2 : ℚ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    have hpow : 1 / (μ + 1 / 3) < (2 : ℚ) ^ N := hN.trans hNlt
    rw [div_lt_iff₀ hpos] at hpow
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let m : ℕ := 2 ^ k / 3
  refine ⟨⟨(m : ℚ) / (2 : ℚ) ^ k, ⟨k, (m : ℤ), by push_cast; rfl⟩⟩, by positivity, ?_, ?_⟩
  · have hnot : ¬ (3 ∣ 2 ^ k) := by
      intro hd
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
      omega
    have hlt_nat : 3 * m < 2 ^ k := by omega
    have hlt_q : (3 : ℚ) * (m : ℚ) < (2 : ℚ) ^ k := by exact_mod_cast hlt_nat
    change (m : ℚ) / (2 : ℚ) ^ k < 1 / 3
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hge_nat : 2 ^ k ≤ 3 * m + 2 := by omega
    have hge_q : ((2 : ℚ) ^ k) ≤ 3 * (m : ℚ) + 2 := by exact_mod_cast hge_nat
    have h2 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hdiff : (1 : ℚ) / 3 - (m : ℚ) / (2 : ℚ) ^ k < 1 / (2 : ℚ) ^ k := by
      have hnum : (2 : ℚ) ^ k - 3 * (m : ℚ) < 3 := by linarith
      calc (1 : ℚ) / 3 - (m : ℚ) / (2 : ℚ) ^ k
          = ((2 : ℚ) ^ k - 3 * (m : ℚ)) / (3 * (2 : ℚ) ^ k) := by field_simp
        _ < 3 / (3 * (2 : ℚ) ^ k) := div_lt_div_of_pos_right hnum (by positivity)
        _ = 1 / (2 : ℚ) ^ k := by field_simp
    change -((m : ℚ) / (2 : ℚ) ^ k) < μ
    linarith

/-! ### Section 2: The `ϖ`-adically complete rank-1 Hahn valuation ring `V` -/

abbrev K : Type := HahnSeries Γ ℚ

/-- Minimal support element `g ∈ Γ` of a nonzero Hahn series `f ∈ K`. -/
noncomputable def kord (f : K) : Γ :=
  @dite Γ (f = 0) (Classical.propDecidable _) (fun _ => 0)
    (fun hf => f.isWF_support.min (HahnSeries.support_nonempty_iff.mpr hf))

/-- Valuation `v(f) ∈ ℚ` of a nonzero Hahn series `f ∈ K` (its minimal support element). -/
noncomputable def kval (f : K) : ℚ := ((kord f : Γ) : ℚ)

lemma orderTop_eq_kord {f : K} (hf : f ≠ 0) : f.orderTop = (kord f : WithTop Γ) := by
  have hk : kord f = f.isWF_support.min (HahnSeries.support_nonempty_iff.mpr hf) := by
    unfold kord; exact dif_neg hf
  rw [hk]; exact HahnSeries.orderTop_of_ne_zero hf

lemma coeff_eq_zero_of_lt_orderTop {f : K} {q : Γ} (h : (q : WithTop Γ) < f.orderTop) :
    f.coeff q = 0 := by
  by_contra hne
  exact not_le_of_gt h (HahnSeries.orderTop_le_of_coeff_ne_zero hne)

lemma le_orderTop_iff_coeff {f : K} {g : Γ} :
    (g : WithTop Γ) ≤ f.orderTop ↔ ∀ q : Γ, q < g → f.coeff q = 0 := by
  constructor
  · intro h q hq
    exact coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hq).trans_le h)
  · intro h
    by_cases hf : f = 0
    · simp [hf]
    · rw [orderTop_eq_kord hf, WithTop.coe_le_coe]
      by_contra hlt
      have hk : kord f = f.isWF_support.min (HahnSeries.support_nonempty_iff.mpr hf) := by
        unfold kord; exact dif_neg hf
      have hmem : kord f ∈ f.support := hk ▸ f.isWF_support.min_mem _
      exact hmem (h (kord f) (lt_of_not_ge hlt))

lemma kval_mul {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    kval (f * g) = kval f + kval g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have h := HahnSeries.orderTop_mul f g
  rw [orderTop_eq_kord hfg, orderTop_eq_kord hf,
    orderTop_eq_kord hg, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
  exact congrArg (Subtype.val : Γ → ℚ) h

lemma kval_pow {f : K} (hf : f ≠ 0) (n : ℕ) :
    kval (f ^ n) = (n : ℚ) * kval f := by
  induction n with
  | zero =>
    have h : (1 : K).orderTop = 0 := HahnSeries.orderTop_one
    rw [orderTop_eq_kord one_ne_zero, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h
    simp [kval, h]
  | succ n ih =>
    rw [pow_succ, kval_mul (pow_ne_zero n hf) hf, ih]
    push_cast; ring

lemma kval_neg (f : K) : kval (-f) = kval f := by
  by_cases hf : f = 0
  · simp [hf]
  · have h : (-f).orderTop = f.orderTop := HahnSeries.orderTop_neg
    rw [orderTop_eq_kord (neg_ne_zero.mpr hf),
      orderTop_eq_kord hf, WithTop.coe_eq_coe] at h
    exact congrArg (Subtype.val : Γ → ℚ) h

lemma kval_add_ge {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (kval f) (kval g) ≤ kval (f + g) := by
  have h := HahnSeries.min_orderTop_le_orderTop_add (x := f) (y := g)
  rw [orderTop_eq_kord hf, orderTop_eq_kord hg,
    orderTop_eq_kord hfg, ← WithTop.coe_min, WithTop.coe_le_coe] at h
  exact h

lemma add_kval_eq_of_lt {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) (hlt : kval f < kval g) :
    f + g ≠ 0 ∧ kval (f + g) = kval f := by
  have hot : f.orderTop < g.orderTop := by
    rw [orderTop_eq_kord hf, orderTop_eq_kord hg, WithTop.coe_lt_coe]
    exact hlt
  have heq : (f + g).orderTop = f.orderTop := HahnSeries.orderTop_add_eq_left hot
  have hfg : f + g ≠ 0 := by
    intro hz
    rw [hz, HahnSeries.orderTop_zero, orderTop_eq_kord hf] at heq
    exact WithTop.top_ne_coe heq
  rw [orderTop_eq_kord hfg, orderTop_eq_kord hf,
    WithTop.coe_eq_coe] at heq
  exact ⟨hfg, congrArg (Subtype.val : Γ → ℚ) heq⟩

lemma finset_sum_kval_ge {ι : Type*} (s : Finset ι) (f : ι → K) (μ : ℚ)
    (h : ∀ i ∈ s, f i = 0 ∨ μ ≤ kval (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ μ ≤ kval (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rcases ha' with hfa | hfa
    · simpa [hfa] using hs'
    · rcases hs' with hfs | hfs
      · rw [hfs, add_zero]
        by_cases h0 : f a = 0
        · left; exact h0
        · right; exact hfa
      · by_cases hfa0 : f a = 0
        · rw [hfa0, zero_add]
          by_cases hs0 : (∑ i ∈ s, f i) = 0
          · left; exact hs0
          · right; exact hfs
        · by_cases hs0 : (∑ i ∈ s, f i) = 0
          · rw [hs0, add_zero]; right; exact hfa
          · by_cases hsum : f a + ∑ i ∈ s, f i = 0
            · left; exact hsum
            · right; exact (le_min hfa hfs).trans (kval_add_ge hfa0 hs0 hsum)

/-- Monomial `t^q ∈ K` for `q ∈ Γ`. -/
noncomputable def kmon (q : Γ) : K := HahnSeries.single q 1

lemma kmon_ne_zero (q : Γ) : kmon q ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

lemma kmon_orderTop (q : Γ) : (kmon q).orderTop = (q : WithTop Γ) :=
  HahnSeries.orderTop_single one_ne_zero

lemma kval_kmon (q : Γ) : kval (kmon q) = (q : ℚ) := by
  have h := kmon_orderTop q
  rw [orderTop_eq_kord (kmon_ne_zero q), WithTop.coe_eq_coe] at h
  exact congrArg (Subtype.val : Γ → ℚ) h

lemma kmon_zero : kmon 0 = 1 := HahnSeries.single_zero_one

lemma kmon_add (p q : Γ) : kmon (p + q) = kmon p * kmon q := by
  simp [kmon, HahnSeries.single_mul_single]

lemma kmon_pow (q : Γ) (n : ℕ) : kmon q ^ n = kmon (n • q) := by
  induction n with
  | zero => simp [kmon_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, kmon_add]

/-- The valuation subring `V = {f ∈ K | 0 ≤ f.orderTop}` of `K = HahnSeries Γ ℚ`. -/
def vSubring : Subring K where
  carrier := {f : K | (0 : WithTop Γ) ≤ f.orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb :=
    show (0 : WithTop Γ) ≤ (a + b).orderTop from
      (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
  neg_mem' {a} ha := by simpa [HahnSeries.orderTop_neg] using ha
  mul_mem' {a b} ha hb := by
    change (0 : WithTop Γ) ≤ (a * b).orderTop
    rw [HahnSeries.orderTop_mul]
    exact add_nonneg ha hb

abbrev V : Type := vSubring

lemma mem_vSubring_orderTop (f : K) : f ∈ vSubring ↔ (0 : WithTop Γ) ≤ f.orderTop := Iff.rfl

lemma mem_vSubring_iff (f : K) : f ∈ vSubring ↔ f = 0 ∨ (0 : ℚ) ≤ kval f := by
  rw [mem_vSubring_orderTop]
  by_cases hf : f = 0
  · simp [hf]
  · rw [orderTop_eq_kord hf, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hf⟩

/-- The pseudo-uniformizer `ϖ = t^1 ∈ V`. -/
noncomputable def piV : V :=
  ⟨kmon (gammaNat 1), by rw [mem_vSubring_iff]; right; simp [kval_kmon, gammaNat]⟩

lemma piV_val : (piV : K) = kmon (gammaNat 1) := rfl

lemma piV_pow_val (n : ℕ) : ((piV ^ n : V) : K) = kmon (gammaNat n) := by
  induction n with
  | zero => simp [gammaNat_zero, kmon_zero]
  | succ n ih =>
    rw [Subring.coe_pow] at ih ⊢
    rw [pow_succ, ih, piV_val, ← kmon_add, ← gammaNat_add]

lemma piV_ne_zero : piV ≠ 0 := by
  intro h
  exact kmon_ne_zero (gammaNat 1) (congrArg Subtype.val h)

lemma v_dvd_of_orderTop_le {a b : V} (h : a.1.orderTop ≤ b.1.orderTop) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b.1.orderTop = ⊤ := top_unique (by simpa using h)
    have hb0 : b = 0 := Subtype.ext (HahnSeries.orderTop_eq_top.mp hb)
    exact ⟨0, by simp [hb0]⟩
  · by_cases hb : b = 0
    · exact ⟨0, by simp [hb]⟩
    · have ha' : a.1 ≠ 0 := fun h0 => ha (Subtype.ext h0)
      have hb' : b.1 ≠ 0 := fun h0 => hb (Subtype.ext h0)
      have hle : kval a.1 ≤ kval b.1 := by
        rw [orderTop_eq_kord ha', orderTop_eq_kord hb',
          WithTop.coe_le_coe] at h
        exact h
      have hc_ne : a.1⁻¹ * b.1 ≠ 0 := mul_ne_zero (inv_ne_zero ha') hb'
      have hinv : kval a.1⁻¹ = -kval a.1 := by
        have h1 := kval_mul ha' (inv_ne_zero ha')
        rw [mul_inv_cancel₀ ha'] at h1
        have hone : kval (1 : K) = 0 := by simpa [kmon_zero, gammaNat_zero] using kval_kmon 0
        linarith
      have hc_mem : a.1⁻¹ * b.1 ∈ vSubring := by
        rw [mem_vSubring_iff]; right
        rw [kval_mul (inv_ne_zero ha') hb', hinv]; linarith
      exact ⟨⟨a.1⁻¹ * b.1, hc_mem⟩, Subtype.ext (mul_inv_cancel_left₀ ha' b.1).symm⟩

lemma v_isUnit_iff (u : V) : IsUnit u ↔ u.1.orderTop = 0 := by
  constructor
  · rintro ⟨⟨x, y, hxy, _⟩, rfl⟩
    have hx : (0 : WithTop Γ) ≤ x.1.orderTop := (mem_vSubring_orderTop x.1).mp x.2
    have hy : (0 : WithTop Γ) ≤ y.1.orderTop := (mem_vSubring_orderTop y.1).mp y.2
    have hmul : x.1.orderTop + y.1.orderTop = 0 := by
      rw [← HahnSeries.orderTop_mul, show x.1 * y.1 = 1 from congrArg Subtype.val hxy,
        HahnSeries.orderTop_one]
    cases hx' : x.1.orderTop with
    | top => simp [hx'] at hmul
    | coe qx =>
      cases hy' : y.1.orderTop with
      | top => simp [hy'] at hmul
      | coe qy =>
        rw [hx'] at hx
        rw [hy'] at hy
        rw [hx', hy', ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hmul
        rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hx hy
        have hqx0 : qx = 0 := Subtype.ext (by
          change (qx : ℚ) = 0
          have hsum : (qx : ℚ) + (qy : ℚ) = 0 := congrArg Subtype.val hmul
          have hxq : (0 : ℚ) ≤ (qx : ℚ) := hx
          have hyq : (0 : ℚ) ≤ (qy : ℚ) := hy
          linarith)
        simp [hqx0]
  · intro h0
    have hd : u ∣ (1 : V) := v_dvd_of_orderTop_le (by simp [h0])
    exact isUnit_of_dvd_one hd

lemma v_valuationRing : ValuationRing V where
  cond' a b := by
    rcases le_total a.1.orderTop b.1.orderTop with h | h
    · obtain ⟨c, rfl⟩ := v_dvd_of_orderTop_le h
      exact ⟨c, Or.inl rfl⟩
    · obtain ⟨c, rfl⟩ := v_dvd_of_orderTop_le h
      exact ⟨c, Or.inr rfl⟩

lemma piV_not_isUnit : ¬ IsUnit piV := by
  rw [v_isUnit_iff, piV_val, kmon_orderTop, ← WithTop.coe_zero, WithTop.coe_eq_coe]
  intro h
  have : (1 : ℚ) = 0 := congrArg Subtype.val h
  norm_num at this

lemma v_isRankOne : IsRankOneValuationRing V := by
  refine ⟨inferInstance, v_valuationRing, ?_, ?_⟩
  · intro hf
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel piV_ne_zero
    exact piV_not_isUnit (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)
  · intro P hP hPne
    refine ⟨hP.ne_top, ?_⟩
    intro J hPJ
    obtain ⟨x, hxJ, hxP⟩ := SetLike.exists_of_lt hPJ
    obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
    have hp_not_unit : ¬ IsUnit p := fun hu => hP.ne_top (Ideal.eq_top_of_isUnit_mem P hpP hu)
    have hp_pos : (0 : ℚ) < kval p.1 := by
      have hp0' : p.1 ≠ 0 := fun h => hp0 (Subtype.ext h)
      have hge : (0 : ℚ) ≤ kval p.1 := (mem_vSubring_iff p.1).mp p.2 |>.resolve_left hp0'
      refine lt_of_le_of_ne hge fun heq => hp_not_unit ?_
      rw [v_isUnit_iff, orderTop_eq_kord hp0', ← WithTop.coe_zero, WithTop.coe_eq_coe]
      exact Subtype.ext heq.symm
    have hx_unit : IsUnit x := by
      by_contra hxu
      have hx0 : x.1 ≠ 0 := fun h => hxP ((show x = 0 from Subtype.ext h) ▸ P.zero_mem)
      have hx_ge : (0 : ℚ) ≤ kval x.1 := (mem_vSubring_iff x.1).mp x.2 |>.resolve_left hx0
      have hx_pos : (0 : ℚ) < kval x.1 := by
        refine lt_of_le_of_ne hx_ge fun heq => hxu ?_
        rw [v_isUnit_iff, orderTop_eq_kord hx0, ← WithTop.coe_zero,
          WithTop.coe_eq_coe]
        exact Subtype.ext heq.symm
      obtain ⟨m, hm⟩ := exists_nat_gt (kval p.1 / kval x.1)
      have hm_pos : 0 < m := by
        by_contra hm0
        simp only [not_lt, Nat.le_zero] at hm0
        subst hm0
        have : (0 : ℚ) < kval p.1 / kval x.1 := div_pos hp_pos hx_pos
        linarith
      have hle : p.1.orderTop ≤ ((x ^ m : V) : K).orderTop := by
        have hxm0 : ((x ^ m : V) : K) ≠ 0 := pow_ne_zero m hx0
        rw [orderTop_eq_kord (fun h => hp0 (Subtype.ext h)),
          orderTop_eq_kord hxm0, WithTop.coe_le_coe]
        change kval p.1 ≤ kval (x.1 ^ m)
        rw [kval_pow hx0 m]
        exact ((div_lt_iff₀ hx_pos).mp hm).le
      obtain ⟨c, hc⟩ := v_dvd_of_orderTop_le hle
      have hxmP : x ^ m ∈ P := hc ▸ P.mul_mem_right c hpP
      exact hxP (hP.mem_of_pow_mem m hxmP)
    exact Ideal.eq_top_of_isUnit_mem J hxJ hx_unit

lemma piV_isPseudoUniformizer : IsPseudoUniformizer piV := by
  refine ⟨piV_ne_zero, piV_not_isUnit, ?_⟩
  intro c hc
  have hc0 : c.1 ≠ 0 := fun h => hc (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_nat_gt (kval c.1)
  refine ⟨n, v_dvd_of_orderTop_le ?_⟩
  rw [piV_pow_val, kmon_orderTop, orderTop_eq_kord hc0, WithTop.coe_le_coe]
  exact hn.le

lemma mem_span_piV_pow_iff (x : V) (n : ℕ) :
    x ∈ (Ideal.span {piV}) ^ n ↔ ((gammaNat n : Γ) : WithTop Γ) ≤ x.1.orderTop := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    change ((gammaNat n : Γ) : WithTop Γ) ≤ ((piV ^ n : V).1 * c.1).orderTop
    rw [HahnSeries.orderTop_mul, piV_pow_val, kmon_orderTop]
    have hc2 : (0 : WithTop Γ) ≤ c.1.orderTop := (mem_vSubring_orderTop c.1).mp c.2
    simpa using add_le_add_right hc2 ((gammaNat n : Γ) : WithTop Γ)
  · intro h
    refine v_dvd_of_orderTop_le ?_
    rwa [piV_pow_val, kmon_orderTop]

lemma v_isAdicComplete : IsAdicComplete (Ideal.span {piV}) V where
  haus' x hx := by
    apply Subtype.ext; ext q
    change x.1.coeff q = 0
    obtain ⟨n, hn⟩ := exists_nat_gt (q : ℚ)
    have hmem : x ∈ (Ideal.span {piV}) ^ n := by
      simpa [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top] using hx n
    rw [mem_span_piV_pow_iff, le_orderTop_iff_coeff] at hmem
    exact hmem q hn
  prec' f hf := by
    let idx : Γ → ℕ := fun q => Int.toNat ⌊(q : ℚ)⌋ + 1
    let g : Γ → ℚ := fun q => if (q : ℚ) < 0 then 0 else (f (idx q)).1.coeff q
    have hg_agree : ∀ (N : ℕ) (q : Γ), (q : ℚ) < (N : ℚ) → g q = (f N).1.coeff q := by
      intro N q hq
      by_cases hneg : (q : ℚ) < 0
      · have h0 : (f N).1.coeff q = 0 :=
          (le_orderTop_iff_coeff.mp ((mem_vSubring_orderTop _).mp (f N).2)) q hneg
        simp [g, hneg, h0]
      · push Not at hneg
        have hfl_nn : (0 : ℤ) ≤ ⌊(q : ℚ)⌋ := Int.floor_nonneg.mpr hneg
        have hfl_lt : ⌊(q : ℚ)⌋ < (N : ℤ) := (Int.floor_lt).mpr (by exact_mod_cast hq)
        have hle : idx q ≤ N := by
          dsimp [idx]; omega
        have hlt_idx : (q : ℚ) < ((idx q : ℕ) : ℚ) := by
          have h1 : (q : ℚ) < (⌊(q : ℚ)⌋ : ℚ) + 1 := Int.lt_floor_add_one (q : ℚ)
          have h2 : ((Int.toNat ⌊(q : ℚ)⌋ : ℕ) : ℚ) = (⌊(q : ℚ)⌋ : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl_nn
          dsimp [idx]; push_cast; linarith
        have hsub : f (idx q) - f N ∈ (Ideal.span {piV}) ^ (idx q) := by
          have hsm := hf hle
          rw [SModEq.sub_mem] at hsm
          simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hsm
        rw [mem_span_piV_pow_iff, le_orderTop_iff_coeff] at hsub
        have hzero : ((f (idx q)).1 - (f N).1).coeff q = 0 := hsub q hlt_idx
        change (f (idx q)).1.coeff q - (f N).1.coeff q = 0 at hzero
        rw [sub_eq_zero] at hzero
        simp [g, not_lt.mpr hneg, hzero]
    have hwf : g.support.IsWF := by
      rw [Set.isWF_iff_no_descending_seq]
      intro seq hanti hmem_seq
      obtain ⟨N, hN⟩ := exists_nat_gt ((seq 0 : Γ) : ℚ)
      have hsub : ∀ k : ℕ, seq k ∈ (f N).1.support := by
        intro k
        have hanti' : StrictAnti seq := hanti
        have hle0 : ((seq k : Γ) : ℚ) ≤ ((seq 0 : Γ) : ℚ) :=
          hanti'.antitone (Nat.zero_le k)
        have hltN : ((seq k : Γ) : ℚ) < (N : ℚ) := lt_of_le_of_lt hle0 hN
        rw [HahnSeries.mem_support, ← hg_agree N (seq k) hltN]
        exact hmem_seq k
      exact Set.isWF_iff_no_descending_seq.mp (f N).1.isWF_support seq hanti hsub
    let L_raw : K := ⟨g, hwf.isPWO⟩
    have hL_mem : L_raw ∈ vSubring := by
      rw [mem_vSubring_orderTop, show (0 : WithTop Γ) = ((0 : Γ) : WithTop Γ) from rfl,
        le_orderTop_iff_coeff]
      intro q hq
      change g q = 0
      simp [g, show (q : ℚ) < 0 from hq]
    refine ⟨⟨L_raw, hL_mem⟩, fun n => ?_⟩
    rw [SModEq.sub_mem]
    simp only [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [mem_span_piV_pow_iff, le_orderTop_iff_coeff]
    intro q hq
    change (f n).1.coeff q - g q = 0
    rw [hg_agree n q hq, sub_self]

/-! ### Section 3: The smooth Tate disc `B = A[1/ϖ]` of radius `|ϖ|^{1/3}` and its model `A` -/

/-- Weighted term valuation `v(c) + n / 3` of the `n`-th coefficient `c = φ_n`. -/
noncomputable def termVal (n : ℕ) (c : K) : ℚ := kval c + (n : ℚ) / 3

/-- A power series `φ ∈ K⟦X⟧` belongs to the radius-`|ϖ|^{1/3}` Tate algebra `B` if
`v(φ_n) + n / 3 → +∞` as `n → ∞`. -/
def IsConvSeries (φ : PowerSeries K) : Prop :=
  ∀ r : ℚ, {n : ℕ | PowerSeries.coeff n φ ≠ 0 ∧ termVal n (PowerSeries.coeff n φ) < r}.Finite

lemma isConvSeries_lower_bound {φ : PowerSeries K} (hφ : IsConvSeries φ) :
    ∃ M : ℚ, ∀ n : ℕ, PowerSeries.coeff n φ ≠ 0 → M ≤ termVal n (PowerSeries.coeff n φ) := by
  have hfin := hφ 0
  let s := hfin.toFinset
  by_cases hs : s.Nonempty
  · let M := min 0 (s.inf' hs (fun n => termVal n (PowerSeries.coeff n φ)))
    refine ⟨M, fun n hn => ?_⟩
    by_cases hlt : termVal n (PowerSeries.coeff n φ) < 0
    · have hns : n ∈ s := hfin.mem_toFinset.mpr ⟨hn, hlt⟩
      exact (min_le_right _ _).trans (Finset.inf'_le _ hns)
    · exact (min_le_left _ _).trans (not_lt.mp hlt)
  · refine ⟨0, fun n hn => ?_⟩
    by_contra hlt
    exact hs ⟨n, hfin.mem_toFinset.mpr ⟨hn, lt_of_not_ge hlt⟩⟩

/-- The Tate algebra `B ⊂ K⟦X⟧` of power series converging on `|X| ≤ |ϖ|^{1/3}`. -/
def bSubring : Subring (PowerSeries K) where
  carrier := {φ | IsConvSeries φ}
  zero_mem' r := by simp
  one_mem' r := by
    refine (Set.finite_singleton 0).subset ?_
    intro n ⟨hne, _⟩
    by_contra hn0
    rw [PowerSeries.coeff_one, if_neg (show n ≠ 0 from hn0)] at hne
    exact hne rfl
  add_mem' {φ ψ} hφ hψ r := by
    refine ((hφ r).union (hψ r)).subset ?_
    intro n ⟨hne, hlt⟩
    change PowerSeries.coeff n φ + PowerSeries.coeff n ψ ≠ 0 at hne
    change termVal n (PowerSeries.coeff n φ + PowerSeries.coeff n ψ) < r at hlt
    by_cases h1 : PowerSeries.coeff n φ = 0
    · right
      rw [h1, zero_add] at hne hlt
      exact ⟨hne, hlt⟩
    · by_cases h2 : PowerSeries.coeff n ψ = 0
      · left
        rw [h2, add_zero] at hne hlt
        exact ⟨hne, hlt⟩
      · have hge := kval_add_ge h1 h2 hne
        have hmin : min (termVal n (PowerSeries.coeff n φ))
            (termVal n (PowerSeries.coeff n ψ)) < r := by
          rcases min_cases (kval (PowerSeries.coeff n φ)) (kval (PowerSeries.coeff n ψ)) with
            ⟨hm, _⟩ | ⟨hm, _⟩
          · refine lt_of_le_of_lt (min_le_left _ _) ?_
            dsimp [termVal] at hlt ⊢; linarith
          · refine lt_of_le_of_lt (min_le_right _ _) ?_
            dsimp [termVal] at hlt ⊢; linarith
        rcases min_lt_iff.mp hmin with hlt1 | hlt2
        · left; exact ⟨h1, hlt1⟩
        · right; exact ⟨h2, hlt2⟩
  neg_mem' {φ} hφ r := by
    refine (hφ r).subset ?_
    intro n ⟨hne, hlt⟩
    change -PowerSeries.coeff n φ ≠ 0 at hne
    change termVal n (-PowerSeries.coeff n φ) < r at hlt
    exact ⟨neg_ne_zero.mp hne, by simpa [termVal, kval_neg] using hlt⟩
  mul_mem' {φ ψ} hφ hψ r := by
    obtain ⟨M₁, hM₁⟩ := isConvSeries_lower_bound hφ
    obtain ⟨M₂, hM₂⟩ := isConvSeries_lower_bound hψ
    let S₁ := {i : ℕ | PowerSeries.coeff i φ ≠ 0 ∧ termVal i (PowerSeries.coeff i φ) < r - M₂}
    let S₂ := {j : ℕ | PowerSeries.coeff j ψ ≠ 0 ∧ termVal j (PowerSeries.coeff j ψ) < r - M₁}
    refine (Set.Finite.image2 (fun i j : ℕ => i + j) (hφ (r - M₂)) (hψ (r - M₁))).subset ?_
    intro n ⟨hne, hlt⟩
    rw [PowerSeries.coeff_mul] at hne
    have hlt' : termVal n (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ) < r := by
      rwa [← PowerSeries.coeff_mul]
    have hex : ∃ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ ≠ 0 ∧
          kval (PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ) < r - (n : ℚ) / 3 := by
      by_contra hall
      push Not at hall
      have hge := finset_sum_kval_ge (Finset.HasAntidiagonal.antidiagonal n)
        (fun p => PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ) (r - (n : ℚ) / 3)
        (fun p hp => by
          by_cases h0 : PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ = 0
          · left; exact h0
          · right; exact hall p hp h0)
      have hk := hge.resolve_left hne
      dsimp [termVal] at hlt'; linarith
    obtain ⟨⟨i, j⟩, hij, hmul0, hklt⟩ := hex
    have hi0 : PowerSeries.coeff i φ ≠ 0 := left_ne_zero_of_mul hmul0
    have hj0 : PowerSeries.coeff j ψ ≠ 0 := right_ne_zero_of_mul hmul0
    have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have htv : termVal i (PowerSeries.coeff i φ) + termVal j (PowerSeries.coeff j ψ) < r := by
      rw [kval_mul hi0 hj0] at hklt
      have hn_cast : (n : ℚ) = (i : ℚ) + (j : ℚ) := by exact_mod_cast hsum.symm
      dsimp [termVal]; linarith
    have hiS : i ∈ S₁ := ⟨hi0, by have := hM₂ j hj0; linarith⟩
    have hjS : j ∈ S₂ := ⟨hj0, by have := hM₁ i hi0; linarith⟩
    exact ⟨i, hiS, j, hjS, hsum⟩

abbrev B : Type := bSubring

/-- Coefficient accessor `b_n ∈ K` for `b ∈ B`. -/
noncomputable def bcoeff (n : ℕ) (b : B) : K := PowerSeries.coeff n b.1

lemma b_ext {b₁ b₂ : B} (h : ∀ n : ℕ, bcoeff n b₁ = bcoeff n b₂) : b₁ = b₂ :=
  Subtype.ext (PowerSeries.ext h)



/-- Gauss valuation `w(b) = min_n (v(b_n) + n/3)` on `B \ {0}`: attained and multiplicative. -/
lemma exists_gaussVal {b : B} (hb : b ≠ 0) :
    ∃ (w : ℚ) (n₀ : ℕ), bcoeff n₀ b ≠ 0 ∧ termVal n₀ (bcoeff n₀ b) = w ∧
      (∀ n : ℕ, bcoeff n b ≠ 0 → w ≤ termVal n (bcoeff n b)) ∧
      (∀ n : ℕ, n₀ < n → bcoeff n b ≠ 0 → w < termVal n (bcoeff n b)) := by
  have hex : ∃ m : ℕ, bcoeff m b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (b_ext fun n => hall n)
  obtain ⟨m, hm⟩ := hex
  let r := termVal m (bcoeff m b) + 1
  have hfin := b.2 r
  let s := hfin.toFinset
  have hms : m ∈ s := hfin.mem_toFinset.mpr ⟨hm, lt_add_one _⟩
  let w := s.inf' ⟨m, hms⟩ (fun n => termVal n (bcoeff n b))
  have hw_le_m : w ≤ termVal m (bcoeff m b) := Finset.inf'_le _ hms
  have hw_all : ∀ n : ℕ, bcoeff n b ≠ 0 → w ≤ termVal n (bcoeff n b) := by
    intro n hn
    by_cases hlt : termVal n (bcoeff n b) < r
    · exact Finset.inf'_le _ (hfin.mem_toFinset.mpr ⟨hn, hlt⟩)
    · have : r ≤ termVal n (bcoeff n b) := not_lt.mp hlt
      change termVal m (bcoeff m b) + 1 ≤ _ at this; linarith
  obtain ⟨n₁, hn₁s, hn₁w⟩ := Finset.exists_mem_eq_inf' ⟨m, hms⟩ (fun n => termVal n (bcoeff n b))
  let t := s.filter (fun n => termVal n (bcoeff n b) = w)
  have ht : t.Nonempty := ⟨n₁, Finset.mem_filter.mpr ⟨hn₁s, hn₁w.symm⟩⟩
  let n₀ := t.max' ht
  have hn₀t : n₀ ∈ t := Finset.max'_mem t ht
  have hn₀_mem := (Finset.mem_filter.mp hn₀t)
  have hn₀_ne : bcoeff n₀ b ≠ 0 := (hfin.mem_toFinset.mp hn₀_mem.1).1
  refine ⟨w, n₀, hn₀_ne, hn₀_mem.2, hw_all, ?_⟩
  intro n hgt hn
  refine lt_of_le_of_ne (hw_all n hn) fun heq => ?_
  have hns : n ∈ s := hfin.mem_toFinset.mpr
    ⟨hn, heq.symm.trans_lt (hw_le_m.trans_lt (lt_add_one _))⟩
  have hnt : n ∈ t := Finset.mem_filter.mpr ⟨hns, heq.symm⟩
  exact not_le_of_gt hgt (Finset.le_max' t n hnt)

noncomputable def gaussVal (b : B) : ℚ :=
  @dite ℚ (b = 0) (Classical.propDecidable _) (fun _ => 0)
    (fun hb => (exists_gaussVal hb).choose)

lemma gaussVal_of_ne_zero {b : B} (hb : b ≠ 0) :
    gaussVal b = (exists_gaussVal hb).choose := by
  unfold gaussVal; exact dif_neg hb

lemma gaussVal_le_termVal {b : B} {n : ℕ} (hn : bcoeff n b ≠ 0) :
    gaussVal b ≤ termVal n (bcoeff n b) := by
  have hb : b ≠ 0 := fun h => hn (by simp [h, bcoeff])
  rw [gaussVal_of_ne_zero hb]
  exact (exists_gaussVal hb).choose_spec.choose_spec.2.2.1 n hn

lemma gaussVal_mul {b₁ b₂ : B} (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0) :
    b₁ * b₂ ≠ 0 ∧ gaussVal (b₁ * b₂) = gaussVal b₁ + gaussVal b₂ := by
  have hs₁ := (exists_gaussVal h₁).choose_spec
  have hs₂ := (exists_gaussVal h₂).choose_spec
  set w₁ := (exists_gaussVal h₁).choose
  set w₂ := (exists_gaussVal h₂).choose
  obtain ⟨n₁, hn₁, hw₁, hall₁, hgt₁⟩ := hs₁
  obtain ⟨n₂, hn₂, hw₂, hall₂, hgt₂⟩ := hs₂
  have hg₁ : gaussVal b₁ = w₁ := gaussVal_of_ne_zero h₁
  have hg₂ : gaussVal b₂ = w₂ := gaussVal_of_ne_zero h₂
  let N := n₁ + n₂
  have hmain_ne : bcoeff n₁ b₁ * bcoeff n₂ b₂ ≠ 0 := mul_ne_zero hn₁ hn₂
  have hmain_val : kval (bcoeff n₁ b₁ * bcoeff n₂ b₂) = w₁ + w₂ - (N : ℚ) / 3 := by
    rw [kval_mul hn₁ hn₂]
    dsimp [termVal] at hw₁ hw₂
    have hN : (N : ℚ) = (n₁ : ℚ) + (n₂ : ℚ) := by dsimp [N]; push_cast; rfl
    linarith
  let rest := ((Finset.HasAntidiagonal.antidiagonal N).erase (n₁, n₂)).sum
    (fun p => bcoeff p.1 b₁ * bcoeff p.2 b₂)
  have hcoeff_split : bcoeff N (b₁ * b₂) = bcoeff n₁ b₁ * bcoeff n₂ b₂ + rest := by
    change PowerSeries.coeff N (b₁.1 * b₂.1) = _
    have hmemN : (n₁, n₂) ∈ Finset.HasAntidiagonal.antidiagonal N :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmemN]
    rfl
  have hrest_gt : rest = 0 ∨ w₁ + w₂ - (N : ℚ) / 3 < kval rest := by
    classical
    let S := (Finset.HasAntidiagonal.antidiagonal N).erase (n₁, n₂)
    have hterm : ∀ p ∈ S, bcoeff p.1 b₁ * bcoeff p.2 b₂ = 0 ∨
        w₁ + w₂ - (N : ℚ) / 3 < kval (bcoeff p.1 b₁ * bcoeff p.2 b₂) := by
      intro p hp
      by_cases h0 : bcoeff p.1 b₁ * bcoeff p.2 b₂ = 0
      · left; exact h0
      · right
        have hp1 : bcoeff p.1 b₁ ≠ 0 := left_ne_zero_of_mul h0
        have hp2 : bcoeff p.2 b₂ ≠ 0 := right_ne_zero_of_mul h0
        have hne_p : p ≠ (n₁, n₂) := (Finset.mem_erase.mp hp).1
        have hsum_p : p.1 + p.2 = N :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        have hstrict : w₁ + w₂ < termVal p.1 (bcoeff p.1 b₁) + termVal p.2 (bcoeff p.2 b₂) := by
          by_cases h1lt : n₁ < p.1
          · linarith [hgt₁ p.1 h1lt hp1, hall₂ p.2 hp2]
          · have h2lt : n₂ < p.2 := by
              rcases p with ⟨i, j⟩
              simp only [ne_eq, Prod.mk.injEq] at hne_p
              dsimp at h1lt hsum_p ⊢; omega
            linarith [hall₁ p.1 hp1, hgt₂ p.2 h2lt hp2]
        rw [kval_mul hp1 hp2]
        dsimp [termVal] at hstrict
        have hN : (N : ℚ) = (p.1 : ℚ) + (p.2 : ℚ) := by exact_mod_cast hsum_p.symm
        linarith
    let S' := S.filter (fun p => bcoeff p.1 b₁ * bcoeff p.2 b₂ ≠ 0)
    by_cases hS' : S'.Nonempty
    · let μ := S'.inf' hS' (fun p => kval (bcoeff p.1 b₁ * bcoeff p.2 b₂))
      have hμ : w₁ + w₂ - (N : ℚ) / 3 < μ :=
        (Finset.lt_inf'_iff hS').mpr fun p hp => by
          have ⟨hpS, hne0⟩ := Finset.mem_filter.mp hp
          exact (hterm p hpS).resolve_left hne0
      have hge := finset_sum_kval_ge S (fun p => bcoeff p.1 b₁ * bcoeff p.2 b₂) μ fun p hp => by
        by_cases h0 : bcoeff p.1 b₁ * bcoeff p.2 b₂ = 0
        · left; exact h0
        · right; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
      rcases hge with h0 | hle
      · left; exact h0
      · right; exact hμ.trans_le hle
    · left
      refine Finset.sum_eq_zero fun p hp => ?_
      by_contra h0
      exact hS' ⟨p, Finset.mem_filter.mpr ⟨hp, h0⟩⟩
  have hN_res : bcoeff N (b₁ * b₂) ≠ 0 ∧ kval (bcoeff N (b₁ * b₂)) = w₁ + w₂ - (N : ℚ) / 3 := by
    rw [hcoeff_split]
    rcases hrest_gt with hr0 | hrgt
    · rw [hr0, add_zero]; exact ⟨hmain_ne, hmain_val⟩
    · by_cases hr0' : rest = 0
      · rw [hr0', add_zero]; exact ⟨hmain_ne, hmain_val⟩
      · have ⟨hne', hkv'⟩ := add_kval_eq_of_lt hmain_ne hr0' (hmain_val ▸ hrgt)
        exact ⟨hne', hkv'.trans hmain_val⟩
  have hprod_ne : b₁ * b₂ ≠ 0 := fun h => hN_res.1 (by simp [h, bcoeff])
  refine ⟨hprod_ne, ?_⟩
  rw [hg₁, hg₂]
  apply le_antisymm
  · have hle := gaussVal_le_termVal hN_res.1
    dsimp [termVal] at hle; linarith [hN_res.2]
  · rw [gaussVal_of_ne_zero hprod_ne]
    obtain ⟨n₀, hn₀, hw₀, _, _⟩ := (exists_gaussVal hprod_ne).choose_spec
    rw [← hw₀]
    change w₁ + w₂ ≤ kval (PowerSeries.coeff n₀ (b₁.1 * b₂.1)) + (n₀ : ℚ) / 3
    change PowerSeries.coeff n₀ (b₁.1 * b₂.1) ≠ 0 at hn₀
    rw [PowerSeries.coeff_mul] at hn₀ ⊢
    have hge := finset_sum_kval_ge (Finset.HasAntidiagonal.antidiagonal n₀)
      (fun p => bcoeff p.1 b₁ * bcoeff p.2 b₂) (w₁ + w₂ - (n₀ : ℚ) / 3) fun p hp => by
        by_cases h0 : bcoeff p.1 b₁ * bcoeff p.2 b₂ = 0
        · left; exact h0
        · right
          have hp1 : bcoeff p.1 b₁ ≠ 0 := left_ne_zero_of_mul h0
          have hp2 : bcoeff p.2 b₂ ≠ 0 := right_ne_zero_of_mul h0
          have h1 := hall₁ p.1 hp1
          have h2 := hall₂ p.2 hp2
          have hsum : (n₀ : ℚ) = (p.1 : ℚ) + (p.2 : ℚ) := by
            exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
          rw [kval_mul hp1 hp2]
          dsimp [termVal] at h1 h2; linarith
    have hge' : w₁ + w₂ - (n₀ : ℚ) / 3 ≤
        kval (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n₀,
          PowerSeries.coeff p.1 b₁.1 * PowerSeries.coeff p.2 b₂.1) := hge.resolve_left hn₀
    linarith

lemma gaussVal_pow {b : B} (hb : b ≠ 0) :
    ∀ d : ℕ, b ^ d ≠ 0 ∧ gaussVal (b ^ d) = (d : ℚ) * gaussVal b
  | 0 => by
    have h1 : (1 : B) ≠ 0 := fun h =>
      one_ne_zero (α := K) (by simpa [bcoeff] using congrArg (bcoeff 0) h)
    refine ⟨h1, ?_⟩
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have h10 : bcoeff 0 (1 : B) ≠ 0 := by simp [bcoeff]
    have hone_kv : kval (1 : K) = 0 := by simpa [kmon_zero] using kval_kmon 0
    apply le_antisymm
    · simpa [bcoeff, termVal, hone_kv] using gaussVal_le_termVal h10
    · rw [gaussVal_of_ne_zero h1]
      obtain ⟨n₀, hn₀, hw₀, _, _⟩ := (exists_gaussVal h1).choose_spec
      have hn₀_eq : n₀ = 0 := by
        by_contra hne
        exact hn₀ (by simp [bcoeff, PowerSeries.coeff_one, hne])
      subst hn₀_eq
      rw [← hw₀]; simp [bcoeff, termVal, hone_kv]
  | d + 1 => by
    obtain ⟨hd_ne, hd_val⟩ := gaussVal_pow hb d
    obtain ⟨hm_ne, hm_val⟩ := gaussVal_mul hd_ne hb
    refine ⟨by simpa [pow_succ] using hm_ne, ?_⟩
    rw [pow_succ, hm_val, hd_val]; push_cast; ring

lemma gaussVal_add_ge {b₁ b₂ : B} (_h₁ : b₁ ≠ 0) (_h₂ : b₂ ≠ 0) (h12 : b₁ + b₂ ≠ 0) :
    min (gaussVal b₁) (gaussVal b₂) ≤ gaussVal (b₁ + b₂) := by
  rw [gaussVal_of_ne_zero h12]
  obtain ⟨n₀, hn₀, hw₀, _, _⟩ := (exists_gaussVal h12).choose_spec
  rw [← hw₀]
  have hadd : bcoeff n₀ (b₁ + b₂) = bcoeff n₀ b₁ + bcoeff n₀ b₂ := map_add _ _ _
  rw [hadd] at hn₀ ⊢
  by_cases hc₁ : bcoeff n₀ b₁ = 0
  · rw [hc₁, zero_add] at hn₀ ⊢
    exact (min_le_right _ _).trans (gaussVal_le_termVal hn₀)
  · by_cases hc₂ : bcoeff n₀ b₂ = 0
    · rw [hc₂, add_zero] at hn₀ ⊢
      exact (min_le_left _ _).trans (gaussVal_le_termVal hn₀)
    · have hk := kval_add_ge hc₁ hc₂ hn₀
      have hg₁ := gaussVal_le_termVal hc₁
      have hg₂ := gaussVal_le_termVal hc₂
      rcases min_cases (kval (bcoeff n₀ b₁)) (kval (bcoeff n₀ b₂)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · refine (min_le_left _ _).trans (hg₁.trans ?_)
        dsimp [termVal]; linarith
      · refine (min_le_right _ _).trans (hg₂.trans ?_)
        dsimp [termVal]; linarith

lemma gaussVal_finset_sum_ge {ι : Type*} (s : Finset ι) (f : ι → B) (μ : ℚ)
    (h : ∀ i ∈ s, f i = 0 ∨ μ ≤ gaussVal (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ μ ≤ gaussVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    by_cases hfa0 : f a = 0
    · simpa [hfa0] using hs'
    · by_cases hs0 : (∑ i ∈ s, f i) = 0
      · rw [hs0, add_zero]; right; exact ha'.resolve_left hfa0
      · by_cases hsum : f a + ∑ i ∈ s, f i = 0
        · left; exact hsum
        · right
          exact (le_min (ha'.resolve_left hfa0) (hs'.resolve_left hs0)).trans
            (gaussVal_add_ge hfa0 hs0 hsum)

/-- Single-term element `c · X^n ∈ B`. -/
noncomputable def bmon (c : K) (n : ℕ) : B :=
  ⟨PowerSeries.monomial n c, fun r => by
    refine (Set.finite_singleton n).subset ?_
    intro m ⟨hne, _⟩
    by_contra hmn
    rw [PowerSeries.coeff_monomial, if_neg (show m ≠ n from hmn)] at hne
    exact hne rfl⟩

lemma bcoeff_bmon (c : K) (n m : ℕ) :
    bcoeff m (bmon c n) = if m = n then c else 0 :=
  PowerSeries.coeff_monomial m n c

lemma bmon_mul (c₁ c₂ : K) (n₁ n₂ : ℕ) :
    bmon c₁ n₁ * bmon c₂ n₂ = bmon (c₁ * c₂) (n₁ + n₂) :=
  Subtype.ext (PowerSeries.monomial_mul_monomial n₁ n₂ c₁ c₂)

lemma bmon_add (c₁ c₂ : K) (n : ℕ) :
    bmon (c₁ + c₂) n = bmon c₁ n + bmon c₂ n :=
  Subtype.ext (map_add (PowerSeries.monomial n) c₁ c₂)

lemma bmon_one_zero : bmon 1 0 = (1 : B) :=
  b_ext fun n => by
    change PowerSeries.coeff n (PowerSeries.monomial 0 (1 : K)) = PowerSeries.coeff n 1
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_one]

/-- The formal model `A = V⟨X, Y⟩ / (ϖ Y - X^3) ⊂ B`, consisting of `b ∈ B` with
`v(b_n) + ⌊n / 3⌋ ≥ 0` for all `n : ℕ`. -/
def aSubring : Subring B where
  carrier := {b : B | ∀ n : ℕ, bcoeff n b = 0 ∨ (0 : ℚ) ≤ kval (bcoeff n b) + ((n / 3 : ℕ) : ℚ)}
  zero_mem' n := Or.inl rfl
  one_mem' n := by
    by_cases hn : n = 0
    · subst hn; right
      have hone : kval (1 : K) = 0 := by simpa [kmon_zero] using kval_kmon 0
      have hc1 : bcoeff 0 (1 : B) = 1 := by simp [bcoeff]
      rw [hc1, hone]; norm_num
    · left; simp [bcoeff, PowerSeries.coeff_one, hn]
  add_mem' {a b} ha hb n := by
    change bcoeff n a + bcoeff n b = 0 ∨ (0 : ℚ) ≤ kval (bcoeff n a + bcoeff n b) + _
    by_cases h1 : bcoeff n a = 0
    · simpa [h1] using hb n
    · by_cases h2 : bcoeff n b = 0
      · simpa [h2] using ha n
      · by_cases h12 : bcoeff n a + bcoeff n b = 0
        · left; exact h12
        · right
          have hge := kval_add_ge h1 h2 h12
          have hmin : -((n / 3 : ℕ) : ℚ) ≤ min (kval (bcoeff n a)) (kval (bcoeff n b)) :=
            le_min (by linarith [(ha n).resolve_left h1]) (by linarith [(hb n).resolve_left h2])
          linarith
  neg_mem' {a} ha n := by
    change -bcoeff n a = 0 ∨ (0 : ℚ) ≤ kval (-bcoeff n a) + _
    rw [neg_eq_zero, kval_neg]
    exact ha n
  mul_mem' {a b} ha hb n := by
    show bcoeff n (a * b) = 0 ∨ _
    change PowerSeries.coeff n (a.1 * b.1) = 0 ∨ _
    rw [PowerSeries.coeff_mul]
    have hge := finset_sum_kval_ge (Finset.HasAntidiagonal.antidiagonal n)
      (fun p => bcoeff p.1 a * bcoeff p.2 b) (-((n / 3 : ℕ) : ℚ)) fun p hp => by
        by_cases h0 : bcoeff p.1 a * bcoeff p.2 b = 0
        · left; exact h0
        · right
          have hp1 : bcoeff p.1 a ≠ 0 := left_ne_zero_of_mul h0
          have hp2 : bcoeff p.2 b ≠ 0 := right_ne_zero_of_mul h0
          have h1 := (ha p.1).resolve_left hp1
          have h2 := (hb p.2).resolve_left hp2
          have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hdiv : p.1 / 3 + p.2 / 3 ≤ n / 3 := by omega
          have hdiv_q : ((p.1 / 3 : ℕ) : ℚ) + ((p.2 / 3 : ℕ) : ℚ) ≤ ((n / 3 : ℕ) : ℚ) := by
            exact_mod_cast hdiv
          rw [kval_mul hp1 hp2]; linarith
    rcases hge with h0 | hle
    · left; exact h0
    · right
      have hle' : -((n / 3 : ℕ) : ℚ) ≤ kval (bcoeff n (a * b)) := by
        change -((n / 3 : ℕ) : ℚ) ≤ kval (PowerSeries.coeff n (a.1 * b.1))
        rw [PowerSeries.coeff_mul]; exact hle
      linarith

abbrev A : Type := aSubring

lemma a_gaussVal_nonneg {a : A} (ha : a.1 ≠ 0) : (0 : ℚ) ≤ gaussVal a.1 := by
  rw [gaussVal_of_ne_zero ha]
  obtain ⟨n₀, hn₀, hw₀, _, _⟩ := (exists_gaussVal ha).choose_spec
  rw [← hw₀]
  have h1 := (a.2 n₀).resolve_left hn₀
  have hdiv : ((n₀ / 3 : ℕ) : ℚ) ≤ (n₀ : ℚ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 3 * (n₀ / 3) ≤ n₀ := Nat.mul_div_le n₀ 3
    have hq : (3 : ℚ) * ((n₀ / 3 : ℕ) : ℚ) ≤ (n₀ : ℚ) := by exact_mod_cast this
    linarith
  dsimp [termVal]; linarith

/-- The `V`-algebra structure on `A` sending `v ∈ V` to the constant power series `v`. -/
noncomputable def vToA : V →+* A where
  toFun v := ⟨bmon v.1 0, fun n => by
    by_cases hn : n = 0
    · subst hn
      simp only [bcoeff_bmon, ↓reduceIte, Nat.zero_div, Nat.cast_zero, add_zero]
      exact (mem_vSubring_iff v.1).mp v.2
    · left; simp [bcoeff_bmon, hn]⟩
  map_zero' := Subtype.ext (b_ext fun n => by
    change bcoeff n (bmon 0 0) = 0; simp [bcoeff_bmon])
  map_one' := Subtype.ext bmon_one_zero
  map_add' x y := Subtype.ext (by
    show bmon (x.1 + y.1) 0 = bmon x.1 0 + bmon y.1 0
    exact bmon_add x.1 y.1 0)
  map_mul' x y := Subtype.ext (by
    show bmon (x.1 * y.1) 0 = bmon x.1 0 * bmon y.1 0
    rw [bmon_mul])

noncomputable instance instAlgebraVA : Algebra V A := vToA.toAlgebra

lemma algebraMap_VA_apply (v : V) : (algebraMap V A v).1 = bmon v.1 0 := rfl

noncomputable abbrev piA : A := algebraMap V A piV

lemma piA_pow_val (k : ℕ) : ((piA ^ k : A) : B) = bmon (kmon (gammaNat k)) 0 := by
  rw [piA, ← map_pow, algebraMap_VA_apply, piV_pow_val]

lemma bcoeff_mul_bmon_zero (c : K) (b : B) (n : ℕ) :
    bcoeff n (bmon c 0 * b) = c * bcoeff n b := by
  change PowerSeries.coeff n (PowerSeries.monomial 0 c * b.1) = c * PowerSeries.coeff n b.1
  rw [PowerSeries.monomial_zero_eq_C_apply, PowerSeries.coeff_C_mul]

lemma mem_span_piA_pow_iff (a : A) (k : ℕ) :
    a ∈ (Ideal.span {piA}) ^ k ↔
      ∀ n : ℕ, bcoeff n a.1 = 0 ∨ (k : ℚ) ≤ kval (bcoeff n a.1) + ((n / 3 : ℕ) : ℚ) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ n
    have hcoeff : bcoeff n (piA ^ k * c).1 = kmon (gammaNat k) * bcoeff n c.1 := by
      change bcoeff n (((piA ^ k : A) : B) * c.1) = _
      rw [piA_pow_val, bcoeff_mul_bmon_zero]
    rw [hcoeff]
    by_cases hcn : bcoeff n c.1 = 0
    · left; simp [hcn]
    · right
      rw [kval_mul (kmon_ne_zero _) hcn, kval_kmon, gammaNat_coe]
      linarith [(c.2 n).resolve_left hcn]
  · intro h
    let cB : B := bmon (kmon (-gammaNat k)) 0 * a.1
    have hc_coeff : ∀ n, bcoeff n cB = kmon (-gammaNat k) * bcoeff n a.1 :=
      bcoeff_mul_bmon_zero _ a.1
    have hc_mem : cB ∈ aSubring := fun n => by
      rw [hc_coeff]
      by_cases han : bcoeff n a.1 = 0
      · left; simp [han]
      · right
        rw [kval_mul (kmon_ne_zero _) han, kval_kmon]
        have hneg : ((-gammaNat k : Γ) : ℚ) = -(k : ℚ) := rfl
        rw [hneg]; linarith [(h n).resolve_left han]
    refine ⟨⟨cB, hc_mem⟩, Subtype.ext (b_ext fun n => ?_)⟩
    change bcoeff n a.1 = bcoeff n (((piA ^ k : A) : B) * cB)
    rw [piA_pow_val, bcoeff_mul_bmon_zero, hc_coeff, ← mul_assoc, ← kmon_add,
      add_neg_cancel, kmon_zero, one_mul]

/-- The element `X ∈ A`. -/
noncomputable def xA : A :=
  ⟨bmon 1 1, fun n => by
    by_cases hn : n = 1
    · subst hn; right
      have hone : kval (1 : K) = 0 := by simpa [kmon_zero] using kval_kmon 0
      simp [bcoeff_bmon, hone]
    · left; simp [bcoeff_bmon, hn]⟩

/-- The element `Y = ϖ⁻¹ X^3 ∈ A`, satisfying `ϖ Y = X^3`. -/
noncomputable def yA : A :=
  ⟨bmon (kmon (-gammaNat 1)) 3, fun n => by
    by_cases hn : n = 3
    · subst hn; right
      simp only [bcoeff_bmon, ↓reduceIte, kval_kmon]
      change (0 : ℚ) ≤ -(1 : ℚ) + ((3 / 3 : ℕ) : ℚ)
      norm_num
    · left; simp [bcoeff_bmon, hn]⟩

lemma xA_pow_mul_yA_pow (r q : ℕ) :
    ((xA ^ r * yA ^ q : A) : B) = bmon (kmon (-gammaNat q)) (3 * q + r) := by
  have hx : ∀ m : ℕ, ((xA ^ m : A) : B) = bmon 1 m := by
    intro m
    induction m with
    | zero => exact bmon_one_zero.symm
    | succ m ih =>
      change ((xA ^ m : A) : B) * xA.1 = _
      rw [ih]; change bmon 1 m * bmon 1 1 = bmon 1 (m + 1)
      rw [bmon_mul, one_mul]
  have hy : ∀ m : ℕ, ((yA ^ m : A) : B) = bmon (kmon (-gammaNat m)) (3 * m) := by
    intro m
    induction m with
    | zero =>
      simp only [gammaNat_zero, neg_zero, kmon_zero, Nat.mul_zero]
      exact bmon_one_zero.symm
    | succ m ih =>
      change ((yA ^ m : A) : B) * yA.1 = _
      rw [ih]
      change bmon (kmon (-gammaNat m)) (3 * m) * bmon (kmon (-gammaNat 1)) 3 = _
      rw [bmon_mul, ← kmon_add, show -gammaNat m + -gammaNat 1 = -gammaNat (m + 1) from by
        rw [gammaNat_add, neg_add], show 3 * m + 3 = 3 * (m + 1) from by ring]
  change ((xA ^ r : A) : B) * ((yA ^ q : A) : B) = _
  rw [hx r, hy q, bmon_mul, one_mul, add_comm]

lemma a_isAdicComplete : IsAdicComplete (Ideal.span {piA}) A where
  haus' a ha := by
    apply Subtype.ext; apply b_ext; intro n
    change bcoeff n a.1 = 0
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_gt (kval (bcoeff n a.1) + ((n / 3 : ℕ) : ℚ))
    have hmem : a ∈ (Ideal.span {piA}) ^ k := by
      simpa [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top] using ha k
    have hle := ((mem_span_piA_pow_iff a k).mp hmem n).resolve_left hne
    linarith
  prec' f hf := by
    have hd_mem : ∀ (k n : ℕ), kmon (gammaNat (n / 3)) * bcoeff n (f k).1 ∈ vSubring := by
      intro k n
      rw [mem_vSubring_iff]
      by_cases h0 : bcoeff n (f k).1 = 0
      · left; simp [h0]
      · right
        rw [kval_mul (kmon_ne_zero _) h0, kval_kmon, gammaNat_coe]
        linarith [((f k).2 n).resolve_left h0]
    let d : ℕ → ℕ → V := fun n k => ⟨kmon (gammaNat (n / 3)) * bcoeff n (f k).1, hd_mem k n⟩
    have hd_cauchy : ∀ n : ℕ, ∀ {k m : ℕ}, k ≤ m →
        d n k ≡ d n m [SMOD ((Ideal.span {piV}) ^ k • (⊤ : Submodule V V))] := by
      intro n k m hkm
      rw [SModEq.sub_mem]
      simp only [Ideal.smul_eq_mul, Ideal.mul_top]
      rw [mem_span_piV_pow_iff]
      have hfm : f k - f m ∈ (Ideal.span {piA}) ^ k := by
        have h := hf hkm
        rw [SModEq.sub_mem] at h
        simpa [Ideal.smul_eq_mul, Ideal.mul_top] using h
      have hn := (mem_span_piA_pow_iff (f k - f m) k).mp hfm n
      have hdiff : (d n k - d n m).1 = kmon (gammaNat (n / 3)) * bcoeff n (f k - f m).1 := by
        change kmon (gammaNat (n / 3)) * bcoeff n (f k).1 -
          kmon (gammaNat (n / 3)) * bcoeff n (f m).1 =
          kmon (gammaNat (n / 3)) * (bcoeff n (f k).1 - bcoeff n (f m).1)
        rw [mul_sub]
      rw [hdiff]
      rcases hn with h0 | hge
      · rw [h0, mul_zero]; simp
      · by_cases h0 : bcoeff n (f k - f m).1 = 0
        · rw [h0, mul_zero]; simp
        · have hne : kmon (gammaNat (n / 3)) * bcoeff n (f k - f m).1 ≠ 0 :=
            mul_ne_zero (kmon_ne_zero _) h0
          rw [orderTop_eq_kord hne, WithTop.coe_le_coe]
          change (k : ℚ) ≤ kval (kmon (gammaNat (n / 3)) * bcoeff n (f k - f m).1)
          rw [kval_mul (kmon_ne_zero _) h0, kval_kmon, gammaNat_coe]; linarith
    have hd_lim : ∀ n : ℕ, ∃ L : V, ∀ k : ℕ,
        d n k - L ∈ (Ideal.span {piV}) ^ k := by
      intro n
      obtain ⟨L, hL⟩ := v_isAdicComplete.prec' (d n) (fun hkm => hd_cauchy n hkm)
      refine ⟨L, fun k => ?_⟩
      have hk := hL k
      rw [SModEq.sub_mem] at hk
      simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hk
    choose dLim hdLim using hd_lim
    let φ : PowerSeries K := PowerSeries.mk fun n => kmon (-gammaNat (n / 3)) * (dLim n).1
    have hdiff_ge : ∀ (k n : ℕ), bcoeff n (f k).1 - PowerSeries.coeff n φ = 0 ∨
        (k : ℚ) ≤ kval (bcoeff n (f k).1 - PowerSeries.coeff n φ) + ((n / 3 : ℕ) : ℚ) := by
      intro k n
      have hk := (mem_span_piV_pow_iff _ k).mp (hdLim n k)
      have heq : bcoeff n (f k).1 - PowerSeries.coeff n φ =
          kmon (-gammaNat (n / 3)) * (d n k - dLim n).1 := by
        have hsub_coe : (d n k - dLim n).1 =
            kmon (gammaNat (n / 3)) * bcoeff n (f k).1 - (dLim n).1 := rfl
        have hφc : PowerSeries.coeff n φ = kmon (-gammaNat (n / 3)) * (dLim n).1 :=
          PowerSeries.coeff_mk n _
        rw [hφc, hsub_coe, mul_sub, ← mul_assoc, ← kmon_add, neg_add_cancel, kmon_zero, one_mul]
      rw [heq]
      by_cases h0 : (d n k - dLim n).1 = 0
      · left; simp [h0]
      · right
        rw [kval_mul (kmon_ne_zero _) h0, kval_kmon]
        rw [orderTop_eq_kord h0, WithTop.coe_le_coe] at hk
        have hneg : ((-gammaNat (n / 3) : Γ) : ℚ) = -((n / 3 : ℕ) : ℚ) := rfl
        have hk' : (k : ℚ) ≤ kval (d n k - dLim n).1 := hk
        rw [hneg]; linarith
    have hφ_conv : IsConvSeries φ := by
      intro r
      obtain ⟨k, hk⟩ := exists_nat_gt r
      refine ((f k).1.2 ((k : ℚ) + 1)).subset ?_
      intro n ⟨hne, hlt⟩
      have hdiv : (n : ℚ) / 3 - 1 ≤ ((n / 3 : ℕ) : ℚ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]
        have : n ≤ 3 * (n / 3) + 2 := by omega
        have hq : (n : ℚ) ≤ 3 * ((n / 3 : ℕ) : ℚ) + 2 := by exact_mod_cast this
        linarith
      have hφ_lt : kval (PowerSeries.coeff n φ) + ((n / 3 : ℕ) : ℚ) < (k : ℚ) := by
        have hdiv2 : ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) / 3 := by
          rw [le_div_iff₀ (by norm_num)]
          have : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
          have hq : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
          linarith
        dsimp [termVal] at hlt; linarith
      let delta := bcoeff n (f k).1 - PowerSeries.coeff n φ
      have hfk_eq : PowerSeries.coeff n (f k).1.1 = PowerSeries.coeff n φ + delta := by
        change bcoeff n (f k).1 = PowerSeries.coeff n φ + delta; simp [delta]
      by_cases hd0' : delta = 0
      · have hfk_eq' : PowerSeries.coeff n (f k).1.1 = PowerSeries.coeff n φ :=
          sub_eq_zero.mp hd0'
        refine ⟨hfk_eq' ▸ hne, ?_⟩
        change termVal n (PowerSeries.coeff n (f k).1.1) < (k : ℚ) + 1
        rw [hfk_eq']; exact hlt.trans (hk.trans (by linarith))
      · have hdge : (k : ℚ) ≤ kval delta + ((n / 3 : ℕ) : ℚ) :=
          (hdiff_ge k n).resolve_left hd0'
        have hlt_d : kval (PowerSeries.coeff n φ) < kval delta := by linarith
        obtain ⟨hsum_ne, hsum_kv⟩ := add_kval_eq_of_lt hne hd0' hlt_d
        refine ⟨hfk_eq ▸ hsum_ne, ?_⟩
        change kval (PowerSeries.coeff n (f k).1.1) + (n : ℚ) / 3 < (k : ℚ) + 1
        rw [hfk_eq, hsum_kv]; linarith
    have hφ_memB : φ ∈ bSubring := hφ_conv
    let bLim : B := ⟨φ, hφ_memB⟩
    have hbLim_memA : bLim ∈ aSubring := fun n => by
      have hc : bcoeff n bLim = kmon (-gammaNat (n / 3)) * (dLim n).1 := by
        change PowerSeries.coeff n φ = _; exact PowerSeries.coeff_mk n _
      rw [hc]
      by_cases h0 : (dLim n).1 = 0
      · left; simp [h0]
      · right
        rw [kval_mul (kmon_ne_zero _) h0, kval_kmon]
        have hd_ge := ((mem_vSubring_iff (dLim n).1).mp (dLim n).2).resolve_left h0
        have hneg : ((-gammaNat (n / 3) : Γ) : ℚ) = -((n / 3 : ℕ) : ℚ) := rfl
        rw [hneg]; linarith
    let aLim : A := ⟨bLim, hbLim_memA⟩
    refine ⟨aLim, fun k => ?_⟩
    rw [SModEq.sub_mem]
    simp only [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [mem_span_piA_pow_iff]
    exact fun n => hdiff_ge k n

/-! ### Section 4: `A` is topologically of finite type over `(V, (ϖ))` -/

lemma a_isTopologicallyFiniteType : IsTopologicallyFiniteType piV A := by
  refine ⟨a_isAdicComplete, 2, ?_⟩
  let S := MvPolynomial (Fin 2) V
  let J : Ideal S := Ideal.map MvPolynomial.C (Ideal.span {piV})
  let IA : Ideal A := Ideal.span {piA}
  let φ₀ : S →ₐ[V] A := MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then xA else yA)
  have hmap_J : ∀ {k : ℕ} {s : S}, s ∈ J ^ k → φ₀ s ∈ IA ^ k := by
    intro k s hs
    have hJ : J = Ideal.span {(MvPolynomial.C piV : S)} := by
      change Ideal.map (MvPolynomial.C : V →+* S) (Ideal.span {piV}) = _
      rw [Ideal.map_span, Set.image_singleton]
    rw [hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
    obtain ⟨t, rfl⟩ := hs
    rw [map_mul, map_pow]
    have hC : φ₀ (MvPolynomial.C piV) = piA := MvPolynomial.aeval_C _ piV
    rw [hC, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨φ₀ t, rfl⟩
  let R2 := RestrictedPoly V (Ideal.span {piV}) 2
  have hex_lim : ∀ ξ : R2, ∃ a : A, ∀ k : ℕ, ∀ s : S,
      Submodule.Quotient.mk (p := J ^ k • (⊤ : Submodule S S)) s = ξ.1 k →
        φ₀ s - a ∈ IA ^ k := by
    intro ξ
    choose rep hrep using fun k =>
      Submodule.Quotient.mk_surjective (J ^ k • (⊤ : Submodule S S)) (ξ.1 k)
    have hcauchy : ∀ {k m : ℕ}, k ≤ m →
        φ₀ (rep k) ≡ φ₀ (rep m) [SMOD (IA ^ k • (⊤ : Submodule A A))] := by
      intro k m hkm
      have htr := ξ.2 hkm
      rw [← hrep m, ← hrep k] at htr
      change Submodule.Quotient.mk (rep m) = Submodule.Quotient.mk (rep k) at htr
      rw [Submodule.Quotient.eq] at htr
      simp only [Ideal.smul_eq_mul, Ideal.mul_top] at htr
      rw [SModEq.sub_mem]
      simp only [Ideal.smul_eq_mul, Ideal.mul_top]
      have : φ₀ (rep k) - φ₀ (rep m) = -φ₀ (rep m - rep k) := by rw [map_sub, neg_sub]
      rw [this]
      exact (IA ^ k).neg_mem (hmap_J htr)
    obtain ⟨a, ha⟩ := a_isAdicComplete.prec' (fun k => φ₀ (rep k)) hcauchy
    refine ⟨a, fun k s hs => ?_⟩
    have heq : Submodule.Quotient.mk (p := J ^ k • (⊤ : Submodule S S)) s =
        Submodule.Quotient.mk (rep k) := hs.trans (hrep k).symm
    rw [Submodule.Quotient.eq] at heq
    simp only [Ideal.smul_eq_mul, Ideal.mul_top] at heq
    have hak := ha k
    rw [SModEq.sub_mem] at hak
    simp only [Ideal.smul_eq_mul, Ideal.mul_top] at hak
    have hsplit : φ₀ s - a = φ₀ (s - rep k) + (φ₀ (rep k) - a) := by rw [map_sub]; ring
    rw [hsplit]
    exact (IA ^ k).add_mem (hmap_J heq) hak
  have huniq : ∀ (a₁ a₂ : A), (∀ k : ℕ, a₁ - a₂ ∈ IA ^ k) → a₁ = a₂ := by
    intro a₁ a₂ h
    refine sub_eq_zero.mp (a_isAdicComplete.haus' (a₁ - a₂) fun k => ?_)
    rw [SModEq.zero]
    simpa [Ideal.smul_eq_mul, Ideal.mul_top] using h k
  let liftFn : R2 → A := fun ξ => (hex_lim ξ).choose
  have hlift : ∀ (ξ : R2) (k : ℕ) (s : S),
      Submodule.Quotient.mk (p := J ^ k • (⊤ : Submodule S S)) s = ξ.1 k →
        φ₀ s - liftFn ξ ∈ IA ^ k := fun ξ => (hex_lim ξ).choose_spec
  have hlift_eq : ∀ (ξ : R2) (a : A),
      (∀ k : ℕ, ∃ s : S,
        Submodule.Quotient.mk (p := J ^ k • (⊤ : Submodule S S)) s = ξ.1 k ∧
          φ₀ s - a ∈ IA ^ k) → liftFn ξ = a := by
    intro ξ a h
    refine huniq (liftFn ξ) a fun k => ?_
    obtain ⟨s, hs, hsa⟩ := h k
    have hsx := hlift ξ k s hs
    have : liftFn ξ - a = (φ₀ s - a) - (φ₀ s - liftFn ξ) := by ring
    rw [this]
    exact (IA ^ k).sub_mem hsa hsx
  let φ : R2 →ₐ[V] A :=
    { toFun := liftFn
      map_zero' := hlift_eq 0 0 fun k => ⟨0, rfl, by simp⟩
      map_one' := hlift_eq 1 1 fun k => ⟨1, rfl, by simp⟩
      map_add' := fun ξ η => hlift_eq (ξ + η) (liftFn ξ + liftFn η) fun k => by
        obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (ξ.1 k)
        obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (η.1 k)
        refine ⟨s + t, ?_, ?_⟩
        · change Submodule.Quotient.mk s + Submodule.Quotient.mk t = ξ.1 k + η.1 k
          rw [hs, ht]
        · have : φ₀ (s + t) - (liftFn ξ + liftFn η) =
              (φ₀ s - liftFn ξ) + (φ₀ t - liftFn η) := by rw [map_add]; ring
          rw [this]
          exact (IA ^ k).add_mem (hlift ξ k s hs) (hlift η k t ht)
      map_mul' := fun ξ η => hlift_eq (ξ * η) (liftFn ξ * liftFn η) fun k => by
        obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (ξ.1 k)
        obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (η.1 k)
        refine ⟨s * t, ?_, ?_⟩
        · change Submodule.Quotient.mk s * Submodule.Quotient.mk t = ξ.1 k * η.1 k
          rw [hs, ht]
        · have : φ₀ (s * t) - liftFn ξ * liftFn η =
              (φ₀ s - liftFn ξ) * φ₀ t + liftFn ξ * (φ₀ t - liftFn η) := by rw [map_mul]; ring
          rw [this]
          exact (IA ^ k).add_mem ((IA ^ k).mul_mem_right _ (hlift ξ k s hs))
            ((IA ^ k).mul_mem_left _ (hlift η k t ht))
      commutes' := fun v => hlift_eq (algebraMap V R2 v) (algebraMap V A v) fun k =>
        ⟨MvPolynomial.C v, rfl, by
          rw [show φ₀ (MvPolynomial.C v) = algebraMap V A v
            from MvPolynomial.aeval_C _ v, sub_self]; exact (IA ^ k).zero_mem⟩ }
  refine ⟨φ, fun a => ?_⟩
  classical
  have hd_mem : ∀ n : ℕ, kmon (gammaNat (n / 3)) * bcoeff n a.1 ∈ vSubring := fun n => by
    rw [mem_vSubring_iff]
    by_cases h0 : bcoeff n a.1 = 0
    · left; simp [h0]
    · right
      rw [kval_mul (kmon_ne_zero _) h0, kval_kmon, gammaNat_coe]
      linarith [(a.2 n).resolve_left h0]
  let d : ℕ → V := fun n => ⟨kmon (gammaNat (n / 3)) * bcoeff n a.1, hd_mem n⟩
  have hfin_k : ∀ k : ℕ, {n : ℕ | (d n).1 ≠ 0 ∧ kval (d n).1 < (k : ℚ)}.Finite := fun k => by
    refine (a.1.2 ((k : ℚ) + 1)).subset ?_
    intro n ⟨hdn, hlt⟩
    have han : bcoeff n a.1 ≠ 0 := right_ne_zero_of_mul hdn
    rw [kval_mul (kmon_ne_zero _) han, kval_kmon, gammaNat_coe] at hlt
    refine ⟨han, ?_⟩
    have hdiv : (n : ℚ) / 3 < ((n / 3 : ℕ) : ℚ) + 1 := by
      rw [div_lt_iff₀ (by norm_num)]
      have : n < 3 * (n / 3) + 3 := by omega
      have hq : (n : ℚ) < 3 * ((n / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast this
      linarith
    change kval (bcoeff n a.1) + (n : ℚ) / 3 < (k : ℚ) + 1; linarith
  let termS : ℕ → S := fun n =>
    MvPolynomial.C (d n) * MvPolynomial.X 0 ^ (n % 3) * MvPolynomial.X 1 ^ (n / 3)
  let P : ℕ → S := fun k => (hfin_k k).toFinset.sum termS
  have hterm_mem : ∀ {k n : ℕ}, n ∉ (hfin_k k).toFinset → termS n ∈ J ^ k := by
    intro k n hn
    rw [Set.Finite.mem_toFinset] at hn
    have hdv : d n ∈ (Ideal.span {piV}) ^ k := by
      rw [mem_span_piV_pow_iff]
      by_cases h0 : (d n).1 = 0
      · simp [h0]
      · have hge : (k : ℚ) ≤ kval (d n).1 := not_lt.mp fun hlt => hn ⟨h0, hlt⟩
        rw [orderTop_eq_kord h0, WithTop.coe_le_coe]
        exact hge
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdv
    obtain ⟨u, hu⟩ := hdv
    have hCmem : MvPolynomial.C (d n) ∈ J ^ k := by
      rw [hu, map_mul, map_pow]
      exact (J ^ k).mul_mem_right _
        (Ideal.pow_mem_pow
          (Ideal.mem_map_of_mem (MvPolynomial.C : V →+* S) (Ideal.mem_span_singleton_self piV)) k)
    exact (J ^ k).mul_mem_right _ ((J ^ k).mul_mem_right _ hCmem)
  have hP_coh : ∀ {k m : ℕ} (hkm : k ≤ m),
      @Submodule.factor S S _ _ _ (J ^ m • (⊤ : Submodule S S))
        (J ^ k • (⊤ : Submodule S S))
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right hkm))
        (Submodule.Quotient.mk (P m)) = Submodule.Quotient.mk (P k) := by
    intro k m hkm
    change Submodule.Quotient.mk (p := J ^ k • (⊤ : Submodule S S)) (P m) =
      Submodule.Quotient.mk (P k)
    rw [Submodule.Quotient.eq]
    simp only [Ideal.smul_eq_mul, Ideal.mul_top]
    have hsub : (hfin_k k).toFinset ⊆ (hfin_k m).toFinset := fun n hn => by
      rw [Set.Finite.mem_toFinset] at hn ⊢
      exact ⟨hn.1, hn.2.trans_le (by exact_mod_cast hkm)⟩
    have hdiff : P m - P k = ((hfin_k m).toFinset \ (hfin_k k).toFinset).sum termS :=
      (eq_sub_of_add_eq (Finset.sum_sdiff hsub)).symm
    rw [hdiff]
    exact (J ^ k).sum_mem fun n hn => hterm_mem (Finset.mem_sdiff.mp hn).2
  let ξ : R2 := ⟨fun k => Submodule.Quotient.mk (P k), fun hkm => hP_coh hkm⟩
  refine ⟨ξ, hlift_eq ξ a fun k => ⟨P k, rfl, ?_⟩⟩
  rw [mem_span_piA_pow_iff]
  intro n
  have hterm_val : ∀ m : ℕ, (φ₀ (termS m)).1 = bmon (bcoeff m a.1) m := by
    intro m
    simp only [termS, map_mul, map_pow]
    have hC : φ₀ (MvPolynomial.C (d m)) = algebraMap V A (d m) := MvPolynomial.aeval_C _ _
    have hX0 : φ₀ (MvPolynomial.X 0) = xA := by
      change MvPolynomial.aeval _ (MvPolynomial.X (0 : Fin 2)) = xA
      rw [MvPolynomial.aeval_X]; simp
    have hX1 : φ₀ (MvPolynomial.X 1) = yA := by
      change MvPolynomial.aeval _ (MvPolynomial.X (1 : Fin 2)) = yA
      rw [MvPolynomial.aeval_X]; simp
    rw [hC, hX0, hX1, mul_assoc, Subring.coe_mul, algebraMap_VA_apply]
    change bmon (d m).1 0 * ((xA ^ (m % 3) * yA ^ (m / 3) : A) : B) = _
    rw [xA_pow_mul_yA_pow, bmon_mul, zero_add,
      show 3 * (m / 3) + m % 3 = m from Nat.div_add_mod m 3]
    congr 1
    change (kmon (gammaNat (m / 3)) * bcoeff m a.1) * kmon (-gammaNat (m / 3)) = bcoeff m a.1
    rw [mul_right_comm, ← kmon_add, add_neg_cancel, kmon_zero, one_mul]
  have hPk_coeff : bcoeff n (φ₀ (P k)).1 =
      if n ∈ (hfin_k k).toFinset then bcoeff n a.1 else 0 := by
    simp only [P, map_sum, AddSubmonoidClass.coe_finsetSum]
    have hcoeB : (∑ i ∈ (hfin_k k).toFinset, (φ₀ (termS i)).1).1 =
        ∑ i ∈ (hfin_k k).toFinset, (φ₀ (termS i)).1.1 := AddSubmonoidClass.coe_finsetSum _ _
    change PowerSeries.coeff n (∑ i ∈ (hfin_k k).toFinset, (φ₀ (termS i)).1).1 = _
    rw [hcoeB, map_sum]
    have : ∀ m ∈ (hfin_k k).toFinset,
        PowerSeries.coeff n (φ₀ (termS m)).1.1 = if n = m then bcoeff m a.1 else 0 := by
      intro m _
      change bcoeff n (φ₀ (termS m)).1 = _
      rw [hterm_val m, bcoeff_bmon]
    rw [Finset.sum_congr rfl this]
    by_cases hn : n ∈ (hfin_k k).toFinset
    · rw [Finset.sum_eq_single n (fun m _ hmn => if_neg hmn.symm) (fun h => (h hn).elim),
        if_pos rfl, if_pos hn]
    · rw [if_neg hn]
      exact Finset.sum_eq_zero fun m hm => if_neg (fun hnm : n = m => hn (hnm.symm ▸ hm))
  change bcoeff n (φ₀ (P k)).1 - bcoeff n a.1 = 0 ∨
    (k : ℚ) ≤ kval (bcoeff n (φ₀ (P k)).1 - bcoeff n a.1) + ((n / 3 : ℕ) : ℚ)
  rw [hPk_coeff]
  by_cases hn : n ∈ (hfin_k k).toFinset
  · left; rw [if_pos hn, sub_self]
  · rw [if_neg hn, zero_sub, neg_eq_zero, kval_neg]
    by_cases han : bcoeff n a.1 = 0
    · left; exact han
    · right
      rw [Set.Finite.mem_toFinset] at hn
      have hdn : (d n).1 ≠ 0 := mul_ne_zero (kmon_ne_zero _) han
      have hge : (k : ℚ) ≤ kval (d n).1 := not_lt.mp fun hlt => hn ⟨hdn, hlt⟩
      rw [kval_mul (kmon_ne_zero _) han, kval_kmon, gammaNat_coe] at hge
      linarith

/-! ### Section 5: `B ≅ A[1/ϖ]` and non-adhesiveness of `(A⁺, (ϖ) A⁺)` -/

noncomputable instance instAlgebraAB : Algebra A B := aSubring.subtype.toAlgebra

lemma b_isLocalization : IsLocalization (Submonoid.powers piA) B where
  map_units := by
    rintro ⟨_, k, rfl⟩
    refine ⟨⟨bmon (kmon (gammaNat k)) 0, bmon (kmon (-gammaNat k)) 0, ?_, ?_⟩,
      (piA_pow_val k).symm⟩
    · rw [bmon_mul, ← kmon_add, add_neg_cancel, kmon_zero]
      exact bmon_one_zero
    · rw [bmon_mul, ← kmon_add, neg_add_cancel, kmon_zero]
      exact bmon_one_zero
  surj b := by
    obtain ⟨M, hM⟩ := isConvSeries_lower_bound b.2
    obtain ⟨k, hk⟩ := exists_nat_gt (-M + 1)
    have ha_mem : bmon (kmon (gammaNat k)) 0 * b ∈ aSubring := fun n => by
      rw [bcoeff_mul_bmon_zero]
      by_cases hbn : bcoeff n b = 0
      · left; simp [hbn]
      · right
        rw [kval_mul (kmon_ne_zero _) hbn, kval_kmon, gammaNat_coe]
        have hMn : M ≤ kval (bcoeff n b) + (n : ℚ) / 3 := hM n hbn
        have hdiv : (n : ℚ) / 3 - 1 < ((n / 3 : ℕ) : ℚ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]
          have : n < 3 * (n / 3) + 3 := by omega
          have hq : (n : ℚ) < 3 * ((n / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast this
          linarith
        linarith
    refine ⟨(⟨bmon (kmon (gammaNat k)) 0 * b, ha_mem⟩, ⟨piA ^ k, k, rfl⟩), ?_⟩
    change b * ((piA ^ k : A) : B) = bmon (kmon (gammaNat k)) 0 * b
    rw [piA_pow_val, mul_comm]
  exists_of_eq {a₁ a₂} h := ⟨1, by simp [Subtype.ext h]⟩

/-- The integral closure `B⁺` of `A` in `B`. -/
noncomputable abbrev Bplus : Subalgebra A B := integralClosure A B

lemma bplus_gaussVal_nonneg (x : Bplus) (hx : x.1 ≠ 0) : (0 : ℚ) ≤ gaussVal x.1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hPmon, hPeval⟩ := x.2
  let d := P.natDegree
  have hlead : x.1 ^ d = -(Finset.range d).sum (fun i => (P.coeff i).1 * x.1 ^ i) := by
    have hsum : Polynomial.eval₂ (algebraMap A B) x.1 P =
        (Finset.range (d + 1)).sum (fun i => (P.coeff i).1 * x.1 ^ i) := by
      rw [Polynomial.eval₂_eq_sum_range]; rfl
    rw [hsum, Finset.sum_range_succ] at hPeval
    have hcd : P.coeff d = 1 := hPmon.coeff_natDegree
    rw [hcd, Subring.coe_one, one_mul] at hPeval
    exact eq_neg_of_add_eq_zero_right hPeval
  have hd_pos : 0 < d := by
    by_contra hd0
    simp only [not_lt, Nat.le_zero] at hd0
    rw [hd0, Finset.range_zero, Finset.sum_empty, neg_zero, pow_zero] at hlead
    exact one_ne_zero (α := K) (by simpa [bcoeff] using congrArg (bcoeff 0) hlead)
  obtain ⟨hxd_ne, hxd_val⟩ := gaussVal_pow hx d
  have hrhs := gaussVal_finset_sum_ge (Finset.range d)
    (fun i => (P.coeff i).1 * x.1 ^ i) (((d - 1 : ℕ) : ℚ) * gaussVal x.1) fun i hi => by
      by_cases hci : (P.coeff i).1 = 0
      · left; simp [hci]
      · right
        obtain ⟨hxi_ne, hxi_val⟩ := gaussVal_pow hx i
        obtain ⟨_, hmul_val⟩ := gaussVal_mul hci hxi_ne
        rw [hmul_val, hxi_val]
        have hai := a_gaussVal_nonneg (a := P.coeff i) hci
        have hile : (i : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by
          have : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
          exact_mod_cast this
        have hmul_le : ((d - 1 : ℕ) : ℚ) * gaussVal x.1 ≤ (i : ℚ) * gaussVal x.1 :=
          mul_le_mul_of_nonpos_right hile hlt.le
        linarith
  have hneg_eq : ∀ u : B, u ≠ 0 → gaussVal (-u) = gaussVal u := by
    intro u hu
    have h1 : gaussVal (-u) ≤ gaussVal u := by
      rw [gaussVal_of_ne_zero hu]
      obtain ⟨n₀, hn₀, hw₀, _, _⟩ := (exists_gaussVal hu).choose_spec
      have hn₀' : bcoeff n₀ (-u) ≠ 0 := by
        change -bcoeff n₀ u ≠ 0; exact neg_ne_zero.mpr hn₀
      have hle := gaussVal_le_termVal hn₀'
      have htv : termVal n₀ (bcoeff n₀ (-u)) = termVal n₀ (bcoeff n₀ u) := by
        change kval (-bcoeff n₀ u) + _ = kval (bcoeff n₀ u) + _
        rw [kval_neg]
      linarith
    have h2 : gaussVal u ≤ gaussVal (-u) := by
      have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
      rw [gaussVal_of_ne_zero hnu]
      obtain ⟨n₀, hn₀, hw₀, _, _⟩ := (exists_gaussVal hnu).choose_spec
      have hn₀' : bcoeff n₀ u ≠ 0 := fun h => hn₀ (by change -bcoeff n₀ u = 0; simp [h])
      have hle := gaussVal_le_termVal hn₀'
      have htv : termVal n₀ (bcoeff n₀ (-u)) = termVal n₀ (bcoeff n₀ u) := by
        change kval (-bcoeff n₀ u) + _ = kval (bcoeff n₀ u) + _
        rw [kval_neg]
      linarith
    exact le_antisymm h1 h2
  rcases hrhs with h0 | hge
  · rw [h0, neg_zero] at hlead
    exact hxd_ne hlead
  · have hsum_ne : (Finset.range d).sum (fun i => (P.coeff i).1 * x.1 ^ i) ≠ 0 :=
      fun h0 => hxd_ne (by rw [hlead, h0, neg_zero])
    have hlhs_val : gaussVal (x.1 ^ d) =
        gaussVal ((Finset.range d).sum (fun i => (P.coeff i).1 * x.1 ^ i)) := by
      rw [hlead, hneg_eq _ hsum_ne]
    rw [← hlhs_val, hxd_val] at hge
    have hd_sub : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
      have : 1 ≤ d := hd_pos
      exact_mod_cast Nat.cast_sub (R := ℚ) this
    rw [hd_sub] at hge
    linarith

lemma bplus_coeff0_nonneg (x : Bplus) :
    bcoeff 0 x.1 = 0 ∨ (0 : ℚ) ≤ kval (bcoeff 0 x.1) := by
  by_cases h0 : bcoeff 0 x.1 = 0
  · left; exact h0
  · right
    have hx : x.1 ≠ 0 := fun h => h0 (by simp [h, bcoeff])
    have hle := (bplus_gaussVal_nonneg x hx).trans (gaussVal_le_termVal h0)
    dsimp [termVal] at hle; linarith

lemma bplus_coeff1_gt_neg_third (x : Bplus) :
    bcoeff 1 x.1 = 0 ∨ -(1 / 3 : ℚ) < kval (bcoeff 1 x.1) := by
  by_cases h0 : bcoeff 1 x.1 = 0
  · left; exact h0
  · right
    have hx : x.1 ≠ 0 := fun h => h0 (by simp [h, bcoeff])
    have hle := (bplus_gaussVal_nonneg x hx).trans (gaussVal_le_termVal h0)
    have hge : -(1 / 3 : ℚ) ≤ kval (bcoeff 1 x.1) := by dsimp [termVal] at hle; linarith
    exact lt_of_le_of_ne hge (dyadic_ne_neg_third (kord (bcoeff 1 x.1))).symm

/-- For every dyadic `q ∈ Γ` with `0 ≤ q < 1/3`, the element `z_q = t^{-q} X ∈ B` is integral
over `A` (since `z_q^3 = t^{1 - 3q} Y ∈ A`). -/
lemma zq_mem_bplus (q : Γ) (hq : (q : ℚ) < 1 / 3) : bmon (kmon (-q)) 1 ∈ Bplus := by
  have hcube_mem : (bmon (kmon (-q)) 1) ^ 3 ∈ aSubring := by
    have hcube : (bmon (kmon (-q)) 1) ^ 3 = bmon (kmon (-(3 • q))) 3 := by
      rw [pow_succ, pow_succ, pow_one, bmon_mul, bmon_mul, ← kmon_add, ← kmon_add]
      congr 2
      · ext; change -(q : ℚ) + -(q : ℚ) + -(q : ℚ) = -(3 * (q : ℚ)); ring
    rw [hcube]
    intro n
    by_cases hn : n = 3
    · subst hn; right
      simp only [bcoeff_bmon, ↓reduceIte, kval_kmon]
      have : ((-(3 • q) : Γ) : ℚ) = -3 * (q : ℚ) := by
        change -(3 * (q : ℚ)) = -3 * (q : ℚ); ring
      rw [this]
      have hd : ((3 / 3 : ℕ) : ℚ) = 1 := by norm_num
      rw [hd]; linarith
    · left; simp [bcoeff_bmon, hn]
  let c : A := ⟨(bmon (kmon (-q)) 1) ^ 3, hcube_mem⟩
  refine ⟨Polynomial.X ^ 3 - Polynomial.C c, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C c (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_self _

/-- The pair `(B⁺, (ϖ) B⁺)` is not adhesive: the `(ϖ)`-torsion submodule of the cyclic module
`B⁺ / (X · B⁺)` is not finitely generated over `B⁺`. -/
lemma bplus_coeff0_eq_zero_of_torsion (g : Bplus) (n : ℕ)
    (h : (algebraMap A Bplus piA) ^ n * g ∈ Ideal.span {algebraMap A Bplus xA}) :
    bcoeff 0 g.1 = 0 := by
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  have hc0_eq : bcoeff 0 (((piA ^ n : A) : B) * g.1) = bcoeff 0 (xA.1 * w.1) :=
    congrArg (bcoeff 0) (show ((piA ^ n : A) : B) * g.1 = xA.1 * w.1 from congrArg Subtype.val hw)
  rw [piA_pow_val, bcoeff_mul_bmon_zero] at hc0_eq
  have hrhs0 : bcoeff 0 (xA.1 * w.1) = 0 := by
    change PowerSeries.coeff 0 (PowerSeries.monomial 1 (1 : K) * w.1.1) = 0
    rw [PowerSeries.coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} from rfl,
      Finset.sum_singleton]
    have h01 : PowerSeries.coeff 0 (PowerSeries.monomial 1 (1 : K)) = 0 := by
      rw [PowerSeries.coeff_monomial, if_neg (by norm_num)]
    rw [h01, zero_mul]
  rw [hrhs0] at hc0_eq
  exact (mul_eq_zero.mp hc0_eq).resolve_left (kmon_ne_zero _)

lemma kval_ge_of_eq_add {z a b : K} (hz : z ≠ 0) (hab : z = a + b) {μ : ℚ}
    (ha : a = 0 ∨ μ ≤ kval a) (hb : b = 0 ∨ μ ≤ kval b) : μ ≤ kval z := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at hab; rw [hab]; exact hb.resolve_left (hab ▸ hz)
  · by_cases hb0 : b = 0
    · rw [hb0, add_zero] at hab; rw [hab]; exact ha.resolve_left ha0
    · rw [hab]
      exact (le_min (ha.resolve_left ha0) (hb.resolve_left hb0)).trans
        (kval_add_ge ha0 hb0 (hab ▸ hz))

lemma bplus_zq_not_in_sum {ι : Type*} (S : Finset ι) (c g : ι → Bplus) (u : Bplus)
    (hg0 : ∀ t ∈ S, bcoeff 0 (g t).1 = 0)
    (μ : ℚ) (hμ0 : μ ≤ 0) (hμg : ∀ t ∈ S, bcoeff 1 (g t).1 = 0 ∨ μ ≤ kval (bcoeff 1 (g t).1))
    (q : Γ) (hneg_q : -(q : ℚ) < μ)
    (heq : bmon (kmon (-q)) 1 = (S.sum (fun t => c t * g t)).1 + xA.1 * u.1) : False := by
  have hcoeff1 := congrArg (bcoeff 1) heq
  have hlhs : bcoeff 1 (bmon (kmon (-q)) 1) = kmon (-q) := by simp [bcoeff_bmon]
  have hxBu : bcoeff 1 (xA.1 * u.1) = bcoeff 0 u.1 := by
    change PowerSeries.coeff 1 (PowerSeries.monomial 1 (1 : K) * u.1.1) = PowerSeries.coeff 0 u.1.1
    rw [PowerSeries.coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl,
      Finset.sum_pair (fun h0 => Nat.zero_ne_one (congrArg Prod.fst h0))]
    simp [PowerSeries.coeff_monomial]
  have hsum1 : bcoeff 1 (S.sum (fun t => c t * g t)).1 =
      S.sum (fun t => bcoeff 0 (c t).1 * bcoeff 1 (g t).1 +
        bcoeff 1 (c t).1 * bcoeff 0 (g t).1) := by
    have hcoe : (S.sum (fun t => c t * g t)).1.1 = S.sum (fun t => (c t * g t).1.1) := by
      simp only [AddSubmonoidClass.coe_finsetSum]
    change PowerSeries.coeff 1 (S.sum (fun t => c t * g t)).1.1 = _
    rw [hcoe, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change PowerSeries.coeff 1 ((c t).1.1 * (g t).1.1) = _
    rw [PowerSeries.coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl,
      Finset.sum_pair (fun h0 => Nat.zero_ne_one (congrArg Prod.fst h0))]
    rfl
  have hsum_ge : bcoeff 1 (S.sum (fun t => c t * g t)).1 = 0 ∨
      μ ≤ kval (bcoeff 1 (S.sum (fun t => c t * g t)).1) := by
    rw [hsum1]
    refine finset_sum_kval_ge S _ μ fun t ht => ?_
    rw [hg0 t ht, mul_zero, add_zero]
    by_cases h0 : bcoeff 0 (c t).1 * bcoeff 1 (g t).1 = 0
    · left; exact h0
    · right
      have hc0 : bcoeff 0 (c t).1 ≠ 0 := left_ne_zero_of_mul h0
      have hg1 : bcoeff 1 (g t).1 ≠ 0 := right_ne_zero_of_mul h0
      rw [kval_mul hc0 hg1]
      exact ((hμg t ht).resolve_left hg1).trans
        (le_add_of_nonneg_left ((bplus_coeff0_nonneg (c t)).resolve_left hc0))
  have hu_ge : bcoeff 0 u.1 = 0 ∨ μ ≤ kval (bcoeff 0 u.1) :=
    (bplus_coeff0_nonneg u).imp_right (hμ0.trans ·)
  have hrhs : bcoeff 1 ((S.sum (fun t => c t * g t)).1 + xA.1 * u.1) =
      bcoeff 1 (S.sum (fun t => c t * g t)).1 + bcoeff 0 u.1 := by
    rw [← hxBu]; exact map_add _ _ _
  rw [hlhs, hrhs] at hcoeff1
  have hge := kval_ge_of_eq_add (kmon_ne_zero (-q)) hcoeff1 hsum_ge hu_ge
  rw [kval_kmon] at hge
  exact not_le_of_gt hneg_q hge

lemma bplus_not_adhesive :
    ¬ IsAdhesivePair Bplus (Ideal.span {algebraMap A Bplus piA}) := by
  rintro ⟨_, _, hadh⟩
  let piB : Bplus := algebraMap A Bplus piA
  let xB : Bplus := algebraMap A Bplus xA
  let IX : Ideal Bplus := Ideal.span {xB}
  let M : Type := Bplus ⧸ IX
  have hfinT : Module.Finite Bplus (iTorsionSubmodule (Ideal.span {piB}) M) :=
    hadh M inferInstance
  classical
  obtain ⟨S, hS⟩ := @Module.Finite.fg_top Bplus _ _ _ _ hfinT
  let val1 : Bplus → ℚ := fun g =>
    if bcoeff 1 g.1 = 0 then 0 else kval (bcoeff 1 g.1)
  have hval1_gt : ∀ g : Bplus, -(1 / 3 : ℚ) < val1 g := fun g => by
    dsimp [val1]
    split_ifs with h0
    · norm_num
    · exact (bplus_coeff1_gt_neg_third g).resolve_left h0
  choose liftG hliftG using fun t : iTorsionSubmodule (Ideal.span {piB}) M =>
    Ideal.Quotient.mk_surjective t.1
  let μ : ℚ := (insert (0 : ℚ) (S.image (fun t => val1 (liftG t)))).min'
    (Finset.insert_nonempty _ _)
  have hμ_le_zero : μ ≤ 0 := Finset.min'_le _ 0 (Finset.mem_insert_self _ _)
  have hμ_gt : -(1 / 3 : ℚ) < μ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · norm_num
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hval1_gt (liftG t)
  obtain ⟨q, _, hq_lt, hneg_q_lt⟩ := exists_dyadic_approx_third hμ_gt
  let zq : Bplus := ⟨bmon (kmon (-q)) 1, zq_mem_bplus q hq_lt⟩
  have hzq_tors : Ideal.Quotient.mk IX zq ∈ iTorsionSubmodule (Ideal.span {piB}) M := by
    refine ⟨1, fun r hr => ?_⟩
    rw [pow_one, Ideal.mem_span_singleton] at hr
    obtain ⟨w, rfl⟩ := hr
    change Ideal.Quotient.mk IX ((piB * w) * zq) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hcoeff_mem : kmon (gammaNat 1 - q) ∈ vSubring := by
      rw [mem_vSubring_iff]; right
      rw [kval_kmon]
      change (0 : ℚ) ≤ (1 : ℚ) - (q : ℚ); linarith
    let vq : V := ⟨kmon (gammaNat 1 - q), hcoeff_mem⟩
    let uq : Bplus := algebraMap A Bplus (algebraMap V A vq)
    refine ⟨w * uq, ?_⟩
    have hpi_zq : piB * zq = xB * uq := by
      apply Subtype.ext
      change piA.1 * bmon (kmon (-q)) 1 = xA.1 * (algebraMap V A vq).1
      rw [show piA.1 = bmon (kmon (gammaNat 1)) 0 from rfl,
        show xA.1 = bmon 1 1 from rfl, algebraMap_VA_apply,
        bmon_mul, bmon_mul, zero_add, one_mul, ← kmon_add, ← sub_eq_add_neg]
    calc (piB * w) * zq = w * (piB * zq) := by ring
      _ = w * (xB * uq) := by rw [hpi_zq]
      _ = xB * (w * uq) := by ring
  let zT : iTorsionSubmodule (Ideal.span {piB}) M := ⟨Ideal.Quotient.mk IX zq, hzq_tors⟩
  have hz_span : zT ∈ Submodule.span Bplus (S : Set (iTorsionSubmodule (Ideal.span {piB}) M)) := by
    rw [hS]; trivial
  rw [Submodule.mem_span_finset] at hz_span
  obtain ⟨c, hc⟩ := hz_span
  have hmod : Ideal.Quotient.mk IX (S.sum (fun t => c t * liftG t)) = Ideal.Quotient.mk IX zq := by
    change Ideal.Quotient.mk IX (S.sum (fun t => c t * liftG t)) = zT.1
    rw [← hc.2, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hliftG t]; rfl
  have hsub_mem : zq - S.sum (fun t => c t * liftG t) ∈ IX :=
    Ideal.Quotient.eq.mp hmod.symm
  rw [Ideal.mem_span_singleton] at hsub_mem
  obtain ⟨u, hu⟩ := hsub_mem
  have heqB : zq.1 = (S.sum (fun t => c t * liftG t)).1 + xB.1 * u.1 := by
    have : zq = S.sum (fun t => c t * liftG t) + xB * u := by
      calc zq = (zq - S.sum (fun t => c t * liftG t)) + S.sum (fun t => c t * liftG t) := by ring
        _ = xB * u + S.sum (fun t => c t * liftG t) := by rw [hu]
        _ = S.sum (fun t => c t * liftG t) + xB * u := by ring
    exact congrArg Subtype.val this
  refine bplus_zq_not_in_sum S c liftG u (fun t _ => ?_) μ hμ_le_zero (fun t ht => ?_)
    q hneg_q_lt heqB
  · obtain ⟨n, hn⟩ := t.2
    have hpin : piB ^ n ∈ (Ideal.span {piB}) ^ n :=
      Ideal.pow_mem_pow (Ideal.mem_span_singleton_self piB) n
    have hkill : Ideal.Quotient.mk IX (piB ^ n * liftG t) = 0 := by
      have h1 := hn (piB ^ n) hpin
      rw [← hliftG t] at h1
      exact h1
    exact bplus_coeff0_eq_zero_of_torsion (liftG t) n (Ideal.Quotient.eq_zero_iff_mem.mp hkill)
  · by_cases hg1 : bcoeff 1 (liftG t).1 = 0
    · left; exact hg1
    · right
      have h2 : μ ≤ val1 (liftG t) :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))
      rwa [show val1 (liftG t) = kval (bcoeff 1 (liftG t).1) from if_neg hg1] at h2

/-! ### Section 6: Transport along ring isomorphisms and refutation of the main statement -/

lemma isAdhesivePair_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (h : IsAdhesivePair R I) :
    IsAdhesivePair S (Ideal.map e.toRingHom I) := by
  refine ⟨h.1.map e.toRingHom, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hfI, rfl⟩ : ∃ f ∈ I, e f = g := by
      have hmem : e.symm g ∈ I := by
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hg
        obtain ⟨f, hf, hfe⟩ := hg
        have : f = e.symm g := by rw [← hfe]; exact (e.symm_apply_apply f).symm
        exact this ▸ hf
      exact ⟨e.symm g, hmem, e.apply_symm_apply g⟩
    have : IsNoetherianRing (Localization.Away f) := h.2.1 f hfI
    have hpow : Submonoid.map e (Submonoid.powers f) = Submonoid.powers (e f) := by
      ext x; simp [Submonoid.mem_powers_iff]
    let eLoc : Localization.Away f ≃+* Localization.Away (e f) :=
      IsLocalization.ringEquivOfRingEquiv (Localization.Away f) (Localization.Away (e f)) e hpow
    exact isNoetherianRing_of_ringEquiv (Localization.Away f) eLoc
  · intro M _ _ hfinM
    let modRM : Module R M := Module.compHom M e.toRingHom
    have htopRM : (@Submodule.FG R M _ _ modRM (@Top.top (@Submodule R M _ _ modRM) _)) := by
      obtain ⟨s, hs⟩ := @Module.Finite.fg_top S M _ _ _ hfinM
      refine ⟨s, eq_top_iff.mpr fun m _ => ?_⟩
      have hm : m ∈ Submodule.span S (s : Set M) := by rw [hs]; trivial
      refine Submodule.span_induction
        (fun x hx => @Submodule.subset_span R M _ _ modRM (s : Set M) x hx)
        (@Submodule.zero_mem R M _ _ modRM _)
        (fun _ _ _ _ hx hy => @Submodule.add_mem R M _ _ modRM _ _ _ hx hy)
        (fun c x _ hx => ?_) hm
      have hcs : c • x = @SMul.smul R M modRM.toSMul (e.symm c) x := by
        change c • x = (e (e.symm c)) • x
        rw [e.apply_symm_apply]
      rw [hcs]
      exact @Submodule.smul_mem R M _ _ modRM _ _ (e.symm c) hx
    have hfinRM : @Module.Finite R M _ _ modRM :=
      ⟨htopRM⟩
    have hfinT := @h.2.2 M _ modRM hfinRM
    have hcarrier : ∀ m : M,
        m ∈ iTorsionSubmodule (Ideal.map e.toRingHom I) M ↔
          m ∈ @iTorsionSubmodule R _ I M _ modRM := by
      intro m
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, fun r hr => ?_⟩
        have hmr : e r ∈ (Ideal.map e.toRingHom I) ^ n := by
          rw [← Ideal.map_pow]
          exact Ideal.mem_map_of_mem e.toRingHom hr
        exact hn (e r) hmr
      · rintro ⟨n, hn⟩
        refine ⟨n, fun s hs => ?_⟩
        rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hs
        obtain ⟨r, hr, rfl⟩ := hs
        exact hn r hr
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top R (@iTorsionSubmodule R _ I M _ modRM) _ _ _ hfinT
    classical
    let sS : Finset (iTorsionSubmodule (Ideal.map e.toRingHom I) M) :=
      s.image (fun t => ⟨t.1, (hcarrier t.1).mpr t.2⟩)
    refine ⟨⟨sS, eq_top_iff.mpr fun t _ => ?_⟩⟩
    let tR : @iTorsionSubmodule R _ I M _ modRM := ⟨t.1, (hcarrier t.1).mp t.2⟩
    have htR : tR ∈ @Submodule.span R (@iTorsionSubmodule R _ I M _ modRM) _ _ _ (s : Set _) :=
      by rw [hs]; trivial
    obtain ⟨cr, _, hcr⟩ := (@Submodule.mem_span_finset R
      (@iTorsionSubmodule R _ I M _ modRM) _ _ _ s tR).mp htR
    have hsum_val : (s.sum fun x => (e (cr x)) •
        (⟨x.1, (hcarrier x.1).mpr x.2⟩ : iTorsionSubmodule (Ideal.map e.toRingHom I) M)) = t := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have h1 := congrArg Subtype.val hcr
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    rw [← hsum_val]
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ (e (cr x))
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))

lemma isAdhesivePair_of_universallyAdhesive {R : Type} [CommRing R] (I : Ideal R)
    (h : IsUniversallyAdhesivePair R I) : IsAdhesivePair R I := by
  let e : MvPolynomial (Fin 0) R ≃+* R := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv
  have h0 := isAdhesivePair_of_ringEquiv e (Ideal.map MvPolynomial.C I) (h 0)
  have hI : Ideal.map e.toRingHom (Ideal.map MvPolynomial.C I) = I := by
    rw [Ideal.map_map]
    have hcomp : e.toRingHom.comp (MvPolynomial.C : R →+* MvPolynomial (Fin 0) R) =
        RingHom.id R := by
      ext r; exact (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).commutes r
    rw [hcomp, Ideal.map_id]
  rwa [hI] at h0

theorem not_main : ¬ (∀ (V : Type) [CommRing V],
    IsRankOneValuationRing V →
    ∀ ϖ : V, IsPseudoUniformizer ϖ →
    IsAdicComplete (Ideal.span {ϖ}) V →
    ∀ (A : Type) [CommRing A] [Algebra V A],
      IsTopologicallyFiniteType ϖ A →
      IsTopUniversallyAdhesivePair (integralPlus ϖ A)
        (Ideal.span {plusUniformizer ϖ A})) := by
  intro hmain
  have htua := hmain V v_isRankOne piV piV_isPseudoUniformizer v_isAdicComplete
    A a_isTopologicallyFiniteType
  have hadh_plus : IsAdhesivePair (integralPlus piV A) (Ideal.span {plusUniformizer piV A}) :=
    isAdhesivePair_of_universallyAdhesive _ htua.1
  have : IsLocalization (Submonoid.powers piA) B := b_isLocalization
  let eLoc : Localization.Away piA ≃+* B :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away piA) B (RingEquiv.refl A)
      (Submonoid.map_id (Submonoid.powers piA))
  have heLoc_comm : ∀ a : A, eLoc (algebraMap A (Localization.Away piA) a) = algebraMap A B a :=
    fun a => IsLocalization.ringEquivOfRingEquiv_eq _ a
  have heLoc_symm_comm : ∀ a : A,
      eLoc.symm (algebraMap A B a) = algebraMap A (Localization.Away piA) a :=
    fun a => eLoc.symm_apply_eq.mpr (heLoc_comm a).symm
  let ePlus : integralPlus piV A ≃+* Bplus :=
    { toFun := fun x => ⟨eLoc x.1, by
        obtain ⟨P, hPm, hPe⟩ := x.2
        refine ⟨P, hPm, ?_⟩
        have h0 : eLoc.toRingHom
            (Polynomial.eval₂ (algebraMap A (Localization.Away piA)) x.1 P) = 0 := by
          rw [show Polynomial.eval₂ (algebraMap A (Localization.Away piA)) x.1 P = 0 from hPe,
            map_zero]
        rw [Polynomial.hom_eval₂,
          show eLoc.toRingHom.comp (algebraMap A (Localization.Away piA)) = algebraMap A B
            from RingHom.ext heLoc_comm] at h0
        exact h0⟩
      invFun := fun y => ⟨eLoc.symm y.1, by
        obtain ⟨P, hPm, hPe⟩ := y.2
        refine ⟨P, hPm, ?_⟩
        have h0 : eLoc.symm.toRingHom (Polynomial.eval₂ (algebraMap A B) y.1 P) = 0 := by
          rw [hPe, map_zero]
        rw [Polynomial.hom_eval₂,
          show eLoc.symm.toRingHom.comp (algebraMap A B) = algebraMap A (Localization.Away piA)
            from RingHom.ext heLoc_symm_comm] at h0
        exact h0⟩
      left_inv := fun x => Subtype.ext (eLoc.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eLoc.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eLoc x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add eLoc x.1 y.1) }
  have hadh_B := isAdhesivePair_of_ringEquiv ePlus (Ideal.span {plusUniformizer piV A}) hadh_plus
  have hmap_pi : Ideal.map ePlus.toRingHom (Ideal.span {plusUniformizer piV A}) =
      Ideal.span {algebraMap A Bplus piA} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    apply Subtype.ext
    exact heLoc_comm piA
  rw [hmap_pi] at hadh_B
  exact bplus_not_adhesive hadh_B

end Mo503717

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503717.main) :=
  Mo503717.not_main
