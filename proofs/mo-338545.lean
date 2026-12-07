import OMAStatements.S_mo_338545
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FinCases

noncomputable section

namespace MO338545Proof

open OMA.S_mo_338545

/-. ### Section 1: The rank-`≤ 1` `3 × 3` matrix algebra `A₀` and its Weyl star deformation -/

abbrev Var6 := Fin 3 ⊕ Fin 3
abbrev P6 := MvPolynomial Var6 ℂ
abbrev PS := PowerSeries ℂ

def IsBalanced (d : Var6 →₀ ℕ) : Prop :=
  (∑ i : Fin 3, d (Sum.inl i)) = ∑ i : Fin 3, d (Sum.inr i)

noncomputable def A0Sub : Subalgebra ℂ P6 where
  carrier := {f : P6 | ∀ d ∈ f.support, IsBalanced d}
  add_mem' {f g} hf hg d hd :=
    (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hf d) (hg d)
  mul_mem' {f g} hf hg d hd := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
    obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have h1 : IsBalanced d₁ := hf d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
    have h2 : IsBalanced d₂ := hg d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    rw [← Finset.mem_antidiagonal.mp hmem]
    simp only [IsBalanced, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [h1, h2]
  algebraMap_mem' c d hd := by
    by_cases h0 : d = 0
    · subst h0; simp [IsBalanced]
    · rw [MvPolynomial.mem_support_iff] at hd
      change (MvPolynomial.C c : P6).coeff d ≠ 0 at hd
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm h0)] at hd
      exact (hd rfl).elim

abbrev A0 : Type := A0Sub

noncomputable def eExp (i j : Fin 3) : Var6 →₀ ℕ :=
  Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr j) (1 : ℕ)

lemma isBalanced_eExp (i j : Fin 3) : IsBalanced (eExp i j) := by
  simp [IsBalanced, eExp, Finsupp.single_apply]

noncomputable def Eij (i j : Fin 3) : A0 :=
  ⟨MvPolynomial.monomial (eExp i j) 1, fun d hd => by
    by_cases h : d = eExp i j
    · rw [h]; exact isBalanced_eExp i j
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_neg (Ne.symm h)] at hd
      exact absurd rfl hd⟩

lemma E12_mul_E23 : Eij 0 1 * Eij 1 2 = Eij 0 2 * Eij 1 1 := by
  apply Subtype.ext
  change MvPolynomial.monomial (eExp 0 1) (1 : ℂ) * MvPolynomial.monomial (eExp 1 2) 1 =
    MvPolynomial.monomial (eExp 0 2) 1 * MvPolynomial.monomial (eExp 1 1) 1
  simp only [MvPolynomial.monomial_mul, one_mul]
  congr 1; simp only [eExp]; abel

abbrev E6 := Module.End ℂ P6

def OpSeries : Type := ℕ → E6

namespace OpSeries

instance : AddCommGroup OpSeries := Pi.addCommGroup

instance : One OpSeries where
  one n := if n = 0 then 1 else 0

instance : Mul OpSeries where
  mul F G n := ∑ p ∈ Finset.antidiagonal n, F p.1 * G p.2

instance : SMul ℂ OpSeries where
  smul c F n := c • F n

instance : SMul PS OpSeries where
  smul s F n := ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 s • F p.2

lemma zero_def (n : ℕ) : (0 : OpSeries) n = 0 := rfl
lemma add_def (F G : OpSeries) (n : ℕ) : (F + G) n = F n + G n := rfl
lemma neg_def (F : OpSeries) (n : ℕ) : (-F) n = -F n := rfl
lemma sub_def (F G : OpSeries) (n : ℕ) : (F - G) n = F n - G n := rfl
lemma smul_c_def (c : ℂ) (F : OpSeries) (n : ℕ) : (c • F) n = c • F n := rfl
lemma one_def (n : ℕ) : (1 : OpSeries) n = if n = 0 then 1 else 0 := rfl
lemma mul_def (F G : OpSeries) (n : ℕ) :
    (F * G) n = ∑ p ∈ Finset.antidiagonal n, F p.1 * G p.2 := rfl
lemma smul_ps_def (s : PS) (F : OpSeries) (n : ℕ) :
    (s • F) n = ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 s • F p.2 := rfl

lemma sum_antidiag_assoc {M : Type*} [AddCommMonoid M] (n : ℕ) (φ : ℕ → ℕ → ℕ → M) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, φ q.1 q.2 p.2) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, φ p.1 q.1 q.2 := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y _ => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    rw [Finset.mem_sigma] at hx ⊢
    rcases hx with ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at h1 h2
    exact ⟨Finset.mem_antidiagonal.mpr (by dsimp at h1 h2 ⊢; omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hy
    rw [Finset.mem_sigma] at hy ⊢
    rcases hy with ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at h1 h2
    exact ⟨Finset.mem_antidiagonal.mpr (by dsimp at h1 h2 ⊢; omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    rw [Finset.mem_sigma] at hx; rcases hx with ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at h1 h2; dsimp at h1 h2
    have : c + d = a := h2
    subst this; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hy
    rw [Finset.mem_sigma] at hy; rcases hy with ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at h1 h2; dsimp at h1 h2
    have : c + d = b := h2
    subst this; rfl

instance : Ring OpSeries :=
  { (inferInstance : AddCommGroup OpSeries) with
    one_mul := fun F => funext fun n => by
      rw [mul_def, Finset.sum_eq_single (0, n)]
      · simp [one_def]
      · intro p _ hp; have : p.1 ≠ 0 := fun h => hp (by
          have := ‹p ∈ Finset.antidiagonal n›; rw [Finset.mem_antidiagonal] at this
          ext <;> dsimp <;> omega)
        simp [one_def, this]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add n)) h
    mul_one := fun F => funext fun n => by
      rw [mul_def, Finset.sum_eq_single (n, 0)]
      · simp [one_def]
      · intro p hp hne
        have : p.2 ≠ 0 := by rw [Finset.mem_antidiagonal] at hp; intro h; apply hne; ext <;> dsimp <;> omega
        simp [one_def, this]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero n)) h
    mul_assoc := fun F G H => funext fun n => by
      simp only [mul_def, Finset.sum_mul, Finset.mul_sum]
      rw [sum_antidiag_assoc n (fun a b c => (F a * G b) * H c)]
      simp only [_root_.mul_assoc]
    left_distrib := fun F G H => funext fun n => by
      simp only [mul_def, add_def, mul_add, Finset.sum_add_distrib]
    right_distrib := fun F G H => funext fun n => by
      simp only [mul_def, add_def, add_mul, Finset.sum_add_distrib]
    zero_mul := fun F => funext fun n => by simp [mul_def, zero_def]
    mul_zero := fun F => funext fun n => by simp [mul_def, zero_def] }

instance : Module PS OpSeries where
  one_smul F := funext fun n => by
    rw [smul_ps_def, Finset.sum_eq_single (0, n)]
    · simp [PowerSeries.coeff_one]
    · intro p hp hne
      have : p.1 ≠ 0 := by rw [Finset.mem_antidiagonal] at hp; intro h; apply hne; ext <;> dsimp <;> omega
      simp [PowerSeries.coeff_one, this]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add n)) h
  mul_smul s t F := funext fun n => by
    simp only [smul_ps_def, PowerSeries.coeff_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact sum_antidiag_assoc n (fun a b c => PowerSeries.coeff a s • PowerSeries.coeff b t • F c)
  smul_zero s := funext fun n => by simp [smul_ps_def, zero_def]
  smul_add s F G := funext fun n => by
    simp only [smul_ps_def, add_def, smul_add, Finset.sum_add_distrib]
  add_smul s t F := funext fun n => by
    simp only [smul_ps_def, add_def, map_add, add_smul, Finset.sum_add_distrib]
  zero_smul F := funext fun n => by simp [smul_ps_def, zero_def]

instance : Algebra PS OpSeries :=
  Algebra.ofModule
    (fun s F G => funext fun n => by
      simp only [smul_ps_def, mul_def, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
      exact sum_antidiag_assoc n (fun a b c => PowerSeries.coeff a s • (F b * G c)))
    (fun s F G => funext fun n => by
      simp only [smul_ps_def, mul_def, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      rw [← sum_antidiag_assoc n (fun a b c => PowerSeries.coeff b s • (F a * G c)),
        ← sum_antidiag_assoc n (fun a b c => PowerSeries.coeff a s • (F b * G c))]
      refine Finset.sum_congr rfl fun p _ =>
        Finset.Nat.sum_antidiagonal_swap (n := p.1)
          (f := fun q : ℕ × ℕ => PowerSeries.coeff q.1 s • (F q.2 * G p.2)))

instance : Module ℂ OpSeries where
  one_smul F := funext fun n => one_smul ℂ (F n)
  mul_smul a b F := funext fun n => mul_smul a b (F n)
  smul_zero a := funext fun _ => smul_zero a
  smul_add a F G := funext fun n => smul_add a (F n) (G n)
  add_smul a b F := funext fun n => add_smul a b (F n)
  zero_smul F := funext fun n => zero_smul ℂ (F n)

instance : IsScalarTower ℂ PS OpSeries where
  smul_assoc c s F := funext fun n => by
    simp only [smul_ps_def, smul_c_def, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul]

instance : Algebra ℂ OpSeries :=
  Algebra.ofModule
    (fun c F G => funext fun n => by
      simp only [mul_def, smul_c_def, Finset.smul_sum, smul_mul_assoc])
    (fun c F G => funext fun n => by
      simp only [mul_def, smul_c_def, Finset.smul_sum, mul_smul_comm])

lemma X_smul (F : OpSeries) :
    ((PowerSeries.X : PS) • F) 0 = 0 ∧
      ∀ n : ℕ, ((PowerSeries.X : PS) • F) (n + 1) = F n := by
  refine ⟨by simp [smul_ps_def, PowerSeries.coeff_zero_X], fun n => ?_⟩
  rw [smul_ps_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro b _ hb; simp [PowerSeries.coeff_X, hb]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma X_pow_smul_zero {r n : ℕ} (h : n < r) (F : OpSeries) :
    (((PowerSeries.X : PS) ^ r) • F) n = 0 := by
  induction r generalizing n F with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', mul_smul]
    cases n with
    | zero => exact (X_smul _).1
    | succ n => rw [(X_smul _).2]; exact ih (by omega) F

lemma X_pow_smul_add (r n : ℕ) (F : OpSeries) :
    (((PowerSeries.X : PS) ^ r) • F) (n + r) = F n := by
  induction r generalizing n F with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_smul, show n + (r + 1) = (n + r) + 1 by omega, (X_smul _).2]
    exact ih n F

def const (T : E6) : OpSeries := fun n => if n = 0 then T else 0

lemma const_mul (S T : E6) : const S * const T = const (S * T) := by
  funext n
  cases n with
  | zero => simp [mul_def, const]
  | succ n =>
    simp only [mul_def, const]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := by omega
      simp [h1, h2]
    · simp [h1]

noncomputable def mulOp (p : P6) : E6 := Algebra.lsmul ℂ ℂ P6 p
noncomputable def derivOp (i : Fin 3) : E6 := (MvPolynomial.pderiv (Sum.inl i)).toLinearMap
noncomputable def opX (i : Fin 3) : OpSeries := const (mulOp (MvPolynomial.X (Sum.inl i)))
noncomputable def opY (i : Fin 3) : OpSeries :=
  const (mulOp (MvPolynomial.X (Sum.inr i))) + (PowerSeries.X : PS) • const (derivOp i)

lemma mulOp_comm (p q : P6) : mulOp p * mulOp q = mulOp q * mulOp p := by
  apply LinearMap.ext; intro f; simp [mulOp, mul_left_comm]

lemma derivOp_mulOp (i : Fin 3) (p : P6) :
    derivOp i * mulOp p =
      mulOp p * derivOp i + mulOp (MvPolynomial.pderiv (Sum.inl i) p) := by
  apply LinearMap.ext; intro f
  change MvPolynomial.pderiv (Sum.inl i) (p * f) =
    p * MvPolynomial.pderiv (Sum.inl i) f + MvPolynomial.pderiv (Sum.inl i) p * f
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

lemma derivOp_comm (i j : Fin 3) : derivOp i * derivOp j = derivOp j * derivOp i := by
  apply LinearMap.ext; intro f
  simp only [Module.End.mul_apply, derivOp, Derivation.coeFn_coe]
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · have hne : (Sum.inl i : Var6) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
      have h1 : ((d - Finsupp.single (Sum.inl j) 1 : Var6 →₀ ℕ) (Sum.inl i)) = d (Sum.inl i) := by
        simp [hne]
      have h2 : ((d - Finsupp.single (Sum.inl i) 1 : Var6 →₀ ℕ) (Sum.inl j)) = d (Sum.inl j) := by
        simp [Ne.symm hne]
      have h3 : d - Finsupp.single (Sum.inl j) (1 : ℕ) - Finsupp.single (Sum.inl i) (1 : ℕ) =
          d - Finsupp.single (Sum.inl i) (1 : ℕ) - Finsupp.single (Sum.inl j) (1 : ℕ) := by
        ext w; simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
      rw [h1, h2, h3]; congr 1; ring
  | add p q hp hq => simp [hp, hq]

lemma opX_comm (i j : Fin 3) : opX i * opX j = opX j * opX i := by
  simp only [opX, const_mul, mulOp_comm]

lemma const_add (S T : E6) : const (S + T) = const S + const T := by
  funext n; simp only [const, add_def]; split_ifs <;> simp

lemma const_zero : const (0 : E6) = 0 := by
  funext n; simp only [const, zero_def]; split_ifs <;> rfl

lemma const_one : const (1 : E6) = 1 := rfl

lemma mulOp_zero : mulOp (0 : P6) = 0 := LinearMap.ext fun _ => by simp [mulOp]
lemma mulOp_one : mulOp (1 : P6) = 1 := LinearMap.ext fun _ => by simp [mulOp]

lemma opY_comm (i j : Fin 3) : opY i * opY j = opY j * opY i := by
  have h1 : derivOp i * mulOp (MvPolynomial.X (Sum.inr j)) =
      mulOp (MvPolynomial.X (Sum.inr j)) * derivOp i := by
    rw [derivOp_mulOp]; simp [MvPolynomial.pderiv_X, mulOp_zero]
  have h2 : derivOp j * mulOp (MvPolynomial.X (Sum.inr i)) =
      mulOp (MvPolynomial.X (Sum.inr i)) * derivOp j := by
    rw [derivOp_mulOp]; simp [MvPolynomial.pderiv_X, mulOp_zero]
  let A := const (mulOp (MvPolynomial.X (Sum.inr i)))
  let B := const (mulOp (MvPolynomial.X (Sum.inr j)))
  let C := (PowerSeries.X : PS) • const (derivOp i)
  let D := (PowerSeries.X : PS) • const (derivOp j)
  change (A + C) * (B + D) = (B + D) * (A + C)
  have hAB : A * B = B * A := by simp only [A, B, const_mul, mulOp_comm]
  have hCB : C * B = B * C := by
    simp only [C, B, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, const_mul, h1]
  have hAD : A * D = D * A := by
    simp only [A, D, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, const_mul, h2]
  have hCD : C * D = D * C := by
    simp only [C, D, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, const_mul, derivOp_comm]
  simp only [add_mul, mul_add, hAB, hCB, hAD, hCD]
  funext n; simp only [add_def]; abel

lemma opY_mul_opX (i j : Fin 3) :
    opY i * opX j =
      opX j * opY i + if i = j then (PowerSeries.X : PS) • (1 : OpSeries) else 0 := by
  dsimp only [opY, opX]
  rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    const_mul, const_mul, const_mul, const_mul,
    mulOp_comm (MvPolynomial.X (Sum.inr i)), derivOp_mulOp, const_add, smul_add, ← add_assoc]
  congr 1
  by_cases hij : i = j
  · subst hij
    have hp : MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl i) : P6) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [if_pos rfl, hp, mulOp_one, const_one]
  · have hne : (Sum.inl j : Var6) ≠ Sum.inl i := fun h => hij (Sum.inl.inj h.symm)
    have hp : MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl j) : P6) = 0 := by
      simp [MvPolynomial.pderiv_X, hne]
    rw [if_neg hij, hp, mulOp_zero, const_zero, smul_zero]

noncomputable def quantMon (d : Var6 →₀ ℕ) : OpSeries :=
  (opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * opX 2 ^ d (Sum.inl 2)) * (opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2))

noncomputable def quantPoly (f : P6) : OpSeries :=
  ∑ d ∈ f.support, f.coeff d • quantMon d

noncomputable def quantSeries (F : ℕ → A0) : OpSeries := fun n =>
  ∑ p ∈ Finset.antidiagonal n, quantPoly (F p.1).1 p.2

lemma opX_mul_quantMon (i : Fin 3) (d : Var6 →₀ ℕ) :
    opX i * quantMon d = quantMon (d + Finsupp.single (Sum.inl i) (1 : ℕ)) := by
  have hc : ∀ a b : Fin 3, ∀ m, opX a * opX b ^ m = opX b ^ m * opX a :=
    fun a b m => (Commute.pow_right (opX_comm a b) m).eq
  dsimp only [quantMon]
  rw [← mul_assoc (opX i)]
  refine congrArg₂ (· * ·) ?_ (by simp)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inl.injEq, Fin.reduceEq, ↓reduceIte, add_zero, pow_succ', mul_assoc]
  · simp only [Fin.mk_one, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inl.injEq, Fin.reduceEq, ↓reduceIte, add_zero, pow_succ']
    rw [← mul_assoc, ← mul_assoc, hc 1 0]; simp only [mul_assoc]
  · simp only [Fin.reduceFinMk, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inl.injEq, Fin.reduceEq, ↓reduceIte, add_zero, pow_succ']
    rw [← mul_assoc, ← mul_assoc, hc 2 0, mul_assoc (opX 0 ^ _), hc 2 1]; simp only [mul_assoc]

lemma quantMon_mul_opY (d : Var6 →₀ ℕ) (i : Fin 3) :
    quantMon d * opY i = quantMon (d + Finsupp.single (Sum.inr i) (1 : ℕ)) := by
  have hc : ∀ a b : Fin 3, ∀ m, opY a ^ m * opY b = opY b * opY a ^ m :=
    fun a b m => (Commute.pow_left (opY_comm a b) m).eq
  dsimp only [quantMon]
  rw [mul_assoc _ _ (opY i)]
  refine congrArg₂ (· * ·) (by simp) ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inr.injEq, Fin.reduceEq, ↓reduceIte, add_zero, pow_succ]
    rw [mul_assoc _ (opY 2 ^ _), hc 2 0,
      show opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * (opY 0 * opY 2 ^ d (Sum.inr 2)) =
        opY 0 ^ d (Sum.inr 0) * (opY 1 ^ d (Sum.inr 1) * opY 0) * opY 2 ^ d (Sum.inr 2) by
        simp only [mul_assoc],
      hc 1 0]; simp only [mul_assoc]
  · simp only [Fin.mk_one, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inr.injEq, Fin.reduceEq, ↓reduceIte, add_zero, pow_succ]
    rw [mul_assoc _ (opY 2 ^ _), hc 2 1]; simp only [mul_assoc]
  · simp only [Fin.reduceFinMk, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Sum.inr.injEq, Fin.reduceEq, ↓reduceIte, add_zero, pow_succ, mul_assoc]

lemma opY_mul_opX_pow (i : Fin 3) (m : ℕ) :
    opY i * opX i ^ m =
      opX i ^ m * opY i + (m : ℂ) • ((PowerSeries.X : PS) • opX i ^ (m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, opY_mul_opX, if_pos rfl, add_mul, mul_assoc, ih,
      mul_add, Algebra.smul_mul_assoc, one_mul, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m =>
      have h1 : opX i * (opX i ^ (m + 1) * opY i) = opX i ^ (m + 2) * opY i := by
        rw [← mul_assoc, ← pow_succ']
      have h2 : opX i * (((m + 1 : ℕ) : ℂ) • ((PowerSeries.X : PS) • opX i ^ (m + 1 - 1))) =
          ((m + 1 : ℕ) : ℂ) • ((PowerSeries.X : PS) • opX i ^ (m + 1)) := by
        rw [Nat.add_sub_cancel, Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← pow_succ']
      rw [h1, h2, add_assoc]
      have hc : ((m + 1 + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) + 1 := Nat.cast_succ (m + 1)
      rw [hc, add_smul, one_smul, ← pow_succ']

lemma opY_mul_quantMon (i : Fin 3) (d : Var6 →₀ ℕ) :
    opY i * quantMon d =
      quantMon (d + Finsupp.single (Sum.inr i) (1 : ℕ)) +
        (d (Sum.inl i) : ℂ) •
          ((PowerSeries.X : PS) • quantMon (d - Finsupp.single (Sum.inl i) (1 : ℕ))) := by
  have hne : ∀ a b : Fin 3, a ≠ b → opY a * opX b ^ d (Sum.inl b) =
      opX b ^ d (Sum.inl b) * opY a := fun a b hab =>
    (Commute.pow_right
      (show opY a * opX b = opX b * opY a by rw [opY_mul_opX, if_neg hab, add_zero]) _).eq
  let d' : Var6 →₀ ℕ := d - Finsupp.single (Sum.inl i) (1 : ℕ)
  have hprod : opY i * (opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * opX 2 ^ d (Sum.inl 2)) =
      (opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * opX 2 ^ d (Sum.inl 2)) * opY i +
        (d (Sum.inl i) : ℂ) • ((PowerSeries.X : PS) •
          (opX 0 ^ d' (Sum.inl 0) * opX 1 ^ d' (Sum.inl 1) * opX 2 ^ d' (Sum.inl 2))) := by
    have hd' : ∀ j : Fin 3, d' (Sum.inl j) = d (Sum.inl j) - if i = j then 1 else 0 := fun j => by
      simp [d', Finsupp.single_apply]
    simp only [hd']
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      rw [← mul_assoc, ← mul_assoc, opY_mul_opX_pow, add_mul, add_mul,
        mul_assoc (opX 0 ^ _), hne 0 1 (by intro h; cases h), ← mul_assoc (opX 0 ^ _),
        mul_assoc _ (opY 0), hne 0 2 (by intro h; cases h)]
      simp only [Algebra.smul_mul_assoc, mul_assoc]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      rw [← mul_assoc, ← mul_assoc, hne 1 0 (by intro h; cases h),
        mul_assoc (opX 0 ^ _) (opY 1), opY_mul_opX_pow, mul_add, add_mul,
        show opX 0 ^ d (Sum.inl 0) * (opX 1 ^ d (Sum.inl 1) * opY 1) * opX 2 ^ d (Sum.inl 2) =
          opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * (opY 1 * opX 2 ^ d (Sum.inl 2)) by
          simp only [mul_assoc],
        hne 1 2 (by intro h; cases h)]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      rw [← mul_assoc, ← mul_assoc, hne 2 0 (by intro h; cases h),
        mul_assoc (opX 0 ^ _) (opY 2), hne 2 1 (by intro h; cases h),
        show opX 0 ^ d (Sum.inl 0) * (opX 1 ^ d (Sum.inl 1) * opY 2) * opX 2 ^ d (Sum.inl 2) =
          opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * (opY 2 * opX 2 ^ d (Sum.inl 2)) by
          simp only [mul_assoc],
        opY_mul_opX_pow, mul_add]
      simp only [Algebra.mul_smul_comm, mul_assoc]
  have hL : opY i * quantMon d =
      (opY i * (opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * opX 2 ^ d (Sum.inl 2))) *
        (opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2)) :=
    (mul_assoc _ _ _).symm
  rw [hL, hprod, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hYp : ∀ j m, opY i * opY j ^ m = opY j ^ m * opY i :=
      fun j m => (Commute.pow_right (opY_comm i j) m).eq
    have hcommY :
        opY i * (opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2)) =
          (opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2)) * opY i := by
      rw [mul_assoc (opY 0 ^ _), ← mul_assoc (opY i), hYp 0, mul_assoc (opY 0 ^ _),
        ← mul_assoc (opY i), hYp 1, mul_assoc (opY 1 ^ _), hYp 2]
      simp only [mul_assoc]
    rw [mul_assoc, hcommY, ← mul_assoc]
    exact quantMon_mul_opY d i
  · have hr : d' (Sum.inr 0) = d (Sum.inr 0) ∧ d' (Sum.inr 1) = d (Sum.inr 1) ∧
        d' (Sum.inr 2) = d (Sum.inr 2) := by simp [d']
    have hqm : (opX 0 ^ d' (Sum.inl 0) * opX 1 ^ d' (Sum.inl 1) * opX 2 ^ d' (Sum.inl 2)) *
        (opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2)) = quantMon d' := by
      simp only [quantMon, hr.1, hr.2.1, hr.2.2]
    rw [hqm]

lemma quantMon_zero : quantMon 0 = 1 := by simp [quantMon]

lemma pderiv_inl_X_inr_pow (j i : Fin 3) (m : ℕ) :
    MvPolynomial.pderiv (Sum.inl j) ((MvPolynomial.X (Sum.inr i) : P6) ^ m) = 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', Derivation.leibniz, ih]; simp [MvPolynomial.pderiv_X]

lemma eval_opY_pow (i : Fin 3) (m : ℕ) (p : P6)
    (hp : ∀ j : Fin 3, MvPolynomial.pderiv (Sum.inl j) p = 0) (n : ℕ) :
    (opY i ^ m) n p = if n = 0 then MvPolynomial.X (Sum.inr i) ^ m * p else 0 := by
  induction m generalizing n with
  | zero => rw [pow_zero, one_def]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', mul_def, LinearMap.sum_apply, Finset.sum_eq_single (n, 0)]
    · simp only [Module.End.mul_apply, ih 0, ↓reduceIte]
      cases n with
      | zero =>
        simp [opY, add_def, const, (X_smul _).1, mulOp, pow_succ', mul_assoc]
      | succ n =>
        rw [opY, add_def, (X_smul _).2]
        cases n with
        | zero =>
          simp [const, derivOp, hp i]
        | succ n => simp [const]
    · intro q hq hne
      have hq2 : q.2 ≠ 0 := by
        rw [Finset.mem_antidiagonal] at hq; intro h0; apply hne; ext <;> dsimp <;> omega
      exact Module.End.mul_apply _ _ _ |>.trans (by rw [ih q.2, if_neg hq2, map_zero])
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero n)) h

lemma opX_pow_eq (i : Fin 3) (m : ℕ) :
    opX i ^ m = const (mulOp ((MvPolynomial.X (Sum.inl i) : P6) ^ m)) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mulOp_one, const_one]
  | succ m ih =>
    rw [pow_succ', ih, opX, const_mul]; congr 1
    apply LinearMap.ext; intro f; simp [mulOp, pow_succ']

lemma mulOp_mul (p q : P6) : mulOp p * mulOp q = mulOp (p * q) := by
  apply LinearMap.ext; intro f; simp [mulOp]

lemma opY_pow_zero (i : Fin 3) (m : ℕ) :
    (opY i ^ m) 0 = mulOp ((MvPolynomial.X (Sum.inr i) : P6) ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mulOp_one, one_def, if_pos rfl]
  | succ m ih =>
    rw [pow_succ', mul_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih,
      opY, add_def, const, if_pos rfl, (X_smul _).1, add_zero, mulOp_mul, pow_succ']

lemma monomial_one_split (d : Var6 →₀ ℕ) :
    (MvPolynomial.monomial d 1 : P6) =
      ((MvPolynomial.X (Sum.inl 0) : P6) ^ d (Sum.inl 0) *
        (MvPolynomial.X (Sum.inl 1) : P6) ^ d (Sum.inl 1) *
        (MvPolynomial.X (Sum.inl 2) : P6) ^ d (Sum.inl 2)) *
      ((MvPolynomial.X (Sum.inr 0) : P6) ^ d (Sum.inr 0) *
        (MvPolynomial.X (Sum.inr 1) : P6) ^ d (Sum.inr 1) *
        (MvPolynomial.X (Sum.inr 2) : P6) ^ d (Sum.inr 2)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) (fun v e => MvPolynomial.X v ^ e)
      (fun v _ => pow_zero (MvPolynomial.X v : P6)),
    Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_three]

lemma quantMon_eval_one (d : Var6 →₀ ℕ) (n : ℕ) :
    quantMon d n 1 = if n = 0 then MvPolynomial.monomial d 1 else 0 := by
  have hy : ∀ k : ℕ,
      (opY 0 ^ d (Sum.inr 0) * opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2)) k 1 =
        if k = 0 then (MvPolynomial.X (Sum.inr 0) : P6) ^ d (Sum.inr 0) *
          (MvPolynomial.X (Sum.inr 1) : P6) ^ d (Sum.inr 1) *
          (MvPolynomial.X (Sum.inr 2) : P6) ^ d (Sum.inr 2) else 0 := by
    have h2 := eval_opY_pow 2 (d (Sum.inr 2)) 1 (fun _ => Derivation.map_one_eq_zero _)
    have hp2 : ∀ j, MvPolynomial.pderiv (Sum.inl j)
        ((MvPolynomial.X (Sum.inr 2) : P6) ^ d (Sum.inr 2)) = 0 :=
      fun j => pderiv_inl_X_inr_pow j 2 _
    have h12 : ∀ k, (opY 1 ^ d (Sum.inr 1) * opY 2 ^ d (Sum.inr 2)) k 1 =
        if k = 0 then (MvPolynomial.X (Sum.inr 1) : P6) ^ d (Sum.inr 1) *
          (MvPolynomial.X (Sum.inr 2) : P6) ^ d (Sum.inr 2) else 0 := by
      intro k; rw [mul_def, LinearMap.sum_apply, Finset.sum_eq_single (k, 0)]
      · simp only [Module.End.mul_apply, h2 0, ↓reduceIte, mul_one]
        exact eval_opY_pow 1 (d (Sum.inr 1)) _ hp2 k
      · intro q hq hne
        have hq2 : q.2 ≠ 0 := by
          rw [Finset.mem_antidiagonal] at hq; intro hz; apply hne; ext <;> dsimp <;> omega
        exact Module.End.mul_apply _ _ _ |>.trans (by rw [h2 q.2, if_neg hq2, map_zero])
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero k)) h
    have hp12 : ∀ j, MvPolynomial.pderiv (Sum.inl j)
        ((MvPolynomial.X (Sum.inr 1) : P6) ^ d (Sum.inr 1) *
          (MvPolynomial.X (Sum.inr 2) : P6) ^ d (Sum.inr 2)) = 0 := fun j => by
      simp
    intro k; rw [mul_assoc, mul_def, LinearMap.sum_apply, Finset.sum_eq_single (k, 0)]
    · simp only [Module.End.mul_apply, h12 0, ↓reduceIte]
      simpa [mul_assoc] using eval_opY_pow 0 (d (Sum.inr 0)) _ hp12 k
    · intro q hq hne
      have hq2 : q.2 ≠ 0 := by
        rw [Finset.mem_antidiagonal] at hq; intro hz; apply hne; ext <;> dsimp <;> omega
      exact Module.End.mul_apply _ _ _ |>.trans (by rw [h12 q.2, if_neg hq2, map_zero])
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero k)) h
  have hx : ∀ k : ℕ,
      (opX 0 ^ d (Sum.inl 0) * opX 1 ^ d (Sum.inl 1) * opX 2 ^ d (Sum.inl 2)) k =
        if k = 0 then mulOp ((MvPolynomial.X (Sum.inl 0) : P6) ^ d (Sum.inl 0) *
          (MvPolynomial.X (Sum.inl 1) : P6) ^ d (Sum.inl 1) *
          (MvPolynomial.X (Sum.inl 2) : P6) ^ d (Sum.inl 2)) else 0 := fun k => by
    simp only [opX_pow_eq, const_mul, mulOp_mul, const]
  cases n with
  | zero =>
    rw [quantMon, mul_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Module.End.mul_apply, hx 0, hy 0, if_pos rfl, if_pos rfl, if_pos rfl, monomial_one_split]
    rfl
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), quantMon, mul_def, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    by_cases h1 : q.1 = 0
    · have h2 : q.2 ≠ 0 := by rw [Finset.mem_antidiagonal] at hq; omega
      simp only [Module.End.mul_apply, hy q.2, if_neg h2, map_zero]
    · simp only [Module.End.mul_apply, hx q.1, if_neg h1, LinearMap.zero_apply]

lemma sum_op_apply {ι : Type*} (s : Finset ι) (φ : ι → OpSeries) (n : ℕ) :
    (∑ x ∈ s, φ x) n = ∑ x ∈ s, φ x n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_def, ih]

lemma quantPoly_eval_one (f : P6) (n : ℕ) :
    quantPoly f n 1 = if n = 0 then f else 0 := by
  rw [quantPoly, sum_op_apply, LinearMap.sum_apply]
  cases n with
  | zero =>
    simp only [smul_c_def, LinearMap.smul_apply, quantMon_eval_one, ↓reduceIte]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun d _ => by simp [MvPolynomial.smul_monomial]
  | succ n =>
    simp [smul_c_def, quantMon_eval_one]

lemma quantPoly_zero : quantPoly 0 = 0 := by simp [quantPoly]

lemma quantPoly_sum_sup (s : Finset (Var6 →₀ ℕ)) (f : P6) (hs : f.support ⊆ s) :
    quantPoly f = ∑ d ∈ s, f.coeff d • quantMon d :=
  Finset.sum_subset hs fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]

lemma quantPoly_add (f g : P6) : quantPoly (f + g) = quantPoly f + quantPoly g := by
  classical
  let s := (f + g).support ∪ f.support ∪ g.support
  rw [quantPoly_sum_sup s (f + g) (by intro d hd; simp [s, hd]),
    quantPoly_sum_sup s f (by intro d hd; simp [s, hd]),
    quantPoly_sum_sup s g (by intro d hd; simp [s, hd]), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.coeff_add, add_smul]

lemma quantPoly_smul (c : ℂ) (f : P6) : quantPoly (c • f) = c • quantPoly f := by
  classical
  let s := (c • f).support ∪ f.support
  rw [quantPoly_sum_sup s (c • f) Finset.subset_union_left,
    quantPoly_sum_sup s f Finset.subset_union_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma quantPoly_monomial (d : Var6 →₀ ℕ) (c : ℂ) :
    quantPoly (MvPolynomial.monomial d c) = c • quantMon d := by
  classical
  rw [quantPoly_sum_sup {d} _ (MvPolynomial.support_monomial_subset), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

lemma quantSeries_eval_one (F : ℕ → A0) (n : ℕ) :
    quantSeries F n 1 = (F n).1 := by
  simp only [quantSeries, LinearMap.sum_apply, quantPoly_eval_one]
  rw [Finset.sum_eq_single (n, 0)]
  · simp
  · intro q hq hne
    have h2 : q.2 ≠ 0 := by
      rw [Finset.mem_antidiagonal] at hq; intro h0; apply hne; ext <;> dsimp <;> omega
    rw [if_neg h2]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero n)) h

lemma quantSeries_injective : Function.Injective quantSeries := by
  intro F G h; funext n; apply Subtype.ext
  simpa [quantSeries_eval_one] using congrArg (fun H : OpSeries => H n 1) h

lemma quantSeries_add (F G : ℕ → A0) :
    quantSeries (F + G) = quantSeries F + quantSeries G := by
  funext n
  simp only [quantSeries, Pi.add_apply, AddMemClass.coe_add, quantPoly_add, add_def, Finset.sum_add_distrib]

lemma quantSeries_X_smul (F : ℕ → A0) :
    (PowerSeries.X : PS) • quantSeries F =
      quantSeries (fun n => if n = 0 then 0 else F (n - 1)) := by
  funext n
  cases n with
  | zero => rw [(X_smul _).1]; simp [quantSeries, quantPoly_zero, zero_def]
  | succ n =>
    rw [(X_smul _).2]
    simp only [quantSeries]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ' _ (n + 1)]
    simp only [↓reduceIte, ZeroMemClass.coe_zero, quantPoly_zero, zero_def, add_zero,
      Nat.add_one_ne_zero, add_tsub_cancel_right, Nat.succ_sub_succ_eq_sub]

lemma quantSeries_ps_smul (s : PS) (F : ℕ → A0) :
    s • quantSeries F =
      quantSeries (fun n => ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 s • F p.2) := by
  funext n
  simp only [smul_ps_def, quantSeries, Finset.smul_sum, AddSubmonoidClass.coe_finsetSum,
    SetLike.val_smul]
  have hlin : ∀ m k : ℕ,
      quantPoly (∑ x ∈ Finset.antidiagonal m, PowerSeries.coeff x.1 s • (F x.2).1) k =
        ∑ x ∈ Finset.antidiagonal m, PowerSeries.coeff x.1 s • quantPoly (F x.2).1 k := by
    intro m k
    induction (Finset.antidiagonal m) using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, quantPoly_zero]; rfl
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, quantPoly_add, quantPoly_smul, add_def, smul_c_def, ih]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => (hlin p.1 p.2).symm)
  exact (sum_antidiag_assoc n (fun a b c => PowerSeries.coeff a s • quantPoly (F b).1 c)).symm

def HasShift (δ : ℤ) (Φ : OpSeries) : Prop :=
  ∃ g : ℕ →₀ P6,
    (∀ k (d : Var6 →₀ ℕ), d ∈ (g k).support →
      (∑ i : Fin 3, (d (Sum.inl i) : ℤ)) - (∑ i : Fin 3, (d (Sum.inr i) : ℤ)) = δ) ∧
    Φ = g.sum (fun k p => ((PowerSeries.X : PS) ^ k) • quantPoly p)

lemma hasShift_zero (δ : ℤ) : HasShift δ 0 := ⟨0, by simp, by simp⟩

lemma hasShift_add {δ : ℤ} {Φ Ψ : OpSeries} (h₁ : HasShift δ Φ) (h₂ : HasShift δ Ψ) :
    HasShift δ (Φ + Ψ) := by
  rcases h₁ with ⟨g₁, hg₁, rfl⟩; rcases h₂ with ⟨g₂, hg₂, rfl⟩
  refine ⟨g₁ + g₂, fun k d hd =>
    (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hg₁ k d) (hg₂ k d), ?_⟩
  exact (Finsupp.sum_add_index' (fun _ => by rw [quantPoly_zero, smul_zero])
    (fun _ _ _ => by rw [quantPoly_add, smul_add])).symm

lemma hasShift_smul {δ : ℤ} (c : ℂ) {Φ : OpSeries} (h : HasShift δ Φ) :
    HasShift δ (c • Φ) := by
  rcases h with ⟨g, hg, rfl⟩
  refine ⟨c • g, fun k d hd => hg k d (MvPolynomial.support_smul hd), ?_⟩
  rw [Finsupp.sum_smul_index' (fun _ => by rw [quantPoly_zero, smul_zero]), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by dsimp; rw [quantPoly_smul, smul_comm]

lemma hasShift_X_smul {δ : ℤ} {Φ : OpSeries} (h : HasShift δ Φ) :
    HasShift δ ((PowerSeries.X : PS) • Φ) := by
  rcases h with ⟨g, hg, rfl⟩
  refine ⟨g.mapDomain (· + 1), fun k d hd => ?_, ?_⟩
  · cases k with
    | zero =>
      have : (g.mapDomain (· + 1)) 0 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨m, hm⟩; dsimp at hm; omega)
      rw [this] at hd; simp at hd
    | succ k =>
      rw [Finsupp.mapDomain_apply Nat.succ_injective g k] at hd; exact hg k d hd
  · rw [Finsupp.sum_mapDomain_index (fun _ => by rw [quantPoly_zero, smul_zero])
      (fun _ _ _ => by simp [quantPoly_add, smul_add]), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp; rw [pow_succ', mul_smul]

lemma hasShift_quantMon (d : Var6 →₀ ℕ) :
    HasShift ((∑ i : Fin 3, (d (Sum.inl i) : ℤ)) - ∑ i : Fin 3, (d (Sum.inr i) : ℤ))
      (quantMon d) := by
  refine ⟨Finsupp.single 0 (MvPolynomial.monomial d 1), fun k d' hd' => ?_, ?_⟩
  · by_cases hk : k = 0
    · subst hk; rw [Finsupp.single_eq_same] at hd'
      by_cases hne : d' = d
      · rw [hne]
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
          if_neg (Ne.symm hne)] at hd'
        exact absurd rfl hd'
    · rw [Finsupp.single_eq_of_ne hk] at hd'; simp at hd'
  · rw [Finsupp.sum_single_index (by rw [quantPoly_zero, smul_zero]), pow_zero, one_smul, quantPoly_monomial, one_smul]

lemma hasShift_opX_mul {δ : ℤ} (i : Fin 3) {Φ : OpSeries} (h : HasShift δ Φ) :
    HasShift (δ + 1) (opX i * Φ) := by
  classical
  rcases h with ⟨g, hg, rfl⟩
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_induction _ (HasShift (δ + 1)) (fun _ _ => hasShift_add)
    (hasShift_zero _) fun k _ => ?_
  rw [Algebra.mul_smul_comm]
  suffices h0 : HasShift (δ + 1) (opX i * quantPoly (g k)) by
    have : ∀ m : ℕ, HasShift (δ + 1) (((PowerSeries.X : PS) ^ m) • (opX i * quantPoly (g k))) := by
      intro m; induction m with
      | zero => simpa using h0
      | succ m ihm => rw [pow_succ', mul_smul]; exact hasShift_X_smul ihm
    exact this k
  simp only [quantPoly, Finset.mul_sum]
  refine Finset.sum_induction _ (HasShift (δ + 1)) (fun _ _ => hasShift_add)
    (hasShift_zero _) fun d hd => ?_
  rw [Algebra.mul_smul_comm, opX_mul_quantMon]
  refine hasShift_smul _ ?_
  have hsh := hasShift_quantMon (d + Finsupp.single (Sum.inl i) (1 : ℕ))
  have heq : (∑ j : Fin 3, (((d + Finsupp.single (Sum.inl i) 1 : Var6 →₀ ℕ) (Sum.inl j)) : ℤ)) -
      (∑ j : Fin 3, (((d + Finsupp.single (Sum.inl i) 1 : Var6 →₀ ℕ) (Sum.inr j)) : ℤ)) = δ + 1 := by
    rw [← hg k d hd]; simp [Finsupp.single_apply, Finset.sum_add_distrib]; ring
  rwa [heq] at hsh

lemma hasShift_opY_mul {δ : ℤ} (i : Fin 3) {Φ : OpSeries} (h : HasShift δ Φ) :
    HasShift (δ - 1) (opY i * Φ) := by
  classical
  rcases h with ⟨g, hg, rfl⟩
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_induction _ (HasShift (δ - 1)) (fun _ _ => hasShift_add)
    (hasShift_zero _) fun k _ => ?_
  rw [Algebra.mul_smul_comm]
  suffices h0 : HasShift (δ - 1) (opY i * quantPoly (g k)) by
    have : ∀ m : ℕ, HasShift (δ - 1) (((PowerSeries.X : PS) ^ m) • (opY i * quantPoly (g k))) := by
      intro m; induction m with
      | zero => simpa using h0
      | succ m ihm => rw [pow_succ', mul_smul]; exact hasShift_X_smul ihm
    exact this k
  simp only [quantPoly, Finset.mul_sum]
  refine Finset.sum_induction _ (HasShift (δ - 1)) (fun _ _ => hasShift_add)
    (hasShift_zero _) fun d hd => ?_
  rw [Algebra.mul_smul_comm, opY_mul_quantMon]
  refine hasShift_smul _ (hasShift_add ?_ ?_)
  · have hsh := hasShift_quantMon (d + Finsupp.single (Sum.inr i) (1 : ℕ))
    have heq : (∑ j : Fin 3, (((d + Finsupp.single (Sum.inr i) 1 : Var6 →₀ ℕ) (Sum.inl j)) : ℤ)) -
        (∑ j : Fin 3, (((d + Finsupp.single (Sum.inr i) 1 : Var6 →₀ ℕ) (Sum.inr j)) : ℤ)) = δ - 1 := by
      rw [← hg k d hd]; simp [Finsupp.single_apply, Finset.sum_add_distrib]; ring
    rwa [heq] at hsh
  · by_cases hdi : d (Sum.inl i) = 0
    · simp [hdi]; exact hasShift_zero _
    · refine hasShift_smul _ (hasShift_X_smul ?_)
      have hsh := hasShift_quantMon (d - Finsupp.single (Sum.inl i) (1 : ℕ))
      have hpos : 1 ≤ d (Sum.inl i) := Nat.pos_of_ne_zero hdi
      have heq : (∑ j : Fin 3, (((d - Finsupp.single (Sum.inl i) 1 : Var6 →₀ ℕ) (Sum.inl j)) : ℤ)) -
          (∑ j : Fin 3, (((d - Finsupp.single (Sum.inl i) 1 : Var6 →₀ ℕ) (Sum.inr j)) : ℤ)) = δ - 1 := by
        rw [← hg k d hd]
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, reduceCtorEq,
          ↓reduceIte, Nat.sub_zero, Sum.inl.injEq, Fin.sum_univ_three]
        fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, ↓reduceIte, Nat.sub_zero] at hpos ⊢ <;> omega
      rwa [heq] at hsh

lemma hasShift_quantMon_mul (d₁ d₂ : Var6 →₀ ℕ) :
    HasShift
      (((∑ i : Fin 3, (d₁ (Sum.inl i) : ℤ)) - ∑ i : Fin 3, (d₁ (Sum.inr i) : ℤ)) +
       ((∑ i : Fin 3, (d₂ (Sum.inl i) : ℤ)) - ∑ i : Fin 3, (d₂ (Sum.inr i) : ℤ)))
      (quantMon d₁ * quantMon d₂) := by
  have hy : ∀ (i : Fin 3) (m : ℕ) {δ : ℤ} {Φ : OpSeries},
      HasShift δ Φ → HasShift (δ - m) (opY i ^ m * Φ) := by
    intro i m; induction m with
    | zero => intro δ Φ h; simpa using h
    | succ m ih =>
      intro δ Φ h; rw [pow_succ', mul_assoc]
      convert hasShift_opY_mul i (ih h) using 1; push_cast; ring
  have hx : ∀ (i : Fin 3) (m : ℕ) {δ : ℤ} {Φ : OpSeries},
      HasShift δ Φ → HasShift (δ + m) (opX i ^ m * Φ) := by
    intro i m; induction m with
    | zero => intro δ Φ h; simpa using h
    | succ m ih =>
      intro δ Φ h; rw [pow_succ', mul_assoc]
      convert hasShift_opX_mul i (ih h) using 1; push_cast; ring
  have h6 := hx 0 (d₁ (Sum.inl 0)) (hx 1 (d₁ (Sum.inl 1)) (hx 2 (d₁ (Sum.inl 2))
    (hy 0 (d₁ (Sum.inr 0)) (hy 1 (d₁ (Sum.inr 1)) (hy 2 (d₁ (Sum.inr 2))
      (hasShift_quantMon d₂))))))
  simp only [quantMon, mul_assoc] at h6 ⊢
  convert h6 using 1
  simp only [Fin.sum_univ_three]; ring

lemma quantPoly_mul_mem_A0 (f g : A0) :
    ∃ H : ℕ → A0, quantPoly f.1 * quantPoly g.1 = quantSeries H := by
  classical
  have hsh : HasShift 0 (quantPoly f.1 * quantPoly g.1) := by
    simp only [quantPoly, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_induction _ (HasShift 0) (fun _ _ => hasShift_add)
      (hasShift_zero 0) fun d₁ hd₁ => ?_
    refine Finset.sum_induction _ (HasShift 0) (fun _ _ => hasShift_add)
      (hasShift_zero 0) fun d₂ hd₂ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    refine hasShift_smul _ (hasShift_smul _ ?_)
    have h1 : (∑ i : Fin 3, (d₁ (Sum.inl i) : ℤ)) = ∑ i : Fin 3, (d₁ (Sum.inr i) : ℤ) := by
      exact_mod_cast g.2 d₁ hd₁
    have h2 : (∑ i : Fin 3, (d₂ (Sum.inl i) : ℤ)) = ∑ i : Fin 3, (d₂ (Sum.inr i) : ℤ) := by
      exact_mod_cast f.2 d₂ hd₂
    simpa [h1, h2] using hasShift_quantMon_mul d₂ d₁
  rcases hsh with ⟨H0, hH0, heq⟩
  refine ⟨fun k => ⟨H0 k, fun d hd => ?_⟩, ?_⟩
  · have := hH0 k d hd
    have hz : (∑ i : Fin 3, (d (Sum.inl i) : ℤ)) = ∑ i : Fin 3, (d (Sum.inr i) : ℤ) := by omega
    exact_mod_cast hz
  · rw [heq]; funext n
    simp only [Finsupp.sum, quantSeries]
    have happ : (∑ k ∈ H0.support, ((PowerSeries.X : PS) ^ k) • quantPoly (H0 k)) n =
        ∑ k ∈ H0.support, (((PowerSeries.X : PS) ^ k) • quantPoly (H0 k)) n := by
      induction H0.support using Finset.induction_on with
      | empty => simp [zero_def]
      | @insert a s ha ih => simp [Finset.sum_insert ha, add_def, ih]
    rw [happ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ k : ℕ, (((PowerSeries.X : PS) ^ k) • quantPoly (H0 k)) n =
        if k ≤ n then quantPoly (H0 k) (n - k) else 0 := fun k => by
      by_cases hle : k ≤ n
      · rw [if_pos hle]; conv_lhs => rw [show n = (n - k) + k by omega]
        exact X_pow_smul_add k (n - k) _
      · rw [if_neg hle, X_pow_smul_zero (by omega)]
    simp_rw [hterm]
    let U : Finset ℕ := H0.support ∪ Finset.range (n + 1)
    trans ∑ k ∈ U, (if k ≤ n then quantPoly (H0 k) (n - k) else (0 : Module.End ℂ P6))
    · refine Finset.sum_subset (Finset.subset_union_left : H0.support ⊆ U) fun k _ hk => ?_
      rw [Finsupp.notMem_support_iff.mp hk, quantPoly_zero, zero_def]; split_ifs <;> rfl
    · symm
      trans ∑ k ∈ Finset.range (n + 1),
        (if k ≤ n then quantPoly (H0 k) (n - k) else (0 : Module.End ℂ P6))
      · exact Finset.sum_congr rfl fun k hk =>
          (if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
      · exact Finset.sum_subset
          (Finset.subset_union_right : Finset.range (n + 1) ⊆ U)
          fun k _ hk => if_neg (fun hle => hk (Finset.mem_range.mpr (by omega)))

lemma quantSeries_mul_closed (F G : ℕ → A0) :
    ∃ H : ℕ → A0, quantSeries F * quantSeries G = quantSeries H := by
  choose M hM using quantPoly_mul_mem_A0
  refine ⟨fun n => ∑ p ∈ Finset.antidiagonal n,
    ∑ q ∈ Finset.antidiagonal p.1, M (F q.1) (G q.2) p.2, ?_⟩
  funext n
  have hmul : ∀ (a b : A0) (k : ℕ), (quantPoly a.1 * quantPoly b.1) k = quantSeries (M a b) k :=
    fun a b k => congrFun (hM a b) k
  have hadd : ∀ {ι : Type} (s : Finset ι) (φ : ι → A0) (k : ℕ),
      quantPoly (∑ x ∈ s, φ x).1 k = ∑ x ∈ s, quantPoly (φ x).1 k := by
    classical
    intro ι s φ k; induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, ZeroMemClass.coe_zero, quantPoly_zero]; rfl
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, AddMemClass.coe_add, quantPoly_add, add_def, ih]
  have hrhs_exp :
      (∑ p ∈ Finset.antidiagonal n,
        quantPoly (∑ r ∈ Finset.antidiagonal p.1,
          ∑ q ∈ Finset.antidiagonal r.1, M (F q.1) (G q.2) r.2).1 p.2) =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ r ∈ Finset.antidiagonal p.1,
          ∑ q ∈ Finset.antidiagonal r.1, quantPoly (M (F q.1) (G q.2) r.2).1 p.2 :=
    Finset.sum_congr rfl fun p _ =>
      (hadd _ _ p.2).trans (Finset.sum_congr rfl fun r _ => hadd _ _ p.2)
  change (∑ p ∈ Finset.antidiagonal n,
      (∑ a ∈ Finset.antidiagonal p.1, quantPoly (F a.1).1 a.2) *
      (∑ b ∈ Finset.antidiagonal p.2, quantPoly (G b.1).1 b.2)) =
    ∑ p ∈ Finset.antidiagonal n,
      quantPoly (∑ r ∈ Finset.antidiagonal p.1,
        ∑ q ∈ Finset.antidiagonal r.1, M (F q.1) (G q.2) r.2).1 p.2
  rw [hrhs_exp]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  trans ∑ t ∈ Finset.antidiagonal n,
      ∑ q ∈ Finset.antidiagonal t.1, (quantPoly (F q.1).1 * quantPoly (G q.2).1) t.2
  · simp only [mul_def, Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun ⟨_, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ _ => ⟨(a1 + b1, a2 + b2), ⟨(a1, b1), (a2, b2)⟩⟩)
      (fun ⟨_, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ _ => ⟨(a1 + a2, b1 + b2), ⟨(a1, a2), (b1, b2)⟩⟩)
      (fun ⟨⟨p1, p2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
        obtain ⟨h1, h2, h3⟩ := hx; exact ⟨by omega, trivial, trivial⟩)
      (fun ⟨⟨t1, t2⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ hy => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
        obtain ⟨h1, h2, h3⟩ := hy; exact ⟨by omega, trivial, trivial⟩)
      (fun ⟨⟨p1, p2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        obtain ⟨_, h2, h3⟩ := hx; subst h2; subst h3; rfl)
      (fun ⟨⟨t1, t2⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ hy => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        obtain ⟨_, h2, h3⟩ := hy; subst h2; subst h3; rfl)
      (fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ _ => rfl)
  · simp_rw [hmul, quantSeries]
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun ⟨⟨t1, _⟩, q, ⟨u1, u2⟩⟩ _ => ⟨(t1 + u1, u2), ⟨(t1, u1), q⟩⟩)
      (fun ⟨⟨_, p2⟩, ⟨r1, r2⟩, q⟩ _ => ⟨(r1, r2 + p2), ⟨q, (r2, p2)⟩⟩)
      (fun ⟨⟨t1, t2⟩, ⟨q1, q2⟩, ⟨u1, u2⟩⟩ hx => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
        obtain ⟨h1, h2, h3⟩ := hx; exact ⟨by omega, trivial, h2⟩)
      (fun ⟨⟨p1, p2⟩, ⟨r1, r2⟩, ⟨q1, q2⟩⟩ hy => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
        obtain ⟨h1, h2, h3⟩ := hy; exact ⟨by omega, h3, trivial⟩)
      (fun ⟨⟨t1, t2⟩, ⟨q1, q2⟩, ⟨u1, u2⟩⟩ hx => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        obtain ⟨_, _, h3⟩ := hx; subst h3; rfl)
      (fun ⟨⟨p1, p2⟩, ⟨r1, r2⟩, ⟨q1, q2⟩⟩ hy => by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        obtain ⟨_, h2, _⟩ := hy; subst h2; rfl)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ _ => rfl)

noncomputable def B0Sub : Subalgebra PS OpSeries where
  carrier := Set.range quantSeries
  mul_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    obtain ⟨H, hH⟩ := quantSeries_mul_closed F G; exact ⟨H, hH.symm⟩
  add_mem' := by rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩; exact ⟨F + G, quantSeries_add F G⟩
  algebraMap_mem' s := by
    have h1 : (1 : OpSeries) = quantSeries (fun n => if n = 0 then 1 else 0) := by
      have hm1 : (1 : P6) = MvPolynomial.monomial 0 1 := rfl
      funext n
      cases n with
      | zero =>
        rw [one_def, if_pos rfl, quantSeries, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, if_pos rfl, OneMemClass.coe_one, hm1,
          quantPoly_monomial, one_smul, quantMon_zero, one_def, if_pos rfl]
      | succ n =>
        rw [one_def, if_neg (Nat.succ_ne_zero n), quantSeries]
        refine (Finset.sum_eq_zero fun p hp => ?_).symm
        by_cases hp1 : p.1 = 0
        · have hp2 : p.2 ≠ 0 := by rw [Finset.mem_antidiagonal] at hp; omega
          rw [if_pos hp1, OneMemClass.coe_one, hm1, quantPoly_monomial, one_smul,
            quantMon_zero, one_def, if_neg hp2]
        · rw [if_neg hp1, ZeroMemClass.coe_zero, quantPoly_zero, zero_def]
    rw [Algebra.algebraMap_eq_smul_one, h1, quantSeries_ps_smul]
    exact ⟨_, rfl⟩

end OpSeries

abbrev B0 : Type := OpSeries.B0Sub

noncomputable instance : Algebra ℂ B0 := Subalgebra.algebra' OpSeries.B0Sub

instance : IsScalarTower ℂ PS B0 :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; change c • (1 : OpSeries) = (algebraMap ℂ PS c) • (1 : OpSeries); rw [Algebra.algebraMap_eq_smul_one, smul_one_smul])

lemma B0_isTorsionFree : Module.IsTorsionFree PS B0 := by
  refine ⟨fun s hs => ?_⟩
  have hs0 : s ≠ 0 := hs.ne_zero
  intro ⟨_, F, rfl⟩ ⟨_, G, rfl⟩ heq
  apply Subtype.ext
  have heq' : s • OpSeries.quantSeries F = s • OpSeries.quantSeries G :=
    congrArg Subtype.val heq
  rw [OpSeries.quantSeries_ps_smul, OpSeries.quantSeries_ps_smul] at heq'
  have hFG := OpSeries.quantSeries_injective heq'
  classical
  have hex : ∃ m : ℕ, PowerSeries.coeff m s ≠ 0 := by
    by_contra hall; simp only [not_exists, not_not] at hall; exact hs0 (PowerSeries.ext hall)
  let m := Nat.find hex
  have hm : PowerSeries.coeff m s ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < m, PowerSeries.coeff k s = 0 := fun k hk =>
    not_not.mp (Nat.find_min hex hk)
  suffices ∀ n : ℕ, F n = G n from congrArg OpSeries.quantSeries (funext this)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hstep := congrFun hFG (m + n)
    have hmem_mn : (m, n) ∈ Finset.antidiagonal (m + n) := Finset.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem_mn, ← Finset.add_sum_erase _ _ hmem_mn] at hstep
    have hrest :
        ∑ p ∈ (Finset.antidiagonal (m + n)).erase (m, n), PowerSeries.coeff p.1 s • F p.2 =
        ∑ p ∈ (Finset.antidiagonal (m + n)).erase (m, n), PowerSeries.coeff p.1 s • G p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hne, hanti⟩ := Finset.mem_erase.mp hp
      have hsum := Finset.mem_antidiagonal.mp hanti
      by_cases h1 : p.1 < m
      · simp [hlt p.1 h1]
      · have h2 : p.2 < n := by
          by_cases he : p.1 = m
          · exfalso; apply hne; ext <;> omega
          · omega
        rw [ih p.2 h2]
    rw [hrest] at hstep
    exact smul_right_injective A0 hm (add_right_cancel hstep)

lemma B0_flat : Module.Flat PS B0 := by
  have : Module.IsTorsionFree PS B0 := B0_isTorsionFree
  infer_instance

lemma quantPoly_zero_eq (p : P6) : OpSeries.quantPoly p 0 = OpSeries.mulOp p := by
  classical
  have hmon : ∀ d : Var6 →₀ ℕ,
      OpSeries.quantMon d 0 = OpSeries.mulOp (MvPolynomial.monomial d 1) := by
    intro d
    have h0 : ∀ F G : OpSeries, (F * G) 0 = F 0 * G 0 := fun _ _ => by simp [OpSeries.mul_def]
    have hx : ∀ i m, (OpSeries.opX i ^ m) 0 =
        OpSeries.mulOp ((MvPolynomial.X (Sum.inl i) : P6) ^ m) := fun i m => by
      simp [OpSeries.opX_pow_eq, OpSeries.const]
    simp only [OpSeries.quantMon, h0, hx, OpSeries.opY_pow_zero]
    apply LinearMap.ext; intro q
    simp only [Module.End.mul_apply, OpSeries.mulOp, Algebra.lsmul_coe, smul_eq_mul,
      OpSeries.monomial_one_split, mul_assoc]
  simp only [OpSeries.quantPoly]
  apply LinearMap.ext; intro q
  have : (∑ d ∈ p.support, p.coeff d • OpSeries.quantMon d) 0 q =
      ∑ d ∈ p.support, p.coeff d • (OpSeries.quantMon d 0 q) := by
    induction p.support using Finset.induction_on with
    | empty => simp [OpSeries.zero_def]
    | @insert a s ha ih =>
      simp [Finset.sum_insert ha, OpSeries.add_def, OpSeries.smul_c_def, ih]
  rw [this]
  simp only [hmon, OpSeries.mulOp, Algebra.lsmul_coe, smul_eq_mul]
  conv_rhs => rw [p.as_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => by
    rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

noncomputable def B0_specialFibre : B0 →ₐ[ℂ] A0 where
  toFun x := ⟨x.1 0 1, by
    rcases x with ⟨_, F, rfl⟩; rw [OpSeries.quantSeries_eval_one]; exact (F 0).2⟩
  map_one' := Subtype.ext rfl
  map_mul' := by
    rintro ⟨_, F, rfl⟩ ⟨_, G, rfl⟩; apply Subtype.ext
    change (OpSeries.quantSeries F * OpSeries.quantSeries G) 0 1 =
      (OpSeries.quantSeries F 0 1) * (OpSeries.quantSeries G 0 1)
    rw [OpSeries.quantSeries_eval_one, OpSeries.quantSeries_eval_one]
    simp [OpSeries.mul_def, OpSeries.quantSeries, quantPoly_zero_eq, OpSeries.mulOp]
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' c := by
    apply Subtype.ext
    change (c • (1 : OpSeries)) 0 1 = algebraMap ℂ P6 c
    rw [Algebra.algebraMap_eq_smul_one]; rfl

noncomputable def liftA0 (a : A0) : B0 :=
  ⟨OpSeries.quantSeries (fun n => if n = 0 then a else 0), _, rfl⟩

lemma specialFibre_liftA0 (a : A0) : B0_specialFibre (liftA0 a) = a := by
  apply Subtype.ext
  change OpSeries.quantSeries (fun n => if n = 0 then a else 0) 0 1 = a.1
  simp [OpSeries.quantSeries_eval_one]

noncomputable def B0_deformation : IsFlatAssocDeformation ℂ A0 B0 where
  flat := B0_flat
  separated := by
    rintro ⟨Φ, _⟩ h; apply Subtype.ext; funext n
    obtain ⟨⟨Ψ, _⟩, heq⟩ := h (n + 1)
    have hval : Φ n = (((PowerSeries.X : PS) ^ (n + 1)) • Ψ) n :=
      congrFun (congrArg Subtype.val heq) n
    exact hval.trans (OpSeries.X_pow_smul_zero (Nat.lt_succ_self n) Ψ)
  complete := by
    intro f hf
    have hcoeff : ∀ r : ℕ, ∃ G : ℕ → A0, f r = ⟨OpSeries.quantSeries G, _, rfl⟩ := by
      intro r; rcases f r with ⟨_, G, rfl⟩; exact ⟨G, rfl⟩
    choose G hG using hcoeff
    have hagree : ∀ r k : ℕ, k < r → G (r + 1) k = G r k := by
      intro r k hk
      obtain ⟨⟨Ψ, _⟩, heq⟩ := hf r
      have hval := congrArg Subtype.val heq
      simp only [hG] at hval
      have hpt := congrArg (fun Φ : OpSeries => Φ k 1) hval
      change OpSeries.quantSeries (G (r + 1)) k 1 - OpSeries.quantSeries (G r) k 1 =
        (((PowerSeries.X : PS) ^ r) • Ψ) k 1 at hpt
      rw [OpSeries.quantSeries_eval_one, OpSeries.quantSeries_eval_one,
        OpSeries.X_pow_smul_zero hk, LinearMap.zero_apply] at hpt
      exact Subtype.ext (sub_eq_zero.mp hpt)
    have hagree_le : ∀ {r m k : ℕ}, k < r → r ≤ m → G m k = G r k := by
      intro r m k hkr hrm
      induction m, hrm using Nat.le_induction with
      | base => rfl
      | succ m hrm ih => rw [hagree m k (lt_of_lt_of_le hkr hrm), ih]
    let Xlim : ℕ → A0 := fun k => G (k + 1) k
    refine ⟨⟨OpSeries.quantSeries Xlim, _, rfl⟩, fun r => ?_⟩
    let Y : ℕ → A0 := fun n => Xlim (n + r) - G r (n + r)
    refine ⟨⟨OpSeries.quantSeries Y, _, rfl⟩, Subtype.ext ?_⟩
    rw [hG r]
    change OpSeries.quantSeries Xlim - OpSeries.quantSeries (G r) =
      ((PowerSeries.X : PS) ^ r) • OpSeries.quantSeries Y
    have hsub : OpSeries.quantSeries Xlim - OpSeries.quantSeries (G r) =
        OpSeries.quantSeries (Xlim - G r) :=
      (eq_sub_iff_add_eq.mpr ((OpSeries.quantSeries_add _ _).symm.trans
        (congrArg OpSeries.quantSeries (sub_add_cancel Xlim (G r))))).symm
    have hpow : ∀ (t : ℕ) (U : ℕ → A0),
        ((PowerSeries.X : PS) ^ t) • OpSeries.quantSeries U =
          OpSeries.quantSeries (fun n => if n < t then 0 else U (n - t)) := by
      intro t; induction t with
      | zero => intro U; simp
      | succ t ih =>
        intro U; rw [pow_succ', mul_smul, ih, OpSeries.quantSeries_X_smul]
        congr 1; funext n; cases n <;> simp
    rw [hsub, hpow]
    congr 1; funext n
    by_cases hlt : n < r
    · simp only [Pi.sub_apply, hlt, ↓reduceIte, Xlim]
      exact sub_eq_zero.mpr (hagree_le (r := n + 1) (m := r) (k := n) (Nat.lt_succ_self n) (by omega)).symm
    · simp only [Pi.sub_apply, hlt, ↓reduceIte, Y, show n - r + r = n by omega]
  specialFibre := B0_specialFibre
  specialFibre_surjective a := ⟨liftA0 a, specialFibre_liftA0 a⟩
  specialFibre_ker := by
    rintro ⟨_, F, rfl⟩
    constructor
    · intro h0
      have hF0 : F 0 = 0 := Subtype.ext <| by
        have h0' : OpSeries.quantSeries F 0 1 = 0 := congrArg Subtype.val h0
        rwa [OpSeries.quantSeries_eval_one] at h0'
      refine ⟨⟨OpSeries.quantSeries (fun n => F (n + 1)), _, rfl⟩, Subtype.ext ?_⟩
      change OpSeries.quantSeries F =
        (PowerSeries.X : PS) • OpSeries.quantSeries (fun n => F (n + 1))
      rw [OpSeries.quantSeries_X_smul]
      congr 1; funext n; cases n <;> simp [hF0]
    · rintro ⟨⟨Ψ, _⟩, heq⟩; apply Subtype.ext
      have : OpSeries.quantSeries F 0 = ((PowerSeries.X : PS) • Ψ) 0 :=
        congrFun (congrArg Subtype.val heq) 0
      change OpSeries.quantSeries F 0 1 = 0
      rw [this, (OpSeries.X_smul Ψ).1]; rfl

/-. ### Section 2: Induced Poisson bracket `π₀` on `A₀` -/

noncomputable def piP6 (f g : P6) : P6 :=
  ∑ i : Fin 3,
    (MvPolynomial.pderiv (Sum.inr i) f * MvPolynomial.pderiv (Sum.inl i) g -
     MvPolynomial.pderiv (Sum.inl i) f * MvPolynomial.pderiv (Sum.inr i) g)

lemma piP6_balanced {f g : P6} (hf : f ∈ A0Sub) (hg : g ∈ A0Sub) : piP6 f g ∈ A0Sub := by
  have hterm : ∀ (i : Fin 3) (p q : P6), p ∈ A0Sub → q ∈ A0Sub →
      MvPolynomial.pderiv (Sum.inr i) p * MvPolynomial.pderiv (Sum.inl i) q ∈ A0Sub := by
    intro i p q hp hq d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
    obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have h1 : (MvPolynomial.pderiv (Sum.inr i) p).coeff d₁ ≠ 0 := left_ne_zero_of_mul hne
    have h2 : (MvPolynomial.pderiv (Sum.inl i) q).coeff d₂ ≠ 0 := right_ne_zero_of_mul hne
    rw [MvPolynomial.coeff_pderiv] at h1 h2
    have hp1 := hp _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h1))
    have hq2 := hq _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h2))
    rw [← Finset.mem_antidiagonal.mp hmem]
    simp only [IsBalanced, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib] at hp1 hq2 ⊢
    have hs1 : (∑ r : Fin 3, (Finsupp.single (Sum.inr i) (1 : ℕ) : Var6 →₀ ℕ) (Sum.inl r)) = 0 ∧
        (∑ r : Fin 3, (Finsupp.single (Sum.inr i) (1 : ℕ) : Var6 →₀ ℕ) (Sum.inr r)) = 1 := by
      simp [Finsupp.single_apply]
    have hs2 : (∑ r : Fin 3, (Finsupp.single (Sum.inl i) (1 : ℕ) : Var6 →₀ ℕ) (Sum.inl r)) = 1 ∧
        (∑ r : Fin 3, (Finsupp.single (Sum.inl i) (1 : ℕ) : Var6 →₀ ℕ) (Sum.inr r)) = 0 := by
      simp [Finsupp.single_apply]
    omega
  refine Subalgebra.sum_mem A0Sub fun i _ => Subalgebra.sub_mem A0Sub (hterm i f g hf hg) ?_
  rw [mul_comm]; exact hterm i g f hg hf

noncomputable def pi0 (a b : A0) : A0 := ⟨piP6 a.1 b.1, piP6_balanced a.2 b.2⟩

lemma pi0_skew (a b : A0) : pi0 b a = -pi0 a b := by
  apply Subtype.ext
  simp only [pi0, piP6, NegMemClass.coe_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma pi0_add_right (a b c : A0) : pi0 a (b + c) = pi0 a b + pi0 a c := by
  apply Subtype.ext
  simp only [pi0, piP6, AddMemClass.coe_add, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma pi0_smul_right (a : A0) (c : ℂ) (b : A0) : pi0 a (c • b) = c • pi0 a b := by
  apply Subtype.ext
  simp only [pi0, piP6, SetLike.val_smul, Derivation.map_smul, Finset.smul_sum, smul_sub,
    mul_smul_comm]

lemma pi0_mul_right (a b c : A0) : pi0 a (b * c) = pi0 a b * c + b * pi0 a c := by
  apply Subtype.ext
  simp only [pi0, piP6, AddMemClass.coe_add, MulMemClass.coe_mul, Derivation.leibniz,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma pi0_zero_right (a : A0) : pi0 a 0 = 0 := Subtype.ext (by simp [pi0, piP6])
lemma pi0_one_right (a : A0) : pi0 a 1 = 0 := Subtype.ext (by simp [pi0, piP6])

lemma quantMon_one_apply (d : Var6 →₀ ℕ) (p : P6) :
    OpSeries.quantMon d 1 p =
      ∑ i : Fin 3, MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.monomial d 1) *
        MvPolynomial.pderiv (Sum.inl i) p := by
  have hdy_other : ∀ (i j : Fin 3) (m : ℕ) (q : P6),
      MvPolynomial.pderiv (Sum.inl i) ((MvPolynomial.X (Sum.inr j) : P6) ^ m * q) =
        (MvPolynomial.X (Sum.inr j) : P6) ^ m * MvPolynomial.pderiv (Sum.inl i) q :=
    fun i j m q => by simp [Derivation.leibniz]
  have hm1 : ∀ F G : OpSeries, (F * G) 1 = F 0 * G 1 + F 1 * G 0 := fun _ _ => by
    rw [OpSeries.mul_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hY1 : ∀ (i : Fin 3) (m : ℕ) (p : P6),
      (OpSeries.opY i ^ m) 1 p =
        (m : P6) * (MvPolynomial.X (Sum.inr i) : P6) ^ (m - 1) *
          MvPolynomial.pderiv (Sum.inl i) p := by
    intro i m p; induction m with
    | zero => simp [OpSeries.one_def]
    | succ m ih =>
      have hopY0 : (OpSeries.opY i) 0 = OpSeries.mulOp (MvPolynomial.X (Sum.inr i)) := by
        simp [OpSeries.opY, OpSeries.add_def, OpSeries.const, (OpSeries.X_smul _).1]
      have hopY1 : (OpSeries.opY i) 1 = OpSeries.derivOp i := by
        simp [OpSeries.opY, OpSeries.add_def, OpSeries.const, (OpSeries.X_smul _).2]
      rw [pow_succ', hm1, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
        hopY0, hopY1, ih, OpSeries.opY_pow_zero, Nat.add_sub_cancel]
      simp only [OpSeries.mulOp, Algebra.lsmul_coe, smul_eq_mul, OpSeries.derivOp,
        Derivation.coeFn_coe, hdy_other]
      cases m with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ']; push_cast; ring
  exact (by
    have h0X : (OpSeries.opX 0 ^ d (Sum.inl 0) * OpSeries.opX 1 ^ d (Sum.inl 1) *
        OpSeries.opX 2 ^ d (Sum.inl 2)) 0 =
        OpSeries.mulOp ((MvPolynomial.X (Sum.inl 0) : P6) ^ d (Sum.inl 0) *
          (MvPolynomial.X (Sum.inl 1) : P6) ^ d (Sum.inl 1) *
          (MvPolynomial.X (Sum.inl 2) : P6) ^ d (Sum.inl 2)) := by
      simp [OpSeries.opX_pow_eq, OpSeries.const_mul, OpSeries.mulOp_mul, OpSeries.const]
    have h1X : (OpSeries.opX 0 ^ d (Sum.inl 0) * OpSeries.opX 1 ^ d (Sum.inl 1) * OpSeries.opX 2 ^ d (Sum.inl 2)) 1 = 0 := by
      simp [OpSeries.opX_pow_eq, OpSeries.const_mul, OpSeries.const]
    have hmon_eq := OpSeries.monomial_one_split d
    have hdx_zero : ∀ (i j : Fin 3) (m : ℕ),
        MvPolynomial.pderiv (Sum.inr i) ((MvPolynomial.X (Sum.inl j) : P6) ^ m) = 0 := by
      intro i j m; induction m with
      | zero => simp
      | succ k ih => rw [pow_succ', Derivation.leibniz, ih]; simp [MvPolynomial.pderiv_X]
    have hdy_pow : ∀ (i j : Fin 3) (m : ℕ),
        MvPolynomial.pderiv (Sum.inr i) ((MvPolynomial.X (Sum.inr j) : P6) ^ m) =
          if j = i then (m : P6) * (MvPolynomial.X (Sum.inr i) : P6) ^ (m - 1) else 0 := by
      intro i j m; induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Derivation.leibniz, ih, MvPolynomial.pderiv_X]
        simp only [smul_eq_mul]
        by_cases h : j = i
        · subst h; simp only [↓reduceIte, Nat.add_sub_cancel]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Pi.single_eq_same]
            rw [Nat.add_sub_cancel, pow_succ']; push_cast; ring
        · have hne : (Sum.inr j : Var6) ≠ Sum.inr i := fun e => h (Sum.inr.inj e)
          simp [h, hne]
    have hm0 : ∀ F G : OpSeries, (F * G) 0 = F 0 * G 0 := fun _ _ => by
      rw [OpSeries.mul_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [OpSeries.quantMon, hm1, h1X, zero_mul, add_zero, h0X, hmon_eq]
    simp only [hm1, hm0, OpSeries.opY_pow_zero, Module.End.mul_apply,
      LinearMap.add_apply, OpSeries.mulOp, Algebra.lsmul_coe, smul_eq_mul, hY1, hdy_other,
      Fin.sum_univ_three, Derivation.leibniz, hdx_zero, hdy_pow, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, add_zero, zero_add]
    ring)

lemma quantPoly_mul_one (a b : P6) :
    (OpSeries.quantPoly a * OpSeries.quantPoly b) 1 1 =
      ∑ i : Fin 3, MvPolynomial.pderiv (Sum.inr i) a * MvPolynomial.pderiv (Sum.inl i) b := by
  classical
  have hm1 : (OpSeries.quantPoly a * OpSeries.quantPoly b) 1 =
      OpSeries.quantPoly a 0 * OpSeries.quantPoly b 1 +
        OpSeries.quantPoly a 1 * OpSeries.quantPoly b 0 := by
    rw [OpSeries.mul_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hb0 : OpSeries.quantPoly b 0 1 = b := by
    rw [OpSeries.quantPoly_eval_one, if_pos rfl]
  have hb1 : OpSeries.quantPoly b 1 1 = 0 := by
    rw [OpSeries.quantPoly_eval_one, if_neg one_ne_zero]
  have h1 : (OpSeries.quantPoly a * OpSeries.quantPoly b) 1 1 = OpSeries.quantPoly a 1 b := by
    rw [hm1, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      hb1, map_zero, zero_add, hb0]
  rw [h1]
  have happ : OpSeries.quantPoly a 1 b =
      ∑ d ∈ a.support, a.coeff d • (OpSeries.quantMon d 1 b) := by
    rw [OpSeries.quantPoly, OpSeries.sum_op_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun d _ => rfl
  rw [happ]; simp_rw [quantMon_one_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : MvPolynomial.pderiv (Sum.inr i) a =
      ∑ d ∈ a.support, a.coeff d • MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.monomial d 1) := by
    conv_lhs => rw [a.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hm : MvPolynomial.monomial d (a.coeff d) =
        a.coeff d • (MvPolynomial.monomial d (1 : ℂ) : P6) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, Derivation.map_smul]
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (smul_mul_assoc _ _ _).symm

lemma quantPoly_comm_one (f g : P6) :
    (OpSeries.quantPoly f * OpSeries.quantPoly g -
      OpSeries.quantPoly g * OpSeries.quantPoly f) 1 1 = piP6 f g := by
  have hsub : (OpSeries.quantPoly f * OpSeries.quantPoly g -
      OpSeries.quantPoly g * OpSeries.quantPoly f) 1 1 =
      (OpSeries.quantPoly f * OpSeries.quantPoly g) 1 1 -
        (OpSeries.quantPoly g * OpSeries.quantPoly f) 1 1 := rfl
  rw [hsub, quantPoly_mul_one, quantPoly_mul_one, piP6, Finset.sum_sub_distrib]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma B0_inducedPoisson : IsInducedPoisson B0_deformation pi0 := by
  rintro ⟨_, F, rfl⟩ ⟨_, G, rfl⟩ ⟨_, H, rfl⟩ heq
  apply Subtype.ext
  have h1 := congrArg (fun Φ : OpSeries => Φ 1 1) (congrArg Subtype.val heq)
  have hrhs1 : ((PowerSeries.X : PS) • OpSeries.quantSeries H) 1 1 = (H 0).1 := by
    rw [(OpSeries.X_smul (OpSeries.quantSeries H)).2, OpSeries.quantSeries_eval_one]
  have hsf : ∀ U : ℕ → A0,
      (B0_deformation.specialFibre ⟨OpSeries.quantSeries U, ⟨U, rfl⟩⟩).1 = (U 0).1 :=
    fun U => OpSeries.quantSeries_eval_one U 0
  change piP6 (B0_deformation.specialFibre ⟨OpSeries.quantSeries F, ⟨F, rfl⟩⟩).1
      (B0_deformation.specialFibre ⟨OpSeries.quantSeries G, ⟨G, rfl⟩⟩).1 =
    (B0_deformation.specialFibre ⟨OpSeries.quantSeries H, ⟨H, rfl⟩⟩).1
  rw [hsf F, hsf G, hsf H]
  refine Eq.trans ?_ (h1.trans hrhs1)
  change piP6 (F 0).1 (G 0).1 =
    (OpSeries.quantSeries F * OpSeries.quantSeries G -
      OpSeries.quantSeries G * OpSeries.quantSeries F) 1 1
  have hexp : ∀ U V : ℕ → A0, (OpSeries.quantSeries U * OpSeries.quantSeries V) 1 1 =
      (OpSeries.quantPoly (U 0).1 * OpSeries.quantPoly (V 0).1) 1 1 +
        (U 0).1 * (V 1).1 + (U 1).1 * (V 0).1 := by
    intro U V
    have hm1 : ∀ A B : OpSeries, (A * B) 1 = A 0 * B 1 + A 1 * B 0 := fun _ _ => by
      rw [OpSeries.mul_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
    have hq0 : ∀ W : ℕ → A0, OpSeries.quantSeries W 0 = OpSeries.quantPoly (W 0).1 0 :=
      fun _ => by simp [OpSeries.quantSeries]
    have hq1 : ∀ W : ℕ → A0, OpSeries.quantSeries W 1 =
        OpSeries.quantPoly (W 0).1 1 + OpSeries.quantPoly (W 1).1 0 := fun _ => by
      rw [OpSeries.quantSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
    rw [hm1, hm1]
    simp only [hq0, hq1, mul_add, add_mul, LinearMap.add_apply, Module.End.mul_apply,
      quantPoly_zero_eq, OpSeries.mulOp, Algebra.lsmul_coe, smul_eq_mul, mul_one]
    ring
  simp only [OpSeries.sub_def, LinearMap.sub_apply, hexp]
  rw [← quantPoly_comm_one (F 0).1 (G 0).1, OpSeries.sub_def, LinearMap.sub_apply]; ring

lemma pi0_jacobi (a b c : A0) :
    pi0 a (pi0 b c) - pi0 b (pi0 a c) = pi0 (pi0 a b) c := by
  have hcomm : ∀ x y : A0, ∃ z : B0,
      liftA0 x * liftA0 y - liftA0 y * liftA0 x = (PowerSeries.X : PS) • z ∧
        B0_specialFibre z = pi0 x y := by
    intro x y
    obtain ⟨z, hz⟩ := (B0_deformation.specialFibre_ker
      (liftA0 x * liftA0 y - liftA0 y * liftA0 x)).mp (by simp [map_sub, map_mul, mul_comm])
    exact ⟨z, hz, by
      simpa [B0_deformation, specialFibre_liftA0] using
        (B0_inducedPoisson (liftA0 x) (liftA0 y) z hz).symm⟩
  obtain ⟨zbc, hzbc, hsf_bc⟩ := hcomm b c
  obtain ⟨zac, hzac, hsf_ac⟩ := hcomm a c
  obtain ⟨zab, hzab, hsf_ab⟩ := hcomm a b
  obtain ⟨w1, hw1⟩ := (B0_deformation.specialFibre_ker (liftA0 a * zbc - zbc * liftA0 a)).mp
    (by simp [map_sub, map_mul, mul_comm])
  obtain ⟨w2, hw2⟩ := (B0_deformation.specialFibre_ker (liftA0 b * zac - zac * liftA0 b)).mp
    (by simp [map_sub, map_mul, mul_comm])
  obtain ⟨w3, hw3⟩ := (B0_deformation.specialFibre_ker (zab * liftA0 c - liftA0 c * zab)).mp
    (by simp [map_sub, map_mul, mul_comm])
  have hp1 : pi0 a (pi0 b c) = B0_specialFibre w1 := by
    simpa [B0_deformation, specialFibre_liftA0, hsf_bc] using B0_inducedPoisson _ _ _ hw1
  have hp2 : pi0 b (pi0 a c) = B0_specialFibre w2 := by
    simpa [B0_deformation, specialFibre_liftA0, hsf_ac] using B0_inducedPoisson _ _ _ hw2
  have hp3 : pi0 (pi0 a b) c = B0_specialFibre w3 := by
    simpa [B0_deformation, specialFibre_liftA0, hsf_ab] using B0_inducedPoisson _ _ _ hw3
  have hjac : (PowerSeries.X : PS) ^ 2 • (w1 - w2 - w3) = 0 := by
    have hsm : ∀ u v : B0, (PowerSeries.X : PS) • (u * v - v * u) =
        u * ((PowerSeries.X : PS) • v) - ((PowerSeries.X : PS) • v) * u :=
      fun _ _ => by simp [smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hsm' : ∀ u v : B0, (PowerSeries.X : PS) • (u * v - v * u) =
        ((PowerSeries.X : PS) • u) * v - v * ((PowerSeries.X : PS) • u) :=
      fun _ _ => by simp [smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [show w1 - w2 - w3 = w1 - (w2 + w3) by abel, sq, mul_smul, smul_sub, smul_add,
      ← hw1, ← hw2, ← hw3, smul_sub, smul_add,
      hsm (liftA0 a) zbc, ← hzbc, hsm (liftA0 b) zac, ← hzac, hsm' zab (liftA0 c), ← hzab]
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  have hne : (PowerSeries.X : PS) ^ 2 ∈ nonZeroDivisors PS :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero 2 PowerSeries.X_ne_zero)
  have hw : w1 - w2 - w3 = 0 := by
    have := B0_isTorsionFree
    exact smul_right_injective B0 (pow_ne_zero 2 PowerSeries.X_ne_zero) (hjac.trans (smul_zero ((PowerSeries.X : PS) ^ 2)).symm)
  rw [hp1, hp2, hp3, ← map_sub, show w1 - w2 = w3 from sub_eq_zero.mp hw]

lemma pi0_Eij (i j k l : Fin 3) :
    pi0 (Eij i j) (Eij k l) =
      (if j = k then Eij i l else 0) - (if i = l then Eij k j else 0) := by
  apply Subtype.ext
  have hdx : ∀ r a b : Fin 3,
      MvPolynomial.pderiv (Sum.inl r) (MvPolynomial.monomial (eExp a b) (1 : ℂ)) =
        if a = r then MvPolynomial.X (Sum.inr b) else 0 := fun r a b => by
    rw [MvPolynomial.pderiv_monomial, one_mul]
    simp only [eExp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, add_zero]
    by_cases h : a = r
    · subst h; simp [MvPolynomial.X]
    · simp [h]
  have hdy : ∀ r a b : Fin 3,
      MvPolynomial.pderiv (Sum.inr r) (MvPolynomial.monomial (eExp a b) (1 : ℂ)) =
        if b = r then MvPolynomial.X (Sum.inl a) else 0 := fun r a b => by
    rw [MvPolynomial.pderiv_monomial, one_mul]
    simp only [eExp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte, zero_add]
    by_cases h : b = r
    · subst h; simp [MvPolynomial.X]
    · simp [h]
  have hxy : ∀ a b : Fin 3,
      (MvPolynomial.X (Sum.inl a) : P6) * MvPolynomial.X (Sum.inr b) =
        MvPolynomial.monomial (eExp a b) 1 := fun a b => by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul, eExp]
  change piP6 (MvPolynomial.monomial (eExp i j) 1) (MvPolynomial.monomial (eExp k l) 1) = _
  simp only [piP6, hdx, hdy, AddSubgroupClass.coe_sub, Finset.sum_sub_distrib]
  congr 1
  · by_cases hjk : j = k
    · subst hjk; rw [Finset.sum_eq_single j]
      · simp [hxy, Eij]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [hjk, ↓reduceIte, ZeroMemClass.coe_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hjr : j = r
      · subst hjr; simp [Ne.symm hjk]
      · simp [hjr]
  · by_cases hil : i = l
    · subst hil; rw [Finset.sum_eq_single i]
      · simp [mul_comm, hxy, Eij]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hil, ↓reduceIte, ZeroMemClass.coe_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hir : i = r
      · subst hir; simp [Ne.symm hil]
      · simp [hir]

/-. ### Section 3: Canonical derivation `T₀` and jet PVA `λ`-bracket `lbracket₀` on `J(A₀)` -/

abbrev FP := MvPolynomial (A0 × ℕ) ℂ
abbrev JA := JetAlg ℂ A0

lemma jetFreeDeriv_mem_jetIdeal {p : FP} (hp : p ∈ jetIdeal ℂ A0) :
    jetFreeDeriv ℂ A0 p ∈ jetIdeal ℂ A0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
    (fun a _ hx ih => by
      rw [smul_eq_mul, Derivation.leibniz]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ a ih) (Ideal.mul_mem_right _ _ hx)) hp
  rintro _ ⟨m, q, hq, rfl⟩
  exact Ideal.subset_span ⟨m + 1, q, hq, (Function.iterate_succ_apply' _ m q).symm⟩

lemma jetFreeDeriv_X (a : A0) (n : ℕ) :
    jetFreeDeriv ℂ A0 (MvPolynomial.X (a, n)) = MvPolynomial.X (a, n + 1) :=
  MvPolynomial.mkDerivation_X _ _ _

noncomputable def T0 : Derivation ℂ JA JA where
  toLinearMap := Submodule.mapQ ((jetIdeal ℂ A0).restrictScalars ℂ)
    ((jetIdeal ℂ A0).restrictScalars ℂ) (jetFreeDeriv ℂ A0).toLinearMap
    (fun _ hp => Submodule.mem_comap.mpr (jetFreeDeriv_mem_jetIdeal hp))
  map_one_eq_zero' := by
    change Ideal.Quotient.mk (jetIdeal ℂ A0) (jetFreeDeriv ℂ A0 1) = 0; simp
  leibniz' u v := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk (jetIdeal ℂ A0) (jetFreeDeriv ℂ A0 (p * q)) = _
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]; rfl

lemma T0_isJetDeriv : IsJetDeriv ℂ A0 T0 := fun _ => rfl

section PVAHelpers

variable {P : Type} [CommRing P] [Algebra ℂ P] (D : Derivation ℂ P P)

lemma polyDeriv_zero : polyDeriv D 0 = 0 := by simp [polyDeriv]

lemma polyDeriv_coeff (p : Polynomial P) (n : ℕ) :
    (polyDeriv D p).coeff n = D (p.coeff n) := by
  simp only [polyDeriv, Polynomial.coeff_sum, Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Polynomial.sum_def, Finset.sum_eq_single n (fun a _ ha => if_neg ha)
      (fun h => absurd hn h), if_pos rfl]
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero, Polynomial.sum_def]
    exact Finset.sum_eq_zero fun a ha => if_neg (fun (e : a = n) => hn (e ▸ ha))

lemma polyDeriv_add (p q : Polynomial P) :
    polyDeriv D (p + q) = polyDeriv D p + polyDeriv D q := by
  ext n; simp [polyDeriv_coeff]

lemma polyDeriv_neg (p : Polynomial P) : polyDeriv D (-p) = -polyDeriv D p :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← polyDeriv_add, add_neg_cancel, polyDeriv_zero]

lemma polyDeriv_smul (c : ℂ) (p : Polynomial P) :
    polyDeriv D (c • p) = c • polyDeriv D p := by
  ext n; simp [polyDeriv_coeff, Derivation.map_smul]

lemma polyDeriv_C (u : P) : polyDeriv D (Polynomial.C u) = Polynomial.C (D u) := by
  ext n; rw [polyDeriv_coeff]; cases n <;> simp

lemma polyDeriv_mul_X (p : Polynomial P) :
    polyDeriv D (Polynomial.X * p) = Polynomial.X * polyDeriv D p := by
  ext n; rw [polyDeriv_coeff]; cases n <;> simp [polyDeriv_coeff]

lemma polyDeriv_mul (p q : Polynomial P) :
    polyDeriv D (p * q) = polyDeriv D p * q + p * polyDeriv D q := by
  ext n; simp only [polyDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun (x : ℕ × ℕ) _ => mul_comm (q.coeff x.2) (D (p.coeff x.1))

lemma polyDeriv_neg_one_pow_mul (m : ℕ) (q : Polynomial P) :
    polyDeriv D ((-1 : Polynomial P) ^ m * q) = (-1 : Polynomial P) ^ m * polyDeriv D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, neg_one_mul, polyDeriv_neg, ih]; ring

lemma lamPlusTPow_zero (n : ℕ) : lamPlusTPow D n 0 = 0 := by
  induction n with
  | zero => simp [lamPlusTPow]
  | succ n ih => simp [lamPlusTPow, ih, polyDeriv_zero]

lemma lamPlusTPow_add (n : ℕ) (u v : P) :
    lamPlusTPow D n (u + v) = lamPlusTPow D n u + lamPlusTPow D n v := by
  induction n with
  | zero => simp [lamPlusTPow]
  | succ n ih => simp only [lamPlusTPow, ih, mul_add, polyDeriv_add]; abel

lemma lamPlusTPow_smul (n : ℕ) (c : ℂ) (u : P) :
    lamPlusTPow D n (c • u) = c • lamPlusTPow D n u := by
  induction n with
  | zero => ext m; cases m <;> simp [lamPlusTPow]
  | succ n ih => simp [lamPlusTPow, ih, polyDeriv_smul, smul_add, Algebra.mul_smul_comm]

lemma lamPlusTPow_deriv (n : ℕ) (u : P) :
    polyDeriv D (lamPlusTPow D n u) = lamPlusTPow D n (D u) := by
  induction n with
  | zero => simp [lamPlusTPow, polyDeriv_C]
  | succ n ih => simp [lamPlusTPow, polyDeriv_add, polyDeriv_mul_X, ih]

lemma lamPlusTPow_succ' (n : ℕ) (u : P) :
    lamPlusTPow D (n + 1) u = Polynomial.X * lamPlusTPow D n u + lamPlusTPow D n (D u) := by
  rw [lamPlusTPow, lamPlusTPow_deriv]

lemma lamPlusTPow_coeff (n k : ℕ) (u : P) :
    (lamPlusTPow D n u).coeff k = (n.choose k : ℂ) • (D^[n - k] u) := by
  induction n generalizing k u with
  | zero => cases k <;> simp [lamPlusTPow]
  | succ n ih =>
    rw [lamPlusTPow_succ', Polynomial.coeff_add]
    cases k with
    | zero => simp [ih 0, Function.iterate_succ_apply]
    | succ k =>
      rw [Polynomial.coeff_X_mul, ih k, ih (k + 1), Nat.succ_sub_succ_eq_sub,
        Nat.choose_succ_succ, Nat.cast_add, add_smul]
      by_cases hle : k ≤ n
      · by_cases hlt : k < n
        · rw [show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply]
        · have rfl' : k = n := by omega
          subst rfl'; simp
      · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
          Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]

lemma pvaSkew_zero : pvaSkew D 0 = 0 := by simp [pvaSkew]

lemma pvaSkew_add (p q : Polynomial P) :
    pvaSkew D (p + q) = pvaSkew D p + pvaSkew D q :=
  Polynomial.sum_add_index p q _ (fun _ => by simp [lamPlusTPow_zero])
    (fun _ _ _ => by simp [lamPlusTPow_add, mul_add])

lemma pvaSkew_neg (p : Polynomial P) : pvaSkew D (-p) = -pvaSkew D p :=
  eq_neg_of_add_eq_zero_right <| by rw [← pvaSkew_add, add_neg_cancel, pvaSkew_zero]

lemma pvaSkew_C (u : P) : pvaSkew D (Polynomial.C u) = Polynomial.C u := by
  simp [pvaSkew, Polynomial.sum_C_index, lamPlusTPow]


lemma polyDeriv_monomial (n : ℕ) (c : P) :
    polyDeriv D (Polynomial.monomial n c) = Polynomial.monomial n (D c) :=
  Polynomial.sum_monomial_index (a := c) _ (by simp)

lemma pvaSkew_monomial (n : ℕ) (c : P) :
    pvaSkew D (Polynomial.monomial n c) = (-1 : Polynomial P) ^ n * lamPlusTPow D n c :=
  Polynomial.sum_monomial_index (a := c) _ (by simp [lamPlusTPow_zero])

lemma pvaRightApply_monomial (n : ℕ) (c v : P) :
    pvaRightApply D (Polynomial.monomial n c) v = Polynomial.C c * lamPlusTPow D n v :=
  Polynomial.sum_monomial_index (a := c) _ (by simp)

lemma pvaSkew_X_mul (p : Polynomial P) :
    pvaSkew D (Polynomial.X * p) = -(Polynomial.X * pvaSkew D p + polyDeriv D (pvaSkew D p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, pvaSkew_add, polyDeriv_add, hp, hq]; abel
  | monomial n c =>
    rw [mul_comm, Polynomial.monomial_mul_X, pvaSkew_monomial, pvaSkew_monomial,
      polyDeriv_neg_one_pow_mul, pow_succ', lamPlusTPow]; ring

lemma pvaSkew_X_add_D (p : Polynomial P) :
    pvaSkew D (Polynomial.X * p + polyDeriv D p) = -Polynomial.X * pvaSkew D p := by
  have hpd : pvaSkew D (polyDeriv D p) = polyDeriv D (pvaSkew D p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [polyDeriv_add, pvaSkew_add, hp, hq]
    | monomial n c =>
      rw [polyDeriv_monomial, pvaSkew_monomial, pvaSkew_monomial,
        polyDeriv_neg_one_pow_mul, lamPlusTPow_deriv]
  rw [pvaSkew_add, pvaSkew_X_mul, hpd]; ring

lemma pvaRightApply_zero_left (v : P) : pvaRightApply D 0 v = 0 := by simp [pvaRightApply]

lemma pvaRightApply_add_left (p q : Polynomial P) (v : P) :
    pvaRightApply D (p + q) v = pvaRightApply D p v + pvaRightApply D q v :=
  Polynomial.sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

lemma pvaRightApply_neg_left (p : Polynomial P) (v : P) :
    pvaRightApply D (-p) v = -pvaRightApply D p v :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← pvaRightApply_add_left, add_neg_cancel, pvaRightApply_zero_left]

lemma pvaRightApply_smul_left (c : ℂ) (p : Polynomial P) (v : P) :
    pvaRightApply D (c • p) v = c • pvaRightApply D p v := by
  ext m
  simp only [pvaRightApply, Polynomial.sum, Polynomial.coeff_smul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Finset.smul_sum]
  classical
  trans ∑ n ∈ (c • p).support ∪ p.support, (c • p.coeff n) * (lamPlusTPow D n v).coeff m
  · refine Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_
    have h0 : (c • p).coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [Polynomial.coeff_smul] at h0; rw [h0, zero_mul]
  · symm
    refine (Finset.sum_congr rfl fun n _ => (smul_mul_assoc c _ _).symm).trans ?_
    refine Finset.sum_subset
      (f := fun n => (c • p.coeff n) * (lamPlusTPow D n v).coeff m)
      Finset.subset_union_right fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn, smul_zero, zero_mul]

lemma pvaRightApply_zero_right (p : Polynomial P) : pvaRightApply D p 0 = 0 := by
  simp [pvaRightApply, Polynomial.sum, lamPlusTPow_zero]

lemma pvaRightApply_add_right (p : Polynomial P) (v₁ v₂ : P) :
    pvaRightApply D p (v₁ + v₂) = pvaRightApply D p v₁ + pvaRightApply D p v₂ := by
  simp [pvaRightApply, Polynomial.sum, lamPlusTPow_add, mul_add, Finset.sum_add_distrib]

lemma pvaRightApply_smul_right (p : Polynomial P) (c : ℂ) (v : P) :
    pvaRightApply D p (c • v) = c • pvaRightApply D p v := by
  simp [pvaRightApply, Polynomial.sum, lamPlusTPow_smul, Finset.smul_sum, Algebra.mul_smul_comm]

lemma pvaRightApply_C_mul (c : P) (p : Polynomial P) (v : P) :
    pvaRightApply D (Polynomial.C c * p) v = Polynomial.C c * pvaRightApply D p v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, pvaRightApply_add_left, hp, hq]
  | monomial n d =>
    have : Polynomial.C c * Polynomial.monomial n d = Polynomial.monomial n (c * d) := by
      rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, zero_add]
    rw [this, pvaRightApply_monomial, pvaRightApply_monomial, map_mul, mul_assoc]

lemma pvaRightApply_X_mul (p : Polynomial P) (v : P) :
    pvaRightApply D (Polynomial.X * p) v =
      Polynomial.X * pvaRightApply D p v + pvaRightApply D p (D v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, pvaRightApply_add_left, hp, hq]; abel
  | monomial n c =>
    rw [mul_comm, Polynomial.monomial_mul_X, pvaRightApply_monomial, pvaRightApply_monomial,
      pvaRightApply_monomial, lamPlusTPow_succ']; ring

lemma pvaRightApply_X_add_D (p : Polynomial P) (v : P) :
    pvaRightApply D (Polynomial.X * p + polyDeriv D p) v =
      Polynomial.X * pvaRightApply D p v + polyDeriv D (pvaRightApply D p v) := by
  rw [pvaRightApply_add_left, pvaRightApply_X_mul]
  suffices pvaRightApply D p (D v) + pvaRightApply D (polyDeriv D p) v =
      polyDeriv D (pvaRightApply D p v) by rw [← this]; abel
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyDeriv_add, pvaRightApply_add_left, ← hp, ← hq]; abel
  | monomial n c =>
    rw [polyDeriv_monomial, pvaRightApply_monomial, pvaRightApply_monomial,
      pvaRightApply_monomial, polyDeriv_mul, polyDeriv_C, lamPlusTPow_deriv]; ring

lemma pvaRightApply_lamPlusTPow (n : ℕ) (u v : P) :
    pvaRightApply D (lamPlusTPow D n u) v = lamPlusTPow D n (u * v) := by
  induction n generalizing u v with
  | zero => simp [lamPlusTPow, pvaRightApply, Polynomial.sum_C_index, mul_comm]
  | succ n ih =>
    rw [lamPlusTPow_succ', pvaRightApply_add_left, pvaRightApply_X_mul, ih, ih, ih,
      lamPlusTPow_succ', Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v (D u),
      lamPlusTPow_add]; abel

lemma pvaRightApply_comp (p : Polynomial P) (u v : P) :
    pvaRightApply D (pvaRightApply D p u) v = pvaRightApply D p (u * v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [pvaRightApply_add_left, hp, hq]
  | monomial n c =>
    rw [pvaRightApply_monomial, pvaRightApply_monomial,
      pvaRightApply_C_mul, pvaRightApply_lamPlusTPow]

lemma pvaSkew_mul_C (p : Polynomial P) (w : P) :
    pvaSkew D (p * Polynomial.C w) = pvaRightApply D (pvaSkew D p) w := by
  have hneg : ∀ (n : ℕ) (q : Polynomial P),
      pvaRightApply D ((-1 : Polynomial P) ^ n * q) w =
        (-1 : Polynomial P) ^ n * pvaRightApply D q w := by
    intro n q; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, neg_one_mul, pvaRightApply_neg_left, ih]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, pvaSkew_add, pvaRightApply_add_left, hp, hq]
  | monomial n c =>
    have hm : Polynomial.monomial n c * Polynomial.C w = Polynomial.monomial n (c * w) := by
      rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, add_zero]
    rw [hm, pvaSkew_monomial, pvaSkew_monomial, hneg, pvaRightApply_lamPlusTPow]

lemma pvaSkew_pvaRightApply (p : Polynomial P) (v : P) :
    pvaSkew D (pvaRightApply D p v) = Polynomial.C v * pvaSkew D p := by
  have hstep : ∀ (n : ℕ) (c : P),
      pvaSkew D (Polynomial.C c * lamPlusTPow D n v) =
        Polynomial.C v * ((-1 : Polynomial P) ^ n * lamPlusTPow D n c) := by
    intro n c; induction n generalizing v with
    | zero => simp [lamPlusTPow, pvaSkew_C, ← map_mul, mul_comm]
    | succ n ih =>
      rw [lamPlusTPow_succ', mul_add, pvaSkew_add,
        show Polynomial.C c * (Polynomial.X * lamPlusTPow D n v) =
          Polynomial.X * (Polynomial.C c * lamPlusTPow D n v) by ring,
        pvaSkew_X_mul, ih v, ih (D v), polyDeriv_mul, polyDeriv_C,
        polyDeriv_neg_one_pow_mul, pow_succ', lamPlusTPow]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [pvaRightApply_add_left, pvaSkew_add, hp, hq, mul_add]
  | monomial n c =>
    rw [pvaRightApply_monomial, pvaSkew_monomial, hstep]

end PVAHelpers

noncomputable def freeGenBr (g : A0 × ℕ) : Derivation ℂ FP (Polynomial FP) :=
  MvPolynomial.mkDerivation ℂ fun h =>
    (-Polynomial.X) ^ g.2 *
      lamPlusTPow (jetFreeDeriv ℂ A0) h.2 (MvPolynomial.X (pi0 g.1 h.1, 0))

lemma freeGenBr_X (g h : A0 × ℕ) :
    freeGenBr g (MvPolynomial.X h) =
      (-Polynomial.X) ^ g.2 *
        lamPlusTPow (jetFreeDeriv ℂ A0) h.2 (MvPolynomial.X (pi0 g.1 h.1, 0)) :=
  MvPolynomial.mkDerivation_X _ _ _

lemma freeGenBr_succ (a : A0) (m : ℕ) (q : FP) :
    freeGenBr (a, m + 1) q = -Polynomial.X * freeGenBr (a, m) q := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, mul_add]
  | mul_X _ _ ih =>
    simp only [Derivation.leibniz, ih, freeGenBr_X, Algebra.smul_def,
      Polynomial.algebraMap_eq, pow_succ']; ring

lemma freeGenBr_deriv_right (g : A0 × ℕ) (q : FP) :
    freeGenBr g (jetFreeDeriv ℂ A0 q) =
      Polynomial.X * freeGenBr g q + polyDeriv (jetFreeDeriv ℂ A0) (freeGenBr g q) := by
  have hneg : ∀ (m : ℕ) (p : Polynomial FP),
      polyDeriv (jetFreeDeriv ℂ A0) ((-Polynomial.X) ^ m * p) =
        (-Polynomial.X) ^ m * polyDeriv (jetFreeDeriv ℂ A0) p := by
    intro m p; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, show -Polynomial.X * ((-Polynomial.X : Polynomial FP) ^ m * p) = -(Polynomial.X * ((-Polynomial.X) ^ m * p)) by ring, polyDeriv_neg, polyDeriv_mul_X, ih]; ring
  induction q using MvPolynomial.induction_on with
  | C _ => simp [polyDeriv_zero]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add, polyDeriv_add]; abel
  | mul_X q h ih =>
    have hdX : jetFreeDeriv ℂ A0 (MvPolynomial.X h) = MvPolynomial.X (h.1, h.2 + 1) :=
      MvPolynomial.mkDerivation_X _ _ _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, ih, Algebra.smul_def,
      Polynomial.algebraMap_eq, hdX, freeGenBr_X, lamPlusTPow, polyDeriv_add, polyDeriv_mul,
      polyDeriv_C, hneg]; ring

noncomputable def freeLbrAux (p q : FP) : Polynomial FP :=
  ∑ g ∈ p.vars, pvaRightApply (jetFreeDeriv ℂ A0) (freeGenBr g q) (MvPolynomial.pderiv g p)

lemma freeLbrAux_sum_sup (s : Finset (A0 × ℕ)) (p q : FP) (hs : p.vars ⊆ s) :
    freeLbrAux p q =
      ∑ g ∈ s, pvaRightApply (jetFreeDeriv ℂ A0) (freeGenBr g q) (MvPolynomial.pderiv g p) :=
  Finset.sum_subset hs fun g _ hg => by
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hg, pvaRightApply_zero_right]

noncomputable def freeLbr : FP →ₗ[ℂ] FP →ₗ[ℂ] Polynomial FP where
  toFun p :=
    { toFun := fun q => freeLbrAux p q
      map_add' := fun _ _ => by simp [freeLbrAux, pvaRightApply_add_left, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [freeLbrAux, pvaRightApply_smul_left, Finset.smul_sum] }
  map_add' p₁ p₂ := by
    classical
    apply LinearMap.ext; intro q
    change freeLbrAux (p₁ + p₂) q = freeLbrAux p₁ q + freeLbrAux p₂ q
    let s := (p₁ + p₂).vars ∪ p₁.vars ∪ p₂.vars
    rw [freeLbrAux_sum_sup s (p₁ + p₂) q (by intro x hx; simp [s, hx]),
      freeLbrAux_sum_sup s p₁ q (by intro x hx; simp [s, hx]),
      freeLbrAux_sum_sup s p₂ q (by intro x hx; simp [s, hx])]
    simp [map_add, pvaRightApply_add_right, Finset.sum_add_distrib]
  map_smul' c p := by
    classical
    apply LinearMap.ext; intro q
    change freeLbrAux (c • p) q = c • freeLbrAux p q
    let s := (c • p).vars ∪ p.vars
    rw [freeLbrAux_sum_sup s (c • p) q Finset.subset_union_left,
      freeLbrAux_sum_sup s p q Finset.subset_union_right]
    simp [Derivation.map_smul, pvaRightApply_smul_right, Finset.smul_sum]

lemma freeLbr_X_left (g : A0 × ℕ) (q : FP) :
    freeLbr (MvPolynomial.X g) q = freeGenBr g q := by
  classical
  change freeLbrAux (MvPolynomial.X g) q = freeGenBr g q
  rw [freeLbrAux_sum_sup {g} _ q (by simp [MvPolynomial.vars_X]), Finset.sum_singleton]
  have hp1 : ∀ r : Polynomial FP, pvaRightApply (jetFreeDeriv ℂ A0) r 1 = r := by
    intro r
    have h1 : ∀ n : ℕ, lamPlusTPow (jetFreeDeriv ℂ A0) n (1 : FP) = Polynomial.X ^ n := by
      intro n; induction n with
      | zero => simp [lamPlusTPow]
      | succ n ih => rw [lamPlusTPow_succ', ih, Derivation.map_one_eq_zero, lamPlusTPow_zero, add_zero, pow_succ']
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => simp [pvaRightApply_add_left, h₁, h₂]
    | monomial n c =>
      rw [pvaRightApply_monomial, h1, Polynomial.C_mul_X_pow_eq_monomial]
  simp [MvPolynomial.pderiv_X, hp1]

lemma freeLbr_X_X (a b : A0) :
    freeLbr (MvPolynomial.X (a, 0)) (MvPolynomial.X (b, 0)) =
      Polynomial.C (MvPolynomial.X (pi0 a b, 0)) := by
  rw [freeLbr_X_left, freeGenBr_X]; simp [lamPlusTPow]

lemma freeLbr_C_left (c : ℂ) (q : FP) : freeLbr (MvPolynomial.C c) q = 0 := by
  rw [MvPolynomial.C_eq_smul_one, map_smul]; change c • freeLbrAux 1 q = 0; simp [freeLbrAux]

lemma freeLbr_C_right (p : FP) (c : ℂ) : freeLbr p (MvPolynomial.C c) = 0 := by
  change freeLbrAux p (MvPolynomial.C c) = 0; simp [freeLbrAux, pvaRightApply_zero_left]

lemma freeLbr_leibniz_left (p₁ p₂ q : FP) :
    freeLbr (p₁ * p₂) q =
      pvaRightApply (jetFreeDeriv ℂ A0) (freeLbr p₁ q) p₂ +
        pvaRightApply (jetFreeDeriv ℂ A0) (freeLbr p₂ q) p₁ := by
  classical
  let s := (p₁ * p₂).vars ∪ p₁.vars ∪ p₂.vars
  change freeLbrAux (p₁ * p₂) q =
    pvaRightApply (jetFreeDeriv ℂ A0) (freeLbrAux p₁ q) p₂ +
      pvaRightApply (jetFreeDeriv ℂ A0) (freeLbrAux p₂ q) p₁
  rw [freeLbrAux_sum_sup s (p₁ * p₂) q (by intro x hx; simp [s, hx]),
    freeLbrAux_sum_sup s p₁ q (by intro x hx; simp [s, hx]),
    freeLbrAux_sum_sup s p₂ q (by intro x hx; simp [s, hx])]
  have hsum : ∀ (φ : A0 × ℕ → Polynomial FP) (v : FP),
      pvaRightApply (jetFreeDeriv ℂ A0) (∑ g ∈ s, φ g) v =
        ∑ g ∈ s, pvaRightApply (jetFreeDeriv ℂ A0) (φ g) v := by
    intro φ v; induction s using Finset.induction_on with
    | empty => simp [pvaRightApply_zero_left]
    | @insert a t ha ih => simp [Finset.sum_insert ha, pvaRightApply_add_left, ih]
  rw [hsum, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pvaRightApply_add_right,
    pvaRightApply_comp, pvaRightApply_comp, mul_comm p₂, mul_comm p₁, add_comm]

lemma freeLbr_leibniz_right (p q₁ q₂ : FP) :
    freeLbr p (q₁ * q₂) =
      freeLbr p q₁ * Polynomial.C q₂ + Polynomial.C q₁ * freeLbr p q₂ := by
  change freeLbrAux p (q₁ * q₂) =
    freeLbrAux p q₁ * Polynomial.C q₂ + Polynomial.C q₁ * freeLbrAux p q₂
  simp only [freeLbrAux, Derivation.leibniz, Algebra.smul_def, Polynomial.algebraMap_eq,
    pvaRightApply_add_left, pvaRightApply_C_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [add_comm]; refine congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma freeLbr_sesqui_right (p q : FP) :
    freeLbr p (jetFreeDeriv ℂ A0 q) =
      Polynomial.X * freeLbr p q + polyDeriv (jetFreeDeriv ℂ A0) (freeLbr p q) := by
  have hpd_sum : ∀ (s : Finset (A0 × ℕ)) (φ : A0 × ℕ → Polynomial FP),
      polyDeriv (jetFreeDeriv ℂ A0) (∑ g ∈ s, φ g) =
        ∑ g ∈ s, polyDeriv (jetFreeDeriv ℂ A0) (φ g) := by
    classical
    intro s φ; induction s using Finset.induction_on with
    | empty => simp [polyDeriv_zero]
    | @insert a t ha ih => simp [Finset.sum_insert ha, polyDeriv_add, ih]
  change freeLbrAux p (jetFreeDeriv ℂ A0 q) =
    Polynomial.X * freeLbrAux p q + polyDeriv (jetFreeDeriv ℂ A0) (freeLbrAux p q)
  simp only [freeLbrAux, freeGenBr_deriv_right, pvaRightApply_X_add_D, Finset.sum_add_distrib,
    Finset.mul_sum, hpd_sum]

lemma freeLbr_sesqui_left (p q : FP) :
    freeLbr (jetFreeDeriv ℂ A0 p) q = -Polynomial.X * freeLbr p q := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [freeLbr_C_left]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂, mul_add]
  | mul_X p g ih =>
    have hdX : jetFreeDeriv ℂ A0 (MvPolynomial.X g) = MvPolynomial.X (g.1, g.2 + 1) :=
      jetFreeDeriv_X g.1 g.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, LinearMap.add_apply,
      freeLbr_leibniz_left, freeLbr_leibniz_left, freeLbr_leibniz_left, ih, hdX,
      freeLbr_X_left (g.1, g.2 + 1), freeGenBr_succ, ← freeLbr_X_left g]
    have hnm : ∀ a b : Polynomial FP, -a * b = -(a * b) := fun _ _ => by ring
    have hnegX : ∀ (r : Polynomial FP) (w : FP),
        pvaRightApply (jetFreeDeriv ℂ A0) (-Polynomial.X * r) w =
          -(Polynomial.X * pvaRightApply (jetFreeDeriv ℂ A0) r w +
            pvaRightApply (jetFreeDeriv ℂ A0) r (jetFreeDeriv ℂ A0 w)) :=
      fun r w => by rw [hnm, pvaRightApply_neg_left, pvaRightApply_X_mul]
    rw [hnegX, hnegX, hnm, mul_add]
    simp only [hdX, neg_add_rev]; abel

noncomputable def mkJA : FP →ₐ[ℂ] JA := Ideal.Quotient.mkₐ ℂ (jetIdeal ℂ A0)

lemma jetIncl_zero : jetIncl ℂ A0 0 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, _, Or.inl rfl, rfl⟩)

lemma jetIncl_add (a b : A0) : jetIncl ℂ A0 (a + b) = jetIncl ℂ A0 a + jetIncl ℂ A0 b :=
  eq_of_sub_eq_zero <| by
    change Ideal.Quotient.mk (jetIdeal ℂ A0)
      (MvPolynomial.X (a + b, 0) - (MvPolynomial.X (a, 0) + MvPolynomial.X (b, 0))) = 0
    rw [← sub_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨0, _, Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)), rfl⟩)

lemma jetIncl_smul (c : ℂ) (a : A0) : jetIncl ℂ A0 (c • a) = c • jetIncl ℂ A0 a := by
  have h : Ideal.Quotient.mk (jetIdeal ℂ A0)
      (MvPolynomial.X (c • a, 0) - MvPolynomial.C c * MvPolynomial.X (a, 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨0, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨c, a, rfl⟩))), rfl⟩)
  rw [map_sub, sub_eq_zero, MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul] at h
  exact h.trans (Ideal.Quotient.mkₐ_eq_mk ℂ (jetIdeal ℂ A0) ▸
    map_smul (Ideal.Quotient.mkₐ ℂ (jetIdeal ℂ A0)) c (MvPolynomial.X (a, 0)))

lemma jetIncl_neg (a : A0) : jetIncl ℂ A0 (-a) = -jetIncl ℂ A0 a := by
  simpa using jetIncl_smul (-1 : ℂ) a

lemma jetIncl_mul (a b : A0) : jetIncl ℂ A0 (a * b) = jetIncl ℂ A0 a * jetIncl ℂ A0 b :=
  eq_of_sub_eq_zero <| by
    change Ideal.Quotient.mk (jetIdeal ℂ A0)
      (MvPolynomial.X (a * b, 0) - MvPolynomial.X (a, 0) * MvPolynomial.X (b, 0)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨0, _, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩))), rfl⟩)

noncomputable def mapPolyJALin : Polynomial FP →ₗ[ℂ] Polynomial JA where
  toFun := Polynomial.map mkJA.toRingHom
  map_add' _ _ := Polynomial.map_add mkJA.toRingHom
  map_smul' _ _ := by ext n; simp

lemma mapPoly_polyDeriv (r : Polynomial FP) :
    mapPolyJALin (polyDeriv (jetFreeDeriv ℂ A0) r) = polyDeriv T0 (mapPolyJALin r) := by
  ext n; simp [mapPolyJALin, polyDeriv_coeff]; rfl

lemma mapPoly_lamPlusTPow (n : ℕ) (u : FP) :
    mapPolyJALin (lamPlusTPow (jetFreeDeriv ℂ A0) n u) = lamPlusTPow T0 n (mkJA u) := by
  induction n with
  | zero => simp [lamPlusTPow, mapPolyJALin]
  | succ n ih =>
    rw [lamPlusTPow, map_add, mapPoly_polyDeriv, ih]
    have hX : mapPolyJALin (Polynomial.X * lamPlusTPow (jetFreeDeriv ℂ A0) n u) =
        Polynomial.X * mapPolyJALin (lamPlusTPow (jetFreeDeriv ℂ A0) n u) := by
      simp [mapPolyJALin]
    rw [hX, ih, lamPlusTPow]

lemma mapPoly_pvaRightApply (r : Polynomial FP) (v : FP) :
    mapPolyJALin (pvaRightApply (jetFreeDeriv ℂ A0) r v) =
      pvaRightApply T0 (mapPolyJALin r) (mkJA v) := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => simp [pvaRightApply_add_left, h₁, h₂]
  | monomial n c =>
    have hm : mapPolyJALin (Polynomial.monomial n c) = Polynomial.monomial n (mkJA c) := by
      simp [mapPolyJALin]
    rw [pvaRightApply_monomial, hm,
      pvaRightApply_monomial, ← mapPoly_lamPlusTPow]
    simp [mapPolyJALin]

lemma mapPoly_freeLbr_zero_right (p : FP) {q : FP} (hq : q ∈ jetIdeal ℂ A0) :
    mapPolyJALin (freeLbr p q) = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by simp [map_add, hx, hy])
    (fun a x hx ih => by
      have hx0 : mkJA x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have : mapPolyJALin (freeLbr p (a * x)) =
          mapPolyJALin (freeLbr p a) * Polynomial.C (mkJA x) +
            Polynomial.C (mkJA a) * mapPolyJALin (freeLbr p x) := by
        rw [freeLbr_leibniz_right]; simp [mapPolyJALin]
      rw [smul_eq_mul, this, hx0, ih]; simp) hq
  rintro _ ⟨m, r, hr, rfl⟩
  induction m with
  | zero =>
    change mapPolyJALin (freeLbrAux p r) = 0
    rw [freeLbrAux, map_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [mapPoly_pvaRightApply]
    suffices mapPolyJALin (freeGenBr g r) = 0 by rw [this, pvaRightApply_zero_left]
    have hk : ∀ (b : A0) (k : ℕ),
        freeGenBr (b, k) r = (-Polynomial.X) ^ k * freeGenBr (b, 0) r := by
      intro b k; induction k with
      | zero => simp
      | succ k ihk => rw [freeGenBr_succ, ihk, pow_succ']; ring
    rcases g with ⟨b, k⟩
    suffices h0 : mapPolyJALin (freeGenBr (b, 0) r) = 0 by
      have : mapPolyJALin (freeGenBr (b, k) r) =
          (-Polynomial.X) ^ k * mapPolyJALin (freeGenBr (b, 0) r) := by
        rw [hk b k]; simp [mapPolyJALin]
      rw [this, h0, mul_zero]
    have hX0 : ∀ x : A0, mapPolyJALin (freeGenBr (b, 0) (MvPolynomial.X (x, 0))) =
        Polynomial.C (jetIncl ℂ A0 (pi0 b x)) := fun x => by
      simp [freeGenBr_X, lamPlusTPow, mapPolyJALin]; rfl
    rcases hr with rfl | rfl | ⟨x, y, rfl⟩ | ⟨c, x, rfl⟩ | ⟨x, y, rfl⟩
    · rw [hX0, pi0_zero_right, jetIncl_zero, map_zero]
    · rw [map_sub, map_sub, hX0 1, pi0_one_right, jetIncl_zero, map_zero,
        Derivation.map_one_eq_zero, map_zero, sub_zero]
    · simp only [map_sub, hX0, pi0_add_right, jetIncl_add, map_add]; ring
    · have hcm : freeGenBr (b, 0) (MvPolynomial.C c * MvPolynomial.X (x, 0)) =
          c • freeGenBr (b, 0) (MvPolynomial.X (x, 0)) := by
        rw [MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul, Derivation.map_smul]
      rw [map_sub, map_sub, hcm, map_smul, hX0, hX0, pi0_smul_right, jetIncl_smul]
      ext n; cases n <;> simp
    · rw [map_sub, map_sub, Derivation.leibniz, map_add, hX0, pi0_mul_right, jetIncl_add,
        jetIncl_mul, jetIncl_mul]
      have hmul : ∀ (u : A0) (t : Polynomial FP),
          mapPolyJALin (MvPolynomial.X (u, 0) • t) =
            Polynomial.C (jetIncl ℂ A0 u) * mapPolyJALin t := fun u t => by
        rw [Algebra.smul_def (MvPolynomial.X (u, 0) : FP) t, Polynomial.algebraMap_eq]
        simp only [mapPolyJALin, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_mul,
          Polynomial.map_C]; rfl
      rw [hmul, hmul, hX0, hX0, map_add, map_mul, map_mul]; ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', freeLbr_sesqui_right, map_add, mapPoly_polyDeriv]
    have hX : mapPolyJALin (Polynomial.X * freeLbr p ((jetFreeDeriv ℂ A0)^[m] r)) =
        Polynomial.X * mapPolyJALin (freeLbr p ((jetFreeDeriv ℂ A0)^[m] r)) := by
      simp [mapPolyJALin]
    rw [hX, ih, polyDeriv_zero, mul_zero, add_zero]

lemma mapPoly_freeLbr_skew (p q : FP) :
    mapPolyJALin (freeLbr q p) = -pvaSkew T0 (mapPolyJALin (freeLbr p q)) := by
  have hmC : ∀ (r : Polynomial FP) (w : FP),
      mapPolyJALin (r * Polynomial.C w) = mapPolyJALin r * Polynomial.C (mkJA w) :=
    fun _ _ => by simp [mapPolyJALin]
  have hCm : ∀ (w : FP) (r : Polynomial FP),
      mapPolyJALin (Polynomial.C w * r) = Polynomial.C (mkJA w) * mapPolyJALin r :=
    fun _ _ => by simp [mapPolyJALin]
  have hXm : ∀ r : Polynomial FP,
      mapPolyJALin (Polynomial.X * r) = Polynomial.X * mapPolyJALin r :=
    fun _ => by simp [mapPolyJALin]
  have hnXm : ∀ r : Polynomial FP,
      mapPolyJALin (-Polynomial.X * r) = -Polynomial.X * mapPolyJALin r :=
    fun _ => by simp [mapPolyJALin]
  induction p using MvPolynomial.induction_on with
  | C c => simp [freeLbr_C_left, freeLbr_C_right, pvaSkew_zero]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, pvaSkew_add, neg_add]
  | mul_X p g ih =>
    suffices hX : mapPolyJALin (freeLbr q (MvPolynomial.X g)) =
        -pvaSkew T0 (mapPolyJALin (freeLbr (MvPolynomial.X g) q)) by
      rw [freeLbr_leibniz_right, freeLbr_leibniz_left, map_add, map_add, hmC, hCm,
        mapPoly_pvaRightApply, mapPoly_pvaRightApply, ih, hX, pvaSkew_add,
        pvaSkew_pvaRightApply, pvaSkew_pvaRightApply]; ring
    clear ih p
    rcases g with ⟨a, m⟩
    induction m with
    | zero =>
      induction q using MvPolynomial.induction_on with
      | C c => simp [freeLbr_C_left, freeLbr_C_right, pvaSkew_zero]
      | add q₁ q₂ hq₁ hq₂ =>
        have hL : mapPolyJALin (freeLbr (q₁ + q₂) (MvPolynomial.X (a, 0))) =
            mapPolyJALin (freeLbr q₁ (MvPolynomial.X (a, 0))) +
              mapPolyJALin (freeLbr q₂ (MvPolynomial.X (a, 0))) := by
          rw [freeLbr.map_add, LinearMap.add_apply, mapPolyJALin.map_add]
        have hR : mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) (q₁ + q₂)) =
            mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) q₁) +
              mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) q₂) := by
          rw [(freeLbr (MvPolynomial.X (a, 0))).map_add, mapPolyJALin.map_add]
        rw [hL, hR, hq₁, hq₂, pvaSkew_add, neg_add_rev]; abel
      | mul_X q h ihq =>
        suffices hh : mapPolyJALin (freeLbr (MvPolynomial.X h) (MvPolynomial.X (a, 0))) =
            -pvaSkew T0 (mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) (MvPolynomial.X h))) by
          have hL : mapPolyJALin (freeLbr (q * MvPolynomial.X h) (MvPolynomial.X (a, 0))) =
              pvaRightApply T0 (mapPolyJALin (freeLbr q (MvPolynomial.X (a, 0))))
                (mkJA (MvPolynomial.X h)) +
              pvaRightApply T0 (mapPolyJALin (freeLbr (MvPolynomial.X h) (MvPolynomial.X (a, 0))))
                (mkJA q) := by
            rw [freeLbr_leibniz_left, map_add, mapPoly_pvaRightApply, mapPoly_pvaRightApply]
          have hR : mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) (q * MvPolynomial.X h)) =
              mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) q) *
                Polynomial.C (mkJA (MvPolynomial.X h)) +
              mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) (MvPolynomial.X h)) *
                Polynomial.C (mkJA q) := by
            rw [freeLbr_leibniz_right, map_add, hmC, hCm, mul_comm (Polynomial.C (mkJA q))]
          rw [hL, hR, ihq, hh, pvaSkew_add, pvaSkew_mul_C, pvaSkew_mul_C,
            pvaRightApply_neg_left, pvaRightApply_neg_left, neg_add_rev]
          abel
        rcases h with ⟨b, n⟩
        induction n with
        | zero =>
          have hC : ∀ x : A0, mapPolyJALin (Polynomial.C (MvPolynomial.X (x, 0))) =
              Polynomial.C (jetIncl ℂ A0 x) := fun x => by
            simp only [mapPolyJALin, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_C]; rfl
          rw [freeLbr_X_X, freeLbr_X_X, hC, hC, pvaSkew_C, pi0_skew, jetIncl_neg, map_neg]
        | succ n ihn =>
          have hd : MvPolynomial.X (b, n + 1) = jetFreeDeriv ℂ A0 (MvPolynomial.X (b, n)) :=
            (jetFreeDeriv_X b n).symm
          rw [hd, freeLbr_sesqui_left, freeLbr_sesqui_right, hnXm, map_add, hXm,
            mapPoly_polyDeriv, pvaSkew_X_add_D, ihn]
          ring
    | succ m ihm =>
      have hd : MvPolynomial.X (a, m + 1) = jetFreeDeriv ℂ A0 (MvPolynomial.X (a, m)) :=
        (jetFreeDeriv_X a m).symm
      have hih : pvaSkew T0 (mapPolyJALin (freeLbr (MvPolynomial.X (a, m)) q)) =
          -mapPolyJALin (freeLbr q (MvPolynomial.X (a, m))) := by
        rw [ihm, neg_neg]
      rw [hd, freeLbr_sesqui_right, freeLbr_sesqui_left, map_add, hXm, mapPoly_polyDeriv,
        hnXm]
      simp only [neg_mul, pvaSkew_neg, pvaSkew_X_mul, hih, mul_neg, polyDeriv_neg, neg_add_rev,
        neg_neg]
      abel

noncomputable def lbracket0Right (p : FP) : JA →ₗ[ℂ] Polynomial JA :=
  Submodule.liftQ ((jetIdeal ℂ A0).restrictScalars ℂ) (mapPolyJALin.comp (freeLbr p))
    fun _ hq => LinearMap.mem_ker.mpr (mapPoly_freeLbr_zero_right p hq)

noncomputable def lbracket0 : JA →ₗ[ℂ] JA →ₗ[ℂ] Polynomial JA :=
  Submodule.liftQ ((jetIdeal ℂ A0).restrictScalars ℂ)
    { toFun := lbracket0Right
      map_add' := fun p₁ p₂ => by
        apply LinearMap.ext; intro u; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
        change mapPolyJALin (freeLbr (p₁ + p₂) q) =
          mapPolyJALin (freeLbr p₁ q) + mapPolyJALin (freeLbr p₂ q)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c p => by
        apply LinearMap.ext; intro u; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
        change mapPolyJALin (freeLbr (c • p) q) = c • mapPolyJALin (freeLbr p q)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    fun p hp => LinearMap.mem_ker.mpr <| by
      apply LinearMap.ext; intro u; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
      change mapPolyJALin (freeLbr p q) = 0
      rw [mapPoly_freeLbr_skew, mapPoly_freeLbr_zero_right q hp, pvaSkew_zero, neg_zero]

lemma lbracket0_sesqui_left (u v : JA) :
    lbracket0 (T0 u) v = -Polynomial.X * lbracket0 u v := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  change mapPolyJALin (freeLbr (jetFreeDeriv ℂ A0 p) q) =
    -Polynomial.X * mapPolyJALin (freeLbr p q)
  rw [freeLbr_sesqui_left]; simp [mapPolyJALin]

lemma lbracket0_sesqui_right (u v : JA) :
    lbracket0 u (T0 v) = Polynomial.X * lbracket0 u v + polyDeriv T0 (lbracket0 u v) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  change mapPolyJALin (freeLbr p (jetFreeDeriv ℂ A0 q)) =
    Polynomial.X * mapPolyJALin (freeLbr p q) + polyDeriv T0 (mapPolyJALin (freeLbr p q))
  rw [freeLbr_sesqui_right, map_add, mapPoly_polyDeriv]; simp [mapPolyJALin]

lemma lbracket0_skew (u v : JA) : lbracket0 v u = -pvaSkew T0 (lbracket0 u v) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact mapPoly_freeLbr_skew p q

lemma lbracket0_leibniz_right (u v w : JA) :
    lbracket0 u (v * w) = lbracket0 u v * Polynomial.C w + Polynomial.C v * lbracket0 u w := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  change mapPolyJALin (freeLbr p (q * r)) =
    mapPolyJALin (freeLbr p q) * Polynomial.C (mkJA r) +
      Polynomial.C (mkJA q) * mapPolyJALin (freeLbr p r)
  rw [freeLbr_leibniz_right]; simp [mapPolyJALin]

lemma lbracket0_leibniz_left (u v w : JA) :
    lbracket0 (u * v) w =
      pvaRightApply T0 (lbracket0 u w) v + pvaRightApply T0 (lbracket0 v w) u := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  change mapPolyJALin (freeLbr (p * q) r) = _
  rw [freeLbr_leibniz_left, map_add, mapPoly_pvaRightApply, mapPoly_pvaRightApply]; rfl

lemma lbracket0_on_incl (a b : A0) :
    lbracket0 (jetIncl ℂ A0 a) (jetIncl ℂ A0 b) = Polynomial.C (jetIncl ℂ A0 (pi0 a b)) := by
  change mapPolyJALin (freeLbr (MvPolynomial.X (a, 0)) (MvPolynomial.X (b, 0))) = _
  rw [freeLbr_X_X]; simp [mapPolyJALin]; rfl

lemma lbracket0_C_left (c : ℂ) (v : JA) : lbracket0 (algebraMap ℂ JA c) v = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  change mapPolyJALin (freeLbr (MvPolynomial.C c) q) = 0
  simp [freeLbr_C_left]

lemma lbracket0_C_right (u : JA) (c : ℂ) : lbracket0 u (algebraMap ℂ JA c) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  change mapPolyJALin (freeLbr p (MvPolynomial.C c)) = 0
  simp [freeLbr_C_right]

lemma choose_identity_A (i j s q : ℕ) (_hq : j ≤ q) :
    ∑ m ∈ Finset.range (i + 1),
      (i - m + j).choose (i - m) * q.choose (i - m + j) * s.choose m =
    q.choose j * (q - j + s).choose i := by
  have hterm : ∀ m ∈ Finset.range (i + 1),
      (i - m + j).choose (i - m) * q.choose (i - m + j) * s.choose m =
        q.choose j * ((q - j).choose (i - m) * s.choose m) := by
    intro m _
    have h1 : q.choose (i - m + j) * (i - m + j).choose j =
        q.choose j * (q - j).choose (i - m + j - j) := Nat.choose_mul (by omega)
    have h2 : (i - m + j).choose (i - m) = (i - m + j).choose j := by
      exact Nat.choose_symm_add (a := i - m) (b := j)
    rw [Nat.add_sub_cancel] at h1
    rw [h2, mul_comm ((i - m + j).choose j), h1, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (q - j).choose a * s.choose b)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := Finset.mem_range.mp hm
  rw [show i + 1 - 1 - m = i - m by omega, show i - (i - m) = m by omega]

lemma choose_alt_sum (r s i : ℕ) :
    ∑ m ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((r + s - m).choose (i - m) : ℤ) =
    (r.choose i : ℤ) := by
  induction s generalizing r i with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; cases m with | zero => exact absurd rfl hm | succ m => simp
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ i)) h
  | succ s ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hsplit : ∀ m ∈ Finset.range (i + 2),
          (-1 : ℤ) ^ m * ((s + 1).choose m : ℤ) * ((r + (s + 1) - m).choose (i + 1 - m) : ℤ) =
          (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((r + 1 + s - m).choose (i + 1 - m) : ℤ) -
          (if m = 0 then 0 else
            (-1 : ℤ) ^ (m - 1) * (s.choose (m - 1) : ℤ) *
              ((r + s - (m - 1)).choose (i - (m - 1)) : ℤ)) := by
        intro m hm
        have hlt := Finset.mem_range.mp hm
        cases m with
        | zero => simp [show r + (s + 1) = r + 1 + s by omega]
        | succ m =>
          have hch : (s + 1).choose (m + 1) = s.choose m + s.choose (m + 1) :=
            Nat.choose_succ_succ s m
          rw [if_neg (Nat.add_one_ne_zero m), Nat.add_sub_cancel, hch, Nat.cast_add,
            show r + (s + 1) - (m + 1) = r + s - m by omega,
            show r + 1 + s - (m + 1) = r + s - m by omega,
            show i + 1 - (m + 1) = i - m by omega,
            pow_succ' (-1 : ℤ) m]
          ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ih (r + 1) (i + 1),
        Finset.sum_range_succ' _ (i + 1)]
      simp only [↓reduceIte, add_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      rw [ih r i, show r + 1 = r + 1 from rfl, Nat.choose_succ_succ r i, Nat.cast_add]; ring

lemma choose_identity_B (r s i j : ℕ) (hri : i ≤ r) :
    ∑ m ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((i - m + j).choose (i - m) : ℤ) *
        ((r + s - m).choose (i - m + j) : ℤ) =
    (r.choose i : ℤ) * ((r - i + s).choose j : ℤ) := by
  by_cases hle : j ≤ r - i + s
  · have hterm : ∀ m ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((i - m + j).choose (i - m) : ℤ) *
          ((r + s - m).choose (i - m + j) : ℤ) =
        ((r - i + s).choose j : ℤ) *
          ((-1 : ℤ) ^ m * (s.choose m : ℤ) * ((r + s - m).choose (i - m) : ℤ)) := by
      intro m hm
      have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hms : m ≤ s
      · have h1 : (r + s - m).choose (i - m + j) * (i - m + j).choose (i - m) =
            (r + s - m).choose (i - m) * (r + s - m - (i - m)).choose (i - m + j - (i - m)) :=
          Nat.choose_mul (by omega)
        rw [show r + s - m - (i - m) = r - i + s by omega,
          show i - m + j - (i - m) = j by omega] at h1
        have h1z : ((r + s - m).choose (i - m + j) : ℤ) * ((i - m + j).choose (i - m) : ℤ) =
            ((r + s - m).choose (i - m) : ℤ) * ((r - i + s).choose j : ℤ) := by
          exact_mod_cast h1
        calc (-1 : ℤ) ^ m * s.choose m * (i - m + j).choose (i - m) *
              (r + s - m).choose (i - m + j)
            = (-1 : ℤ) ^ m * s.choose m *
              ((r + s - m).choose (i - m + j) * (i - m + j).choose (i - m)) := by ring
          _ = _ := by rw [h1z]; ring
      · simp [Nat.choose_eq_zero_of_lt (show s < m by omega)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, choose_alt_sum, mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (show r - i + s < j by omega), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := Finset.mem_range.mp hm
    by_cases hms : m ≤ s
    · rw [Nat.choose_eq_zero_of_lt (show r + s - m < i - m + j by omega), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show s < m by omega)]; simp

def JacAt (u v w : JA) : Prop :=
  ∀ i j : ℕ,
    (lbracket0 u ((lbracket0 v w).coeff j)).coeff i -
      (lbracket0 v ((lbracket0 u w).coeff i)).coeff j =
    ∑ m ∈ Finset.range (i + 1),
      ((i - m + j).choose (i - m) : ℂ) •
        (lbracket0 ((lbracket0 u v).coeff m) w).coeff (i - m + j)

lemma lbracket0_iter_right (v u : JA) (k j : ℕ) :
    (lbracket0 v (T0^[k] u)).coeff j =
      ∑ s ∈ Finset.range ((lbracket0 u v).natDegree + 1),
        (-1 : ℂ) ^ (s + 1) • (((k + s).choose j : ℂ) •
          (T0^[k + s - j] ((lbracket0 u v).coeff s))) := by
  have hpow : ∀ (t : ℕ) (x : JA),
      lbracket0 v (T0^[t] x) =
        ∑ s ∈ Finset.range ((lbracket0 x v).natDegree + 1),
          (-1 : Polynomial JA) ^ (s + 1) * lamPlusTPow T0 (t + s) ((lbracket0 x v).coeff s) := by
    intro t x; induction t with
    | zero =>
      rw [Function.iterate_zero_apply, lbracket0_skew, pvaSkew,
        Polynomial.sum_over_range' _ (fun _ => by simp [lamPlusTPow_zero])
          ((lbracket0 x v).natDegree + 1) (Nat.lt_succ_self _)]
      simp only [zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [pow_succ']; ring
    | succ t ih =>
      rw [Function.iterate_succ_apply', lbracket0_sesqui_right, ih, Finset.mul_sum]
      have hpd : ∀ (n : ℕ) (φ : ℕ → Polynomial JA),
          polyDeriv T0 (∑ s ∈ Finset.range n, φ s) =
            ∑ s ∈ Finset.range n, polyDeriv T0 (φ s) := by
        intro n φ; induction n with
        | zero => simp [polyDeriv_zero]
        | succ n ihn => simp [Finset.sum_range_succ, polyDeriv_add, ihn]
      rw [hpd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [polyDeriv_neg_one_pow_mul, show t + 1 + s = (t + s) + 1 by omega, lamPlusTPow]; ring
  rw [hpow k u, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hneg : ∀ (m : ℕ) (q : Polynomial JA),
      ((-1 : Polynomial JA) ^ m * q).coeff j = (-1 : ℂ) ^ m • q.coeff j := by
    intro m q; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, neg_one_mul, Polynomial.coeff_neg, ih,
        pow_succ', neg_one_mul, neg_smul]
  rw [hneg, lamPlusTPow_coeff]

lemma lbracket0_iter_left (k : ℕ) (u w : JA) :
    lbracket0 (T0^[k] u) w = (-Polynomial.X) ^ k * lbracket0 u w := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', lbracket0_sesqui_left, ih, pow_succ']; ring

lemma jacAt_mul_left {u₁ u₂ v w : JA} (h₁ : JacAt u₁ v w) (h₂ : JacAt u₂ v w) :
    JacAt (u₁ * u₂) v w := by
  intro i j
  have hra : ∀ (p : Polynomial JA) (b : JA) (M : ℕ), p.natDegree < M → ∀ k : ℕ,
      (pvaRightApply T0 p b).coeff k =
        ∑ r ∈ Finset.range M, ((r.choose k : ℂ) • (T0^[r - k] b)) * p.coeff r := by
    intro p b M hM k
    rw [pvaRightApply, Polynomial.sum_over_range' _ (fun _ => by simp) M hM,
      Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun r _ => by
      rw [Polynomial.coeff_C_mul, lamPlusTPow_coeff, mul_comm]
  have hA : ∀ (a b : JA), JacAt a v w →
      (pvaRightApply T0 (lbracket0 a ((lbracket0 v w).coeff j)) b).coeff i -
        (∑ r ∈ Finset.range ((lbracket0 a w).natDegree + 1),
          ((r.choose i : ℂ) • (T0^[r - i] b)) * (lbracket0 v ((lbracket0 a w).coeff r)).coeff j) =
      ∑ m ∈ Finset.range (i + 1),
        ((i - m + j).choose (i - m) : ℂ) •
          (∑ s ∈ Finset.range ((lbracket0 a v).natDegree + 1),
            (pvaRightApply T0 (lbracket0 ((lbracket0 a v).coeff s) w)
              ((s.choose m : ℂ) • (T0^[s - m] b))).coeff (i - m + j)) := by
    intro a b haw
    let S := (lbracket0 a v).natDegree + 1
    let Q := Finset.sup (Finset.range S)
      (fun s => (lbracket0 ((lbracket0 a v).coeff s) w).natDegree) + 1
    let M := max (lbracket0 a ((lbracket0 v w).coeff j)).natDegree
      (max (lbracket0 a w).natDegree (S + Q + i + j)) + 1
    have hsub1 :
        ∑ r ∈ Finset.range ((lbracket0 a w).natDegree + 1),
          ((r.choose i : ℂ) • (T0^[r - i] b)) * (lbracket0 v ((lbracket0 a w).coeff r)).coeff j =
        ∑ r ∈ Finset.range M,
          ((r.choose i : ℂ) • (T0^[r - i] b)) * (lbracket0 v ((lbracket0 a w).coeff r)).coeff j :=
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_trans (le_max_left _ _) (le_max_right _ _)))) fun r _ hr => by
        have hlt : (lbracket0 a w).natDegree < r := by rw [Finset.mem_range] at hr; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, Polynomial.coeff_zero, mul_zero]
    rw [hra _ b M (Nat.lt_succ_of_le (le_max_left _ _)) i, hsub1, ← Finset.sum_sub_distrib]
    have hstep1 : ∀ r ∈ Finset.range M,
        ((r.choose i : ℂ) • (T0^[r - i] b)) * (lbracket0 a ((lbracket0 v w).coeff j)).coeff r -
        ((r.choose i : ℂ) • (T0^[r - i] b)) * (lbracket0 v ((lbracket0 a w).coeff r)).coeff j =
        ∑ s ∈ Finset.range S,
          if s ≤ r ∧ i ≤ r then
            ((r.choose i * (r - s + j).choose (r - s) : ℕ) : ℂ) •
              ((T0^[r - i] b) * (lbracket0 ((lbracket0 a v).coeff s) w).coeff (r - s + j))
          else 0 := by
      intro r _
      rw [← mul_sub, haw r j, Finset.mul_sum]
      by_cases hir : i ≤ r
      · trans ∑ s ∈ Finset.range (r + 1),
            if s ≤ r ∧ i ≤ r then
              ((r.choose i * (r - s + j).choose (r - s) : ℕ) : ℂ) •
                ((T0^[r - i] b) * (lbracket0 ((lbracket0 a v).coeff s) w).coeff (r - s + j))
            else 0
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [if_pos ⟨hsr, hir⟩, smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul]
        · trans ∑ s ∈ Finset.range (max (r + 1) S),
              if s ≤ r ∧ i ≤ r then
                ((r.choose i * (r - s + j).choose (r - s) : ℕ) : ℂ) •
                  ((T0^[r - i] b) * (lbracket0 ((lbracket0 a v).coeff s) w).coeff (r - s + j))
              else 0
          · refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun s _ hs => ?_
            have : ¬ s ≤ r := by simp at hs; omega
            simp [this]
          · refine (Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _))
              fun s _ hs => ?_).symm
            have hgt : (lbracket0 a v).natDegree < s := by
              rw [Finset.mem_range] at hs; dsimp only [S] at hs; omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      · simp [Nat.choose_eq_zero_of_lt (show r < i by omega), hir]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_congr rfl fun m _ => Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    let ps := lbracket0 ((lbracket0 a v).coeff s) w
    have hps : ps.natDegree < Q :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun t => (lbracket0 ((lbracket0 a v).coeff t) w).natDegree) hs)
    have hsm : s < S := Finset.mem_range.mp hs
    -- Rewrite both sides as a sum over `q ∈ Finset.range Q` with `j ≤ q ∧ i ≤ q - j + s`.
    trans ∑ q ∈ Finset.range Q,
        if j ≤ q ∧ i ≤ q - j + s then
          ((q.choose j * (q - j + s).choose i : ℕ) : ℂ) • ((T0^[q - j + s - i] b) * ps.coeff q)
        else 0
    · trans ∑ r ∈ Finset.range M,
          if s ≤ r ∧ i ≤ r ∧ r - s + j < Q then
            ((r.choose i * (r - s + j).choose (r - s) : ℕ) : ℂ) •
              ((T0^[r - i] b) * ps.coeff (r - s + j))
          else 0
      · refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hsr : s ≤ r ∧ i ≤ r
        · by_cases hlt : r - s + j < Q
          · rw [if_pos hsr, if_pos ⟨hsr.1, hsr.2, hlt⟩]
          · have h0 : ps.coeff (r - s + j) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hps (Nat.not_lt.mp hlt))
            rw [if_pos hsr, if_neg (fun h => hlt h.2.2)]
            change ((r.choose i * (r - s + j).choose (r - s) : ℕ) : ℂ) •
              ((T0^[r - i] b) * ps.coeff (r - s + j)) = 0
            rw [h0, mul_zero, smul_zero]
        · rw [if_neg hsr, if_neg (fun h => hsr ⟨h.1, h.2.1⟩)]
      · rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij' (fun r _ => r - s + j) (fun q _ => q - j + s)
          (fun r hr => by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
          (fun q hq => by simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; have : S + Q + i + j < M := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _)); omega)
          (fun r hr => by simp only [Finset.mem_filter] at hr; omega)
          (fun q hq => by simp only [Finset.mem_filter] at hq; omega) ?_
        intro r hr
        simp only [Finset.mem_filter] at hr
        rw [Nat.choose_symm_add (a := r - s) (b := j), show r - s + j - j + s = r by omega,
          mul_comm (r.choose i)]
    · -- Wait: above `r - s + j < Q` only holds after trimming `range M`. Handled below:
      have hrhs_m : ∀ m ∈ Finset.range (i + 1),
          ((i - m + j).choose (i - m) : ℂ) •
            (pvaRightApply T0 ps ((s.choose m : ℂ) • (T0^[s - m] b))).coeff (i - m + j) =
          ∑ q ∈ Finset.range Q,
            (((i - m + j).choose (i - m) * q.choose (i - m + j) * s.choose m : ℕ) : ℂ) •
              ((T0^[q - j + s - i] b) * ps.coeff q) := by
        intro m hm
        have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [pvaRightApply_smul_right, Polynomial.coeff_smul, hra ps _ Q hps (i - m + j),
          Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hms : m ≤ s
        · by_cases hq : i - m + j ≤ q
          · rw [← Function.iterate_add_apply,
              show q - (i - m + j) + (s - m) = q - j + s - i by omega,
              smul_mul_assoc, smul_smul, smul_smul, Nat.cast_mul, Nat.cast_mul]
            congr 1; ring
          · simp [Nat.choose_eq_zero_of_lt (show q < i - m + j by omega)]
        · simp [Nat.choose_eq_zero_of_lt (show s < m by omega)]
      rw [Finset.sum_congr rfl hrhs_m, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      by_cases hqj : j ≤ q
      · have hcid : (∑ m ∈ Finset.range (i + 1),
            (((i - m + j).choose (i - m) * q.choose (i - m + j) * s.choose m : ℕ) : ℂ)) =
            ((q.choose j * (q - j + s).choose i : ℕ) : ℂ) := by
          exact_mod_cast choose_identity_A i j s q hqj
        rw [hcid]
        by_cases hi : i ≤ q - j + s
        · simp [hqj, hi]
        · simp [hqj, hi, Nat.choose_eq_zero_of_lt (show q - j + s < i by omega)]
      · simp only [hqj, false_and, ↓reduceIte]
        suffices ∀ m ∈ Finset.range (i + 1), q.choose (i - m + j) = 0 by
          simp (config := { contextual := true }) [this]
        intro m _; exact Nat.choose_eq_zero_of_lt (by omega)
  have hB : ∀ (a b : JA),
      -(∑ r ∈ Finset.range ((lbracket0 b w).natDegree + 1),
          (lbracket0 v (((r.choose i : ℂ) • (T0^[r - i] a)))).coeff j *
            (lbracket0 b w).coeff r) =
      ∑ m ∈ Finset.range (i + 1),
        ((i - m + j).choose (i - m) : ℂ) •
          (∑ s ∈ Finset.range ((lbracket0 a v).natDegree + 1),
            (pvaRightApply T0 (lbracket0 ((s.choose m : ℂ) • (T0^[s - m] b)) w)
              ((lbracket0 a v).coeff s)).coeff (i - m + j)) := by
    intro a b
    let R := (lbracket0 b w).natDegree + 1
    let S := (lbracket0 a v).natDegree + 1
    have hlhs :
        -(∑ r ∈ Finset.range R,
            (lbracket0 v (((r.choose i : ℂ) • (T0^[r - i] a)))).coeff j *
              (lbracket0 b w).coeff r) =
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
          ((-1 : ℤ) ^ s * (r.choose i : ℤ) * ((r - i + s).choose j : ℤ) : ℂ) •
            ((T0^[r - i + s - j] ((lbracket0 a v).coeff s)) * (lbracket0 b w).coeff r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, Polynomial.coeff_smul, lbracket0_iter_right v a (r - i) j,
        Finset.smul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_succ', neg_one_mul, neg_smul, smul_neg, neg_mul_eq_neg_mul, neg_neg,
        smul_mul_assoc, smul_smul, smul_mul_assoc, smul_smul]
      congr 1; push_cast; ring
    have hrhs : ∀ m ∈ Finset.range (i + 1), ∀ s ∈ Finset.range S,
        ((i - m + j).choose (i - m) : ℂ) •
          (pvaRightApply T0 (lbracket0 ((s.choose m : ℂ) • (T0^[s - m] b)) w)
            ((lbracket0 a v).coeff s)).coeff (i - m + j) =
        ∑ r ∈ Finset.range R,
          ((-1 : ℤ) ^ s * ((-1 : ℤ) ^ m * (s.choose m : ℤ) *
            ((i - m + j).choose (i - m) : ℤ) * ((r + s - m).choose (i - m + j) : ℤ)) : ℂ) •
            ((T0^[r + s - (i + j)] ((lbracket0 a v).coeff s)) * (lbracket0 b w).coeff r) := by
      intro m hm s _
      have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hms : m ≤ s
      · rw [map_smul, LinearMap.smul_apply, pvaRightApply_smul_left, Polynomial.coeff_smul,
          lbracket0_iter_left (s - m) b w]
        -- Expand `(-X)^(s - m) * lbracket0 b w = (-1)^(s - m) * ∑_{r < R} monomial (r + s - m) q_r`.
        have hexp : (-Polynomial.X : Polynomial JA) ^ (s - m) * lbracket0 b w =
            (-1 : ℂ) ^ (s - m) • ∑ r ∈ Finset.range R,
              Polynomial.monomial (r + (s - m)) ((lbracket0 b w).coeff r) := by
          ext k
          have h1 : ((-Polynomial.X : Polynomial JA) ^ (s - m) * lbracket0 b w).coeff k =
              (-1 : ℂ) ^ (s - m) •
                (if s - m ≤ k then (lbracket0 b w).coeff (k - (s - m)) else 0) := by
            have : (-Polynomial.X : Polynomial JA) ^ (s - m) * lbracket0 b w =
                (-1 : ℂ) ^ (s - m) • (Polynomial.X ^ (s - m) * lbracket0 b w) := by
              induction (s - m) with
              | zero => simp
              | succ t iht =>
                rw [pow_succ', mul_assoc, iht, pow_succ', neg_one_mul, neg_mul,
                  Algebra.mul_smul_comm, neg_smul, pow_succ', mul_assoc]
            rw [this, Polynomial.coeff_smul, Polynomial.coeff_X_pow_mul']
          rw [h1, Polynomial.coeff_smul, Polynomial.finsetSum_coeff]
          congr 1
          by_cases hle : s - m ≤ k
          · rw [if_pos hle]
            by_cases hlt : k - (s - m) < R
            · rw [Finset.sum_eq_single (k - (s - m))]
              · simp [show k - (s - m) + (s - m) = k by omega]
              · intro r _ hr
                rw [Polynomial.coeff_monomial, if_neg (by omega)]
              · intro h; exact absurd (Finset.mem_range.mpr hlt) h
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [R] at hlt; omega)]
              refine (Finset.sum_eq_zero fun r hr => ?_).symm
              have := Finset.mem_range.mp hr
              rw [Polynomial.coeff_monomial, if_neg (by omega)]
          · rw [if_neg hle]
            refine (Finset.sum_eq_zero fun r _ => ?_).symm
            rw [Polynomial.coeff_monomial, if_neg (by omega)]
        have hra_sum : ∀ (n : ℕ) (φ : ℕ → Polynomial JA) (x : JA),
            pvaRightApply T0 (∑ r ∈ Finset.range n, φ r) x =
              ∑ r ∈ Finset.range n, pvaRightApply T0 (φ r) x := by
          intro n φ x; induction n with
          | zero => simp [pvaRightApply_zero_left]
          | succ n ihn => simp [Finset.sum_range_succ, pvaRightApply_add_left, ihn]
        rw [hexp, pvaRightApply_smul_left, hra_sum, Polynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pvaRightApply_monomial,
          Polynomial.coeff_C_mul, lamPlusTPow_coeff, mul_comm ((lbracket0 b w).coeff r),
          smul_mul_assoc, smul_smul, smul_smul, smul_smul, show r + (s - m) = r + s - m by omega]
        by_cases hge : i - m + j ≤ r + s - m
        · rw [show r + s - m - (i - m + j) = r + s - (i + j) by omega]
          congr 1
          have hsign : (-1 : ℂ) ^ (s - m) = (-1 : ℂ) ^ s * (-1 : ℂ) ^ m := by
            have : (-1 : ℂ) ^ s = (-1 : ℂ) ^ (s - m) * (-1 : ℂ) ^ m := by
              rw [← pow_add, show s - m + m = s by omega]
            rw [this, mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, mul_one]
          rw [hsign]; push_cast; ring
        · have hlt' : r + s - m < i - m + j := by omega
          simp [Nat.choose_eq_zero_of_lt hlt']
      · have hlt' : s < m := by omega
        simp [Nat.choose_eq_zero_of_lt hlt', pvaRightApply_zero_left]
    rw [hlhs]
    conv_rhs =>
      rw [Finset.sum_congr rfl fun m _ => Finset.smul_sum]
      rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s hs => hrhs m hm s hs]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul]
    by_cases hri : i ≤ r
    · rw [show r + s - (i + j) = r - i + s - j by omega]
      congr 1
      have hcid : (∑ m ∈ Finset.range (i + 1),
          ((-1 : ℂ) ^ s * ((-1 : ℂ) ^ m * (s.choose m : ℂ) *
            ((i - m + j).choose (i - m) : ℂ) * ((r + s - m).choose (i - m + j) : ℂ)))) =
          (-1 : ℂ) ^ s * ((r.choose i : ℂ) * ((r - i + s).choose j : ℂ)) := by
        rw [← Finset.mul_sum]; congr 1
        exact_mod_cast choose_identity_B r s i j hri
      have hcid' : (∑ m ∈ Finset.range (i + 1),
          ((-1 : ℤ) ^ s * ((-1 : ℤ) ^ m * (s.choose m : ℤ) *
            ((i - m + j).choose (i - m) : ℤ) * ((r + s - m).choose (i - m + j) : ℤ)) : ℂ)) =
          (-1 : ℂ) ^ s * ((r.choose i : ℂ) * ((r - i + s).choose j : ℂ)) := by
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
          using hcid
      rw [hcid']; push_cast; ring
    · simp only [Nat.choose_eq_zero_of_lt (show r < i by omega), Int.ofNat_zero, mul_zero,
        zero_mul, Int.cast_zero, zero_smul]
      symm
      suffices (∑ m ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((i - m + j).choose (i - m) : ℤ) *
            ((r + s - m).choose (i - m + j) : ℤ)) = 0 by
        have h0 : (∑ m ∈ Finset.range (i + 1),
            ((-1 : ℤ) ^ s * ((-1 : ℤ) ^ m * (s.choose m : ℤ) *
              ((i - m + j).choose (i - m) : ℤ) * ((r + s - m).choose (i - m + j) : ℤ)) : ℂ)) =
            (-1 : ℂ) ^ s * ((∑ m ∈ Finset.range (i + 1),
              (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((i - m + j).choose (i - m) : ℤ) *
                ((r + s - m).choose (i - m + j) : ℤ) : ℤ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
        rw [h0, this]; simp
      by_cases hge : i + j ≤ r + s
      · have hterm : ∀ m ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ m * (s.choose m : ℤ) * ((i - m + j).choose (i - m) : ℤ) *
              ((r + s - m).choose (i - m + j) : ℤ) =
            ((r + s - i).choose j : ℤ) *
              ((-1 : ℤ) ^ m * (s.choose m : ℤ) * ((r + s - m).choose (i - m) : ℤ)) := by
          intro m hm
          have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          by_cases hms : m ≤ s
          · have h1 := Nat.choose_mul (n := r + s - m) (k := i - m + j) (s := i - m) (by omega)
            rw [show r + s - m - (i - m) = r + s - i by omega,
              show i - m + j - (i - m) = j by omega] at h1
            have h1z : ((r + s - m).choose (i - m + j) : ℤ) * ((i - m + j).choose (i - m) : ℤ) =
                ((r + s - m).choose (i - m) : ℤ) * ((r + s - i).choose j : ℤ) := by
              exact_mod_cast h1
            calc (-1 : ℤ) ^ m * s.choose m * (i - m + j).choose (i - m) *
                  (r + s - m).choose (i - m + j)
                = (-1 : ℤ) ^ m * s.choose m *
                  ((r + s - m).choose (i - m + j) * (i - m + j).choose (i - m)) := by ring
              _ = _ := by rw [h1z]; ring
          · simp [Nat.choose_eq_zero_of_lt (show s < m by omega)]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, choose_alt_sum,
          Nat.choose_eq_zero_of_lt (show r < i by omega), Nat.cast_zero, mul_zero]
      · refine Finset.sum_eq_zero fun m hm => ?_
        have := Finset.mem_range.mp hm
        by_cases hms : m ≤ s
        · rw [Nat.choose_eq_zero_of_lt (show r + s - m < i - m + j by omega), Nat.cast_zero,
            mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (show s < m by omega)]; simp
  -- Combine `hA u₁ u₂`, `hA u₂ u₁`, `hB u₁ u₂`, `hB u₂ u₁`.
  have hexpL : ∀ a b : JA,
      (lbracket0 v ((pvaRightApply T0 (lbracket0 a w) b).coeff i)).coeff j =
        (∑ r ∈ Finset.range ((lbracket0 a w).natDegree + 1),
          ((r.choose i : ℂ) • (T0^[r - i] b)) * (lbracket0 v ((lbracket0 a w).coeff r)).coeff j) +
        (∑ r ∈ Finset.range ((lbracket0 a w).natDegree + 1),
          (lbracket0 v ((r.choose i : ℂ) • (T0^[r - i] b))).coeff j * (lbracket0 a w).coeff r) := by
    intro a b
    rw [hra (lbracket0 a w) b _ (Nat.lt_succ_self _) i, map_sum, Polynomial.finsetSum_coeff,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [lbracket0_leibniz_right, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_mul, add_comm]
  have hexpR : ∀ (a b : JA) (m : ℕ),
      (lbracket0 ((pvaRightApply T0 (lbracket0 a v) b).coeff m) w).coeff (i - m + j) =
        (∑ s ∈ Finset.range ((lbracket0 a v).natDegree + 1),
          (pvaRightApply T0 (lbracket0 ((lbracket0 a v).coeff s) w)
            ((s.choose m : ℂ) • (T0^[s - m] b))).coeff (i - m + j)) +
        (∑ s ∈ Finset.range ((lbracket0 a v).natDegree + 1),
          (pvaRightApply T0 (lbracket0 ((s.choose m : ℂ) • (T0^[s - m] b)) w)
            ((lbracket0 a v).coeff s)).coeff (i - m + j)) := by
    intro a b m
    rw [hra (lbracket0 a v) b _ (Nat.lt_succ_self _) m, map_sum, LinearMap.sum_apply,
      Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lbracket0_leibniz_left, Polynomial.coeff_add, add_comm]
  simp only [lbracket0_leibniz_left, Polynomial.coeff_add, map_add, LinearMap.add_apply,
    hexpL, hexpR, smul_add, Finset.sum_add_distrib]
  have eA1 := hA u₁ u₂ h₁
  have eA2 := hA u₂ u₁ h₂
  have eB1 := hB u₁ u₂
  have eB2 := hB u₂ u₁
  rw [← eA1, ← eA2, ← eB1, ← eB2]; abel

lemma lbracket0_isJetPVA : IsJetPVABracket ℂ A0 pi0 T0 lbracket0 where
  sesqui_left := lbracket0_sesqui_left
  sesqui_right := lbracket0_sesqui_right
  skew := lbracket0_skew
  leibniz_right := lbracket0_leibniz_right
  leibniz_left := lbracket0_leibniz_left
  on_incl := lbracket0_on_incl
  jacobi := by
    have hadd_l : ∀ {u₁ u₂ v w}, JacAt u₁ v w → JacAt u₂ v w → JacAt (u₁ + u₂) v w :=
      fun h₁ h₂ i j => by
        simp only [map_add, LinearMap.add_apply, Polynomial.coeff_add, smul_add,
          Finset.sum_add_distrib, ← h₁ i j, ← h₂ i j]; abel
    have hadd_m : ∀ {u v₁ v₂ w}, JacAt u v₁ w → JacAt u v₂ w → JacAt u (v₁ + v₂) w :=
      fun h₁ h₂ i j => by
        simp only [map_add, LinearMap.add_apply, Polynomial.coeff_add, smul_add,
          Finset.sum_add_distrib, ← h₁ i j, ← h₂ i j]; abel
    have hadd_r : ∀ {u v w₁ w₂}, JacAt u v w₁ → JacAt u v w₂ → JacAt u v (w₁ + w₂) :=
      fun h₁ h₂ i j => by
        simp only [map_add, Polynomial.coeff_add, smul_add, Finset.sum_add_distrib,
          ← h₁ i j, ← h₂ i j]; abel
    have hmul_r : ∀ {u v w₁ w₂}, JacAt u v w₁ → JacAt u v w₂ → JacAt u v (w₁ * w₂) := by
      intro u v w₁ w₂ h₁ h₂ i j
      simp only [lbracket0_leibniz_right, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        Polynomial.coeff_C_mul, map_add, smul_add, Finset.sum_add_distrib]
      have e1 := congrArg (· * w₂) (h₁ i j)
      have e2 := congrArg (w₁ * ·) (h₂ i j)
      simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm] at e1 e2
      rw [← e1, ← e2]; ring
    have hswap : ∀ {u v w}, JacAt v u w → JacAt u v w := by
      -- Swap `u ↔ v` via `lbracket0_skew u v`.
      intro u v w hvu i j
      have lhs_eq :
          (lbracket0 u ((lbracket0 v w).coeff j)).coeff i -
            (lbracket0 v ((lbracket0 u w).coeff i)).coeff j =
          -∑ k ∈ Finset.range (j + 1),
            ((j - k + i).choose (j - k) : ℂ) •
              (lbracket0 ((lbracket0 v u).coeff k) w).coeff (j - k + i) := by
        rw [← neg_sub, hvu j i]
      rw [lhs_eq, lbracket0_skew u v]
      let S := (lbracket0 u v).natDegree + 1
      have hsk : ∀ k : ℕ, (-pvaSkew T0 (lbracket0 u v)).coeff k =
          -∑ s ∈ Finset.range S,
            (-1 : ℂ) ^ s • ((s.choose k : ℂ) • (T0^[s - k] ((lbracket0 u v).coeff s))) := by
        intro k
        rw [Polynomial.coeff_neg, pvaSkew, Polynomial.sum_over_range' _
          (fun _ => by simp [lamPlusTPow_zero]) S (Nat.lt_succ_self _),
          Polynomial.finsetSum_coeff]
        congr 1; refine Finset.sum_congr rfl fun s _ => ?_
        have hneg : ∀ (n : ℕ) (q : Polynomial JA),
            ((-1 : Polynomial JA) ^ n * q).coeff k = (-1 : ℂ) ^ n • q.coeff k := by
          intro n q; induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ', mul_assoc, neg_one_mul, Polynomial.coeff_neg,
              ihn, pow_succ', neg_one_mul, neg_smul]
        rw [hneg, lamPlusTPow_coeff]
      simp_rw [hsk]
      have hterm : ∀ k ∈ Finset.range (j + 1),
          ((j - k + i).choose (j - k) : ℂ) •
            (lbracket0 (-∑ s ∈ Finset.range S,
              (-1 : ℂ) ^ s • ((s.choose k : ℂ) •
                (T0^[s - k] ((lbracket0 u v).coeff s)))) w).coeff (j - k + i) =
          -∑ s ∈ Finset.range S,
            ((-1 : ℤ) ^ k * (s.choose k : ℤ) * ((j - k + i).choose (j - k) : ℤ) : ℂ) •
              (if s ≤ i + j then (lbracket0 ((lbracket0 u v).coeff s) w).coeff (i + j - s)
               else 0) := by
        intro k hk
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [map_neg, LinearMap.neg_apply, Polynomial.coeff_neg, smul_neg, neg_inj,
          map_sum, LinearMap.sum_apply, Polynomial.finsetSum_coeff,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hks : k ≤ s
        · rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
            Polynomial.coeff_smul, Polynomial.coeff_smul, lbracket0_iter_left (s - k)]
          have hpow : ∀ (t : ℕ) (q : Polynomial JA) (d : ℕ),
              ((-Polynomial.X) ^ t * q).coeff d =
                (-1 : ℂ) ^ t • (if t ≤ d then q.coeff (d - t) else 0) := by
            intro t q d
            have : (-Polynomial.X : Polynomial JA) ^ t * q =
                (-1 : ℂ) ^ t • (Polynomial.X ^ t * q) := by
              induction t with
              | zero => simp
              | succ t iht =>
                rw [pow_succ', mul_assoc, iht, pow_succ', neg_one_mul, neg_mul,
                  Algebra.mul_smul_comm, neg_smul, pow_succ', mul_assoc]
            rw [this, Polynomial.coeff_smul, Polynomial.coeff_X_pow_mul']
          rw [hpow, smul_smul, smul_smul, smul_smul]
          have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ (s - k) = (-1 : ℂ) ^ k := by
            have : (-1 : ℂ) ^ s = (-1 : ℂ) ^ (s - k) * (-1 : ℂ) ^ k := by
              rw [← pow_add, show s - k + k = s by omega]
            rw [this, mul_comm ((-1 : ℂ) ^ (s - k)), mul_assoc, ← mul_pow,
              show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, mul_one]
          by_cases hsij : s ≤ i + j
          · rw [if_pos (by omega), if_pos hsij, show j - k + i - (s - k) = i + j - s by omega]
            congr 1; push_cast
            calc ((j - k + i).choose (j - k) : ℂ) * (-1 : ℂ) ^ s *
                    (s.choose k : ℂ) * (-1 : ℂ) ^ (s - k)
                = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ (s - k)) * (s.choose k : ℂ) *
                    ((j - k + i).choose (j - k) : ℂ) := by ring
              _ = _ := by rw [hsign]
          · rw [if_neg (by omega), if_neg hsij, smul_zero, smul_zero]
        · simp [Nat.choose_eq_zero_of_lt (show s < k by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
      trans ∑ s ∈ Finset.range S,
          if s ≤ i then
            ((i - s + j).choose (i - s) : ℂ) •
              (lbracket0 ((lbracket0 u v).coeff s) w).coeff (i - s + j)
          else 0
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_smul]
        by_cases hsij : s ≤ i + j
        · rw [if_pos hsij]
          have hcid : (∑ k ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ k * (s.choose k : ℤ) * ((j - k + i).choose (j - k) : ℤ)) =
              ((i + j - s).choose j : ℤ) := by
            have := choose_alt_sum (i + j - s) s j
            rw [← this]; refine Finset.sum_congr rfl fun k hk => ?_
            have := Finset.mem_range.mp hk
            by_cases hks : k ≤ s
            · rw [show i + j - s + s - k = j - k + i by omega]
            · simp [Nat.choose_eq_zero_of_lt (show s < k by omega)]
          have hcidC : (∑ k ∈ Finset.range (j + 1),
              ((-1 : ℤ) ^ k * (s.choose k : ℤ) * ((j - k + i).choose (j - k) : ℤ) : ℂ)) =
              (((i + j - s).choose j : ℕ) : ℂ) := by exact_mod_cast hcid
          rw [hcidC]
          by_cases hsi : s ≤ i
          · rw [if_pos hsi, show i + j - s = i - s + j by omega,
              (Nat.choose_symm_add (a := i - s) (b := j)).symm]
          · rw [if_neg hsi, Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [if_neg hsij, if_neg (by omega), smul_zero]
      · trans ∑ s ∈ Finset.range (max S (i + 1)),
            if s ≤ i then
              ((i - s + j).choose (i - s) : ℂ) •
                (lbracket0 ((lbracket0 u v).coeff s) w).coeff (i - s + j)
            else 0
        · refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun s _ hs => ?_
          have hgt : (lbracket0 u v).natDegree < s := by rw [Finset.mem_range] at hs; dsimp only [S] at hs; omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        · rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_right S (i + 1)))
            fun s _ hs => by simp [show ¬ s ≤ i by simp at hs; omega]]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
    have hT_l : ∀ {u v w}, JacAt u v w → JacAt (T0 u) v w := by
      intro u v w h i j
      simp only [lbracket0_sesqui_left, neg_mul, Polynomial.coeff_neg]
      cases i with
      | zero => simp
      | succ i =>
        simp only [Polynomial.coeff_X_mul, map_neg, Polynomial.coeff_neg]
        rw [show -((lbracket0 u ((lbracket0 v w).coeff j)).coeff i) -
              -((lbracket0 v ((lbracket0 u w).coeff i)).coeff j) =
            -((lbracket0 u ((lbracket0 v w).coeff j)).coeff i -
              (lbracket0 v ((lbracket0 u w).coeff i)).coeff j) by abel,
          h i j, Finset.sum_range_succ' _ (i + 1)]
        simp [Finset.sum_neg_distrib]
    have hT_r : ∀ {u v w}, JacAt u v w → JacAt u v (T0 w) := by
      intro u v w h i j
      have hc : ∀ (x y : JA) (k : ℕ), (lbracket0 x (T0 y)).coeff k =
          (if k = 0 then 0 else (lbracket0 x y).coeff (k - 1)) + T0 ((lbracket0 x y).coeff k) :=
        fun x y k => by
          rw [lbracket0_sesqui_right, Polynomial.coeff_add, polyDeriv_coeff]; cases k <;> simp
      rw [hc v w j, hc u w i]
      simp only [map_add, Polynomial.coeff_add, hc]
      have h0 := congrArg T0 (h i j)
      simp only [map_sub, map_sum, Derivation.map_smul] at h0
      cases i with
      | zero =>
        cases j with
        | zero => simpa using h0
        | succ j =>
          simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, map_zero,
            Polynomial.coeff_zero, zero_add] at h0 ⊢
          have h1 := h 0 j
          rw [Finset.sum_range_one] at h0 h1 ⊢
          simp only [Nat.sub_self, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
            one_smul, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h0 h1 ⊢
          rw [← h1, ← h0]; abel
      | succ i =>
        cases j with
        | zero =>
          simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, map_zero,
            Polynomial.coeff_zero, zero_add, Nat.add_zero, Nat.choose_self, Nat.cast_one,
            one_smul] at h0 ⊢
          have h1 := h i 0
          simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_smul] at h1
          rw [Finset.sum_add_distrib, Finset.sum_range_succ _ (i + 1)]
          simp only [Nat.sub_self, ↓reduceIte, add_zero]
          have hr : ∑ m ∈ Finset.range (i + 1),
              (if i + 1 - m = 0 then 0
               else (lbracket0 ((lbracket0 u v).coeff m) w).coeff (i + 1 - m - 1)) =
              ∑ m ∈ Finset.range (i + 1),
                (lbracket0 ((lbracket0 u v).coeff m) w).coeff (i - m) :=
            Finset.sum_congr rfl fun m hm => by
              have := Finset.mem_range.mp hm
              rw [if_neg (by omega), show i + 1 - m - 1 = i - m by omega]
          rw [hr, ← h1, ← h0]; abel
        | succ j =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          convert congrArg₂ (· + ·) (congrArg₂ (· + ·) (h (i + 1) j) (h i (j + 1))) h0 using 1
          · abel
          · simp only [smul_add, Finset.sum_add_distrib]; congr 1
            have h1 : ∑ m ∈ Finset.range (i + 1 + 1),
                ((i + 1 - m + (j + 1)).choose (i + 1 - m) : ℂ) •
                  (if i + 1 - m + (j + 1) = 0 then 0
                   else (lbracket0 ((lbracket0 u v).coeff m) w).coeff
                     (i + 1 - m + (j + 1) - 1)) =
                (∑ m ∈ Finset.range (i + 1),
                  ((i + 1 - m + (j + 1)).choose (i + 1 - m) : ℂ) •
                    (lbracket0 ((lbracket0 u v).coeff m) w).coeff (i + 1 - m + j)) +
                (lbracket0 ((lbracket0 u v).coeff (i + 1)) w).coeff j := by
              rw [Finset.sum_range_succ _ (i + 1)]
              simp only [Nat.sub_self, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
                one_smul, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact congrArg (· + _)
                (Finset.sum_congr rfl fun m _ => by
                  rw [if_neg (by omega), show i + 1 - m + (j + 1) - 1 = i + 1 - m + j by omega])
            rw [h1, Finset.sum_range_succ _ (i + 1)]
            simp only [Nat.sub_self, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul]
            rw [show ∀ a b c : JA, a + b + c = (a + c) + b from fun _ _ _ => by abel]
            congr 1; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m hm => ?_
            have := Finset.mem_range.mp hm
            rw [show i - m + (j + 1) = i + 1 - m + j by omega, ← add_smul]
            congr 1
            have hch : (i + 1 - m + (j + 1)).choose (i + 1 - m) =
                (i + 1 - m + j).choose (i - m) + (i + 1 - m + j).choose (i + 1 - m) := by
              have h1' : i + 1 - m + (j + 1) = (i + 1 - m + j).succ := by omega
              have h2' : i + 1 - m = (i - m).succ := by omega
              have h3' : i + 1 - m = (i - m) + 1 := by omega
              simpa only [← h1', ← h2', ← h3'] using Nat.choose_succ_succ (i + 1 - m + j) (i - m)
            rw [hch, Nat.cast_add, add_comm]
    have hX : ∀ (g : A0 × ℕ), mkJA (MvPolynomial.X g) = T0^[g.2] (jetIncl ℂ A0 g.1) := by
      rintro ⟨a, m⟩; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← ih]
        change mkJA (MvPolynomial.X (a, m + 1)) = mkJA (jetFreeDeriv ℂ A0 (MvPolynomial.X (a, m)))
        rw [jetFreeDeriv_X]
    have hgen : ∀ a b c : A0, ∀ m n k : ℕ,
        JacAt (T0^[m] (jetIncl ℂ A0 a)) (T0^[n] (jetIncl ℂ A0 b)) (T0^[k] (jetIncl ℂ A0 c)) := by
      intro a b c m n k
      have h0 : JacAt (jetIncl ℂ A0 a) (jetIncl ℂ A0 b) (jetIncl ℂ A0 c) := by
        intro i j
        simp only [lbracket0_on_incl]
        cases i with
        | zero =>
          cases j with
          | zero =>
            rw [Finset.sum_range_one]
            simp only [Nat.sub_self, Nat.add_zero, Nat.choose_self,
              Nat.cast_one, one_smul, Polynomial.coeff_C_zero, lbracket0_on_incl]
            rw [sub_eq_add_neg, ← jetIncl_neg, ← jetIncl_add, ← sub_eq_add_neg, pi0_jacobi]
          | succ j => simp [lbracket0_on_incl]
        | succ i =>
          cases j with
          | zero =>
            simp only [Polynomial.coeff_C_zero, lbracket0_on_incl, Polynomial.coeff_C_succ,
              map_zero, Polynomial.coeff_zero, sub_self]
            symm; refine Finset.sum_eq_zero fun t _ => ?_
            cases t <;> simp [lbracket0_on_incl]
          | succ j =>
            simp only [Polynomial.coeff_C_succ, map_zero, Polynomial.coeff_zero, sub_self]
            symm; refine Finset.sum_eq_zero fun t _ => ?_
            rw [show i + 1 - t + (j + 1) = (i + 1 - t + j) + 1 by omega]
            cases t with
            | zero => simp [lbracket0_on_incl]
            | succ t =>
              rw [Polynomial.coeff_C_succ, map_zero, LinearMap.zero_apply,
                Polynomial.coeff_zero, smul_zero]
      have h1 : JacAt (T0^[m] (jetIncl ℂ A0 a)) (jetIncl ℂ A0 b) (jetIncl ℂ A0 c) := by
        induction m with
        | zero => exact h0
        | succ m ih => rw [Function.iterate_succ_apply']; exact hT_l ih
      have h2 : JacAt (T0^[m] (jetIncl ℂ A0 a)) (T0^[n] (jetIncl ℂ A0 b)) (jetIncl ℂ A0 c) := by
        refine hswap ?_
        induction n with
        | zero => exact hswap h1
        | succ n ih => rw [Function.iterate_succ_apply']; exact hT_l ih
      induction k with
      | zero => exact h2
      | succ k ih => rw [Function.iterate_succ_apply']; exact hT_r ih
    intro u v w
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
    change JacAt (mkJA p) (mkJA q) (mkJA r)
    induction p using MvPolynomial.induction_on with
    | C c => intro i j; rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; simp [lbracket0_C_left]
    | add _ _ h₁ h₂ => rw [map_add]; exact hadd_l h₁ h₂
    | mul_X p g ihp =>
      rw [map_mul]; refine jacAt_mul_left ihp ?_
      clear ihp p; refine hswap ?_
      induction q using MvPolynomial.induction_on with
      | C c => intro i j; rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; simp [lbracket0_C_left]
      | add _ _ h₁ h₂ => rw [map_add]; exact hadd_l h₁ h₂
      | mul_X q h ihq =>
        rw [map_mul]; refine jacAt_mul_left ihq ?_
        clear ihq q
        induction r using MvPolynomial.induction_on with
        | C c => intro i j; rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; simp [lbracket0_C_right]
        | add _ _ h₁ h₂ => rw [map_add]; exact hadd_r h₁ h₂
        | mul_X r l ihr =>
          rw [map_mul]; refine hmul_r ihr ?_
          rw [hX h, hX g, hX l]; exact hgen h.1 g.1 l.1 h.2 g.2 l.2

/-. ### Section 4: The 5-line Borcherds obstruction — no flat `ℂ[[ħ]]`-vertex algebra lifts `J(A₀)` -/

/-- Augmentation `Π : J(A₀) →ₐ[ℂ] A₀` extending `id_{A₀}` with `Π ∘ T₀ = 0`. -/
noncomputable def augFree : FP →ₐ[ℂ] A0 :=
  MvPolynomial.aeval fun g : A0 × ℕ => if g.2 = 0 then g.1 else 0

lemma augFree_deriv (p : FP) : augFree (jetFreeDeriv ℂ A0 p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X p g ih =>
    have hdX : jetFreeDeriv ℂ A0 (MvPolynomial.X g) = MvPolynomial.X (g.1, g.2 + 1) :=
      jetFreeDeriv_X g.1 g.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih, mul_zero,
      add_zero, hdX]
    simp [augFree]

lemma augFree_zero_on_ideal {p : FP} (hp : p ∈ jetIdeal ℂ A0) : augFree p = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by simp [map_add, hx, hy])
    (fun a _ _ ih => by simp [smul_eq_mul, map_mul, ih]) hp
  rintro _ ⟨m, r, hr, rfl⟩
  cases m with
  | zero =>
    rcases hr with rfl | rfl | ⟨x, y, rfl⟩ | ⟨c, x, rfl⟩ | ⟨x, y, rfl⟩ <;>
      simp [augFree, sub_sub, Algebra.smul_def]
  | succ m => rw [Function.iterate_succ_apply']; exact augFree_deriv _

noncomputable def augJA : JA →ₐ[ℂ] A0 :=
  Ideal.Quotient.liftₐ (jetIdeal ℂ A0) augFree fun _ => augFree_zero_on_ideal

lemma augJA_incl (a : A0) : augJA (jetIncl ℂ A0 a) = a := by
  change augFree (MvPolynomial.X (a, 0)) = a; simp [augFree]

lemma augJA_T0 (u : JA) : augJA (T0 u) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact augFree_deriv p

/-- Constant-term map `ε : A₀ → ℂ` and trace functional `τ(f) = coeff(E₁₁, f) + coeff(E₃₃, f)`. -/
noncomputable def epsA0 (a : A0) : ℂ := a.1.coeff 0

noncomputable def tauA0 (a : A0) : ℂ := a.1.coeff (eExp 0 0) + a.1.coeff (eExp 2 2)

lemma tauA0_add (a b : A0) : tauA0 (a + b) = tauA0 a + tauA0 b := by
  simp only [tauA0, AddMemClass.coe_add, MvPolynomial.coeff_add]; ring

lemma tauA0_sub (a b : A0) : tauA0 (a - b) = tauA0 a - tauA0 b := by
  simp only [tauA0, AddSubgroupClass.coe_sub, MvPolynomial.coeff_sub]; ring

lemma tauA0_zero : tauA0 0 = 0 := by simp [tauA0]

lemma xdeg_eExp (i j : Fin 3) : ∑ r : Fin 3, eExp i j (Sum.inl r) = 1 := by
  simp [eExp, Finsupp.single_apply]

lemma xdeg_pos_of_ne_zero {d : Var6 →₀ ℕ} (hb : IsBalanced d) (hd : d ≠ 0) :
    1 ≤ ∑ r : Fin 3, d (Sum.inl r) := by
  by_contra h0
  have hxl : ∑ r : Fin 3, d (Sum.inl r) = 0 := by omega
  have hxr : ∑ r : Fin 3, d (Sum.inr r) = 0 := hb.symm.trans hxl
  rw [Finset.sum_eq_zero_iff] at hxl hxr
  apply hd; ext v; cases v with
  | inl r => exact hxl r (Finset.mem_univ r)
  | inr r => exact hxr r (Finset.mem_univ r)

lemma coeff_eExp_mul_of_eps_zero (i : Fin 3) {a b : A0} (ha : epsA0 a = 0) (hb : epsA0 b = 0) :
    (a * b).1.coeff (eExp i i) = 0 := by
  change (a.1 * b.1).coeff (eExp i i) = 0
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases h1 : a.1.coeff p.1 = 0
  · simp [h1]
  · by_cases h2 : b.1.coeff p.2 = 0
    · simp [h2]
    · exfalso
      have hp10 : p.1 ≠ 0 := fun e => h1 (e ▸ ha)
      have hp20 : p.2 ≠ 0 := fun e => h2 (e ▸ hb)
      have hd1 := xdeg_pos_of_ne_zero (a.2 p.1 (MvPolynomial.mem_support_iff.mpr h1)) hp10
      have hd2 := xdeg_pos_of_ne_zero (b.2 p.2 (MvPolynomial.mem_support_iff.mpr h2)) hp20
      have htot : ∑ r : Fin 3, (p.1 + p.2) (Sum.inl r) = 1 := by rw [hsum, xdeg_eExp]
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib] at htot
      omega

lemma tauA0_mul_of_eps_zero {a b : A0} (ha : epsA0 a = 0) (hb : epsA0 b = 0) :
    tauA0 (a * b) = 0 := by
  change (a * b).1.coeff (eExp 0 0) + (a * b).1.coeff (eExp 2 2) = 0
  rw [coeff_eExp_mul_of_eps_zero 0 ha hb, coeff_eExp_mul_of_eps_zero 2 ha hb, add_zero]

lemma tauA0_mul_of_both_zero {a : A0} (he : epsA0 a = 0) (ht : tauA0 a = 0) (b : A0) :
    tauA0 (a * b) = 0 ∧ tauA0 (b * a) = 0 := by
  have h : tauA0 (a * b) = 0 := by
    let b' : A0 := b - algebraMap ℂ A0 (epsA0 b)
    have hb' : epsA0 b' = 0 := by
      simp [b', epsA0, MvPolynomial.algebraMap_eq]
    have hsplit : a * b = a * b' + epsA0 b • a := by
      simp [b', mul_sub, Algebra.algebraMap_eq_smul_one]
    have hsm : tauA0 (epsA0 b • a) = epsA0 b * tauA0 a := by
      simp [tauA0, mul_add]
    rw [hsplit, tauA0_add, tauA0_mul_of_eps_zero he hb', hsm, ht, mul_zero, add_zero]
  exact ⟨h, mul_comm b a ▸ h⟩

lemma eExp_ne_zero (i j : Fin 3) : eExp i j ≠ 0 := by
  intro h; have := xdeg_eExp i j; rw [h] at this; simp at this

lemma eExp_inj {i j k l : Fin 3} (h : eExp i j = eExp k l) : i = k ∧ j = l := by
  have h1 := Finsupp.ext_iff.mp h (Sum.inl i)
  have h2 := Finsupp.ext_iff.mp h (Sum.inr j)
  simp only [eExp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte,
    reduceCtorEq, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
  refine ⟨by by_contra hn; simp [Ne.symm hn] at h1, by by_contra hn; simp [Ne.symm hn] at h2⟩

lemma epsA0_Eij (i j : Fin 3) : epsA0 (Eij i j) = 0 := by
  simp [epsA0, Eij, MvPolynomial.coeff_monomial, eExp_ne_zero]

lemma tauA0_Eij (i j : Fin 3) :
    tauA0 (Eij i j) = if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0 := by
  have hc : ∀ a b : Fin 3, (Eij i j).1.coeff (eExp a b) = if i = a ∧ j = b then 1 else 0 := by
    intro a b; simp only [Eij, MvPolynomial.coeff_monomial]
    by_cases h : eExp i j = eExp a b
    · rcases eExp_inj h with ⟨rfl, rfl⟩; simp
    · have hne : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact h rfl
      simp [h, hne]
  simp only [tauA0, hc]
  by_cases h1 : i = 0 ∧ j = 0
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · by_cases h2 : i = 2 ∧ j = 2
    · rcases h2 with ⟨rfl, rfl⟩; simp
    · simp [h1, h2]

lemma epsA0_and_tauA0_pi0_E31 (a : A0) :
    epsA0 (pi0 (Eij 2 0) a) = 0 ∧ tauA0 (pi0 (Eij 2 0) a) = 0 := by
  have hform : piP6 (Eij 2 0).1 a.1 =
      MvPolynomial.X (Sum.inl 2) * MvPolynomial.pderiv (Sum.inl 0) a.1 -
        MvPolynomial.X (Sum.inr 0) * MvPolynomial.pderiv (Sum.inr 2) a.1 := by
    have hdy : ∀ r : Fin 3, MvPolynomial.pderiv (Sum.inr r) (Eij 2 0).1 =
        if r = 0 then MvPolynomial.X (Sum.inl 2) else 0 := fun r => by
      simp only [Eij, MvPolynomial.pderiv_monomial, eExp, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add, Sum.inr.injEq]
      fin_cases r <;> simp [MvPolynomial.X]
    have hdx : ∀ r : Fin 3, MvPolynomial.pderiv (Sum.inl r) (Eij 2 0).1 =
        if r = 2 then MvPolynomial.X (Sum.inr 0) else 0 := fun r => by
      simp only [Eij, MvPolynomial.pderiv_monomial, eExp, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero, Sum.inl.injEq]
      fin_cases r <;> simp [MvPolynomial.X]
    simp [piP6, hdx, hdy]
  have hmulX : ∀ (v : Var6) (p : P6) (d : Var6 →₀ ℕ),
      (MvPolynomial.X v * p).coeff d =
        if 1 ≤ d v then p.coeff (d - Finsupp.single v 1) else 0 := by
    intro v p d
    by_cases hv : 1 ≤ d v
    · rw [if_pos hv]
      have hd : d = d - Finsupp.single v 1 + Finsupp.single v 1 := by
        ext w; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases h : v = w
        · subst h; simp; omega
        · simp [h]
      conv_lhs => rw [hd, mul_comm, MvPolynomial.coeff_mul_X]
    · rw [if_neg hv, MvPolynomial.coeff_X_mul',
        if_neg (fun hle => hv (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hle)))]
  refine ⟨?_, ?_⟩
  · change (piP6 (Eij 2 0).1 a.1).coeff 0 = 0
    rw [hform, MvPolynomial.coeff_sub, hmulX, hmulX]; simp
  · change (piP6 (Eij 2 0).1 a.1).coeff (eExp 0 0) +
      (piP6 (Eij 2 0).1 a.1).coeff (eExp 2 2) = 0
    simp only [hform, MvPolynomial.coeff_sub, hmulX, MvPolynomial.coeff_pderiv]
    have h00_l : ¬ (1 ≤ eExp 0 0 (Sum.inl 2)) := by simp [eExp]
    have h00_r : 1 ≤ eExp 0 0 (Sum.inr 0) := by simp [eExp]
    have h22_l : 1 ≤ eExp 2 2 (Sum.inl 2) := by simp [eExp]
    have h22_r : ¬ (1 ≤ eExp 2 2 (Sum.inr 0)) := by simp [eExp]
    have he1 : eExp 0 0 - Finsupp.single (Sum.inr 0) (1 : ℕ) + Finsupp.single (Sum.inr 2) (1 : ℕ) =
        eExp 0 2 := by
      ext w; simp only [eExp, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]; cases w with | inl r => fin_cases r <;> simp | inr r => fin_cases r <;> simp
    have he2 : eExp 2 2 - Finsupp.single (Sum.inl 2) (1 : ℕ) + Finsupp.single (Sum.inl 0) (1 : ℕ) =
        eExp 0 2 := by
      ext w; simp only [eExp, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]; cases w with | inl r => fin_cases r <;> simp | inr r => fin_cases r <;> simp
    have hc1 : (eExp 0 0 - Finsupp.single (Sum.inr 0) 1 : Var6 →₀ ℕ) (Sum.inr 2) = 0 := by
      simp [eExp]
    have hc2 : (eExp 2 2 - Finsupp.single (Sum.inl 2) 1 : Var6 →₀ ℕ) (Sum.inl 0) = 0 := by
      simp [eExp]
    simp only [h00_l, h00_r, h22_l, h22_r, ↓reduceIte, he1, he2, hc1, hc2]
    norm_num

/-- Key PVA invariant: for EVERY `w ∈ J(A₀)` and `n : ℕ`, `Π({ι(E₃₁)_λ w}_n)` is killed by `ε`
and `τ`. -/
lemma augJA_lbracket0_E31 (w : JA) :
    ∀ n : ℕ, epsA0 (augJA ((lbracket0 (jetIncl ℂ A0 (Eij 2 0)) w).coeff n)) = 0 ∧
      tauA0 (augJA ((lbracket0 (jetIncl ℂ A0 (Eij 2 0)) w).coeff n)) = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
  change ∀ n, epsA0 (augJA ((lbracket0 (jetIncl ℂ A0 (Eij 2 0)) (mkJA q)).coeff n)) = 0 ∧
    tauA0 (augJA ((lbracket0 (jetIncl ℂ A0 (Eij 2 0)) (mkJA q)).coeff n)) = 0
  have hX : ∀ g : A0 × ℕ, mkJA (MvPolynomial.X g) = T0^[g.2] (jetIncl ℂ A0 g.1) := by
    rintro ⟨a, m⟩; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change mkJA (MvPolynomial.X (a, m + 1)) = mkJA (jetFreeDeriv ℂ A0 (MvPolynomial.X (a, m)))
      rw [jetFreeDeriv_X]
  have hgen : ∀ (a : A0) (m : ℕ) (n : ℕ),
      epsA0 (augJA ((lbracket0 (jetIncl ℂ A0 (Eij 2 0)) (T0^[m] (jetIncl ℂ A0 a))).coeff n)) = 0 ∧
      tauA0 (augJA ((lbracket0 (jetIncl ℂ A0 (Eij 2 0)) (T0^[m] (jetIncl ℂ A0 a))).coeff n)) = 0 := by
    intro a m; induction m with
    | zero =>
      intro n; rw [Function.iterate_zero_apply, lbracket0_on_incl]
      cases n with
      | zero => simpa [augJA_incl] using epsA0_and_tauA0_pi0_E31 a
      | succ n => simp [epsA0, tauA0_zero]
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply', lbracket0_sesqui_right, Polynomial.coeff_add,
        polyDeriv_coeff, map_add, augJA_T0, add_zero]
      cases n with
      | zero => simp [epsA0, tauA0_zero]
      | succ n => rw [Polynomial.coeff_X_mul]; exact ih n
  induction q using MvPolynomial.induction_on with
  | C c => intro n; rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; simp [lbracket0_C_right, epsA0, tauA0_zero]
  | add _ _ h₁ h₂ =>
    intro n; rw [map_add, map_add, Polynomial.coeff_add, map_add]
    have heps_add : ∀ x y : A0, epsA0 (x + y) = epsA0 x + epsA0 y :=
      fun x y => MvPolynomial.coeff_add 0 x.1 y.1
    exact ⟨by rw [heps_add, (h₁ n).1, (h₂ n).1, add_zero],
      by rw [tauA0_add, (h₁ n).2, (h₂ n).2, add_zero]⟩
  | mul_X q g ih =>
    intro n
    rw [map_mul, lbracket0_leibniz_right, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_mul, map_add, map_mul, map_mul, hX g]
    obtain ⟨he1, ht1⟩ := ih n
    obtain ⟨he2, ht2⟩ := hgen g.1 g.2 n
    have heps_add : ∀ x y : A0, epsA0 (x + y) = epsA0 x + epsA0 y :=
      fun x y => MvPolynomial.coeff_add 0 x.1 y.1
    have heps_mul : ∀ x y : A0, epsA0 (x * y) = epsA0 x * epsA0 y := fun x y => by
      change (x.1 * y.1).coeff 0 = x.1.coeff 0 * y.1.coeff 0; simp [MvPolynomial.coeff_mul]
    refine ⟨by rw [heps_add, heps_mul, heps_mul, he1, he2, zero_mul, mul_zero, add_zero], ?_⟩
    rw [tauA0_add, (tauA0_mul_of_both_zero he1 ht1 _).1, (tauA0_mul_of_both_zero he2 ht2 _).2,
      add_zero]

lemma zchoose_zero (j : ℕ) : zchoose 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [zchoose, Finset.prod_range_succ', Int.ofNat_zero, sub_zero, mul_zero,
      Int.zero_ediv, Nat.add_one_ne_zero, ↓reduceIte]

lemma zchoose_one (j : ℕ) : zchoose 1 j = if j = 0 ∨ j = 1 then 1 else 0 := by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · simp only [zchoose, Nat.add_one_ne_zero, Nat.add_eq_right, false_or, ↓reduceIte]
    have h0 : ∏ i ∈ Finset.range (j + 2), (1 - (i : ℤ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < j + 2)) (by simp)
    rw [h0, Int.zero_ediv]

theorem no_special_fibre_va : ¬ AdmitsSpecialFibreVertexAlgebra ℂ A0 T0 lbracket0 := by
  rintro ⟨V, va, hflat, hsp⟩
  have : Module.IsTorsionFree PS V := inferInstance
  have hX2_inj : Function.Injective fun v : V => ((PowerSeries.X : PS) ^ 2) • v :=
    smul_right_injective V (pow_ne_zero 2 PowerSeries.X_ne_zero)
  obtain ⟨sp, hsurj, hker, _, _, hprod_neg1, hprod_nonneg⟩ := hsp
  obtain ⟨X31, hX31⟩ := hsurj (jetIncl ℂ A0 (Eij 2 0))
  obtain ⟨X12, hX12⟩ := hsurj (jetIncl ℂ A0 (Eij 0 1))
  obtain ⟨X23, hX23⟩ := hsurj (jetIncl ℂ A0 (Eij 1 2))
  obtain ⟨X13, hX13⟩ := hsurj (jetIncl ℂ A0 (Eij 0 2))
  obtain ⟨X22, hX22⟩ := hsurj (jetIncl ℂ A0 (Eij 1 1))
  -- Quadratic relation `X₁₂_{(-1)} X₂₃ - X₁₃_{(-1)} X₂₂ = ħ W`.
  have hrel0 : sp (va.nthProd (-1) X12 X23 - va.nthProd (-1) X13 X22) = 0 := by
    rw [map_sub, hprod_neg1, hprod_neg1, hX12, hX23, hX13, hX22,
      ← jetIncl_mul, ← jetIncl_mul, E12_mul_E23, sub_self]
  obtain ⟨W, hW⟩ := (hker _).mp hrel0
  -- Borcherds commutator identity (`m = 1, n = 0, l = -1, r = 3`):
  have hbor : ∀ b c : V, ∃ u : V,
      va.nthProd 1 X31 (va.nthProd (-1) b c) =
        va.nthProd (-1) b (va.nthProd 1 X31 c) +
          va.nthProd 0 (va.nthProd 0 X31 b) c +
          va.nthProd (-1) (va.nthProd 1 X31 b) c +
          ((PowerSeries.X : PS) ^ 2) • ((PowerSeries.X : PS) • u) := by
    intro b c
    obtain ⟨N, hN⟩ := va.borcherds X31 b c 1 0 (-1) 3
    obtain ⟨u, hu⟩ := hN (max N 2) (le_max_left N 2)
    have hM : 2 ≤ max N 2 := le_max_right N 2
    have hL : (∑ j ∈ Finset.range (max N 2),
        zchoose 1 j • va.nthProd (1 + -1 - (j : ℤ)) (va.nthProd (0 + (j : ℤ)) X31 b) c) =
        va.nthProd 0 (va.nthProd 0 X31 b) c + va.nthProd (-1) (va.nthProd 1 X31 b) c := by
      have hsub : Finset.range 2 ⊆ Finset.range (max N 2) := Finset.range_mono hM
      rw [← Finset.sum_subset hsub fun j _ hj => by
        have : j ≠ 0 ∧ j ≠ 1 := by simp at hj; omega
        simp [zchoose_one, this.1, this.2]]
      simp [Finset.sum_range_succ, zchoose_one]
    have hR : (∑ j ∈ Finset.range (max N 2),
        ((-1 : ℤ) ^ j * zchoose 0 j) •
          (va.nthProd (1 + 0 - (j : ℤ)) X31 (va.nthProd (-1 + (j : ℤ)) b c) -
            (if Even (0 : ℤ) then (1 : ℤ) else -1) •
              va.nthProd (0 + -1 - (j : ℤ)) b (va.nthProd (1 + (j : ℤ)) X31 c))) =
        va.nthProd 1 X31 (va.nthProd (-1) b c) - va.nthProd (-1) b (va.nthProd 1 X31 c) := by
      have hsub : Finset.range 1 ⊆ Finset.range (max N 2) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub fun j _ hj => by
        have : j ≠ 0 := by simp at hj; omega
        simp [zchoose_zero, this]]
      simp [zchoose_zero]
    rw [hL, hR] at hu
    refine ⟨-u, ?_⟩
    have : va.nthProd 1 X31 (va.nthProd (-1) b c) =
        va.nthProd (-1) b (va.nthProd 1 X31 c) +
          va.nthProd 0 (va.nthProd 0 X31 b) c +
          va.nthProd (-1) (va.nthProd 1 X31 b) c -
          ((PowerSeries.X : PS) ^ 3) • u := by
      have := eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hu).symm
      calc va.nthProd 1 X31 (va.nthProd (-1) b c)
          = (va.nthProd 1 X31 (va.nthProd (-1) b c) - va.nthProd (-1) b (va.nthProd 1 X31 c)) +
              va.nthProd (-1) b (va.nthProd 1 X31 c) := by abel
        _ = _ := by
            have he : va.nthProd 1 X31 (va.nthProd (-1) b c) -
                va.nthProd (-1) b (va.nthProd 1 X31 c) =
              (va.nthProd 0 (va.nthProd 0 X31 b) c + va.nthProd (-1) (va.nthProd 1 X31 b) c) -
                ((PowerSeries.X : PS) ^ 3) • u := by
              rw [← hu]; abel
            rw [he]; abel
    rw [this, smul_neg, smul_neg, ← mul_smul, ← pow_succ, sub_eq_add_neg]
  -- Evaluate each `(1)`-mode on generators: `X₃₁_{(1)} X = ħ² z`.
  have hmode1 : ∀ (X : V) (a : A0), sp X = jetIncl ℂ A0 a →
      ∃ z : V, va.nthProd 1 X31 X = ((PowerSeries.X : PS) ^ 2) • z := by
    intro X a hX
    obtain ⟨w, hw, hsw⟩ := hprod_nonneg X31 X 1
    rw [hX31, hX, lbracket0_on_incl, Polynomial.coeff_C_succ, smul_zero] at hsw
    obtain ⟨z, hz⟩ := (hker w).mp hsw
    rw [Nat.cast_one] at hw
    exact ⟨z, by rw [hw, hz, sq, mul_smul]⟩
  -- Evaluate `(X₃₁_{(0)} b)_{(0)} c = ħ² z` with `sp z = ι(π₀(π₀(E₃₁, eb), ec))`.
  have hmode00 : ∀ (b c : V) (eb ec : A0),
      sp b = jetIncl ℂ A0 eb → sp c = jetIncl ℂ A0 ec →
      ∃ z : V, va.nthProd 0 (va.nthProd 0 X31 b) c = ((PowerSeries.X : PS) ^ 2) • z ∧
        sp z = jetIncl ℂ A0 (pi0 (pi0 (Eij 2 0) eb) ec) := by
    intro b c eb ec hb hc
    obtain ⟨y, hy, hsy⟩ := hprod_nonneg X31 b 0
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul, hX31, hb, lbracket0_on_incl,
      Polynomial.coeff_C_zero] at hsy
    obtain ⟨z, hz, hsz⟩ := hprod_nonneg y c 0
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul, hsy, hc, lbracket0_on_incl,
      Polynomial.coeff_C_zero] at hsz
    refine ⟨z, ?_, hsz⟩
    rw [Nat.cast_zero] at hy hz
    rw [hy, map_smul, LinearMap.smul_apply, hz, sq, mul_smul]
  obtain ⟨u1, hu1⟩ := hbor X12 X23
  obtain ⟨u2, hu2⟩ := hbor X13 X22
  obtain ⟨z1, hz1⟩ := hmode1 X23 (Eij 1 2) hX23
  obtain ⟨z2, hz2⟩ := hmode1 X12 (Eij 0 1) hX12
  obtain ⟨z3, hz3, hsz3⟩ := hmode00 X12 X23 (Eij 0 1) (Eij 1 2) hX12 hX23
  obtain ⟨z4, hz4⟩ := hmode1 X22 (Eij 1 1) hX22
  obtain ⟨z5, hz5⟩ := hmode1 X13 (Eij 0 2) hX13
  obtain ⟨z6, hz6, hsz6⟩ := hmode00 X13 X22 (Eij 0 2) (Eij 1 1) hX13 hX22
  obtain ⟨rW, hrW, hsrW⟩ := hprod_nonneg X31 W 1
  -- Assemble the `ħ²`-identity `X₃₁_{(1)} (X₁₂_{(-1)} X₂₃ - X₁₃_{(-1)} X₂₂) = X₃₁_{(1)} (ħ W)`.
  have hlhs_eq :
      ((PowerSeries.X : PS) ^ 2) • rW =
      ((PowerSeries.X : PS) ^ 2) •
        ((va.nthProd (-1) X12 z1 + z3 + va.nthProd (-1) z2 X23 + (PowerSeries.X : PS) • u1) -
         (va.nthProd (-1) X13 z4 + z6 + va.nthProd (-1) z5 X22 + (PowerSeries.X : PS) • u2)) := by
    calc ((PowerSeries.X : PS) ^ 2) • rW
        = va.nthProd 1 X31 ((PowerSeries.X : PS) • W) := by
            rw [Nat.cast_one] at hrW
            rw [map_smul, hrW, sq, mul_smul]
      _ = va.nthProd 1 X31 (va.nthProd (-1) X12 X23) -
            va.nthProd 1 X31 (va.nthProd (-1) X13 X22) := by rw [← hW, map_sub]
      _ = _ := by
            rw [hu1, hu2, hz1, hz2, hz3, hz4, hz5, hz6]
            simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_add]
  have hcancel := hX2_inj hlhs_eq
  -- Apply `tauA0 ∘ augJA ∘ sp` to both sides: RHS = 0, LHS = 1.
  have hsp_X : ∀ v : V, sp ((PowerSeries.X : PS) • v) = 0 :=
    fun v => (hker _).mpr ⟨v, rfl⟩
  have htau_rhs : tauA0 (augJA (sp rW)) = 0 := by
    simp only [Nat.factorial_one, Nat.cast_one, one_smul, hX31] at hsrW
    rw [hsrW]; exact (augJA_lbracket0_E31 (sp W) 1).2
  have hkill : ∀ (i j : Fin 3), ¬ ((i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2)) →
      ∀ b : A0, tauA0 (Eij i j * b) = 0 ∧ tauA0 (b * Eij i j) = 0 := fun i j hij =>
    tauA0_mul_of_both_zero (epsA0_Eij i j) (by simp [tauA0_Eij, hij])
  have htau_z3 : tauA0 (augJA (sp z3)) = 1 := by
    have hp1 : pi0 (Eij 2 0) (Eij 0 1) = Eij 2 1 := by simp [pi0_Eij]
    have hp2 : pi0 (Eij 2 1) (Eij 1 2) = Eij 2 2 - Eij 1 1 := by simp [pi0_Eij]
    rw [hsz3, augJA_incl, hp1, hp2, tauA0_sub, tauA0_Eij, tauA0_Eij]; simp
  have htau_z6 : tauA0 (augJA (sp z6)) = 0 := by
    have hp1 : pi0 (Eij 2 0) (Eij 0 2) = Eij 2 2 - Eij 0 0 := by simp [pi0_Eij]
    have hp2 : pi0 (Eij 2 2 - Eij 0 0) (Eij 1 1) = 0 := by
      have : ∀ x y z : A0, pi0 (x - y) z = pi0 x z - pi0 y z := fun x y z => by
        rw [pi0_skew, sub_eq_add_neg, pi0_add_right,
          show -y = (-1 : ℂ) • y by simp, pi0_smul_right, pi0_skew z x, pi0_skew z y]
        simp only [neg_add_rev, neg_smul, one_smul, neg_neg, sub_eq_add_neg]; abel
      rw [this]; simp [pi0_Eij]
    rw [hsz6, augJA_incl, hp1, hp2, tauA0_zero]
  have htau_lhs := congrArg (fun v : V => tauA0 (augJA (sp v))) hcancel
  simp only [htau_rhs, map_sub, map_add, hprod_neg1, hsp_X, hX12, hX23, hX13, hX22,
    augJA_incl, map_mul, tauA0_sub, tauA0_add, htau_z3, htau_z6,
    (hkill 0 1 (by omega) _).1, (hkill 1 2 (by omega) _).2,
    (hkill 0 2 (by omega) _).1, (hkill 1 1 (by omega) _).2,
    add_zero, zero_add, sub_zero] at htau_lhs
  exact zero_ne_one htau_lhs

theorem disproof : ¬ (type_of% @OMA.S_mo_338545.main) := fun hmain =>
  no_special_fibre_va
    (hmain ℂ A0 B0 B0_deformation pi0 B0_inducedPoisson T0 T0_isJetDeriv
      lbracket0 lbracket0_isJetPVA)

end MO338545Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338545.main) :=
  MO338545Proof.disproof

end
