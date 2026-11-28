import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

structure TriangularSlots (d : ℕ) where
  center : (Fin d → ℝ) → Fin d → ℝ
  lower : ∀ i x y, (∀ j, j < i → x j = y j) → center x i = center y i

namespace TriangularSlots

variable {d : ℕ}

def residual (A : TriangularSlots d) (b : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (b i : ℝ) - A.center (fun j => (b j : ℝ)) i

theorem integer_unique (A : TriangularSlots d) {b c : Fin d → ℤ} {r t : ℝ}
    (hgap : r + t < 1)
    (hb : ∀ i, |A.residual b i| ≤ r) (hc : ∀ i, |A.residual c i| ≤ t) : b = c := by
  have hall : ∀ n : ℕ, ∀ i : Fin d, i.val = n → b i = c i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have hcenter : A.center (fun j => (b j : ℝ)) i = A.center (fun j => (c j : ℝ)) i := by
        apply A.lower
        intro j hj
        have hjn : j.val < n := by simpa only [Fin.lt_def, ← hi] using hj
        rw [ih j.val hjn j rfl]
      have heq : ((b i - c i : ℤ) : ℝ) = A.residual b i - A.residual c i := by
        simp only [residual, Int.cast_sub, hcenter]
        ring
      have habs : |((b i - c i : ℤ) : ℝ)| < 1 := by
        rw [heq]
        exact (abs_sub _ _).trans_lt ((add_le_add (hb i) (hc i)).trans_lt hgap)
      have hl : (-1 : ℤ) < b i - c i := by exact_mod_cast (abs_lt.mp habs).1
      have hr : b i - c i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
  exact funext (fun i => hall i.val i rfl)

end TriangularSlots

structure PatchKernel (d : ℕ) where
  value : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  support : ∀ x, value x ≠ 0 → ∀ i, |x i| ≤ 1 / 4
  lip : ℝ≥0
  lipschitz : LipschitzWith lip value

namespace TriangularSlots

variable {d : ℕ} (A : TriangularSlots d) (Φ : PatchKernel d)

theorem contributing_unique {b c : Fin d → ℤ}
    (hb : Φ.value (A.residual b) ≠ 0) (hc : Φ.value (A.residual c) ≠ 0) : b = c :=
  A.integer_unique (by norm_num) (Φ.support _ hb) (Φ.support _ hc)

noncomputable def patchValue : ℝ := ∑' b : Fin d → ℤ, Φ.value (A.residual b)

theorem patchValue_eq_of_nonzero {b : Fin d → ℤ} (hb : Φ.value (A.residual b) ≠ 0) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.contributing_unique Φ hc hb)

theorem patchValue_eq_zero (h : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0) :
    A.patchValue Φ = 0 := by
  simp only [patchValue, h, tsum_zero]

theorem patchValue_mem_Icc : A.patchValue Φ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [A.patchValue_eq_of_nonzero Φ hb]
    exact ⟨Φ.nonneg _, Φ.le_one _⟩
  · have hz : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0 := by simpa using h
    rw [A.patchValue_eq_zero Φ hz]
    exact ⟨le_rfl, zero_le_one⟩

end TriangularSlots

end Erdos3

end

section

namespace Erdos3

variable {D E : ℕ}

namespace TriangularSlots

end TriangularSlots

namespace PatchKernel

end PatchKernel

end Erdos3

end

section

namespace Erdos3

theorem stable_sort_symm_lt {n : ℕ} (w : Fin n → ℕ) {i j : Fin n}
    (hij : i < j) (hw : w i ≤ w j) :
    (Tuple.sort w).symm i < (Tuple.sort w).symm j := by
  by_contra h
  have hji : (Tuple.sort w).symm j < (Tuple.sort w).symm i :=
    lt_of_le_of_ne (le_of_not_gt h) (fun he => hij.ne ((Tuple.sort w).symm.injective he.symm))
  have hwji := Tuple.monotone_sort w hji.le
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hwji
  have htie := (Tuple.eq_sort_iff.mp (rfl : Tuple.sort w = Tuple.sort w)).2
    _ _ hji (by simpa only [Equiv.apply_symm_apply] using le_antisymm hwji hw)
  simp only [Equiv.apply_symm_apply] at htie
  exact (lt_asymm hij htie)

structure SlotInterleaving (D E : ℕ) where
  perm : Equiv.Perm (Fin (D + E))
  left_strictMono : StrictMono (fun i : Fin D => perm.symm (i.castAdd E))
  right_strictMono : StrictMono (fun i : Fin E => perm.symm (i.natAdd D))

namespace SlotInterleaving

variable {D E : ℕ}

def left (I : SlotInterleaving D E) (i : Fin D) : Fin (D + E) :=
  I.perm.symm (i.castAdd E)

def right (I : SlotInterleaving D E) (i : Fin E) : Fin (D + E) :=
  I.perm.symm (i.natAdd D)

def fill (I : SlotInterleaving D E) {R : Type*} (x : Fin D → R) (y : Fin E → R) :
    Fin (D + E) → R := fun k => Fin.append x y (I.perm k)

@[simp] theorem fill_left (I : SlotInterleaving D E) {R : Type*}
    (x : Fin D → R) (y : Fin E → R) (i : Fin D) : I.fill x y (I.left i) = x i := by
  simp [fill, left]

@[simp] theorem fill_right (I : SlotInterleaving D E) {R : Type*}
    (x : Fin D → R) (y : Fin E → R) (i : Fin E) : I.fill x y (I.right i) = y i := by
  simp [fill, right]

theorem cases (I : SlotInterleaving D E) {p : Fin (D + E) → Prop}
    (hl : ∀ i, p (I.left i)) (hr : ∀ i, p (I.right i)) (k : Fin (D + E)) : p k := by
  rw [← I.perm.symm_apply_apply k]
  exact Fin.addCases hl hr (I.perm k)

def sorted (w : Fin D → ℕ) (v : Fin E → ℕ) (hw : Monotone w) (hv : Monotone v) :
    SlotInterleaving D E where
  perm := Tuple.sort (Fin.append w v)
  left_strictMono i j hij := stable_sort_symm_lt _
    (by simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
    (by simpa using hw hij.le)
  right_strictMono i j hij := stable_sort_symm_lt _ (by simpa using hij)
    (by simpa using hv hij.le)

theorem sorted_weight_mono (w : Fin D → ℕ) (v : Fin E → ℕ)
    (hw : Monotone w) (hv : Monotone v) :
    Monotone ((sorted w v hw hv).fill w v) := Tuple.monotone_sort _

end SlotInterleaving

theorem dist_restrict_coordinates_le {d n : ℕ} (f : Fin d → Fin n)
    (x y : Fin n → ℝ) : dist (fun i => x (f i)) (fun i => y (f i)) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (f i)

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {D E d : ℕ}

theorem ext {A B : TriangularSlots d}
    (h : ∀ x i, A.center x i = B.center x i) : A = B := by
  have hc : A.center = B.center := funext (fun x => funext (h x))
  cases A
  cases B
  cases hc
  rfl

end Erdos3.TriangularSlots

end

section

namespace Erdos3

variable {D E : ℕ}

namespace PatchKernel

def product (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E) :
    PatchKernel (D + E) where
  value x := Φ.value (fun i => x (I.left i)) * Ψ.value (fun i => x (I.right i))
  nonneg x := mul_nonneg (Φ.nonneg _) (Ψ.nonneg _)
  le_one x := (mul_le_of_le_one_left (Ψ.nonneg _) (Φ.le_one _)).trans (Ψ.le_one _)
  support x hx := by
    have hl := Φ.support _ (mul_ne_zero_iff.mp hx).1
    have hr := Ψ.support _ (mul_ne_zero_iff.mp hx).2
    exact I.cases hl hr
  lip := Φ.lip + Ψ.lip
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let x₁ := fun i => x (I.left i)
    let x₂ := fun i => x (I.right i)
    let y₁ := fun i => y (I.left i)
    let y₂ := fun i => y (I.right i)
    have hl : dist (Φ.value x₁) (Φ.value y₁) ≤ Φ.lip * dist x y :=
      (Φ.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_restrict_coordinates_le I.left x y) Φ.lip.coe_nonneg)
    have hr : dist (Ψ.value x₂) (Ψ.value y₂) ≤ Ψ.lip * dist x y :=
      (Ψ.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_restrict_coordinates_le I.right x y) Ψ.lip.coe_nonneg)
    have h₁ : dist (Φ.value x₁ * Ψ.value x₂) (Φ.value y₁ * Ψ.value x₂) ≤
        dist (Φ.value x₁) (Φ.value y₁) := by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (Ψ.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Ψ.le_one _)
    have h₂ : dist (Φ.value y₁ * Ψ.value x₂) (Φ.value y₁ * Ψ.value y₂) ≤
        dist (Ψ.value x₂) (Ψ.value y₂) := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Φ.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Φ.le_one _)
    exact (dist_triangle _ (Φ.value y₁ * Ψ.value x₂) _).trans
      ((add_le_add (h₁.trans hl) (h₂.trans hr)).trans_eq (by simp [add_mul]))

end PatchKernel

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {D E : ℕ}

theorem factorized_patchValue_at_lift
    (A : TriangularSlots D) (B : (Fin D → ℤ) → TriangularSlots E)
    (T : TriangularSlots (D + E)) (Φ : PatchKernel D) (Ψ : PatchKernel E)
    (K : PatchKernel (D + E)) (I : SlotInterleaving D E)
    (hterm : ∀ z, K.value (T.residual z) =
      Φ.value (A.residual (fun j => z (I.left j))) *
      Ψ.value ((B (fun j => z (I.left j))).residual (fun j => z (I.right j))))
    (b : Fin D → ℤ) (hb : ∀ i, |A.residual b i| ≤ 1 / 3) :
    T.patchValue K = Φ.value (A.residual b) * (B b).patchValue Ψ := by
  have hleft (z : Fin (D + E) → ℤ)
      (hz : Φ.value (A.residual (fun j => z (I.left j))) ≠ 0) :
      (fun j => z (I.left j)) = b :=
    A.integer_unique (by norm_num) (Φ.support _ hz) hb
  by_cases hφ : Φ.value (A.residual b) = 0
  · rw [hφ, zero_mul]
    apply T.patchValue_eq_zero K
    intro z
    rw [hterm]
    by_cases hz : Φ.value (A.residual (fun j => z (I.left j))) = 0
    · rw [hz, zero_mul]
    · rw [hleft z hz, hφ, zero_mul]
  · by_cases hc : ∃ c, Ψ.value ((B b).residual c) ≠ 0
    · obtain ⟨c, hc⟩ := hc
      have hz : K.value (T.residual (I.fill b c)) ≠ 0 := by
        simpa only [hterm, SlotInterleaving.fill_left, SlotInterleaving.fill_right] using
          mul_ne_zero hφ hc
      rw [T.patchValue_eq_of_nonzero K hz, (B b).patchValue_eq_of_nonzero Ψ hc, hterm]
      simp only [SlotInterleaving.fill_left, SlotInterleaving.fill_right]
    · have hc : ∀ c, Ψ.value ((B b).residual c) = 0 := by simpa using hc
      rw [(B b).patchValue_eq_zero Ψ hc, mul_zero]
      apply T.patchValue_eq_zero K
      intro z
      rw [hterm]
      by_cases hz : Φ.value (A.residual (fun j => z (I.left j))) = 0
      · rw [hz, zero_mul]
      · rw [hleft z hz, hc, mul_zero]

theorem factorized_patchValue
    (A : TriangularSlots D) (B : (Fin D → ℤ) → TriangularSlots E)
    (T : TriangularSlots (D + E)) (Φ : PatchKernel D) (Ψ : PatchKernel E)
    (K : PatchKernel (D + E)) (I : SlotInterleaving D E)
    (hterm : ∀ z, K.value (T.residual z) =
      Φ.value (A.residual (fun j => z (I.left j))) *
      Ψ.value ((B (fun j => z (I.left j))).residual (fun j => z (I.right j)))) :
    T.patchValue K = ∑' b, Φ.value (A.residual b) * (B b).patchValue Ψ := by
  classical
  by_cases h : ∃ b, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [A.factorized_patchValue_at_lift B T Φ Ψ K I hterm b
      (fun i => (Φ.support _ hb i).trans (by norm_num))]
    symm
    apply tsum_eq_single b
    intro c hcb
    have hc : Φ.value (A.residual c) = 0 := by
      by_contra hc
      exact hcb (A.contributing_unique Φ hc hb)
    rw [hc, zero_mul]
  · have hzero : ∀ b, Φ.value (A.residual b) = 0 := by simpa using h
    rw [T.patchValue_eq_zero K (fun z => by rw [hterm, hzero, zero_mul])]
    simp only [hzero, zero_mul, tsum_zero]

end Erdos3.TriangularSlots

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Pointwise

variable {σ R : Type*} [CommRing R]

noncomputable def weightedSupportLE (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}

theorem weightedSupportLE_monomial (w : σ → ℕ) (α : σ →₀ ℕ) (r : R) :
    monomial α r ∈ weightedSupportLE w (Finsupp.weight w α) := by
  apply (monomial_mem_restrictSupport R).mpr
  left
  change Finsupp.weight w α ≤ Finsupp.weight w α
  exact le_rfl

theorem weightedSupportLE_mul {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLE w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (hp hβ) (hq hγ))

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_mono {w : σ → ℕ} {d e : ℕ} {p : MvPolynomial σ R}
    (hde : d ≤ e) (hp : p ∈ weightedSupportLE w d) : p ∈ weightedSupportLE w e :=
  fun _ h => (hp h).trans hde

theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))

theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)

theorem weightedSupportLE_pow {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (n : ℕ) :
    p ^ n ∈ weightedSupportLE w (n * d) := by
  induction n with
  | zero => simpa using weightedSupportLE_C w 0 (1 : R)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using weightedSupportLE_mul ih hp

theorem weightedSupportLE_prod {ι : Type*} (s : Finset ι) (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightedSupportLE w (d i)) :
    (∏ i ∈ s, f i) ∈ weightedSupportLE w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSupportLE_C w 0 (1 : R)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedSupportLE_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem weightedSupportLE_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (α : σ →₀ ℕ) (r : R) :
    aeval (R := R) f (monomial α r) ∈ weightedSupportLE v (Finsupp.weight w α) := by
  classical
  rw [aeval_monomial]
  have hprod := weightedSupportLE_prod α.support v (fun i => f i ^ α i)
    (fun i => α i * w i) (fun i _ => weightedSupportLE_pow (hf i) (α i))
  have hweight : (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq, Finsupp.prod] using
    weightedSupportLE_mul (weightedSupportLE_C v 0 r) hprod

theorem weightedSupportLE_aeval (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    aeval (R := R) f p ∈ weightedSupportLE v d := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLE v d).sum_mem
  intro α hα
  exact weightedSupportLE_mono (hp hα) (weightedSupportLE_aeval_monomial w v f hf α _)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def earlierSlot {d : ℕ} (i : Fin d) (j : Fin i.val) : Fin d :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

def patchVariableWeight {σ : Type*} {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    σ ⊕ Fin i.val → ℕ := Sum.elim (fun _ => 1) (fun j => w (earlierSlot i j))

structure PolynomialSlots (σ : Type*) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (patchVariableWeight w i) (w i)

namespace PolynomialSlots

variable {σ : Type*} {d D E : ℕ} {w : Fin d → ℕ}

noncomputable def slots (A : PolynomialSlots σ d w) (t : σ → ℝ) : TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) (by simpa only [Fin.lt_def, earlierSlot] using j.isLt)

end PolynomialSlots

structure PolynomialPatch (σ : Type*) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : PolynomialSlots σ d weight
  kernel : PatchKernel d

namespace PolynomialPatch

variable {σ : Type*} {s d D E : ℕ}

noncomputable def value (A : PolynomialPatch σ s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel

theorem value_mem_Icc (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t ∈ Set.Icc (0 : ℝ) 1 := (A.form.slots t).patchValue_mem_Icc A.kernel

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def ofCoordinates (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) : PolynomialSlots σ d w where
  center i := aeval (fun a => X (Sum.inl a)) (P i)
  degree i := weightedSupportLE_aeval (fun _ : σ => 1) (patchVariableWeight w i)
    (fun a => X (Sum.inl a)) (fun a => weightedSupportLE_X _ (Sum.inl a)) (hP i)

theorem ofCoordinates_center (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i))
    (t : σ → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    ((ofCoordinates P hP).slots t).center x i = aeval t (P i) := by
  simp only [slots, ofCoordinates, MvPolynomial.comp_aeval_apply, aeval_X, Sum.elim_inl]

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

noncomputable def ofCoordinates (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i)
    (hws : ∀ i, w i ≤ s) (hmono : Monotone w) (P : Fin d → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) (Φ : PatchKernel d) :
    PolynomialPatch σ s d where
  weight := w
  weight_pos := hw
  weight_le := hws
  weight_mono := hmono
  form := PolynomialSlots.ofCoordinates P hP
  kernel := Φ

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d n D E : ℕ}

noncomputable def placementSubstitution (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (σ ⊕ Fin k.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a)) (fun j =>
    if h : (f (earlierSlot i j)).val < k.val then X (Sum.inr ⟨_, h⟩) else 0)

theorem placementSubstitution_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (f : Fin d → Fin n) (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d)
    (a : σ ⊕ Fin i.val) :
    placementSubstitution f k i a ∈
      weightedSupportLE (patchVariableWeight v k) (patchVariableWeight w i a) := by
  cases a with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
    simp only [placementSubstitution, Sum.elim_inr]
    split_ifs with h
    · have hX := weightedSupportLE_X (R := ℝ) (patchVariableWeight (σ := σ) v k)
        (Sum.inr (⟨(f (earlierSlot i j)).val, h⟩ : Fin k.val))
      change _ ∈ weightedSupportLE _ (v (f (earlierSlot i j))) at hX
      rw [hweight] at hX
      exact hX
    · exact (weightedSupportLE _ _).zero_mem

noncomputable def placeCenter {w : Fin d → ℕ} (A : PolynomialSlots σ d w)
    (f : Fin d → Fin n) (k : Fin n) (i : Fin d) :
    MvPolynomial (σ ⊕ Fin k.val) ℝ := aeval (placementSubstitution f k i) (A.center i)

theorem placeCenter_degree {w : Fin d → ℕ} {v : Fin n → ℕ}
    (A : PolynomialSlots σ d w) (f : Fin d → Fin n)
    (hweight : ∀ i, v (f i) = w i) (k : Fin n) (i : Fin d) :
    A.placeCenter f k i ∈ weightedSupportLE (patchVariableWeight v k) (w i) :=
  weightedSupportLE_aeval _ _ _ (placementSubstitution_degree f hweight k i) (A.degree i)

theorem placeCenter_eval {w : Fin d → ℕ} (A : PolynomialSlots σ d w)
    (f : Fin d → Fin n) (hf : StrictMono f) (i : Fin d) (t : σ → ℝ) (x : Fin n → ℝ) :
    aeval (Sum.elim t (fun j => x (earlierSlot (f i) j))) (A.placeCenter f (f i) i) =
      (A.slots t).center (fun j => x (f j)) i := by
  simp only [placeCenter, MvPolynomial.comp_aeval_apply, slots]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext a
  cases a with
  | inl a => simp [placementSubstitution]
  | inr j =>
    have h : (f (earlierSlot i j)).val < (f i).val :=
      hf (show earlierSlot i j < i from j.isLt)
    simp only [placementSubstitution, Sum.elim_inr, dif_pos h, aeval_X]
    rfl

end PolynomialSlots

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial

theorem aeval_eq_of_weightedSupport {σ R : Type*} [CommRing R]
    {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (x y : σ → R)
    (hxy : ∀ i, w i ≤ d → x i = y i) : aeval x p = aeval y p := by
  classical
  rw [← p.support_sum_monomial_coeff]
  simp only [map_sum, aeval_monomial]
  apply Finset.sum_congr rfl
  intro α hα
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun z => z ^ α i)
    (hxy i ((Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi)).trans (hp hα)))

def weightedPatchVariableWeight {σ : Type*} {d : ℕ}
    (p : σ → ℕ) (w : Fin d → ℕ) (i : Fin d) : σ ⊕ Fin i.val → ℕ :=
  Sum.elim p (fun j => w (earlierSlot i j))

structure WeightedParameterSlots (σ : Type*) (p : σ → ℕ) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (weightedPatchVariableWeight p w i) (w i)

namespace WeightedParameterSlots

variable {σ : Type*} {p : σ → ℕ} {d : ℕ} {w : Fin d → ℕ}

noncomputable def slots (A : WeightedParameterSlots σ p d w) (t : σ → ℝ) :
    TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) j.isLt

end WeightedParameterSlots

structure WeightedParameterPatch (σ : Type*) (p : σ → ℕ) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : WeightedParameterSlots σ p d weight
  kernel : PatchKernel d

namespace WeightedParameterPatch

variable {σ : Type*} {p : σ → ℕ} {s d : ℕ}

noncomputable def value (A : WeightedParameterPatch σ p s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel

end WeightedParameterPatch

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

def weightedParameters (A : PolynomialPatch σ s d) :
    WeightedParameterPatch σ (fun _ => 1) s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := { center := A.form.center, degree := A.form.degree }
  kernel := A.kernel

@[simp] theorem weightedParameters_value (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.weightedParameters.value t = A.value t := rfl

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace SlotInterleaving

theorem sorted_left_lt_right {D E : ℕ} (w : Fin D → ℕ) (v : Fin E → ℕ)
    (hw : Monotone w) (hv : Monotone v) (i : Fin D) (j : Fin E) (h : w i ≤ v j) :
    (sorted w v hw hv).left i < (sorted w v hw hv).right j := by
  apply stable_sort_symm_lt (Fin.append w v)
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simpa only [Fin.append_left, Fin.append_right] using h

end SlotInterleaving

namespace WeightedParameterSlots

variable {σ : Type*} {D E : ℕ} {w : Fin D → ℕ} {v : Fin E → ℕ}

noncomputable def insertSubstitution (I : SlotInterleaving D E) (k : Fin (D + E))
    (i : Fin E) : (σ ⊕ Fin D) ⊕ Fin i.val → MvPolynomial (σ ⊕ Fin k.val) ℝ :=
  Sum.elim
    (Sum.elim (fun a => X (Sum.inl a))
      (fun j => if h : (I.left j).val < k.val then X (Sum.inr ⟨_, h⟩) else 0))
    (fun j => PolynomialSlots.placementSubstitution I.right k i (Sum.inr j))

theorem insertSubstitution_degree (I : SlotInterleaving D E) (k : Fin (D + E))
    (i : Fin E) (a : (σ ⊕ Fin D) ⊕ Fin i.val) :
    insertSubstitution I k i a ∈ weightedSupportLE (patchVariableWeight (I.fill w v) k)
      (weightedPatchVariableWeight (Sum.elim (fun _ : σ => 1) w) v i a) := by
  rcases a with (a | j) | j
  · exact weightedSupportLE_X _ (Sum.inl a)
  · simp only [insertSubstitution, Sum.elim_inl, Sum.elim_inr]
    split_ifs with h
    · have hX := weightedSupportLE_X (R := ℝ) (patchVariableWeight (σ := σ) (I.fill w v) k)
        (Sum.inr (⟨(I.left j).val, h⟩ : Fin k.val))
      change _ ∈ weightedSupportLE _ (I.fill w v (I.left j)) at hX
      rw [I.fill_left] at hX
      exact hX
    · exact (weightedSupportLE _ _).zero_mem
  · exact PolynomialSlots.placementSubstitution_degree I.right
      (fun j => I.fill_right w v j) k i (Sum.inr j)

noncomputable def insertCenter
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (k : Fin (D + E)) (i : Fin E) :
    MvPolynomial (σ ⊕ Fin k.val) ℝ := aeval (insertSubstitution I k i) (B.center i)

theorem insertCenter_degree
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (k : Fin (D + E)) (i : Fin E) :
    B.insertCenter I k i ∈ weightedSupportLE (patchVariableWeight (I.fill w v) k) (v i) :=
  weightedSupportLE_aeval _ _ _ (insertSubstitution_degree I k i) (B.degree i)

theorem insertCenter_eval
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (hbefore : ∀ j i, w j ≤ v i → I.left j < I.right i)
    (i : Fin E) (t : σ → ℝ) (x : Fin (D + E) → ℝ) :
    aeval (Sum.elim t (fun j => x (earlierSlot (I.right i) j)))
        (B.insertCenter I (I.right i) i) =
      (B.slots (Sum.elim t (fun j => x (I.left j)))).center (fun j => x (I.right j)) i := by
  simp only [insertCenter, MvPolynomial.comp_aeval_apply, slots]
  apply aeval_eq_of_weightedSupport (B.degree i)
  intro a ha
  rcases a with (a | j) | j
  · simp [insertSubstitution]
  · have h : (I.left j).val < (I.right i).val := hbefore j i ha
    simp only [insertSubstitution, Sum.elim_inl, Sum.elim_inr, dif_pos h, aeval_X]
    rfl
  · have h : (I.right (earlierSlot i j)).val < (I.right i).val :=
      I.right_strictMono j.isLt
    simp only [insertSubstitution, Sum.elim_inr, PolynomialSlots.placementSubstitution,
      dif_pos h, aeval_X]
    rfl

end WeightedParameterSlots

namespace PolynomialSlots

variable {σ : Type*} {D E : ℕ} {w : Fin D → ℕ} {v : Fin E → ℕ}

noncomputable def insertLifts (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) : PolynomialSlots σ (D + E) (I.fill w v) where
  center k := Fin.addCases (A.placeCenter I.left k) (B.insertCenter I k) (I.perm k)
  degree k := by
    change Fin.addCases (A.placeCenter I.left k) (B.insertCenter I k) (I.perm k) ∈
      weightedSupportLE (patchVariableWeight (I.fill w v) k) (Fin.append w v (I.perm k))
    generalize I.perm k = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simpa only [Fin.addCases_left, Fin.append_left] using
        A.placeCenter_degree I.left (fun j => I.fill_left w v j) k i
    · simpa only [Fin.addCases_right, Fin.append_right] using B.insertCenter_degree I k i

theorem insertLifts_center_left (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (t : σ → ℝ) (x : Fin (D + E) → ℝ) (i : Fin D) :
    ((A.insertLifts B I).slots t).center x (I.left i) =
      (A.slots t).center (fun j => x (I.left j)) i := by
  change aeval _ (Fin.addCases _ _ (I.perm (I.left i))) = _
  rw [show I.perm (I.left i) = i.castAdd E from I.perm.apply_symm_apply _, Fin.addCases_left]
  exact A.placeCenter_eval I.left I.left_strictMono i t x

theorem insertLifts_center_right (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (hbefore : ∀ j i, w j ≤ v i → I.left j < I.right i)
    (t : σ → ℝ) (x : Fin (D + E) → ℝ) (i : Fin E) :
    ((A.insertLifts B I).slots t).center x (I.right i) =
      (B.slots (Sum.elim t (fun j => x (I.left j)))).center (fun j => x (I.right j)) i := by
  change aeval _ (Fin.addCases _ _ (I.perm (I.right i))) = _
  rw [show I.perm (I.right i) = i.natAdd D from I.perm.apply_symm_apply _, Fin.addCases_right]
  exact B.insertCenter_eval I hbefore i t x

theorem insertLifts_residual_left (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (t : σ → ℝ) (z : Fin (D + E) → ℤ) (i : Fin D) :
    ((A.insertLifts B I).slots t).residual z (I.left i) =
      (A.slots t).residual (fun j => z (I.left j)) i := by
  simp only [TriangularSlots.residual, insertLifts_center_left]

theorem insertLifts_residual_right (A : PolynomialSlots σ D w)
    (B : WeightedParameterSlots (σ ⊕ Fin D) (Sum.elim (fun _ => 1) w) E v)
    (I : SlotInterleaving D E) (hbefore : ∀ j i, w j ≤ v i → I.left j < I.right i)
    (t : σ → ℝ) (z : Fin (D + E) → ℤ) (i : Fin E) :
    ((A.insertLifts B I).slots t).residual z (I.right i) =
      (B.slots (Sum.elim t (fun j => (z (I.left j) : ℝ)))).residual
        (fun j => z (I.right j)) i := by
  simp only [TriangularSlots.residual, insertLifts_center_right A B I hbefore]

end PolynomialSlots
end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace WeightedParameterSlots

variable {σ τ : Type*} {p : σ → ℕ} {q : τ → ℕ} {d : ℕ} {w : Fin d → ℕ}

noncomputable def parameterSubstitution (f : σ → MvPolynomial τ ℝ) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (τ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => aeval (fun b => X (Sum.inl b)) (f a)) (fun j => X (Sum.inr j))

theorem parameterSubstitution_degree (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) (i : Fin d) (a : σ ⊕ Fin i.val) :
    parameterSubstitution f i a ∈ weightedSupportLE (weightedPatchVariableWeight q w i)
      (weightedPatchVariableWeight p w i a) := by
  cases a with
  | inl a =>
    apply weightedSupportLE_aeval q (weightedPatchVariableWeight q w i)
    · intro b
      exact weightedSupportLE_X _ (Sum.inl b)
    · exact hf a
  | inr j => exact weightedSupportLE_X _ (Sum.inr j)

noncomputable def reparam (A : WeightedParameterSlots σ p d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) : WeightedParameterSlots τ q d w where
  center i := aeval (parameterSubstitution f i) (A.center i)
  degree i := weightedSupportLE_aeval _ _ _ (parameterSubstitution_degree f hf i) (A.degree i)

theorem reparam_slots (A : WeightedParameterSlots σ p d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) (t : τ → ℝ) :
    (A.reparam f hf).slots t = A.slots (fun a => aeval t (f a)) := by
  apply TriangularSlots.ext
  intro x i
  simp only [slots, reparam, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext a
  cases a with
  | inl a =>
    simp only [parameterSubstitution, Sum.elim_inl, MvPolynomial.comp_aeval_apply, aeval_X]
  | inr j => simp [parameterSubstitution]

end WeightedParameterSlots

namespace WeightedParameterPatch

variable {σ τ : Type*} {p : σ → ℕ} {q : τ → ℕ} {s d : ℕ}

noncomputable def reparam (A : WeightedParameterPatch σ p s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) : WeightedParameterPatch τ q s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := A.form.reparam f hf
  kernel := A.kernel

theorem reparam_value (A : WeightedParameterPatch σ p s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE q (p a)) (t : τ → ℝ) :
    (A.reparam f hf).value t = A.value (fun a => aeval t (f a)) := by
  change ((A.form.reparam f hf).slots t).patchValue A.kernel = _
  rw [WeightedParameterSlots.reparam_slots]
  rfl

end WeightedParameterPatch
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem le_power_budget {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    p ≤ (p + 2) ^ a := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  calc
    p ≤ p + 2 := by linarith
    _ ≤ (p + 2) ^ a := by simpa only [pow_one] using pow_le_pow_right₀ hbase ha

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem abs_div_sub_div_bound {a b u v r D M E : ℝ} (hr : 0 < r)
    (hu : r ≤ u) (hv : r ≤ v) (hD : 0 ≤ D) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hab : |a - b| ≤ D) (hb : |b| ≤ M) (huv : |u - v| ≤ E) :
    |a / u - b / v| ≤ D / r + M * E / (r * r) := by
  have hu0 : 0 < u := hr.trans_le hu
  have hv0 : 0 < v := hr.trans_le hv
  have heq : a / u - b / v = (a - b) / u + b * (v - u) / (u * v) := by
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / u| + |b * (v - u) / (u * v)| := abs_add_le _ _
    _ = |a - b| / u + |b| * |u - v| / (u * v) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
    _ ≤ D / r + M * E / (r * r) :=
      add_le_add (div_le_div₀ hD hab hr hu)
        (div_le_div₀ (mul_nonneg hM hE) (mul_le_mul hb huv (abs_nonneg _) hM)
          (mul_pos hr hr) (mul_le_mul hu hv hr.le hu0.le))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def uniformIntervalGrid (B : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  -B + (2 * B / N) * k

theorem exists_uniformIntervalGrid_approx {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 0 < N)
    (x : ℝ) (hx : |x| ≤ B) :
    ∃ k : Fin (N + 1), |x - uniformIntervalGrid B N k| ≤ 2 * B / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := 2 * B / N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  let q : ℝ := (x + B) / δ
  have hq0 : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hx).1]) hδ.le
  have hqN : q ≤ N := by
    apply (div_le_iff₀ hδ).mpr
    linarith [(abs_le.mp hx).2]
  let k : Fin (N + 1) := ⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hqN)⟩
  refine ⟨k, ?_⟩
  have hq : δ * q = x + B := by dsimp [q]; field_simp
  have heq : x - uniformIntervalGrid B N k = δ * (q - ⌊q⌋₊) := by
    change x - (-B + δ * (⌊q⌋₊ : ℝ)) = _
    rw [mul_sub, hq]
    ring
  rw [heq, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (Nat.abs_sub_floor_le hq0) hδ.le).trans_eq (mul_one δ)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

noncomputable def boxCoverMeshCount (B : ℝ) (K : ℝ≥0) (ε : ℝ) : ℕ :=
  ⌈2 * B * K / ε⌉₊ + 1

theorem boxCoverMeshCount_pos (B : ℝ) (K : ℝ≥0) (ε : ℝ) : 0 < boxCoverMeshCount B K ε := by
  unfold boxCoverMeshCount
  omega

theorem boxCoverMeshCount_error {B ε : ℝ} (K : ℝ≥0) (hε : 0 < ε) :
    K * (2 * B / boxCoverMeshCount B K ε) ≤ ε := by
  have hN : (0 : ℝ) < boxCoverMeshCount B K ε := by exact_mod_cast boxCoverMeshCount_pos B K ε
  have hceil : 2 * B * K / ε ≤ (boxCoverMeshCount B K ε : ℝ) := by
    exact (Nat.le_ceil _).trans (by unfold boxCoverMeshCount; push_cast; linarith)
  have hm := (div_le_iff₀ hε).mp hceil
  rw [← mul_div_assoc, div_le_iff₀ hN]
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def metricTent (c : X) (r : ℝ) (x : X) : ℝ := max 0 (2 * r - dist x c)

theorem metricTent_nonneg (c : X) (r : ℝ) (x : X) : 0 ≤ metricTent c r x := le_max_left _ _

theorem metricTent_le (c : X) {r : ℝ} (hr : 0 ≤ r) (x : X) : metricTent c r x ≤ 2 * r :=
  max_le (by linarith) (by linarith [dist_nonneg (x := x) (y := c)])

theorem metricTent_zero_of_far (c x : X) {r : ℝ} (hx : 2 * r ≤ dist x c) : metricTent c r x = 0 := by
  exact max_eq_left (by linarith)

theorem abs_metricTent_sub_le (c : X) (r : ℝ) (x y : X) :
    |metricTent c r x - metricTent c r y| ≤ dist x y := by
  calc
    _ = |max (2 * r - dist x c) 0 - max (2 * r - dist y c) 0| := by
      simp only [metricTent, max_comm]
    _ ≤ |(2 * r - dist x c) - (2 * r - dist y c)| := abs_max_sub_max_le_abs _ _ _
    _ = |dist x c - dist y c| := by
      rw [show (2 * r - dist x c) - (2 * r - dist y c) = -(dist x c - dist y c) by ring, abs_neg]
    _ ≤ dist x y := abs_dist_sub_le x y c

variable {ι : Type*} [Fintype ι]

noncomputable def metricTentSum (c : ι → X) (r : ℝ) (x : X) : ℝ := ∑ i, metricTent (c i) r x

theorem abs_metricTentSum_sub_le (c : ι → X) (r : ℝ) (x y : X) :
    |metricTentSum c r x - metricTentSum c r y| ≤ Fintype.card ι * dist x y := by
  unfold metricTentSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |metricTent (c i) r x - metricTent (c i) r y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, dist x y := Finset.sum_le_sum fun i _ => abs_metricTent_sub_le (c i) r x y
    _ = _ := by simp

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem exists_natPolynomial_eval_budget (P : Polynomial ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + N) ^ N := by
  let N := P.eval 1 + P.natDegree + 2
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro p hp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have ht : 1 ≤ p + N := by linarith
  have hcoeff : ((P.eval 1 : ℕ) : ℝ) ≤ p + N := by
    have h : P.eval 1 ≤ N := by dsimp [N]; omega
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left hp)
  have hsum : (∑ n ∈ P.support, (P.coeff n : ℝ)) = ((P.eval 1 : ℕ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one, Nat.cast_sum]
  calc
    P.eval₂ (Nat.castRingHom ℝ) p = ∑ n ∈ P.support, (P.coeff n : ℝ) * p ^ n := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    _ ≤ ∑ n ∈ P.support, (P.coeff n : ℝ) * (p + N) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (pow_le_pow_left₀ hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) n).trans
      exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp n hn)
    _ = ((P.eval 1 : ℕ) : ℝ) * (p + N) ^ P.natDegree := by rw [← Finset.sum_mul, hsum]
    _ ≤ (p + N) * (p + N) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
    _ = (p + N) ^ (P.natDegree + 1) := (pow_succ' _ _).symm
    _ ≤ (p + N) ^ N := pow_le_pow_right₀ ht (by dsimp [N]; omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def integerAbsInterval (B : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊B⌋) ⌊B⌋

theorem mem_integerAbsInterval (B : ℝ) (z : ℤ) :
    z ∈ integerAbsInterval B ↔ |(z : ℝ)| ≤ B := by
  rw [integerAbsInterval, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn : -z ≤ ⌊B⌋ := by omega
    have hn' := Int.le_floor.mp hn
    have hp := Int.le_floor.mp hhi
    push_cast at hn'
    exact ⟨by linarith, hp⟩
  · rintro ⟨hlo, hhi⟩
    have hn : (-z : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr hhi⟩

theorem integerAbsInterval_card_le (B : ℝ) (hB : 0 ≤ B) :
    ((integerAbsInterval B).card : ℝ) ≤ 2 * B + 1 := by
  have hf : (0 : ℤ) ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hc : ((integerAbsInterval B).card : ℤ) = 2 * ⌊B⌋ + 1 := by
    rw [integerAbsInterval, Int.card_Icc]
    omega
  have hc' : ((integerAbsInterval B).card : ℝ) = 2 * (⌊B⌋ : ℝ) + 1 := by
    exact_mod_cast hc
  rw [hc']
  linarith [Int.floor_le B]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem cyclic_representative_add {N : ℕ} [NeZero N] (h x : ZMod N) :
    ((h + x).val : ℤ) = (x.val : ℤ) + h.val -
      if N - h.val ≤ x.val then (N : ℤ) else 0 := by
  have hh := h.val_lt
  by_cases hw : N - h.val ≤ x.val
  · have he := ZMod.val_add_val_of_le (a := h) (b := x) (by omega)
    rw [if_pos hw]
    omega
  · have he := ZMod.val_add_of_lt (a := h) (b := x) (by omega)
    rw [if_neg hw]
    omega

end Erdos3

end

section

namespace Erdos3

noncomputable def cyclicCutNeighborhood (N : ℕ) [NeZero N] (a : ℤ) (δ : ℝ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter (fun x => |(x.val : ℝ) - a| ≤ δ)

theorem mem_cyclicCutNeighborhood (N : ℕ) [NeZero N] (a : ℤ) (δ : ℝ) (x : ZMod N) :
    x ∈ cyclicCutNeighborhood N a δ ↔ |(x.val : ℝ) - a| ≤ δ := by
  classical
  simp only [cyclicCutNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cyclicCutNeighborhood_card_le (N : ℕ) [NeZero N] (a : ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((cyclicCutNeighborhood N a δ).card : ℝ) ≤ 2 * δ + 1 := by
  have hcard : (cyclicCutNeighborhood N a δ).card ≤ (integerAbsInterval δ).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod N => (x.val : ℤ) - a)
    · intro x hx
      change (x.val : ℤ) - a ∈ integerAbsInterval δ
      rw [mem_integerAbsInterval]
      simpa only [Int.cast_sub, Int.cast_natCast] using (mem_cyclicCutNeighborhood N a δ x).mp hx
    · intro x _ y _ hxy
      apply ZMod.val_injective N
      have hv : (x.val : ℤ) = (y.val : ℤ) := by dsimp only at hxy; omega
      exact_mod_cast hv
  exact (Nat.cast_le.mpr hcard).trans (integerAbsInterval_card_le δ hδ)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def linearCutoff (a : ℝ) (h : ℝ≥0) (t : ℝ) : ℝ :=
  max 0 (min 1 ((a + (h : ℝ) - t) / h))

theorem linearCutoff_range (a : ℝ) (h : ℝ≥0) (t : ℝ) :
    0 ≤ linearCutoff a h t ∧ linearCutoff a h t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem linearCutoff_eq_one (a : ℝ) (h : ℝ≥0) (hh : 0 < h) {t : ℝ} (ht : t ≤ a) :
    linearCutoff a h t = 1 := by
  have hhR : (0 : ℝ) < h := hh
  have hfrac : (1 : ℝ) ≤ (a + (h : ℝ) - t) / h := (le_div_iff₀ hhR).mpr (by linarith)
  simp only [linearCutoff, min_eq_left hfrac, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem linearCutoff_eq_zero (a : ℝ) (h : ℝ≥0) {t : ℝ} (ht : a + (h : ℝ) ≤ t) :
    linearCutoff a h t = 0 := by
  have hfrac : (a + (h : ℝ) - t) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h.coe_nonneg
  exact max_eq_left ((min_le_right _ _).trans hfrac)

theorem linearCutoff_lipschitz (a : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    LipschitzWith h⁻¹ (linearCutoff a h) := by
  have hhR : (0 : ℝ) < h := hh
  have haff : LipschitzWith h⁻¹ (fun t : ℝ => (a + (h : ℝ) - t) / h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← sub_div]
    have heq : (a + (h : ℝ) - x) - (a + (h : ℝ) - y) = -(x - y) := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos hhR]
    simp only [NNReal.coe_inv]
    exact le_of_eq (by ring)
  exact (haff.const_min 1).const_max 0

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem abs_sub_le_of_circle_dist_on_interior {x y η δ : ℝ}
    (hx : η ≤ x ∧ x ≤ 1 - η) (hy : η ≤ y ∧ y ≤ 1 - η)
    (hδ : δ < 2 * η) (hdist : dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ δ) :
    |x - y| ≤ δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
  have hxy : |x - y| ≤ 1 - 2 * η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |(round (x - y) : ℝ)| ≤ |x - y - (round (x - y) : ℝ)| + |x - y| := by
    calc
      _ = |((round (x - y) : ℝ) - (x - y)) + (x - y)| := by ring_nf
      _ ≤ |(round (x - y) : ℝ) - (x - y)| + |x - y| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (round (x - y) : ℝ) (x - y)]
  have hzlt : |(round (x - y) : ℝ)| < 1 := by linarith
  have hzlo : (-1 : ℤ) < round (x - y) := by exact_mod_cast (abs_lt.mp hzlt).1
  have hzhi : round (x - y) < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hzlt).2
  have hz0 : round (x - y) = 0 := by omega
  simpa only [hz0, Int.cast_zero, sub_zero] using hdist

theorem same_side_of_cut_of_small_displacement {x y c ρ : ℝ}
    (hxy : |x - y| ≤ ρ) (hgap : ρ < |x - c|) : (c ≤ x ↔ c ≤ y) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hxy
  by_cases hcx : c ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hcx)] at hgap
    have hcy : c ≤ y := by linarith
    simp only [hcx, hcy]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hcx))] at hgap
    have hcy : ¬c ≤ y := by linarith
    simp only [hcx, hcy]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem abs_sub_positive_sum_le {A : Type*} [Fintype A]
    (w c : A → ℝ) (t error : ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (herr : ∀ a, 0 < w a → |t - c a| ≤ error) :
    |t - ∑ a, w a * c a| ≤ error := by
  have hid : t - ∑ a, w a * c a = ∑ a, w a * (t - c a) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hid]
  calc
    _ ≤ ∑ a, |w a * (t - c a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, w a * error := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (hw a)]
      rcases (hw a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (herr a ha) (hw a)
    _ = error := by rw [← Finset.sum_mul, hsum, one_mul]

theorem sum_pair_partition_weights {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) :
    (∑ ij : I × J, a ij.1 * b ij.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hb, mul_one]
  exact ha

end Erdos3

end

section

namespace Erdos3

theorem abs_sub_le_of_circle_dist_from_interior_center {x c δ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (x : UnitAddCircle) (c : UnitAddCircle) ≤ δ) :
    |x - c| ≤ δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
  have hxc : |x - c| < 1 - δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : |(round (x - c) : ℝ)| ≤ |x - c - (round (x - c) : ℝ)| + |x - c| := by
    calc
      _ = |((round (x - c) : ℝ) - (x - c)) + (x - c)| := by ring_nf
      _ ≤ |(round (x - c) : ℝ) - (x - c)| + |x - c| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (round (x - c) : ℝ) (x - c)]
  have hzlt : |(round (x - c) : ℝ)| < 1 := by linarith
  have hzlo : (-1 : ℤ) < round (x - c) := by exact_mod_cast (abs_lt.mp hzlt).1
  have hzhi : round (x - c) < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hzlt).2
  have hz0 : round (x - c) = 0 := by omega
  simpa only [hz0, Int.cast_zero, sub_zero] using hdist

theorem residue_fraction_mem_unit_interval {N : ℕ} [NeZero N] (x : ZMod N) :
    0 ≤ (x.val : ℝ) / N ∧ (x.val : ℝ) / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast x.val_lt.le)⟩

theorem residue_fraction_close_to_interior_center {N : ℕ} [NeZero N]
    (x : ZMod N) {c δ : ℝ} (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (ZMod.toAddCircle x) (c : UnitAddCircle) ≤ δ) :
    |(x.val : ℝ) / N - c| ≤ δ := by
  rw [ZMod.toAddCircle_apply] at hdist
  exact abs_sub_le_of_circle_dist_from_interior_center (residue_fraction_mem_unit_interval x) hc hdist

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

def frozenRealSection {Z Ξ : Type*} (F : Z → Ξ → ℝ) (a : Option Ξ) (z : Z) : ℝ :=
  a.elim 0 (F z)

theorem frozenRealSection_unit_interval {Z Ξ : Type*} (F : Z → Ξ → ℝ)
    (hF : ∀ z a, 0 ≤ F z a ∧ F z a ≤ 1) (a : Option Ξ) (z : Z) :
    0 ≤ frozenRealSection F a z ∧ frozenRealSection F a z ≤ 1 := by
  cases a with
  | none => simp [frozenRealSection]
  | some a => exact hF z a

noncomputable def positiveCellParameter {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A) : Option Ξ := by
  classical
  exact if h : ∃ x, x ∉ E ∧ 0 < w a x then some (xi h.choose) else none

theorem positiveCellParameter_of_empty {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A)
    (h : ¬∃ x, x ∉ E ∧ 0 < w a x) : positiveCellParameter w E xi a = none := by
  simp [positiveCellParameter, h]

theorem positiveCellParameter_of_positive {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A)
    {x : X} (hx : x ∉ E) (hpos : 0 < w a x) :
    ∃ y, y ∉ E ∧ 0 < w a y ∧ positiveCellParameter w E xi a = some (xi y) := by
  classical
  unfold positiveCellParameter
  split_ifs with h
  · exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact (h ⟨x, hx, hpos⟩).elim

theorem positive_discretization_error {A X Z Ξ : Type*} [Fintype A] [PseudoMetricSpace Ξ]
    (w : A → X → ℝ) (E : Set X) (z : X → Z) (xi : X → Ξ)
    (F : Z → Ξ → ℝ) (T : X → ℝ) {L : ℝ≥0} {rho : ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (hsum : ∀ x, ∑ a, w a x = 1)
    (hT : ∀ x, x ∉ E → T x = F (z x) (xi x))
    (hLip : ∀ q, LipschitzWith L (F q))
    (hdiam : ∀ a x y, x ∉ E → y ∉ E → 0 < w a x → 0 < w a y →
      dist (xi x) (xi y) ≤ rho) (x : X) (hx : x ∉ E) :
    |T x - ∑ a, w a x * frozenRealSection F (positiveCellParameter w E xi a) (z x)| ≤ L * rho := by
  apply abs_sub_positive_sum_le (fun a => w a x) _ _ _ (fun a => hw a x) (hsum x)
  intro a ha
  obtain ⟨y, hy, hwy, heq⟩ := positiveCellParameter_of_positive w E xi a hx ha
  rw [heq, hT x hx]
  change |F (z x) (xi x) - F (z x) (xi y)| ≤ (L : ℝ) * rho
  simpa only [Real.dist_eq] using (hLip (z x)).dist_le_mul_of_le (hdiam a x y hx hy ha hwy)

theorem exists_positive_shift_discretization
    {I J G Ξ : Type*} [Fintype I] [Fintype J] [Add G] [PseudoMetricSpace Ξ]
    {Z : G → Type*}
    (A : I → G → ℝ) (B : J → G → ℝ) (E : G → Set G)
    (z : ∀ h, G → Z h) (xi : G → G → Ξ) (F : ∀ h, Z h → Ξ → ℝ) (T : G → G → ℝ)
    {L : ℝ≥0} {rho : ℝ}
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hT : ∀ h n, n ∉ E h → T h n = F h (z h n) (xi h n))
    (hLip : ∀ h q, LipschitzWith L (F h q))
    (hdiam : ∀ i j h n n', n ∉ E h → n' ∉ E h →
      0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) →
      dist (xi h n) (xi h n') ≤ rho) :
    ∃ a : I → J → G → Option Ξ,
      (∀ i j h, (¬∃ n, n ∉ E h ∧ 0 < A i n * B j (n + h)) → a i j h = none) ∧
      ∀ h n, n ∉ E h →
        |T h n - ∑ i, ∑ j, A i n * B j (n + h) * frozenRealSection (F h) (a i j h) (z h n)|
          ≤ L * rho := by
  classical
  let w : G → I × J → G → ℝ := fun h ij n => A ij.1 n * B ij.2 (n + h)
  let a : I → J → G → Option Ξ := fun i j h => positiveCellParameter (w h) (E h) (xi h) (i, j)
  refine ⟨a, ?_, ?_⟩
  · intro i j h hempty
    exact positiveCellParameter_of_empty (w h) (E h) (xi h) (i, j) hempty
  · intro h n hn
    have he := positive_discretization_error (w h) (E h) (z h) (xi h) (F h) (T h)
      (fun ij n => mul_nonneg (hA ij.1 n) (hB ij.2 (n + h)))
      (fun n => sum_pair_partition_weights (fun i => A i n) (fun j => B j (n + h))
        (hAsum n) (hBsum (n + h))) (hT h) (hLip h)
      (fun ij n n' => hdiam ij.1 ij.2 h n n') n hn
    simpa only [Fintype.sum_prod_type, w, a] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem positive_partition_sum_unit_interval {I : Type*} [Fintype I]
    (w c : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    0 ≤ ∑ i, w i * c i ∧ ∑ i, w i * c i ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hc i).1), ?_⟩
  calc
    _ ≤ ∑ i, w i := Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (hc i).2)
    _ = 1 := hsum

theorem expect_abs_le_of_exceptional_set {X : Type*} [Fintype X] [Nonempty X]
    (E : Finset X) (f : X → ℝ) {M ε : ℝ} (hε : 0 ≤ ε)
    (hcap : ∀ x, |f x| ≤ M) (hgood : ∀ x, x ∉ E → |f x| ≤ ε) :
    (𝔼 x, |f x|) ≤ ε + M * (E.card : ℝ) / Fintype.card X := by
  classical
  have hbound (x : X) : |f x| ≤ ε + if x ∈ E then M else 0 := by
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte]
      exact (hcap x).trans (le_add_of_nonneg_left hε)
    · simpa only [hx, ↓reduceIte, add_zero] using hgood x hx
  calc
    _ ≤ (𝔼 x : X, (ε + if x ∈ E then M else 0)) := Finset.expect_le_expect (fun x _ => hbound x)
    _ = ε + M * (E.card : ℝ) / Fintype.card X := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, mul_comm]

theorem positive_partition_approximation_mean_error {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (E : Finset X) (w c : I → X → ℝ) (T : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ x, ∑ i, w i x = 1)
    (hc : ∀ i x, 0 ≤ c i x ∧ c i x ≤ 1) (hT : ∀ x, 0 ≤ T x ∧ T x ≤ 1)
    (hgood : ∀ x, x ∉ E → |T x - ∑ i, w i x * c i x| ≤ ε) :
    (𝔼 x, |T x - ∑ i, w i x * c i x|) ≤ ε + (E.card : ℝ) / Fintype.card X := by
  have hcap (x : X) : |T x - ∑ i, w i x * c i x| ≤ 1 := by
    have hc' := positive_partition_sum_unit_interval (fun i => w i x) (fun i => c i x)
      (fun i => hw i x) (hsum x) (fun i => hc i x)
    exact abs_le.mpr ⟨by linarith [(hT x).1], by linarith [(hT x).2]⟩
  simpa only [one_mul] using expect_abs_le_of_exceptional_set E _ hε hcap hgood

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem cellwise_positive_discretization_error {A X Z Ξ : Type*} [Fintype A] [PseudoMetricSpace Ξ]
    (w : A → X → ℝ) (E : Set X) (z : X → Z) (xi : X → Ξ)
    (F : A → Z → Ξ → ℝ) (T : X → ℝ) {L : ℝ≥0} {rho delta : ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (hsum : ∀ x, ∑ a, w a x = 1)
    (hT : ∀ a x, x ∉ E → 0 < w a x → |T x - F a (z x) (xi x)| ≤ delta)
    (hLip : ∀ a q, LipschitzWith L (F a q))
    (hdiam : ∀ a x y, x ∉ E → y ∉ E → 0 < w a x → 0 < w a y →
      dist (xi x) (xi y) ≤ rho) (x : X) (hx : x ∉ E) :
    |T x - ∑ a, w a x * frozenRealSection (F a) (positiveCellParameter w E xi a) (z x)| ≤
      delta + L * rho := by
  apply abs_sub_positive_sum_le (fun a => w a x) _ _ _ (fun a => hw a x) (hsum x)
  intro a ha
  obtain ⟨y, hy, hwy, heq⟩ := positiveCellParameter_of_positive w E xi a hx ha
  rw [heq]
  change |T x - F a (z x) (xi y)| ≤ delta + (L : ℝ) * rho
  apply (abs_sub_le (T x) (F a (z x) (xi x)) (F a (z x) (xi y))).trans
  apply add_le_add (hT a x hx ha)
  simpa only [Real.dist_eq] using (hLip a (z x)).dist_le_mul_of_le (hdiam a x y hx hy ha hwy)

theorem exists_cellwise_positive_shift_discretization
    {I J G Ξ : Type*} [Fintype I] [Fintype J] [Add G] [PseudoMetricSpace Ξ]
    {Z : G → Type*} (A : I → G → ℝ) (B : J → G → ℝ) (E : G → Set G)
    (z : ∀ h, G → Z h) (xi : G → G → Ξ) (F : I → ∀ h, Z h → Ξ → ℝ) (T : G → G → ℝ)
    {L : ℝ≥0} {rho delta : ℝ}
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hT : ∀ i h n, n ∉ E h → 0 < A i n → |T h n - F i h (z h n) (xi h n)| ≤ delta)
    (hLip : ∀ i h q, LipschitzWith L (F i h q))
    (hdiam : ∀ i j h n n', n ∉ E h → n' ∉ E h →
      0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) →
      dist (xi h n) (xi h n') ≤ rho) :
    ∃ a : I → J → G → Option Ξ,
      (∀ i j h, (¬∃ n, n ∉ E h ∧ 0 < A i n * B j (n + h)) → a i j h = none) ∧
      ∀ h n, n ∉ E h →
        |T h n - ∑ i, ∑ j, A i n * B j (n + h) * frozenRealSection (F i h) (a i j h) (z h n)| ≤
          delta + L * rho := by
  classical
  let w : G → I × J → G → ℝ := fun h ij n => A ij.1 n * B ij.2 (n + h)
  let a : I → J → G → Option Ξ := fun i j h => positiveCellParameter (w h) (E h) (xi h) (i, j)
  refine ⟨a, ?_, ?_⟩
  · intro i j h hempty
    exact positiveCellParameter_of_empty (w h) (E h) (xi h) (i, j) hempty
  · intro h n hn
    have herror (ij : I × J) (x : G) (hx : x ∉ E h) (hpos : 0 < w h ij x) :
        |T h x - F ij.1 h (z h x) (xi h x)| ≤ delta := by
      apply hT ij.1 h x hx
      by_contra hnot
      exact not_le_of_gt hpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot) (hB ij.2 (x + h)))
    have he := cellwise_positive_discretization_error (w h) (E h) (z h) (xi h)
      (fun ij => F ij.1 h) (T h)
      (fun ij n => mul_nonneg (hA ij.1 n) (hB ij.2 (n + h)))
      (fun n => sum_pair_partition_weights (fun i => A i n) (fun j => B j (n + h))
        (hAsum n) (hBsum (n + h))) herror (fun ij => hLip ij.1 h)
      (fun ij n n' => hdiam ij.1 ij.2 h n n') n hn
    simpa only [Fintype.sum_prod_type, w, a] using he

end Erdos3

end

section

namespace Erdos3

noncomputable def cyclicWrapExceptional {N : ℕ} [NeZero N] (h : ZMod N) (ρ : ℝ) : Finset (ZMod N) :=
  cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ) ∪
    cyclicCutNeighborhood N ((N - h.val : ℕ) : ℤ) (N * ρ)

theorem cyclicWrapExceptional_card_le {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ((cyclicWrapExceptional h ρ).card : ℝ) ≤ 6 * N * ρ + 3 := by
  have hδ : 0 ≤ (N : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have h0 := cyclicCutNeighborhood_card_le N 0 hδ
  have hN := cyclicCutNeighborhood_card_le N N hδ
  have hw := cyclicCutNeighborhood_card_le N ((N - h.val : ℕ) : ℤ) hδ
  have hu := Finset.card_union_le (cyclicCutNeighborhood N 0 (N * ρ))
    (cyclicCutNeighborhood N N (N * ρ))
  have hv := Finset.card_union_le
    (cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ))
    (cyclicCutNeighborhood N ((N - h.val : ℕ) : ℤ) (N * ρ))
  have hu' : ((cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ)).card : ℝ) ≤
      (cyclicCutNeighborhood N 0 (N * ρ)).card + (cyclicCutNeighborhood N N (N * ρ)).card := by
    exact_mod_cast hu
  have hv' : ((cyclicWrapExceptional h ρ).card : ℝ) ≤
      (cyclicCutNeighborhood N 0 (N * ρ) ∪ cyclicCutNeighborhood N N (N * ρ)).card +
        (cyclicCutNeighborhood N ((N - h.val : ℕ) : ℤ) (N * ρ)).card := by
    exact_mod_cast hv
  linarith

theorem cyclicWrapExceptional_density_le {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ((cyclicWrapExceptional h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    _ ≤ (6 * (N : ℝ) * ρ + 3) / N :=
      div_le_div_of_nonneg_right (cyclicWrapExceptional_card_le h hρ) (Nat.cast_nonneg _)
    _ = _ := by field_simp

theorem outside_cyclicWrapExceptional {N : ℕ} [NeZero N] (h x : ZMod N) {ρ : ℝ}
    (hx : x ∉ cyclicWrapExceptional h ρ) :
    ρ < (x.val : ℝ) / N ∧ (x.val : ℝ) / N < 1 - ρ ∧
      (N : ℝ) * ρ < |(x.val : ℝ) - ((N - h.val : ℕ) : ℝ)| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxN : (x.val : ℝ) < N := Nat.cast_lt.mpr x.val_lt
  simp only [cyclicWrapExceptional, Finset.mem_union, not_or, mem_cyclicCutNeighborhood] at hx
  have h0 : (N : ℝ) * ρ < (x.val : ℝ) := by
    simpa only [Int.cast_zero, sub_zero,
      abs_of_nonneg (show (0 : ℝ) ≤ x.val from Nat.cast_nonneg _)] using lt_of_not_ge hx.1.1
  have h1 : (N : ℝ) * ρ < (N : ℝ) - x.val := by
    simpa only [Int.cast_natCast, abs_of_neg (sub_neg.mpr hxN), neg_sub] using lt_of_not_ge hx.1.2
  refine ⟨(lt_div_iff₀ hN).mpr (by nlinarith), (div_lt_iff₀ hN).mpr (by nlinarith), ?_⟩
  simpa only [Int.cast_natCast] using lt_of_not_ge hx.2

end Erdos3

end

section

namespace Erdos3

theorem good_circle_observations_control_representatives {N : ℕ} [NeZero N]
    (h x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    |(x.val : ℝ) / N - (y.val : ℝ) / N| ≤ ρ := by
  have hx' := outside_cyclicWrapExceptional h x hx
  have hy' := outside_cyclicWrapExceptional h y hy
  apply abs_sub_le_of_circle_dist_on_interior ⟨hx'.1.le, hx'.2.1.le⟩ ⟨hy'.1.le, hy'.2.1.le⟩
    (by linarith)
  simpa only [ZMod.toAddCircle_apply] using hdist

theorem cyclic_wrap_branch_eq_of_good_circle {N : ℕ} [NeZero N]
    (h x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    (N - h.val ≤ x.val ↔ N - h.val ≤ y.val) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd := good_circle_observations_control_representatives h x y hρ hx hy hdist
  rw [← sub_div, abs_div, abs_of_pos hN] at hd
  have hdiff : |(x.val : ℝ) - y.val| ≤ (N : ℝ) * ρ := by
    have h := (div_le_iff₀ hN).mp hd
    nlinarith
  have hgap := (outside_cyclicWrapExceptional h x hx).2.2
  have hb := same_side_of_cut_of_small_displacement hdiff hgap
  exact_mod_cast hb

theorem cyclic_representative_difference_of_good_circle {N : ℕ} [NeZero N]
    (h x y : ZMod N) {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hdist : dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) :
    ((h + x).val : ℤ) - ((h + y).val : ℤ) = (x.val : ℤ) - (y.val : ℤ) := by
  have hb := cyclic_wrap_branch_eq_of_good_circle h x y hρ hx hy hdist
  rw [cyclic_representative_add h x, cyclic_representative_add h y]
  simp only [← hb]
  ring

end Erdos3

end

section

namespace Erdos3

theorem cyclicCutNeighborhood_mono (N : ℕ) [NeZero N] (a : ℤ)
    {ρ δ : ℝ} (h : ρ ≤ δ) : cyclicCutNeighborhood N a ρ ⊆ cyclicCutNeighborhood N a δ := by
  intro x hx
  exact (mem_cyclicCutNeighborhood N a δ x).mpr
    (((mem_cyclicCutNeighborhood N a ρ x).mp hx).trans h)

theorem cyclicWrapExceptional_mono {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ δ : ℝ} (hscale : ρ ≤ δ) : cyclicWrapExceptional h ρ ⊆ cyclicWrapExceptional h δ := by
  have hmul := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  exact Finset.union_subset_union
    (Finset.union_subset_union (cyclicCutNeighborhood_mono N 0 hmul)
      (cyclicCutNeighborhood_mono N N hmul))
    (cyclicCutNeighborhood_mono N ((N - h.val : ℕ) : ℤ) hmul)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def interiorIntervalCutoff (eta : ℝ≥0) (x : ℝ) : ℝ :=
  linearCutoff (1 / 2 - 2 * eta) eta |x - 1 / 2|

theorem interiorIntervalCutoff_range (eta : ℝ≥0) (x : ℝ) :
    0 ≤ interiorIntervalCutoff eta x ∧ interiorIntervalCutoff eta x ≤ 1 :=
  linearCutoff_range _ _ _

theorem interiorIntervalCutoff_one (eta : ℝ≥0) (heta : 0 < eta) {x : ℝ}
    (hx : 2 * (eta : ℝ) ≤ x ∧ x ≤ 1 - 2 * eta) : interiorIntervalCutoff eta x = 1 := by
  apply linearCutoff_eq_one _ _ heta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem interiorIntervalCutoff_support (eta : ℝ≥0) {x : ℝ}
    (hx : interiorIntervalCutoff eta x ≠ 0) : (eta : ℝ) < x ∧ x < 1 - eta := by
  have h : |x - 1 / 2| < 1 / 2 - eta := by
    by_contra h
    apply hx
    exact linearCutoff_eq_zero _ _ (by linarith [le_of_not_gt h])
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

theorem interiorIntervalCutoff_lipschitz (eta : ℝ≥0) (heta : 0 < eta) :
    LipschitzWith eta⁻¹ (interiorIntervalCutoff eta) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply ((linearCutoff_lipschitz _ eta heta).dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right]; rfl)

theorem interiorIntervalCutoff_cyclic_loss {N : ℕ} [NeZero N]
    (eta : ℝ≥0) (heta : 0 < eta) :
    (𝔼 x : ZMod N, |1 - interiorIntervalCutoff eta ((x.val : ℝ) / N)|) ≤
      12 * (eta : ℝ) + 3 / N := by
  let E := cyclicWrapExceptional (0 : ZMod N) (2 * eta)
  have hcap (x : ZMod N) : |1 - interiorIntervalCutoff eta ((x.val : ℝ) / N)| ≤ 1 := by
    have h := interiorIntervalCutoff_range eta ((x.val : ℝ) / N)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgood (x : ZMod N) (hx : x ∉ E) :
      |1 - interiorIntervalCutoff eta ((x.val : ℝ) / N)| ≤ 0 := by
    obtain ⟨h0, h1, _⟩ := outside_cyclicWrapExceptional (0 : ZMod N) x hx
    rw [interiorIntervalCutoff_one eta heta ⟨h0.le, h1.le⟩]
    norm_num
  have h := expect_abs_le_of_exceptional_set E _ (by norm_num : (0 : ℝ) ≤ 0) hcap hgood
  simp only [zero_add, one_mul, ZMod.card] at h
  apply h.trans
  calc
    _ ≤ 6 * (2 * (eta : ℝ)) + 3 / N :=
      cyclicWrapExceptional_density_le (0 : ZMod N) (show 0 ≤ 2 * (eta : ℝ) by positivity)
    _ = _ := by ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem bounded_cutoff_score_lower {X : Type*} [Fintype X]
    (f b : X → ℝ) {M epsilon sigma : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) (hb : (𝔼 x, |1 - b x|) ≤ epsilon)
    (hscore : sigma ≤ 𝔼 x, f x) :
    sigma - M * epsilon ≤ 𝔼 x, f x * b x := by
  have hloss : (𝔼 x, f x * (1 - b x)) ≤ M * epsilon := by
    calc
      _ ≤ 𝔼 x, M * |1 - b x| := by
        apply Finset.expect_le_expect
        intro x _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _))
      _ = M * (𝔼 x, |1 - b x|) := (Finset.mul_expect ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hM
  have he : (𝔼 x, f x) = (𝔼 x, f x * b x) + (𝔼 x, f x * (1 - b x)) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro x _
    ring
  linarith

theorem interiorIntervalCutoff_score {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (eta : ℝ≥0) (heta : 0 < eta) (hwidth : (eta : ℝ) ≤ sigma / (100 * M))
    (hN : 1 / (N : ℝ) ≤ sigma / (100 * M)) :
    3 * sigma / 4 ≤ 𝔼 x, f x * interiorIntervalCutoff eta ((x.val : ℝ) / N) := by
  have h := bounded_cutoff_score_lower f
    (fun x => interiorIntervalCutoff eta ((x.val : ℝ) / N)) hM.le hf
    (interiorIntervalCutoff_cyclic_loss eta heta) hscore
  have he : M * (sigma / (100 * M)) = sigma / 100 := by field_simp [hM.ne']
  have hw := mul_le_mul_of_nonneg_left hwidth hM.le
  have hrec := mul_le_mul_of_nonneg_left hN hM.le
  have hthree : (3 : ℝ) / N = 3 * (1 / N) := by ring
  rw [he] at hw hrec
  rw [hthree] at h
  nlinarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_weighted_partition_score {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (a : Ω → ℝ) (w : ι → Ω → ℝ) (hsum : ∀ x, ∑ i, w i x = 1)
    {S : ℝ} (hS : S ≤ 𝔼 x, a x) :
    ∃ i, S / Fintype.card ι ≤ 𝔼 x, a x * w i x := by
  have htotal : (∑ i, 𝔼 x, a x * w i x) = 𝔼 x, a x := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.mul_sum, hsum, mul_one]
  have hmean : (𝔼 i, 𝔼 x, a x * w i x) = (𝔼 x, a x) / Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card, htotal]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (show S / Fintype.card ι ≤ 𝔼 i, 𝔼 x, a x * w i x from
      hmean.symm ▸ div_le_div_of_nonneg_right hS (Nat.cast_nonneg _))
  exact ⟨i, hi⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I]

noncomputable def regularizedTentPartition (c : I → X) (r : ℝ) (i : I) (x : X) : ℝ :=
  metricTent (c i) r x / max r (metricTentSum c r x)

theorem regularizedTentPartition_range (c : I → X) {r : ℝ} (hr : 0 < r) (i : I) (x : X) :
    0 ≤ regularizedTentPartition c r i x ∧ regularizedTentPartition c r i x ≤ 1 := by
  have hd : 0 < max r (metricTentSum c r x) := hr.trans_le (le_max_left _ _)
  refine ⟨div_nonneg (metricTent_nonneg _ _ _) hd.le, (div_le_one hd).mpr ?_⟩
  exact (Finset.single_le_sum (fun j _ => metricTent_nonneg (c j) r x)
    (Finset.mem_univ i)).trans (le_max_right _ _)

theorem regularizedTentPartition_sum (c : I → X) {r : ℝ} (hr : 0 < r) (x : X)
    (hx : ∃ i, dist x (c i) ≤ r) : ∑ i, regularizedTentPartition c r i x = 1 := by
  obtain ⟨i, hi⟩ := hx
  have hs : r ≤ metricTentSum c r x := by
    calc
      r ≤ metricTent (c i) r x := (by linarith : r ≤ 2 * r - dist x (c i)).trans (le_max_right _ _)
      _ ≤ metricTentSum c r x := Finset.single_le_sum (fun j _ => metricTent_nonneg (c j) r x) (Finset.mem_univ i)
  simp only [regularizedTentPartition, ← Finset.sum_div, max_eq_right hs]
  exact div_self (hr.trans_le hs).ne'

theorem regularizedTentPartition_zero (c : I → X) (r : ℝ) (i : I) (x : X)
    (hx : 2 * r ≤ dist x (c i)) : regularizedTentPartition c r i x = 0 := by
  simp only [regularizedTentPartition, metricTent_zero_of_far (c i) x hx, zero_div]

theorem regularizedTentPartition_lipschitz (c : I → X) {r : ℝ≥0} (hr : 0 < r) (i : I) :
    LipschitzWith ((2 * Fintype.card I + 1) / r) (regularizedTentPartition c r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd : |max (r : ℝ) (metricTentSum c r x) - max (r : ℝ) (metricTentSum c r y)| ≤
      Fintype.card I * dist x y := by
    rw [max_comm (r : ℝ), max_comm (r : ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_metricTentSum_sub_le c r x y)
  have hb : |metricTent (c i) (r : ℝ) y| ≤ 2 * (r : ℝ) := by
    rw [abs_of_nonneg (metricTent_nonneg _ _ _)]
    exact metricTent_le (c i) r.coe_nonneg y
  have h := abs_div_sub_div_bound (show (0 : ℝ) < r from hr)
    (le_max_left _ _) (le_max_left _ _) dist_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * r) (by positivity : (0 : ℝ) ≤ Fintype.card I * dist x y)
    (abs_metricTent_sub_le (c i) r x y) hb hd
  rw [Real.dist_eq]
  apply h.trans_eq
  push_cast
  field_simp
  ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def intervalSiteCount (B r : ℝ) : ℕ := boxCoverMeshCount B 1 r + 1

noncomputable def intervalSiteCenter (B r : ℝ) (i : Fin (intervalSiteCount B r)) : ℝ :=
  uniformIntervalGrid B (boxCoverMeshCount B 1 r) i

noncomputable def intervalSiteWeight (B r : ℝ) : Fin (intervalSiteCount B r) → ℝ → ℝ :=
  regularizedTentPartition (intervalSiteCenter B r) r

theorem intervalSiteWeight_range (B : ℝ) {r : ℝ} (hr : 0 < r)
    (i : Fin (intervalSiteCount B r)) (x : ℝ) :
    0 ≤ intervalSiteWeight B r i x ∧ intervalSiteWeight B r i x ≤ 1 :=
  regularizedTentPartition_range _ hr i x

theorem intervalSiteWeight_sum {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (x : ℝ) (hx : |x| ≤ B) :
    ∑ i, intervalSiteWeight B r i x = 1 := by
  apply regularizedTentPartition_sum _ hr
  obtain ⟨i, hi⟩ := exists_uniformIntervalGrid_approx hB (boxCoverMeshCount_pos B 1 r) x hx
  refine ⟨i, ?_⟩
  have he := boxCoverMeshCount_error (1 : ℝ≥0) hr (B := B)
  simp only [NNReal.coe_one, one_mul] at he
  exact (show dist x (intervalSiteCenter B r i) ≤ 2 * B / boxCoverMeshCount B 1 r from hi).trans he

theorem intervalSiteWeight_near (B r : ℝ) (i : Fin (intervalSiteCount B r)) (x : ℝ)
    (hx : 0 < intervalSiteWeight B r i x) : dist x (intervalSiteCenter B r i) < 2 * r := by
  by_contra! hn
  exact hx.ne' (regularizedTentPartition_zero _ _ i x hn)

theorem intervalSiteWeight_lipschitz (B : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (i : Fin (intervalSiteCount B r)) :
    LipschitzWith ((2 * intervalSiteCount B r + 1) / r) (intervalSiteWeight B r i) := by
  have h := regularizedTentPartition_lipschitz (intervalSiteCenter B r) hr i
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (regularizedTentPartition (intervalSiteCenter B r) r i x)
    (regularizedTentPartition (intervalSiteCenter B r) r i y) ≤ _
  simpa only [Fintype.card_fin] using h.dist_le_mul x y

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem bounded_weight_cutoff_lipschitz {E : Type*} [PseudoMetricSpace E]
    (w b : E → ℝ) {B K Q : ℝ≥0} (hw : ∀ x, |w x| ≤ B)
    (hb : ∀ x, |b x| ≤ 1) (hwl : LipschitzWith K w) (hbl : LipschitzWith Q b) :
    LipschitzWith (K + B * Q) (fun x => w x * b x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hwxy := hwl.dist_le_mul x y
  have hbxy := hbl.dist_le_mul x y
  rw [Real.dist_eq] at hwxy hbxy
  calc
    _ = |(w x - w y) * b x + w y * (b x - b y)| := by congr 1; ring
    _ ≤ |(w x - w y) * b x| + |w y * (b x - b y)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y * 1 + B * ((Q : ℝ) * dist x y) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hwxy (hb x) (abs_nonneg _) (by positivity))
        (mul_le_mul (hw y) hbxy (abs_nonneg _) B.coe_nonneg)
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

structure RepresentativeWindow where
  center : ℝ
  value : ℝ → ℝ
  lip : ℝ≥0
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  interior : ∀ x, value x ≠ 0 → 0 < x ∧ x < 1
  small : ∀ x, value x ≠ 0 → |x - center| < 1 / 4
  lipschitz : LipschitzWith lip value

noncomputable def representativeWindowCount : ℕ := intervalSiteCount 1 (1 / 16)

theorem representativeWindowCount_pos : 0 < representativeWindowCount := by
  unfold representativeWindowCount intervalSiteCount
  omega

noncomputable def representativeWindowPartitionLip : ℝ≥0 :=
  (2 * representativeWindowCount + 1) / (1 / 16)

noncomputable def localizedRepresentativeWindow (eta : ℝ≥0) (heta : 0 < eta)
    (i : Fin representativeWindowCount) : RepresentativeWindow where
  center := intervalSiteCenter 1 (1 / 16) i
  value x := interiorIntervalCutoff eta x * intervalSiteWeight 1 (1 / 16) i x
  lip := eta⁻¹ + representativeWindowPartitionLip
  nonneg x := mul_nonneg (interiorIntervalCutoff_range eta x).1
    (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1
  le_one x := (mul_le_of_le_one_right (interiorIntervalCutoff_range eta x).1
    (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).2).trans
      (interiorIntervalCutoff_range eta x).2
  interior x hx := by
    have h := interiorIntervalCutoff_support eta (mul_ne_zero_iff.mp hx).1
    exact ⟨lt_trans (show (0 : ℝ) < eta from heta) h.1, by linarith [eta.coe_nonneg]⟩
  small x hx := by
    have hi : 0 < intervalSiteWeight 1 (1 / 16) i x :=
      lt_of_le_of_ne (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1
        (Ne.symm (mul_ne_zero_iff.mp hx).2)
    have h := intervalSiteWeight_near 1 (1 / 16) i x hi
    rw [Real.dist_eq] at h
    linarith
  lipschitz := by
    have h := bounded_weight_cutoff_lipschitz (interiorIntervalCutoff eta)
      (intervalSiteWeight 1 (1 / 16) i) (B := 1)
      (fun x => by rw [abs_of_nonneg (interiorIntervalCutoff_range eta x).1]
                   exact (interiorIntervalCutoff_range eta x).2)
      (fun x => by rw [abs_of_nonneg (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1]
                   exact (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).2)
      (interiorIntervalCutoff_lipschitz eta heta)
      (intervalSiteWeight_lipschitz 1 (by norm_num : (0 : ℝ≥0) < 1 / 16) i)
    simpa only [one_mul, representativeWindowPartitionLip, representativeWindowCount,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h

theorem exists_localizedRepresentativeWindow_score {N : ℕ} [NeZero N]
    (f : ZMod N → ℝ) {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (eta : ℝ≥0) (heta : 0 < eta) (hwidth : (eta : ℝ) ≤ sigma / (100 * M))
    (hN : 1 / (N : ℝ) ≤ sigma / (100 * M)) :
    ∃ i : Fin representativeWindowCount, 3 * sigma / (4 * representativeWindowCount) ≤
      𝔼 x, f x * (localizedRepresentativeWindow eta heta i).value ((x.val : ℝ) / N) := by
  let : Nonempty (Fin representativeWindowCount) := ⟨⟨0, representativeWindowCount_pos⟩⟩
  have hs := interiorIntervalCutoff_score f hM hsigma hf hscore eta heta hwidth hN
  have hsum (x : ZMod N) : (∑ i : Fin representativeWindowCount,
      intervalSiteWeight 1 (1 / 16) i ((x.val : ℝ) / N)) = 1 :=
    intervalSiteWeight_sum (by norm_num) (by norm_num) _
      (by rw [abs_of_nonneg (residue_fraction_mem_unit_interval x).1]
          exact (residue_fraction_mem_unit_interval x).2)
  obtain ⟨i, hi⟩ := exists_weighted_partition_score (ι := Fin representativeWindowCount)
    (fun x : ZMod N => f x * interiorIntervalCutoff eta ((x.val : ℝ) / N))
    (fun i x => intervalSiteWeight 1 (1 / 16) i ((x.val : ℝ) / N)) hsum hs
  refine ⟨i, ?_⟩
  simpa only [Fintype.card_fin, div_div, mul_assoc, localizedRepresentativeWindow] using hi

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal

namespace RepresentativeWindow

noncomputable def kernel (w : RepresentativeWindow) : PatchKernel 1 where
  value r := w.value (w.center - r 0)
  nonneg r := w.nonneg _
  le_one r := w.le_one _
  support r hr i := by
    have h := w.small _ hr
    have he : w.center - r 0 - w.center = -r 0 := by ring
    rw [he, abs_neg] at h
    fin_cases i
    exact h.le
  lip := w.lip
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro r t
    apply (w.lipschitz.dist_le_mul _ _).trans
    rw [dist_sub_left]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist r t 0) w.lip.coe_nonneg

noncomputable def patch {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1) :
    PolynomialPatch σ s 1 :=
  PolynomialPatch.ofCoordinates (fun _ => 1) (fun _ => le_rfl) (fun _ => hs)
    (fun _ _ _ => le_rfl) (fun _ => P - C w.center)
    (fun _ => (weightedSupportLE _ _).sub_mem hP (weightedSupportLE_C _ _ _)) w.kernel

theorem patch_term {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1)
    (t : σ → ℝ) (b : Fin 1 → ℤ) :
    (w.patch s hs P hP).kernel.value (((w.patch s hs P hP).form.slots t).residual b) =
      w.value (aeval t P - (b 0 : ℝ)) := by
  simp only [patch, PolynomialPatch.ofCoordinates, kernel, TriangularSlots.residual,
    PolynomialSlots.ofCoordinates_center, map_sub, aeval_C, Algebra.algebraMap_self_apply]
  congr 1
  ring

theorem patch_value {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1) (t : σ → ℝ) :
    (w.patch s hs P hP).value t = w.value (Int.fract (aeval t P)) := by
  change (∑' b : Fin 1 → ℤ, (w.patch s hs P hP).kernel.value
    (((w.patch s hs P hP).form.slots t).residual b)) = _
  simp_rw [w.patch_term s hs P hP t]
  rw [tsum_eq_single (fun _ : Fin 1 => ⌊aeval t P⌋)]
  · rfl
  · intro b hb
    by_contra h
    obtain ⟨h0, h1⟩ := w.interior _ h
    have hfloor : ⌊aeval t P⌋ = b 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    apply hb
    funext i
    fin_cases i
    exact hfloor.symm

theorem patch_contributing_lift {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1)
    (t : σ → ℝ) (b : Fin 1 → ℤ)
    (hb : (w.patch s hs P hP).kernel.value
      (((w.patch s hs P hP).form.slots t).residual b) ≠ 0) :
    b 0 = ⌊aeval t P⌋ := by
  rw [w.patch_term s hs P hP t] at hb
  obtain ⟨h0, h1⟩ := w.interior _ hb
  exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm

end RepresentativeWindow
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators
open MvPolynomial

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

noncomputable def crtIntegerCoefficient (j : J) : ℤ :=
  ((ZMod.prodEquivPi N hN).symm (Pi.single j (1 : ZMod (N j)))).val

noncomputable def crtIntegerRepresentative (u : J → ℤ) : ℤ :=
  ∑ j, crtIntegerCoefficient N hN j * u j

theorem crtIntegerRepresentative_cast (u : J → ℤ) :
    (crtIntegerRepresentative N hN u : ZMod (∏ j, N j)) =
      (ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j))) := by
  let E := ZMod.prodEquivPi N hN
  have hcoeff (j : J) : (crtIntegerCoefficient N hN j : ZMod (∏ j, N j)) =
      E.symm (Pi.single j (1 : ZMod (N j))) := by
    simp only [crtIntegerCoefficient, Int.cast_natCast, ZMod.natCast_zmod_val, E]
  calc
    _ = ∑ j, E.symm (Pi.single j (1 : ZMod (N j))) * (u j : ZMod (∏ j, N j)) := by
      simp only [crtIntegerRepresentative, Int.cast_sum, Int.cast_mul, hcoeff]
    _ = E.symm (∑ j, Pi.single j (1 : ZMod (N j)) * (u j : (j : J) → ZMod (N j))) := by
      simp only [map_sum, map_mul, map_intCast]
    _ = _ := by
      congr 1
      funext j
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_mul]
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij.symm, zero_mul]
      · simp

noncomputable def crtRepresentativePolynomial : MvPolynomial J ℝ :=
  ∑ j, ((crtIntegerCoefficient N hN j : ℝ) / (∏ i, N i : ℕ)) • X j

omit [NeZero (∏ j, N j)] in
theorem crtRepresentativePolynomial_degree :
    crtRepresentativePolynomial N hN ∈ weightedSupportLE (fun _ => 1) 1 := by
  apply Submodule.sum_mem
  intro j _
  exact (weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ j)

omit [NeZero (∏ j, N j)] in
theorem crtRepresentativePolynomial_eval (u : J → ℤ) :
    aeval (fun j => (u j : ℝ)) (crtRepresentativePolynomial N hN) =
      (crtIntegerRepresentative N hN u : ℝ) / (∏ i, N i : ℕ) := by
  simp only [crtRepresentativePolynomial, map_sum, map_smul, aeval_X,
    smul_eq_mul, crtIntegerRepresentative, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem integer_fraction_eq_zmod_val {N : ℕ} [NeZero N] (a : ℤ) :
    Int.fract ((a : ℝ) / N) = (((a : ZMod N).val : ℝ) / N) := by
  rw [Int.fract_div_intCast_eq_div_intCast_mod]
  exact congrArg (fun z : ℤ => (z : ℝ) / N) (ZMod.val_intCast a).symm

theorem integer_sub_floor_eq_zmod_val {N : ℕ} [NeZero N] (a : ℤ) :
    a - (N : ℤ) * ⌊(a : ℝ) / N⌋ = ((a : ZMod N).val : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast, ZMod.val_intCast]
  have h := Int.emod_add_mul_ediv a (N : ℤ)
  omega

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RepresentativeWindow

open MvPolynomial
open scoped BigOperators

theorem patch_weighted_value {σ : Type*} {N : ℕ} [NeZero N]
    (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1)
    (t : σ → ℝ) (a : ℤ) (he : aeval t P = (a : ℝ) / N) (F : ℤ → ℝ) :
    (∑' b : Fin 1 → ℤ, (w.patch s hs P hP).kernel.value
      (((w.patch s hs P hP).form.slots t).residual b) * F (a - (N : ℤ) * b 0)) =
      w.value (((a : ZMod N).val : ℝ) / N) * F ((a : ZMod N).val) := by
  have hterm (b : Fin 1 → ℤ) :
      (w.patch s hs P hP).kernel.value (((w.patch s hs P hP).form.slots t).residual b) *
        F (a - (N : ℤ) * b 0) =
      (w.patch s hs P hP).kernel.value (((w.patch s hs P hP).form.slots t).residual b) *
        F ((a : ZMod N).val) := by
    by_cases hb : (w.patch s hs P hP).kernel.value
        (((w.patch s hs P hP).form.slots t).residual b) = 0
    · simp only [hb, zero_mul]
    · rw [w.patch_contributing_lift s hs P hP t b hb, he, integer_sub_floor_eq_zmod_val]
  simp_rw [hterm]
  rw [tsum_mul_right]
  change (w.patch s hs P hP).value t * F ((a : ZMod N).val) = _
  rw [w.patch_value s hs P hP t, he, integer_fraction_eq_zmod_val]

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

noncomputable def crtPatch (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) :
    PolynomialPatch J s 1 :=
  w.patch s hs (crtRepresentativePolynomial N hN) (crtRepresentativePolynomial_degree N hN)

theorem crtPatch_value (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) (u : J → ℤ) :
    (w.crtPatch N hN s hs).value (fun j => (u j : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val : ℝ) /
        (∏ j, N j : ℕ)) := by
  rw [crtPatch, w.patch_value, crtRepresentativePolynomial_eval,
    integer_fraction_eq_zmod_val, crtIntegerRepresentative_cast]

theorem crtPatch_value_residues [∀ j, NeZero (N j)] (w : RepresentativeWindow)
    (s : ℕ) (hs : 1 ≤ s) (u : (j : J) → ZMod (N j)) :
    (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm u).val : ℝ) / (∏ j, N j : ℕ)) := by
  have h := w.crtPatch_value N hN s hs (fun j => ((u j).val : ℤ))
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h

theorem crtPatch_weighted_value (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (u : J → ℤ) (F : ℤ → ℝ) :
    (∑' b : Fin 1 → ℤ, (w.crtPatch N hN s hs).kernel.value
      (((w.crtPatch N hN s hs).form.slots (fun j => (u j : ℝ))).residual b) *
        F (crtIntegerRepresentative N hN u - (∏ j, N j : ℕ) * b 0)) =
      w.value ((((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val : ℝ) /
        (∏ j, N j : ℕ)) *
      F (((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val) := by
  have h := w.patch_weighted_value s hs (crtRepresentativePolynomial N hN)
    (crtRepresentativePolynomial_degree N hN) (fun j => (u j : ℝ))
    (crtIntegerRepresentative N hN u) (crtRepresentativePolynomial_eval N hN u) F
  simpa only [crtIntegerRepresentative_cast, crtPatch] using h

omit [NeZero (∏ j, N j)] in
@[simp] theorem crtPatch_lip (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) :
    (w.crtPatch N hN s hs).kernel.lip = w.lip := rfl

end Erdos3.RepresentativeWindow

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.PolynomialPatch

variable {σ : Type*} {s D E : ℕ}

def liftInterleaving (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E) :
    SlotInterleaving D E :=
  SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono

theorem liftInterleaving_before (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (j : Fin D) (i : Fin E) (h : A.weight j ≤ B.weight i) :
    (A.liftInterleaving B).left j < (A.liftInterleaving B).right i :=
  SlotInterleaving.sorted_left_lt_right _ _ _ _ j i h

noncomputable def insertLifts (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E) :
    PolynomialPatch σ s (D + E) :=
  let I := A.liftInterleaving B
  { weight := I.fill A.weight B.weight
    weight_pos := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_pos i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_pos i)
    weight_le := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_le i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_le i)
    weight_mono := SlotInterleaving.sorted_weight_mono _ _ _ _
    form := A.form.insertLifts B.form I
    kernel := A.kernel.product B.kernel I }

theorem insertLifts_term (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (t : σ → ℝ) (z : Fin (D + E) → ℤ) :
    (A.insertLifts B).kernel.value (((A.insertLifts B).form.slots t).residual z) =
      A.kernel.value ((A.form.slots t).residual (fun j => z ((A.liftInterleaving B).left j))) *
      B.kernel.value ((B.form.slots (Sum.elim t
        (fun j => (z ((A.liftInterleaving B).left j) : ℝ)))).residual
          (fun j => z ((A.liftInterleaving B).right j))) := by
  let I := A.liftInterleaving B
  change A.kernel.value (fun i => ((A.form.insertLifts B.form I).slots t).residual z (I.left i)) *
    B.kernel.value (fun i => ((A.form.insertLifts B.form I).slots t).residual z (I.right i)) = _
  simp only [PolynomialSlots.insertLifts_residual_left,
    PolynomialSlots.insertLifts_residual_right A.form B.form I (A.liftInterleaving_before B)]
  rfl

theorem insertLifts_value (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (t : σ → ℝ) :
    (A.insertLifts B).value t = ∑' b : Fin D → ℤ,
      A.kernel.value ((A.form.slots t).residual b) *
        B.value (Sum.elim t (fun j => (b j : ℝ))) :=
  (A.form.slots t).factorized_patchValue
    (fun b => B.form.slots (Sum.elim t (fun j => (b j : ℝ))))
    ((A.insertLifts B).form.slots t) A.kernel B.kernel (A.insertLifts B).kernel
    (A.liftInterleaving B) (A.insertLifts_term B t)

end Erdos3.PolynomialPatch

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

noncomputable def crtLiftPolynomial : MvPolynomial (J ⊕ Fin 1) ℝ :=
  (∑ j, (crtIntegerCoefficient N hN j : ℝ) • X (Sum.inl j)) -
    ((∏ j, N j : ℕ) : ℝ) • X (Sum.inr 0)

omit [NeZero (∏ j, N j)] in
theorem crtLiftPolynomial_degree :
    crtLiftPolynomial N hN ∈
      weightedSupportLE (Sum.elim (fun _ : J => 1) (fun _ : Fin 1 => 1)) 1 := by
  apply (weightedSupportLE _ _).sub_mem
  · apply Submodule.sum_mem
    intro j _
    apply (weightedSupportLE _ _).smul_mem
    exact weightedSupportLE_X _ (Sum.inl j)
  · exact (weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ (Sum.inr 0))

omit [NeZero (∏ j, N j)] in
theorem crtLiftPolynomial_eval (u : J → ℤ) (b : Fin 1 → ℤ) :
    aeval (Sum.elim (fun j => (u j : ℝ)) (fun i => (b i : ℝ))) (crtLiftPolynomial N hN) =
      ((crtIntegerRepresentative N hN u - (∏ j, N j : ℕ) * b 0 : ℤ) : ℝ) := by
  simp only [crtLiftPolynomial, map_sub, map_sum, map_smul, aeval_X,
    Sum.elim_inl, Sum.elim_inr, smul_eq_mul, crtIntegerRepresentative,
    Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

namespace RepresentativeWindow

variable (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) {d : ℕ}

noncomputable def composeCRTPatch (P : PolynomialPatch Unit s d) : PolynomialPatch J s (1 + d) :=
  (w.crtPatch N hN s hs).insertLifts
    (P.weightedParameters.reparam
      (q := Sum.elim (fun _ : J => 1) (w.crtPatch N hN s hs).weight)
      (fun _ : Unit => crtLiftPolynomial N hN)
      (by
        intro _
        change crtLiftPolynomial N hN ∈
          weightedSupportLE (Sum.elim (fun _ : J => 1) (fun _ : Fin 1 => 1)) 1
        exact crtLiftPolynomial_degree N hN))

omit [NeZero (∏ j, N j)] in
@[simp] theorem composeCRTPatch_lip (P : PolynomialPatch Unit s d) :
    (w.composeCRTPatch N hN s hs P).kernel.lip = w.lip + P.kernel.lip := rfl

theorem composeCRTPatch_value (P : PolynomialPatch Unit s d) (u : J → ℤ) :
    (w.composeCRTPatch N hN s hs P).value (fun j => (u j : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val : ℝ) /
        (∏ j, N j : ℕ)) *
      P.value (fun _ => (((ZMod.prodEquivPi N hN).symm
        (fun j => (u j : ZMod (N j)))).val : ℝ)) := by
  rw [composeCRTPatch, PolynomialPatch.insertLifts_value]
  simpa only [WeightedParameterPatch.reparam_value, PolynomialPatch.weightedParameters_value,
    crtLiftPolynomial_eval, Int.cast_natCast] using
    w.crtPatch_weighted_value N hN s hs u (fun n => P.value (fun _ => (n : ℝ)))

theorem composeCRTPatch_value_residues [∀ j, NeZero (N j)]
    (P : PolynomialPatch Unit s d) (u : (j : J) → ZMod (N j)) :
    (w.composeCRTPatch N hN s hs P).value (fun j => ((u j).val : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm u).val : ℝ) / (∏ j, N j : ℕ)) *
      P.value (fun _ => (((ZMod.prodEquivPi N hN).symm u).val : ℝ)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    w.composeCRTPatch_value N hN s hs P (fun j => ((u j).val : ℤ))

omit [NeZero (∏ j, N j)] in

theorem composeCRTPatch_cost (P : PolynomialPatch Unit s d) {p q : ℝ}
    (hP : (d : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ p)
    (hw : Real.log (2 + (w.lip : ℝ)) ≤ q) :
    ((1 + d : ℕ) : ℝ) +
      Real.log (2 + ((w.composeCRTPatch N hN s hs P).kernel.lip : ℝ)) ≤ p + q + 1 := by
  have hp0 := P.kernel.lip.coe_nonneg
  have hw0 := w.lip.coe_nonneg
  have hlog : Real.log (2 + ((w.lip : ℝ) + P.kernel.lip)) ≤
      Real.log (2 + (w.lip : ℝ)) + Real.log (2 + (P.kernel.lip : ℝ)) := by
    calc
      _ ≤ Real.log ((2 + (w.lip : ℝ)) * (2 + (P.kernel.lip : ℝ))) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg hw0 hp0]
      _ = _ := Real.log_mul (by positivity) (by positivity)
  rw [composeCRTPatch_lip, NNReal.coe_add, Nat.cast_add, Nat.cast_one]
  linarith

end RepresentativeWindow
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem shifted_power_le_fixed_base {p : ℝ} (hp : 0 ≤ p) (C : ℕ) (hC : 2 ≤ C) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  have hbase : 0 ≤ p + 2 := by linarith
  have hpTerm : p ≤ (p + 2) ^ C := le_power_budget hp (by omega)
  have htwo : (C : ℝ) ≤ (2 : ℝ) ^ C := by
    exact_mod_cast (show C < 2 ^ C from Nat.lt_two_pow_self).le
  have hCTerm : (C : ℝ) ≤ (p + 2) ^ C :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith) C)
  have hsum : p + C ≤ (p + 2) ^ (C + 1) := by
    calc
      _ ≤ 2 * (p + 2) ^ C := by linarith
      _ ≤ (p + 2) * (p + 2) ^ C :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase _)
      _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) hsum C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_natPolynomial_fixed_power_budget (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  exact (hbound p hp).trans (shifted_power_le_fixed_base hp C hC)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
  (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

theorem crt_representative_patch_score (s : ℕ) (hs : 1 ≤ s)
    (f : ZMod (∏ j, N j) → ℝ) (w : RepresentativeWindow) :
    (𝔼 u : (j : J) → ZMod (N j),
      f ((ZMod.prodEquivPi N hN).symm u) *
        (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ))) =
      𝔼 x, f x * w.value ((x.val : ℝ) / (∏ j, N j : ℕ)) := by
  apply Fintype.expect_equiv (ZMod.prodEquivPi N hN).symm.toEquiv
  intro u
  rw [w.crtPatch_value_residues N hN s hs]
  rfl

theorem exists_scored_crt_representative_patch (s : ℕ) (hs : 1 ≤ s)
    (f : ZMod (∏ j, N j) → ℝ) {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (hsize : 1 / ((∏ j, N j : ℕ) : ℝ) ≤ sigma / (100 * M)) :
    ∃ w : RepresentativeWindow,
      (w.lip : ℝ) = 100 * M / sigma + representativeWindowPartitionLip ∧
      3 * sigma / (4 * representativeWindowCount) ≤
        𝔼 u : (j : J) → ZMod (N j),
          f ((ZMod.prodEquivPi N hN).symm u) *
            (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ)) := by
  let eta : ℝ≥0 := ⟨sigma / (100 * M), by positivity⟩
  have heta : 0 < eta := by change 0 < sigma / (100 * M); positivity
  obtain ⟨i, hi⟩ := exists_localizedRepresentativeWindow_score f hM hsigma hf hscore
    eta heta le_rfl hsize
  let w := localizedRepresentativeWindow eta heta i
  refine ⟨w, ?_, ?_⟩
  · change (sigma / (100 * M))⁻¹ + (representativeWindowPartitionLip : ℝ) = _
    rw [inv_div]
  · rw [crt_representative_patch_score N hN s hs]
    exact hi

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_representativeWindow_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p M sigma : ℝ, 0 ≤ p → 0 < M → M ≤ Real.exp p →
      Real.exp (-p) ≤ sigma →
      Real.log (2 + 100 * M / sigma + representativeWindowPartitionLip) ≤ (p + 2) ^ C ∧
      Real.exp (-((p + 2) ^ C)) ≤ 3 * sigma / (4 * representativeWindowCount) := by
  obtain ⟨a, ha⟩ := exists_nat_ge
    (Real.log (102 + (representativeWindowPartitionLip : ℝ)))
  obtain ⟨b, hb⟩ := exists_nat_ge (Real.log (4 * (representativeWindowCount : ℝ)))
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (2 * Polynomial.X + Polynomial.C (a + b))
  refine ⟨C, hC, ?_⟩
  intro p M sigma hp hM hMexp hsigma
  have hspos : 0 < sigma := lt_of_lt_of_le (Real.exp_pos _) hsigma
  have hbudget : 2 * p + a + b ≤ (p + 2) ^ C := by
    simpa [Nat.cast_add, add_assoc] using hbound p hp
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hK : 0 ≤ (representativeWindowPartitionLip : ℝ) := NNReal.coe_nonneg _
  have hdiv : M / sigma ≤ Real.exp (2 * p) := by
    calc
      _ ≤ Real.exp p / Real.exp (-p) :=
        div_le_div₀ (Real.exp_pos _).le hMexp (Real.exp_pos _) hsigma
      _ = Real.exp (2 * p) := by rw [← Real.exp_sub]; congr 1; ring
  have he : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by positivity)
  have hlip : 2 + 100 * M / sigma + representativeWindowPartitionLip ≤
      (102 + (representativeWindowPartitionLip : ℝ)) * Real.exp (2 * p) := by
    have hscaled := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 100)
    have hrest := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 +
      (representativeWindowPartitionLip : ℝ) by positivity)
    rw [mul_div_assoc]
    nlinarith
  have hcount : 0 < (4 * (representativeWindowCount : ℝ)) := by
    have : (0 : ℝ) < representativeWindowCount := by exact_mod_cast representativeWindowCount_pos
    positivity
  constructor
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ (102 + (representativeWindowPartitionLip : ℝ)) * Real.exp (2 * p) := hlip
      _ = Real.exp (Real.log (102 + (representativeWindowPartitionLip : ℝ)) + 2 * p) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ ≤ Real.exp (-p - Real.log (4 * (representativeWindowCount : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-p) / (4 * representativeWindowCount) := by
        rw [Real.exp_sub, Real.exp_log hcount]
      _ ≤ 3 * sigma / (4 * representativeWindowCount) :=
        div_le_div_of_nonneg_right (by linarith) hcount.le

theorem exists_polynomial_scored_crt_representative_patch :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J]
      (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (s : ℕ) (hs : 1 ≤ s)
      (f : ZMod (∏ j, N j) → ℝ) {p M sigma : ℝ},
      0 ≤ p → 0 < M → M ≤ Real.exp p → Real.exp (-p) ≤ sigma →
      (∀ x, |f x| ≤ M) → sigma ≤ (𝔼 x, f x) →
      1 / ((∏ j, N j : ℕ) : ℝ) ≤ sigma / (100 * M) →
      ∃ w : RepresentativeWindow,
        Real.log (2 + ((w.crtPatch N hN s hs).kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
        Real.exp (-((p + 2) ^ C)) ≤
          𝔼 u : (j : J) → ZMod (N j), f ((ZMod.prodEquivPi N hN).symm u) *
            (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ)) := by
  obtain ⟨C, hC, hbudget⟩ := exists_representativeWindow_budget
  refine ⟨C, hC, ?_⟩
  intro J _ _ N _ _ hN s hs f p M sigma hp hM hMexp hsigma hf hscore hsize
  obtain ⟨w, hw, hws⟩ := exists_scored_crt_representative_patch N hN s hs f hM
    (lt_of_lt_of_le (Real.exp_pos _) hsigma) hf hscore hsize
  have hb := hbudget p M sigma hp hM hMexp hsigma
  refine ⟨w, ?_, hb.2.trans hws⟩
  rw [RepresentativeWindow.crtPatch_lip, hw]
  simpa only [add_assoc] using hb.1

end Erdos3

end

end OAI
end

section
namespace ManuscriptCRT
open OAI.Erdos3 Real MvPolynomial Set
open scoped BigOperators NNReal Classical

def zfin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun z := ⟨z.val,z.val_lt⟩
  invFun i := (i.val : ZMod n)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv i := Fin.ext (by dsimp; rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])

theorem transfer : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro s hs A
  obtain ⟨B,hB,choose⟩ := exists_polynomial_scored_crt_representative_patch
  refine ⟨B+1,by omega,?_⟩
  intro n N _ _ cop x hx hlarge F hF d g hg hsco
  obtain ⟨wt,P,φ,L,hm,hw,hP,hφ,supp,lip,cost,ev⟩ := hg
  let Q : PolynomialPatch Unit s d :=
    ⟨wt,fun i => (hw i).1,fun i => (hw i).2,hm,⟨P,hP⟩,
     ⟨φ,fun z => (hφ z).1,fun z => (hφ z).2,supp,L,lip⟩⟩
  let m := ∏ j, N j
  let T := fun z : ZMod m => F (fun j => z.val % N j) * Q.value (fun _ => (z.val:ℝ))
  have he (t : Unit → ℕ) : g t = Q.value (fun j => (t j:ℝ)) := ev t
  have hscore : exp (-x) ≤ 𝔼 z,T z := by simpa only [T,← he (fun _ => _)] using hsco
  have hsize : 1/(m:ℝ) ≤ exp (-x)/(100*1) := by
    have h : (100:ℝ) ≤ exp 100 := by linarith [add_one_le_exp (100:ℝ)]
    have h' : 100*exp x ≤ (m:ℝ) := by
      rw [exp_add] at hlarge
      nlinarith [mul_le_mul_of_nonneg_left h (exp_pos x).le]
    calc
      _ ≤ 1/(100*exp x) := one_div_le_one_div_of_le (by positivity) h'
      _ = _ := by rw [exp_neg]; ring
  have ht (z) : |T z| ≤ 1 := by
    have hf := hF (fun j => ⟨z.val % N j,Nat.mod_lt _ (NeZero.pos _)⟩)
    have hq := Q.value_mem_Icc (fun _ => (z.val:ℝ))
    dsimp only [T]
    rw [abs_mul, abs_of_nonneg hq.1]
    exact (mul_le_mul_of_nonneg_right hf hq.1).trans (by simpa using hq.2)
  obtain ⟨v,hv,hvs⟩ := choose N cop s hs T (by linarith : 0 ≤ x) (by norm_num : (0:ℝ)<1)
    (one_le_exp (by linarith)) le_rfl ht hscore hsize
  let W := v.composeCRTPatch N cop s hs Q
  have hc : (d:ℝ)+log (2+(Q.kernel.lip:ℝ)) ≤ x := cost
  have hv' : log (2+(v.lip:ℝ)) ≤ (x+2)^B := hv
  have hW := v.composeCRTPatch_cost N cop s hs Q hc hv'
  let y := (x+2)^B
  have hy : x+2 ≤ y := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤x+2 by linarith) (show 1 ≤ B by omega)
  have hpay : x+y+1 ≤ (x+2)^(B+1) := by
    rw [pow_succ]; change x+y+1 ≤ y*(x+2)
    nlinarith [mul_nonneg (show 0≤y by linarith) (show 0≤x-1 by linarith)]
  refine ⟨1+d,fun a => W.value (fun j => (a j:ℝ)),?_,?_⟩
  · exact ⟨W.weight,W.form.center,W.kernel.value,W.kernel.lip,W.weight_mono,
      fun i => ⟨W.weight_pos i,W.weight_le i⟩,W.form.degree,
      fun z => ⟨W.kernel.nonneg z,W.kernel.le_one z⟩,W.kernel.support,
      W.kernel.lipschitz,hW.trans hpay,fun _ => rfl⟩
  · apply (exp_le_exp.mpr (neg_le_neg (show y ≤ (x+2)^(B+1) by linarith))).trans (hvs.trans_eq ?_)
    apply Fintype.expect_equiv (Equiv.piCongrRight fun j => zfin (N j))
    intro u
    let a := (ZMod.prodEquivPi N cop).symm u
    have residue (j) : a.val % N j = (u j).val := by
      rw [← OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.modRep N cop a j]
      simp only [a,RingEquiv.apply_symm_apply]
    change T a * (v.crtPatch N cop s hs).value _ = F (fun j => (u j).val) * (v.composeCRTPatch N cop s hs Q).value (fun j => ((u j).val:ℝ))
    rw [RepresentativeWindow.crtPatch_value_residues,RepresentativeWindow.composeCRTPatch_value_residues]
    dsimp only [T]
    simp only [residue]
    ring
end ManuscriptCRT

end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := ManuscriptCRT.transfer
