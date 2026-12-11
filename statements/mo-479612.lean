import Mathlib.Tactic.Abel
/-
Statement for mo-479612: Restriction of even/odd-parity representations of O(3) to O(2)
and explicit tensor power decompositions and invariant counts.
Source: https://mathoverflow.net/questions/479612
-/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_479612

noncomputable section

/-- An element of the representation ring `R(O(2))`, recording the multiplicities of the
trivial representation `0⁺` (`m0p`), the determinant/pseudoscalar representation `0⁻` (`m0m`),
and the 2-dimensional spin-`(k+1)` irreducible representations (`mspin k`, for `k : ℕ`). -/
structure RepO2 where
  m0p : ℤ
  m0m : ℤ
  mspin : ℕ →₀ ℤ

/-- Trivial representation `0⁺` of `O(2)`. -/
def rep0p : RepO2 := ⟨1, 0, 0⟩

/-- Determinant (pseudoscalar) representation `0⁻` of `O(2)`. -/
def rep0m : RepO2 := ⟨0, 1, 0⟩

/-- Irreducible 2-dimensional spin-`s` representation of `O(2)` for `s ≥ 1` (indexed by `k = s - 1`). -/
def repSpin (k : ℕ) : RepO2 := ⟨0, 0, Finsupp.single k 1⟩

/-- The character map `R(O(2)) → ℤ[z, z⁻¹] × ℤ`, sending a representation to its
`SO(2)`-character (as a Laurent polynomial in `z = e^{iθ}`) and its constant character value
on reflections in `O(2) \ SO(2)`. -/
def charMap (x : RepO2) : AddMonoidAlgebra ℤ ℤ × ℤ :=
  (AddMonoidAlgebra.single (0 : ℤ) (x.m0p + x.m0m) +
     x.mspin.sum (fun k c =>
       AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
       AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c),
   x.m0p - x.m0m)

/-- Addition (direct sum) in `R(O(2))`. -/
def repAdd (x y : RepO2) : RepO2 :=
  ⟨x.m0p + y.m0p, x.m0m + y.m0m, x.mspin + y.mspin⟩

/-- Negation (virtual inverse) in `R(O(2))`. -/
def repNeg (x : RepO2) : RepO2 :=
  ⟨-x.m0p, -x.m0m, -x.mspin⟩

/-- Tensor product multiplication in `R(O(2))` following the Clebsch-Gordan rules:
`0⁺ ⊗ V = V`, `0⁻ ⊗ 0⁻ = 0⁺`, `0⁻ ⊗ s = s`, `s ⊗ s = 0⁺ ⊕ 0⁻ ⊕ (2s)`,
and `s₁ ⊗ s₂ = |s₁ - s₂| ⊕ (s₁ + s₂)` for `s₁ ≠ s₂ ≥ 1`. -/
def repMul (x y : RepO2) : RepO2 :=
  ⟨x.m0p * y.m0p + x.m0m * y.m0m + x.mspin.sum (fun k c => c * y.mspin k),
   x.m0p * y.m0m + x.m0m * y.m0p + x.mspin.sum (fun k c => c * y.mspin k),
   (x.m0p + x.m0m) • y.mspin + (y.m0p + y.m0m) • x.mspin +
     x.mspin.sum (fun j a => y.mspin.sum (fun k b =>
       Finsupp.single (j + k + 1) (a * b) +
       if j = k then 0
       else if j < k then Finsupp.single (k - j - 1) (a * b)
       else Finsupp.single (j - k - 1) (a * b)))⟩

/-- Commutative ring structure on `R(O(2))`, verified via injectivity of `charMap`. -/
instance : CommRing RepO2 :=
  have hext : ∀ {x y : RepO2}, x.m0p = y.m0p → x.m0m = y.m0m → x.mspin = y.mspin → x = y := by
    intro x y h1 h2 h3; cases x; cases y; congr
  have hchar_coeff_zero : ∀ x : RepO2, (charMap x).1.coeff 0 = x.m0p + x.m0m := by
    intro x
    simp only [charMap, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_eq_same]
    have hsum0 : (x.mspin.sum (fun k c =>
        AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
        AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c)).coeff 0 = 0 := by
      rw [Finsupp.sum]
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → AddMonoidAlgebra ℤ ℤ),
          (∑ k ∈ s, f k).coeff 0 = ∑ k ∈ s, (f k).coeff 0 := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
      rw [hlin]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega),
        Finsupp.single_eq_of_ne (by omega), add_zero]
    rw [hsum0, add_zero]
  have hchar_coeff_pos : ∀ (x : RepO2) (n : ℕ),
      (charMap x).1.coeff ((n + 1 : ℕ) : ℤ) = x.mspin n := by
    intro x n
    simp only [charMap, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega : (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ)), zero_add]
    rw [Finsupp.sum]
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → AddMonoidAlgebra ℤ ℤ),
        (∑ k ∈ s, f k).coeff ((n + 1 : ℕ) : ℤ) = ∑ k ∈ s, (f k).coeff ((n + 1 : ℕ) : ℤ) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    rw [hlin]
    have hterm : ∀ k : ℕ,
        (AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) (x.mspin k) +
         AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) (x.mspin k)).coeff ((n + 1 : ℕ) : ℤ) =
        if k = n then x.mspin k else 0 := by
      intro k
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (by omega : ((n + 1 : ℕ) : ℤ) ≠ -((k + 1 : ℕ) : ℤ)), add_zero]
      by_cases hkn : k = n
      · subst hkn; rw [if_pos rfl, Finsupp.single_eq_same]
      · rw [if_neg hkn, Finsupp.single_eq_of_ne (by omega)]
    simp_rw [hterm]
    have hz : (Finsupp.single (0 : ℤ) (x.m0p + x.m0m)) ((n + 1 : ℕ) : ℤ) = 0 :=
      Finsupp.single_eq_of_ne (by omega)
    by_cases hn : n ∈ x.mspin.support
    · rw [Finset.sum_ite_eq', if_pos hn, hz, zero_add]
    · rw [Finset.sum_ite_eq', if_neg hn, Finsupp.notMem_support_iff.mp hn, hz, zero_add]
  have hchar_inj : Function.Injective charMap := by
    intro x y hxy
    have h0 := congrArg (fun p : AddMonoidAlgebra ℤ ℤ × ℤ => p.1.coeff 0) hxy
    have hdiff := congrArg Prod.snd hxy
    rw [hchar_coeff_zero, hchar_coeff_zero] at h0
    change x.m0p - x.m0m = y.m0p - y.m0m at hdiff
    refine hext (by linarith) (by linarith) ?_
    ext n
    have hn := congrArg (fun p : AddMonoidAlgebra ℤ ℤ × ℤ => p.1.coeff ((n + 1 : ℕ) : ℤ)) hxy
    rw [hchar_coeff_pos, hchar_coeff_pos] at hn
    exact hn
  have hspin_sum_add : ∀ (f g : ℕ →₀ ℤ),
      (f + g).sum (fun k c =>
        AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
        AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) =
      f.sum (fun k c =>
        AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
        AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) +
      g.sum (fun k c =>
        AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
        AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) := fun f g =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_add]; abel)
  have hspin_sum_smul : ∀ (r : ℤ) (f : ℕ →₀ ℤ),
      (r • f).sum (fun k c =>
        AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
        AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) =
      AddMonoidAlgebra.single (0 : ℤ) r *
      f.sum (fun k c =>
        AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
        AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) := by
    intro r f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add u v ihu ihv =>
      rw [smul_add, hspin_sum_add, hspin_sum_add, mul_add, ihu, ihv]
    | single k c =>
      rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), mul_add,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        zero_add, zero_add, smul_eq_mul]
  have hchar_add : ∀ x y : RepO2, charMap (repAdd x y) = charMap x + charMap y := by
    intro x y
    apply Prod.ext
    · simp only [charMap, repAdd, Prod.fst_add]
      rw [hspin_sum_add]
      have h0 : AddMonoidAlgebra.single (0 : ℤ) (x.m0p + y.m0p + (x.m0m + y.m0m)) =
          AddMonoidAlgebra.single (0 : ℤ) (x.m0p + x.m0m) +
          AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) := by
        rw [← AddMonoidAlgebra.single_add]; congr 1; ring
      rw [h0]; abel
    · change (x.m0p + y.m0p) - (x.m0m + y.m0m) = (x.m0p - x.m0m) + (y.m0p - y.m0m); ring
  have hchar_mul : ∀ x y : RepO2, charMap (repMul x y) = charMap x * charMap y := by
    intro x y
    apply Prod.ext
    · simp only [charMap, repMul, Prod.fst_mul]
      rw [hspin_sum_add, hspin_sum_add, hspin_sum_smul, hspin_sum_smul]
      have hdiag : ∀ (f g : ℕ →₀ ℤ),
          AddMonoidAlgebra.single (0 : ℤ) (2 * f.sum (fun k c => c * g k)) +
          (f.sum (fun j a => g.sum (fun k b =>
            Finsupp.single (j + k + 1) (a * b) +
            if j = k then 0
            else if j < k then Finsupp.single (k - j - 1) (a * b)
            else Finsupp.single (j - k - 1) (a * b)))).sum
            (fun m c => AddMonoidAlgebra.single ((m + 1 : ℕ) : ℤ) c +
              AddMonoidAlgebra.single (-((m + 1 : ℕ) : ℤ)) c) =
          f.sum (fun j a => AddMonoidAlgebra.single ((j + 1 : ℕ) : ℤ) a +
            AddMonoidAlgebra.single (-((j + 1 : ℕ) : ℤ)) a) *
          g.sum (fun k b => AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) b +
            AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) b) := by
        intro f g
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add u v ihu ihv =>
          have h1 : (u + v).sum (fun k c => c * g k) =
              u.sum (fun k c => c * g k) + v.sum (fun k c => c * g k) :=
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
          have h2 : (u + v).sum (fun j a => g.sum (fun k b =>
              Finsupp.single (j + k + 1) (a * b) +
              if j = k then 0
              else if j < k then Finsupp.single (k - j - 1) (a * b)
              else Finsupp.single (j - k - 1) (a * b))) =
              u.sum (fun j a => g.sum (fun k b =>
                Finsupp.single (j + k + 1) (a * b) +
                if j = k then 0
                else if j < k then Finsupp.single (k - j - 1) (a * b)
                else Finsupp.single (j - k - 1) (a * b))) +
              v.sum (fun j a => g.sum (fun k b =>
                Finsupp.single (j + k + 1) (a * b) +
                if j = k then 0
                else if j < k then Finsupp.single (k - j - 1) (a * b)
                else Finsupp.single (j - k - 1) (a * b))) :=
            Finsupp.sum_add_index'
              (fun _ => by simp)
              (fun _ _ _ => by
                rw [← Finsupp.sum_add]
                refine Finsupp.sum_congr fun k _ => ?_
                split_ifs <;> simp [add_mul, Finsupp.single_add] <;> abel)
          rw [h1, h2, hspin_sum_add, hspin_sum_add, add_mul, mul_add,
            AddMonoidAlgebra.single_add, ← ihu, ← ihv]
          abel
        | single j a =>
          induction g using Finsupp.induction_linear with
          | zero => simp
          | add u v ihu ihv =>
            have h1 : (Finsupp.single j a).sum (fun k c => c * (u + v) k) =
                (Finsupp.single j a).sum (fun k c => c * u k) +
                (Finsupp.single j a).sum (fun k c => c * v k) := by
              simp [Finsupp.sum_single_index, mul_add]
            have h2 : (Finsupp.single j a).sum (fun j' a' => (u + v).sum (fun k b =>
                Finsupp.single (j' + k + 1) (a' * b) +
                if j' = k then 0
                else if j' < k then Finsupp.single (k - j' - 1) (a' * b)
                else Finsupp.single (j' - k - 1) (a' * b))) =
                (Finsupp.single j a).sum (fun j' a' => u.sum (fun k b =>
                  Finsupp.single (j' + k + 1) (a' * b) +
                  if j' = k then 0
                  else if j' < k then Finsupp.single (k - j' - 1) (a' * b)
                  else Finsupp.single (j' - k - 1) (a' * b))) +
                (Finsupp.single j a).sum (fun j' a' => v.sum (fun k b =>
                  Finsupp.single (j' + k + 1) (a' * b) +
                  if j' = k then 0
                  else if j' < k then Finsupp.single (k - j' - 1) (a' * b)
                  else Finsupp.single (j' - k - 1) (a' * b))) := by
              rw [Finsupp.sum_single_index (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp),
                Finsupp.sum_single_index (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp),
                Finsupp.sum_single_index (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp)]
              exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
                (fun _ _ _ => by split_ifs <;> simp [mul_add, Finsupp.single_add] <;> abel)
            rw [h1, h2, hspin_sum_add, hspin_sum_add, mul_add, mul_add,
              AddMonoidAlgebra.single_add, ← ihu, ← ihv]
            abel
          | single k b =>
            have hsum_single : ∀ (m : ℕ) (c : ℤ),
                (Finsupp.single m c).sum (fun n r =>
                  AddMonoidAlgebra.single ((n + 1 : ℕ) : ℤ) r +
                  AddMonoidAlgebra.single (-((n + 1 : ℕ) : ℤ)) r) =
                AddMonoidAlgebra.single ((m + 1 : ℕ) : ℤ) c +
                AddMonoidAlgebra.single (-((m + 1 : ℕ) : ℤ)) c := fun m c =>
              Finsupp.sum_single_index (by simp)
            have hinner : (Finsupp.single j a).sum (fun j' a' => (Finsupp.single k b).sum (fun k' b' =>
                Finsupp.single (j' + k' + 1) (a' * b') +
                if j' = k' then 0
                else if j' < k' then Finsupp.single (k' - j' - 1) (a' * b')
                else Finsupp.single (j' - k' - 1) (a' * b'))) =
                Finsupp.single (j + k + 1) (a * b) +
                if j = k then 0
                else if j < k then Finsupp.single (k - j - 1) (a * b)
                else Finsupp.single (j - k - 1) (a * b) := by
              rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
              · split_ifs <;> simp
              · rw [Finsupp.sum_single_index] <;> split_ifs <;> simp
            rw [hinner, hsum_single, hsum_single, Finsupp.sum_single_index (by simp), Finsupp.single_apply]
            rw [add_mul, mul_add, mul_add,
              AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
              AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
            by_cases hjk : j = k
            · subst hjk
              rw [if_pos rfl, if_pos rfl, add_zero, hsum_single]
              have h1 : (((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) = ((j + j + 1 + 1 : ℕ) : ℤ) := by omega
              have h2 : (((j + 1 : ℕ) : ℤ) + -((j + 1 : ℕ) : ℤ)) = 0 := by omega
              have h3 : (-((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) = 0 := by omega
              have h4 : (-((j + 1 : ℕ) : ℤ) + -((j + 1 : ℕ) : ℤ)) = -((j + j + 1 + 1 : ℕ) : ℤ) := by omega
              have h5 : AddMonoidAlgebra.single (0 : ℤ) (2 * (a * b)) =
                  AddMonoidAlgebra.single (0 : ℤ) (a * b) + AddMonoidAlgebra.single (0 : ℤ) (a * b) := by
                rw [← AddMonoidAlgebra.single_add]; congr 1; ring
              rw [h1, h2, h3, h4, h5]; abel
            · rw [if_neg (Ne.symm hjk), if_neg hjk, mul_zero, mul_zero,
                AddMonoidAlgebra.single_zero, zero_add]
              by_cases hlt : j < k
              · rw [if_pos hlt, hspin_sum_add, hsum_single, hsum_single]
                have h1 : (((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((j + k + 1 + 1 : ℕ) : ℤ) := by omega
                have h2 : (((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = -((k - j - 1 + 1 : ℕ) : ℤ) := by omega
                have h3 : (-((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((k - j - 1 + 1 : ℕ) : ℤ) := by omega
                have h4 : (-((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = -((j + k + 1 + 1 : ℕ) : ℤ) := by omega
                rw [h1, h2, h3, h4]; abel
              · rw [if_neg hlt, hspin_sum_add, hsum_single, hsum_single]
                have h1 : (((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((j + k + 1 + 1 : ℕ) : ℤ) := by omega
                have h2 : (((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = ((j - k - 1 + 1 : ℕ) : ℤ) := by omega
                have h3 : (-((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = -((j - k - 1 + 1 : ℕ) : ℤ) := by omega
                have h4 : (-((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ)) = -((j + k + 1 + 1 : ℕ) : ℤ) := by omega
                rw [h1, h2, h3, h4]; abel
      have h0split :
          AddMonoidAlgebra.single (0 : ℤ)
            (x.m0p * y.m0p + x.m0m * y.m0m + x.mspin.sum (fun k c => c * y.mspin k) +
             (x.m0p * y.m0m + x.m0m * y.m0p + x.mspin.sum (fun k c => c * y.mspin k))) =
          AddMonoidAlgebra.single (0 : ℤ) (x.m0p + x.m0m) *
            AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) +
          AddMonoidAlgebra.single (0 : ℤ) (2 * x.mspin.sum (fun k c => c * y.mspin k)) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, ← AddMonoidAlgebra.single_add]
        congr 1; ring
      rw [h0split]
      have hcomm : AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) *
          x.mspin.sum (fun k c =>
            AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
            AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) =
          x.mspin.sum (fun k c =>
            AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
            AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c) *
          AddMonoidAlgebra.single (0 : ℤ) (y.m0p + y.m0m) := mul_comm _ _
      rw [hcomm, add_mul, mul_add, mul_add, ← hdiag x.mspin y.mspin]
      abel
    · change (x.m0p * y.m0p + x.m0m * y.m0m + x.mspin.sum (fun k c => c * y.mspin k)) -
        (x.m0p * y.m0m + x.m0m * y.m0p + x.mspin.sum (fun k c => c * y.mspin k)) =
        (x.m0p - x.m0m) * (y.m0p - y.m0m)
      ring
  have hchar_one : charMap rep0p = 1 := by
    apply Prod.ext
    · simp [charMap, rep0p, AddMonoidAlgebra.one_def]
    · simp [charMap, rep0p]
  have hchar_zero : charMap ⟨0, 0, 0⟩ = 0 := by
    apply Prod.ext <;> simp [charMap]
  { add := repAdd
    zero := ⟨0, 0, 0⟩
    neg := repNeg
    sub := fun x y => repAdd x (repNeg y)
    one := rep0p
    mul := repMul
    nsmul := fun n x => ⟨(n : ℤ) * x.m0p, (n : ℤ) * x.m0m, (n : ℤ) • x.mspin⟩
    zsmul := fun z x => ⟨z * x.m0p, z * x.m0m, z • x.mspin⟩
    nsmul_zero := fun x => hext
      (by change (0 : ℤ) * x.m0p = 0; simp)
      (by change (0 : ℤ) * x.m0m = 0; simp)
      (by change (0 : ℤ) • x.mspin = 0; simp)
    nsmul_succ := fun n x => hext
      (by change ((n + 1 : ℕ) : ℤ) * x.m0p = (n : ℤ) * x.m0p + x.m0p; push_cast; ring)
      (by change ((n + 1 : ℕ) : ℤ) * x.m0m = (n : ℤ) * x.m0m + x.m0m; push_cast; ring)
      (by change ((n + 1 : ℕ) : ℤ) • x.mspin = (n : ℤ) • x.mspin + x.mspin; push_cast; rw [add_smul, one_smul])
    zsmul_zero' := fun x => hext
      (by change (0 : ℤ) * x.m0p = 0; simp)
      (by change (0 : ℤ) * x.m0m = 0; simp)
      (by change (0 : ℤ) • x.mspin = 0; simp)
    zsmul_succ' := fun n x => hext
      (by change ((n.succ : ℕ) : ℤ) * x.m0p = (n : ℤ) * x.m0p + x.m0p; push_cast; ring)
      (by change ((n.succ : ℕ) : ℤ) * x.m0m = (n : ℤ) * x.m0m + x.m0m; push_cast; ring)
      (by change ((n.succ : ℕ) : ℤ) • x.mspin = (n : ℤ) • x.mspin + x.mspin; push_cast; rw [add_smul, one_smul])
    zsmul_neg' := fun n x => hext
      (by change Int.negSucc n * x.m0p = -(((n.succ : ℕ) : ℤ) * x.m0p); rw [Int.negSucc_eq]; push_cast; ring)
      (by change Int.negSucc n * x.m0m = -(((n.succ : ℕ) : ℤ) * x.m0m); rw [Int.negSucc_eq]; push_cast; ring)
      (by change Int.negSucc n • x.mspin = -(((n.succ : ℕ) : ℤ) • x.mspin)
          rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
    sub_eq_add_neg := fun _ _ => rfl
    add_assoc := fun x y z => hext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    zero_add := fun x => hext (zero_add _) (zero_add _) (zero_add _)
    add_zero := fun x => hext (add_zero _) (add_zero _) (add_zero _)
    neg_add_cancel := fun x => hext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    add_comm := fun x y => hext (add_comm _ _) (add_comm _ _) (add_comm _ _)
    zero_mul := fun x => hchar_inj (by change charMap (repMul ⟨0, 0, 0⟩ x) = charMap ⟨0, 0, 0⟩; rw [hchar_mul, hchar_zero, zero_mul])
    mul_zero := fun x => hchar_inj (by change charMap (repMul x ⟨0, 0, 0⟩) = charMap ⟨0, 0, 0⟩; rw [hchar_mul, hchar_zero, mul_zero])
    one_mul := fun x => hchar_inj (by change charMap (repMul rep0p x) = charMap x; rw [hchar_mul, hchar_one, one_mul])
    mul_one := fun x => hchar_inj (by change charMap (repMul x rep0p) = charMap x; rw [hchar_mul, hchar_one, mul_one])
    mul_assoc := fun x y z => hchar_inj (by change charMap (repMul (repMul x y) z) = charMap (repMul x (repMul y z)); rw [hchar_mul, hchar_mul, hchar_mul, hchar_mul, mul_assoc])
    mul_comm := fun x y => hchar_inj (by change charMap (repMul x y) = charMap (repMul y x); rw [hchar_mul, hchar_mul, mul_comm])
    left_distrib := fun x y z => hchar_inj (by
      change charMap (repMul x (repAdd y z)) = charMap (repAdd (repMul x y) (repMul x z))
      rw [hchar_mul, hchar_add, hchar_add, hchar_mul, hchar_mul, left_distrib])
    right_distrib := fun x y z => hchar_inj (by
      change charMap (repMul (repAdd x y) z) = charMap (repAdd (repMul x z) (repMul y z))
      rw [hchar_mul, hchar_add, hchar_add, hchar_mul, hchar_mul, right_distrib]) }

/-- Restriction of the parity-even (`σ = true`, denoted `ℓ⁺`) or parity-odd
(`σ = false`, denoted `ℓ⁻`) spin-`ℓ` irreducible representation of `O(3)` to `O(2)`:
`Res^{O(3)}_{O(2)}(ℓ^±) = 0^± ⊕ 1 ⊕ 2 ⊕ ... ⊕ ℓ`. -/
def resO3ToO2 (ℓ : ℕ) (σ : Bool) : RepO2 :=
  (if σ then rep0p else rep0m) + ∑ k ∈ Finset.range ℓ, repSpin k

/-- Weight multiplicity `c_m(ℓ₁, ..., ℓₙ) = [z^m] ∏_i (∑_{k = -ℓ_i}^{ℓ_i} z^k)`. -/
def weightCount : List ℕ → ℤ → ℕ
  | [], m => if m = 0 then 1 else 0
  | ℓ :: rest, m => ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), weightCount rest (m - k)

/-- Explicit closed-form `O(2)` decomposition of `∏_i Res^{O(3)}_{O(2)}(ℓ_i^{σ_i})`. -/
def explicitDecomp (ρs : List (ℕ × Bool)) : RepO2 :=
  let ls := ρs.map Prod.fst
  let sgn : ℤ := (ρs.map fun p => if p.2 then (1 : ℤ) else -1).prod
  let c0 : ℤ := (weightCount ls 0 : ℤ)
  ⟨(c0 + sgn) / 2, (c0 - sgn) / 2,
    ∑ m ∈ Finset.range ls.sum, Finsupp.single m (weightCount ls ((m + 1 : ℕ) : ℤ) : ℤ)⟩

/--
Main theorem for mo-479612: General closed-form decomposition and invariant count for
`Res^{O(3)}_{O(2)}(⨂_{i=1}^n ℓ_i^{σ_i})`, together with all eight explicit formulas for
`(Res^{O(3)}_{O(2)} ℓ^±)^{⊗ 3}` and `(Res^{O(3)}_{O(2)} ℓ^±)^{⊗ 4}` (`ℓ = 1, 2`).
Source: https://mathoverflow.net/questions/479612
-/
theorem main :
    (∀ ρs : List (ℕ × Bool),
      let ls := ρs.map Prod.fst
      let sgn : ℤ := (ρs.map fun p => if p.2 then (1 : ℤ) else -1).prod
      Odd (weightCount ls 0) ∧
      (ρs.map fun p => resO3ToO2 p.1 p.2).prod = explicitDecomp ρs ∧
      2 * ((ρs.map fun p => resO3ToO2 p.1 p.2).prod).m0p = (weightCount ls 0 : ℤ) + sgn) ∧
    ((resO3ToO2 1 true) ^ 3 =
      4 * rep0p + 3 * rep0m + 6 * repSpin 0 + 3 * repSpin 1 + 1 * repSpin 2 ∧
      ((resO3ToO2 1 true) ^ 3).m0p = 4) ∧
    ((resO3ToO2 1 false) ^ 3 =
      3 * rep0p + 4 * rep0m + 6 * repSpin 0 + 3 * repSpin 1 + 1 * repSpin 2 ∧
      ((resO3ToO2 1 false) ^ 3).m0p = 3) ∧
    ((resO3ToO2 1 true) ^ 4 =
      10 * rep0p + 9 * rep0m + 16 * repSpin 0 + 10 * repSpin 1 + 4 * repSpin 2 + 1 * repSpin 3 ∧
      ((resO3ToO2 1 true) ^ 4).m0p = 10) ∧
    ((resO3ToO2 1 false) ^ 4 =
      10 * rep0p + 9 * rep0m + 16 * repSpin 0 + 10 * repSpin 1 + 4 * repSpin 2 + 1 * repSpin 3 ∧
      ((resO3ToO2 1 false) ^ 4).m0p = 10) ∧
    ((resO3ToO2 2 true) ^ 3 =
      10 * rep0p + 9 * rep0m + 18 * repSpin 0 + 15 * repSpin 1 + 10 * repSpin 2 +
        6 * repSpin 3 + 3 * repSpin 4 + 1 * repSpin 5 ∧
      ((resO3ToO2 2 true) ^ 3).m0p = 10) ∧
    ((resO3ToO2 2 false) ^ 3 =
      9 * rep0p + 10 * rep0m + 18 * repSpin 0 + 15 * repSpin 1 + 10 * repSpin 2 +
        6 * repSpin 3 + 3 * repSpin 4 + 1 * repSpin 5 ∧
      ((resO3ToO2 2 false) ^ 3).m0p = 9) ∧
    ((resO3ToO2 2 true) ^ 4 =
      43 * rep0p + 42 * rep0m + 80 * repSpin 0 + 68 * repSpin 1 + 52 * repSpin 2 +
        35 * repSpin 3 + 20 * repSpin 4 + 10 * repSpin 5 + 4 * repSpin 6 + 1 * repSpin 7 ∧
      ((resO3ToO2 2 true) ^ 4).m0p = 43) ∧
    ((resO3ToO2 2 false) ^ 4 =
      43 * rep0p + 42 * rep0m + 80 * repSpin 0 + 68 * repSpin 1 + 52 * repSpin 2 +
        35 * repSpin 3 + 20 * repSpin 4 + 10 * repSpin 5 + 4 * repSpin 6 + 1 * repSpin 7 ∧
      ((resO3ToO2 2 false) ^ 4).m0p = 43) := by
  sorry

end

end OMA.S_mo_479612
