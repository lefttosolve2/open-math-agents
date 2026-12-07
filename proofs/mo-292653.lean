import OMAStatements.S_mo_292653
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Separation.Hausdorff

/-!
# Disproof of MathOverflow 292653 (Serre's strict cohomological dimension exercise)

We refute the inequality `scd_p(G) ≤ scd_p(G / H) + cd_p(H)` for a profinite group `G` and closed
normal subgroup `H` with `cd_p(G / H) ≠ 0` (J.-P. Serre, *Galois Cohomology*, Ch. I, Sec. 3.3).
At `p = 3`, let `G = (ℤ₃ × ℤ₃) ⋊ ℤ₃` be the unimodular meta-abelian pro-`3` group in which the
generator of `ℤ₃` acts diagonally by `(4⁻¹, 4)`, and let `H = ℤ₃ × {0} ⋊ {0}`. Then `H` is closed
and normal in `G` with `cd_3(H) ≤ 1`, the non-unimodular quotient `Q = G / H ≅ ℤ₃ ⋊₄ ℤ₃` satisfies
`cd_3(Q) ≠ 0` and `scd_3(Q) ≤ 2` (in fact `cd_3(Q) = scd_3(Q) = 2`), whereas `H^4(G, ℤ)(3) ≠ 0`,
so `scd_3(G) ≥ 4 > 3 = scd_3(G / H) + cd_3(H)` (in fact `cd_3(G) = 3` and `scd_3(G) = 4`).
-/

namespace MO292653

open OMA.S_mo_292653 Finset Filter

/-! ## Section 1: Continuous cochains, cohomology functoriality, and coinduction -/

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G]
variable {A : Type} [AddCommGroup A] [DistribMulAction G A]

lemma isContCochain_iff {q : ℕ} {f : (Fin q → G) → A} :
    IsContCochain G A q f ↔ ∀ x, ∃ U : Set (Fin q → G), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = f x :=
  ⟨fun hf x => ⟨_, hf x, rfl, fun _ h => h⟩, fun hf x => isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨U, hUo, hyU, hU⟩ := hf y
    exact mem_of_superset (hUo.mem_nhds hyU) fun z hz => (hU z hz).trans hy⟩

lemma isContCochain_const (q : ℕ) (a : A) : IsContCochain G A q (fun _ => a) :=
  fun _ => by simpa using isOpen_univ

lemma isContCochain_zero (q : ℕ) : IsContCochain G A q (0 : (Fin q → G) → A) :=
  isContCochain_const q 0

lemma isContCochain_add {q : ℕ} {f g : (Fin q → G) → A}
    (hf : IsContCochain G A q f) (hg : IsContCochain G A q g) :
    IsContCochain G A q (f + g) :=
  isContCochain_iff.2 fun x => ⟨_, (hf x).inter (hg x), ⟨rfl, rfl⟩,
    fun y ⟨h1, h2⟩ => congr_arg₂ (· + ·) h1 h2⟩

lemma isContCochain_neg {q : ℕ} {f : (Fin q → G) → A} (hf : IsContCochain G A q f) :
    IsContCochain G A q (-f) :=
  isContCochain_iff.2 fun x => ⟨_, hf x, rfl, fun y h => congr_arg Neg.neg h⟩

lemma isContCochain_sub {q : ℕ} {f g : (Fin q → G) → A}
    (hf : IsContCochain G A q f) (hg : IsContCochain G A q g) :
    IsContCochain G A q (f - g) := by
  simpa [sub_eq_add_neg] using isContCochain_add hf (isContCochain_neg hg)

lemma isContCochain_zsmul {q : ℕ} (c : ℤ) {f : (Fin q → G) → A} (hf : IsContCochain G A q f) :
    IsContCochain G A q (c • f) :=
  isContCochain_iff.2 fun x => ⟨_, hf x, rfl, fun y h => congr_arg (c • ·) h⟩

lemma isContCochain_nsmul {q : ℕ} (c : ℕ) {f : (Fin q → G) → A} (hf : IsContCochain G A q f) :
    IsContCochain G A q (c • f) :=
  isContCochain_iff.2 fun x => ⟨_, hf x, rfl, fun y h => congr_arg (c • ·) h⟩

lemma isContCochain_sum {ι : Type} (s : Finset ι) {q : ℕ} (f : ι → (Fin q → G) → A)
    (hf : ∀ i ∈ s, IsContCochain G A q (f i)) :
    IsContCochain G A q (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert isContCochain_zero (G := G) (A := A) q using 1
    ext x; simp
  | @insert i s hi ih =>
    have h1 := hf i (mem_insert_self i s)
    have h2 := ih fun j hj => hf j (mem_insert_of_mem hj)
    convert isContCochain_add h1 h2 using 1
    ext x; simp [sum_insert hi]

lemma isContCochain_comp {G' B : Type} [TopologicalSpace G'] {q r : ℕ}
    {f : (Fin q → G) → B} (hf : IsContCochain G B q f)
    {φ : (Fin r → G') → (Fin q → G)} (hφ : Continuous φ) :
    IsContCochain G' B r (f ∘ φ) :=
  fun x => hφ.isOpen_preimage _ (hf (φ x))

lemma isContCochain_post {B : Type} {q : ℕ} {f : (Fin q → G) → A}
    (hf : IsContCochain G A q f) (ψ : A → B) :
    IsContCochain G B q (ψ ∘ f) :=
  fun x => isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset ((hf y).mem_nhds rfl) fun z hz => (congr_arg ψ hz).trans hy

lemma continuous_faceTuple [ContinuousMul G] {q : ℕ} (i : Fin q) :
    Continuous (faceTuple (G := G) i) := by
  refine continuous_pi fun j => ?_
  unfold faceTuple
  split_ifs
  · exact continuous_apply _
  · exact (continuous_apply _).mul (continuous_apply _)
  · exact continuous_apply _

lemma isContCochain_cochainDiff [IsTopologicalGroup G] (hA : IsDiscreteGModule G A)
    {q : ℕ} {f : (Fin q → G) → A} (hf : IsContCochain G A q f) :
    IsContCochain G A (q + 1) (cochainDiff q f) := by
  have h0 : IsContCochain G A (q + 1) (fun x => x 0 • f (fun j => x j.succ)) := by
    refine isContCochain_iff.2 fun x => ?_
    let a := f (fun j => x j.succ)
    have hst : IsOpen {g : G | g • a = x 0 • a} := by
      have : {g : G | g • a = x 0 • a} = (fun g => (x 0)⁻¹ * g) ⁻¹' {g : G | g • a = a} := by
        ext g; simp [mul_smul, inv_smul_eq_iff]
      rw [this]; exact (continuous_mul_left _).isOpen_preimage _ (hA a)
    have hU1 : IsOpen ((fun y : Fin (q + 1) → G => y 0) ⁻¹' {g : G | g • a = x 0 • a}) :=
      hst.preimage (continuous_apply (0 : Fin (q + 1)))
    have hU2 : IsOpen {y : Fin (q + 1) → G | f (fun j => y j.succ) = a} :=
      (continuous_pi fun j => continuous_apply j.succ).isOpen_preimage _ (hf _)
    exact ⟨_, hU1.inter hU2, ⟨rfl, rfl⟩, fun y ⟨hy1, hy2⟩ => by dsimp at hy1 hy2 ⊢; rw [hy2, hy1]⟩
  have h1 : IsContCochain G A (q + 1)
      (fun x => ∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 1) • f (faceTuple i x)) :=
    isContCochain_sum univ _ fun i _ =>
      isContCochain_zsmul _ (isContCochain_comp hf (continuous_faceTuple i))
  have h2 : IsContCochain G A (q + 1)
      (fun x => (-1 : ℤ) ^ (q + 1) • f (fun j => x j.castSucc)) :=
    isContCochain_zsmul _ (isContCochain_comp hf (continuous_pi fun j => continuous_apply _))
  exact isContCochain_add (isContCochain_add h0 h1) h2

lemma cochainDiff_zero (q : ℕ) : cochainDiff q (0 : (Fin q → G) → A) = 0 := by
  funext x; simp [cochainDiff]

lemma cochainDiff_add (q : ℕ) (f g : (Fin q → G) → A) :
    cochainDiff q (f + g) = cochainDiff q f + cochainDiff q g := by
  funext x; simp [cochainDiff, smul_add, sum_add_distrib]; abel

lemma cochainDiff_neg (q : ℕ) (f : (Fin q → G) → A) :
    cochainDiff q (-f) = -cochainDiff q f := by
  funext x; simp [cochainDiff, sum_neg_distrib]; abel

lemma cochainDiff_sub (q : ℕ) (f g : (Fin q → G) → A) :
    cochainDiff q (f - g) = cochainDiff q f - cochainDiff q g := by
  simp [sub_eq_add_neg, cochainDiff_add, cochainDiff_neg]

lemma cochainDiff_nsmul (q c : ℕ) (f : (Fin q → G) → A) :
    cochainDiff q (c • f) = c • cochainDiff q f := by
  induction c with
  | zero => simp [cochainDiff_zero]
  | succ c ih => simp [add_nsmul, one_nsmul, cochainDiff_add, ih]

lemma cochainDiff_zsmul (q : ℕ) (c : ℤ) (f : (Fin q → G) → A) :
    cochainDiff q (c • f) = c • cochainDiff q f := by
  cases c with
  | ofNat n => simpa using cochainDiff_nsmul q n f
  | negSucc n => simp [negSucc_zsmul, cochainDiff_neg, cochainDiff_nsmul]

lemma cochainDiff_map {B : Type} [AddCommGroup B] [DistribMulAction G B]
    (φ : A →+ B) (hφ : ∀ (g : G) a, φ (g • a) = g • φ a) (q : ℕ) (f : (Fin q → G) → A) :
    cochainDiff q (φ ∘ f) = φ ∘ cochainDiff q f := by
  funext x; simp [cochainDiff, hφ, map_sum, map_zsmul]

lemma faceTuple_succ {q : ℕ} (i : Fin q) (x : Fin (q + 2) → G) :
    faceTuple i (fun j => x j.succ) = fun j => faceTuple i.succ x j.succ := by
  funext j; simp only [faceTuple, Fin.val_succ, add_lt_add_iff_right, add_left_inj]; rfl

lemma faceTuple_zero_succ {q : ℕ} (x : Fin (q + 2) → G) :
    (fun j : Fin q => faceTuple (0 : Fin (q + 1)) x j.succ) = fun j => x j.succ.succ := by
  funext j; simp [faceTuple]

lemma faceTuple_castSucc {q : ℕ} (i : Fin q) (x : Fin (q + 2) → G) :
    faceTuple i (fun j => x j.castSucc) = fun j => faceTuple i.castSucc x j.castSucc := by
  funext j; simp only [faceTuple, Fin.val_castSucc]; rfl

lemma faceTuple_last_castSucc {q : ℕ} (x : Fin (q + 2) → G) :
    (fun j : Fin q => faceTuple (Fin.last q) x j.castSucc) = fun j => x j.castSucc.castSucc := by
  funext j; simp [faceTuple, j.isLt]

lemma faceTuple_faceTuple {q : ℕ} (i : Fin (q + 1)) (j : Fin q) (hji : j.1 < i.1)
    (x : Fin (q + 2) → G) :
    faceTuple j (faceTuple i x) =
      faceTuple ⟨i.1 - 1, by omega⟩ (faceTuple j.castSucc x) := by
  funext k
  simp only [faceTuple, Fin.val_castSucc, Fin.castSucc_mk, Fin.succ_mk]
  have harg : ∀ {a b : Fin (q + 2)}, a.1 = b.1 → x a = x b := fun h => congr_arg x (Fin.ext h)
  simp only [Fin.val_succ, Fin.val_castSucc]
  have hi : i.1 < q + 1 := i.isLt
  have hj : j.1 < q := j.isLt
  have hk : k.1 < q := k.isLt
  have ah : ∀ {a b : Fin (q + 2)}, a.1 = b.1 → x a = x b := @harg
  by_cases h1 : k.1 < j.1
  · rw [if_pos h1, if_pos (by omega), if_pos (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : k.1 = j.1
    · rw [if_pos h2]
      by_cases h3 : j.1 + 1 = i.1
      · have he1 : k.1 = i.1 - 1 := by omega
        have hn1 : ¬ k.1 < i.1 - 1 := by omega
        rw [if_pos (by omega : k.1 < i.1), if_neg (by omega : ¬ k.1 + 1 < i.1),
          if_pos (by omega : k.1 + 1 = i.1), if_neg hn1, if_pos he1,
          if_neg h1, if_pos h2, if_neg (by omega : ¬ k.1 + 1 < j.1),
          if_neg (by omega : ¬ k.1 + 1 = j.1), mul_assoc]
        exact congr_arg₂ (· * ·) (ah (by simp))
          (congr_arg₂ (· * ·) (ah (by simp)) (ah (by simp)))
      · rw [if_pos (by omega : k.1 < i.1), if_pos (by omega : k.1 + 1 < i.1),
          if_pos (by omega : k.1 < i.1 - 1), if_neg h1, if_pos h2]
        exact congr_arg₂ (· * ·) (ah (by simp)) (ah (by simp))
    · rw [if_neg h2]
      by_cases h3 : k.1 + 1 < i.1
      · rw [if_pos h3, if_pos (by omega : k.1 < i.1 - 1), if_neg h1, if_neg h2]
        exact ah (by simp)
      · rw [if_neg h3]
        by_cases h4 : k.1 + 1 = i.1
        · rw [if_pos h4, if_neg (by omega : ¬ k.1 < i.1 - 1), if_pos (by omega : k.1 = i.1 - 1),
            if_neg h1, if_neg h2, if_neg (by omega : ¬ k.1 + 1 < j.1),
            if_neg (by omega : ¬ k.1 + 1 = j.1)]
          exact congr_arg₂ (· * ·) (ah (by simp)) (ah (by simp))
        · rw [if_neg h4, if_neg (by omega : ¬ k.1 < i.1 - 1),
            if_neg (by omega : ¬ k.1 = i.1 - 1), if_neg (by omega : ¬ k.1 + 1 < j.1),
            if_neg (by omega : ¬ k.1 + 1 = j.1)]

/-- The fundamental identity `d^{q+1} ∘ d^q = 0` on inhomogeneous cochains. -/
lemma cochainDiff_comp_zero (q : ℕ) (f : (Fin q → G) → A) :
    cochainDiff (q + 1) (cochainDiff q f) = 0 := by
  funext x
  dsimp only [cochainDiff, Pi.zero_apply]
  simp only [smul_add, zsmul_add, smul_sum, sum_add_distrib]
  -- Expand the three blocks and cancel pairwise.
  have hA1 : x 0 • (x 1 • f (fun j => x j.succ.succ)) +
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i.1 + 1) •
        (faceTuple i x 0 • f (fun j => faceTuple i x j.succ)) =
      ∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 2) •
        (x 0 • f (faceTuple i (fun j => x j.succ))) := by
    rw [Fin.sum_univ_succ]
    have hz : faceTuple (0 : Fin (q + 1)) x 0 = x 0 * x 1 := by simp [faceTuple]
    rw [hz, faceTuple_zero_succ, mul_smul]
    have hrest : ∀ i : Fin q, faceTuple i.succ x 0 = x 0 := fun i => by simp [faceTuple]
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Fin.val_succ, hrest,
      ← faceTuple_succ]
    abel
  have hA1' : x 0 • ∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 1) • f (faceTuple i (fun j => x j.succ)) +
      ∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 2) • (x 0 • f (faceTuple i (fun j => x j.succ))) = 0 := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [pow_succ (-1 : ℤ) (i.1 + 1), mul_neg, mul_one, neg_smul, smul_comm (x 0)]
    exact add_neg_cancel _
  have hA3 : x 0 • ((-1 : ℤ) ^ (q + 1) • f (fun j => (x j.succ.castSucc))) +
      (-1 : ℤ) ^ (q + 2) • (x 0 • f (fun j => x j.castSucc.succ)) = 0 := by
    have heq : (fun j : Fin q => x j.succ.castSucc) = (fun j : Fin q => x j.castSucc.succ) := by
      funext j; exact congr_arg x (Fin.succ_castSucc j).symm
    rw [heq, pow_succ (-1 : ℤ) (q + 1), mul_neg, mul_one, neg_smul, smul_comm (x 0)]
    exact add_neg_cancel _
  have hB3 : (∑ i : Fin (q + 1), (-1 : ℤ) ^ (i.1 + 1) •
        ((-1 : ℤ) ^ (q + 1) • f (fun j => faceTuple i x j.castSucc))) +
      (-1 : ℤ) ^ (q + 2) •
        ((∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 1) • f (faceTuple i (fun j => x j.castSucc))) +
          (-1 : ℤ) ^ (q + 1) • f (fun j => x j.castSucc.castSucc)) = 0 := by
    rw [Fin.sum_univ_castSucc, faceTuple_last_castSucc, zsmul_add, smul_sum]
    simp only [Fin.val_castSucc, Fin.val_last, faceTuple_castSucc, smul_smul, ← pow_add]
    have hlast : (-1 : ℤ) ^ (q + 1 + (q + 1)) • f (fun j => x j.castSucc.castSucc) +
        (-1 : ℤ) ^ (q + 2 + (q + 1)) • f (fun j => x j.castSucc.castSucc) = 0 := by
      have : q + 2 + (q + 1) = (q + 1 + (q + 1)) + 1 := by omega
      rw [this, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]
    have hsum : (∑ x_1 : Fin q, (-1 : ℤ) ^ (x_1.1 + 1 + (q + 1)) •
          f (fun j => faceTuple x_1.castSucc x j.castSucc)) +
        ∑ x_1 : Fin q, (-1 : ℤ) ^ (q + 2 + (x_1.1 + 1)) •
          f (fun j => faceTuple x_1.castSucc x j.castSucc) = 0 := by
      rw [← sum_add_distrib]
      refine sum_eq_zero fun i _ => ?_
      have : q + 2 + (i.1 + 1) = (i.1 + 1 + (q + 1)) + 1 := by omega
      rw [this, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]
    abel_nf at hlast hsum ⊢
    have := congr_arg₂ (· + ·) hsum hlast
    simpa [add_assoc, add_comm, add_left_comm] using this
  have hmid : ∑ i : Fin (q + 1), ∑ j : Fin q,
      ((-1 : ℤ) ^ (i.1 + 1) * (-1 : ℤ) ^ (j.1 + 1)) • f (faceTuple j (faceTuple i x)) = 0 := by
    let S := (univ : Finset (Fin (q + 1) × Fin q))
    rw [← sum_product']
    have hpart : S = S.filter (fun p => p.2.1 < p.1.1) ∪ S.filter (fun p => p.1.1 ≤ p.2.1) := by
      ext p; simp [S, lt_or_ge]
    have hdisj : Disjoint (S.filter fun p => p.2.1 < p.1.1) (S.filter fun p => p.1.1 ≤ p.2.1) :=
      disjoint_filter.2 fun _ _ h1 h2 => not_lt_of_ge h2 h1
    change ∑ p ∈ S, _ = 0
    rw [hpart, sum_union hdisj]
    have hbij : ∑ p ∈ S.filter (fun p => p.2.1 < p.1.1),
        ((-1 : ℤ) ^ (p.1.1 + 1) * (-1 : ℤ) ^ (p.2.1 + 1)) • f (faceTuple p.2 (faceTuple p.1 x)) =
      - ∑ p ∈ S.filter (fun p => p.1.1 ≤ p.2.1),
        ((-1 : ℤ) ^ (p.1.1 + 1) * (-1 : ℤ) ^ (p.2.1 + 1)) •
          f (faceTuple p.2 (faceTuple p.1 x)) := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun p hp => (p.2.castSucc, ⟨p.1.1 - 1, by
          have := (mem_filter.1 hp).2; omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp; have h := (mem_filter.1 hp).2; simp [S]; omega
      · intro p1 hp1 p2 hp2 heq
        have h1 := (mem_filter.1 hp1).2; have h2 := (mem_filter.1 hp2).2
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro p hp; have h := (mem_filter.1 hp).2
        refine ⟨(p.2.succ, ⟨p.1.1, by omega⟩), by simp [S]; omega, ?_⟩
        ext <;> simp
      · intro p hp; have h := (mem_filter.1 hp).2
        rw [faceTuple_faceTuple p.1 p.2 h x]
        dsimp only [Fin.val_castSucc]
        rw [← pow_add, ← pow_add, ← neg_smul]
        congr 1
        have : p.1.1 + 1 + (p.2.1 + 1) = (p.2.1 + 1 + (p.1.1 - 1 + 1)) + 1 := by omega
        rw [this, pow_succ, mul_neg, mul_one]
    rw [hbij, neg_add_cancel]
  simp only [smul_smul] at hmid ⊢
  -- Combine all five cancellations.
  have htot := congr_arg₂ (· + ·)
    (congr_arg₂ (· + ·) hA1' hA3) (congr_arg₂ (· + ·) hmid hB3)
  simp only [add_zero] at htot
  rw [← hA1] at htot
  simp only [smul_sum, zsmul_add, smul_smul] at hA1' hA3 hB3 htot ⊢
  have h01 : (Fin.succ (0 : Fin (q + 1))) = (1 : Fin (q + 2)) := Fin.ext rfl
  simp only [h01, mul_smul, sub_eq_add_neg, neg_smul, one_smul] at htot ⊢
  have he1 : ∀ k : ℕ, (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := fun k => by
    rw [pow_succ, mul_neg, mul_one]
  have he2 : ∀ k : ℕ, (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := fun k => by
    rw [pow_add]; simp
  have hcs0 : (Fin.castSucc (0 : Fin (q + 1))) = (0 : Fin (q + 2)) := Fin.ext rfl
  have hcsu : (fun j : Fin q => x j.castSucc.succ) = (fun j : Fin q => x j.succ.castSucc) :=
    funext fun j => congr_arg x (Fin.ext rfl)
  simp only [he2, he1, hcs0, hcsu, neg_smul, smul_neg, sum_neg_distrib,
    smul_comm ((-1 : ℤ) ^ q) (x 0)] at htot ⊢
  convert htot using 1; abel

/-- Every continuous coboundary is a continuous cocycle. -/
lemma isContCocycle_cochainDiff [IsTopologicalGroup G] (hA : IsDiscreteGModule G A)
    {q : ℕ} {h : (Fin q → G) → A} (hh : IsContCochain G A q h) :
    IsContCocycle G A (q + 1) (cochainDiff q h) :=
  ⟨isContCochain_cochainDiff hA hh, cochainDiff_comp_zero q h⟩

/-- Connecting homomorphism and exactness for a short exact sequence `0 → A → B → C → 0`. -/
lemma ses_exact_step [IsTopologicalGroup G]
    {B C : Type} [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C]
    (hA : IsDiscreteGModule G A) (hB : IsDiscreteGModule G B)
    (ι : A →+ B) (π : B →+ C)
    (hιG : ∀ (g : G) a, ι (g • a) = g • ι a) (hπG : ∀ (g : G) b, π (g • b) = g • π b)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ b, π b = 0 ↔ ∃ a, ι a = b)
    {q : ℕ} {f : (Fin q → G) → C} (hf : IsContCocycle G C q f) :
    ∃ g : (Fin (q + 1) → G) → A, IsContCocycle G A (q + 1) g ∧
      (∀ m : ℕ, IsContCoboundary G C q (m • f) → IsContCoboundary G A (q + 1) (m • g)) ∧
      (IsContCoboundary G A (q + 1) g →
        ∃ b : (Fin q → G) → B, IsContCocycle G B q b ∧ π ∘ b = f) := by
  choose σ hσ using hπ
  let sf : (Fin q → G) → B := σ ∘ f
  have hsf : IsContCochain G B q sf := isContCochain_post hf.1 σ
  have hker : ∀ x, ∃ a, ι a = cochainDiff q sf x := fun x => (hex _).1 <| by
    have := congr_fun (cochainDiff_map π hπG q sf) x
    have hπsf : π ∘ sf = f := funext fun y => hσ (f y)
    rw [hπsf, hf.2] at this; exact this.symm
  choose g hg using hker
  have hιg : ι ∘ g = cochainDiff q sf := funext hg
  have hgc : IsContCochain G A (q + 1) g := fun x => by
    convert isContCochain_cochainDiff hB hsf x using 1
    ext y; exact hι.eq_iff.symm.trans (by simp [hg])
  have hgd : cochainDiff (q + 1) g = 0 := by
    funext x; apply hι; change ι (cochainDiff (q + 1) g x) = ι 0; rw [map_zero]
    have := congr_fun (cochainDiff_map ι hιG (q + 1) g) x
    rw [hιg, cochainDiff_comp_zero] at this; exact this.symm
  refine ⟨g, ⟨hgc, hgd⟩, ?_, ?_⟩
  · intro m hm
    cases q with
    | zero =>
      change m • f = 0 at hm
      have hk0 : ∀ x, ∃ a, ι a = (m • sf) x := fun x => (hex _).1 <| by
        change π (m • σ (f x)) = 0; rw [map_nsmul, hσ]; exact congr_fun hm x
      choose a0 ha0 using hk0
      refine ⟨a0, fun x => ?_, funext fun x => hι ?_⟩
      · convert isContCochain_nsmul m hsf x using 1
        ext y; exact hι.eq_iff.symm.trans (by simp [ha0])
      · have := congr_fun (cochainDiff_map ι hιG 0 a0) x
        rw [show ι ∘ a0 = m • sf from funext ha0, cochainDiff_nsmul, ← hιg] at this
        simpa using this.symm
    | succ q =>
      obtain ⟨c0, hc0, hdc0⟩ := hm
      let sc0 : (Fin q → G) → B := σ ∘ c0
      have hsc0 : IsContCochain G B q sc0 := isContCochain_post hc0 σ
      have hk1 : ∀ x, ∃ a, ι a = (m • sf - cochainDiff q sc0) x := fun x => (hex _).1 <| by
        have h1 := congr_fun (cochainDiff_map π hπG q sc0) x
        have : π ∘ sc0 = c0 := funext fun y => hσ (c0 y)
        rw [this, hdc0] at h1
        change π (m • σ (f x) - cochainDiff q sc0 x) = 0
        have h1' : π (cochainDiff q sc0 x) = m • f x := h1.symm
        rw [map_sub, map_nsmul, hσ, h1']; exact sub_self _
      choose a0 ha0 using hk1
      have hιa0 : ι ∘ a0 = m • sf - cochainDiff q sc0 := funext ha0
      refine ⟨a0, fun x => ?_, funext fun x => hι ?_⟩
      · convert isContCochain_sub (isContCochain_nsmul m hsf)
          (isContCochain_cochainDiff hB hsc0) x using 1
        ext y; exact hι.eq_iff.symm.trans (by simp [ha0])
      · have := congr_fun (cochainDiff_map ι hιG (q + 1) a0) x
        rw [hιa0, cochainDiff_sub, cochainDiff_comp_zero, sub_zero, cochainDiff_nsmul,
          ← hιg] at this
        simpa using this.symm
  · rintro ⟨a1, ha1, hda1⟩
    refine ⟨sf - ι ∘ a1, ⟨isContCochain_sub hsf (isContCochain_post ha1 ι), ?_⟩, ?_⟩
    · rw [cochainDiff_sub, cochainDiff_map ι hιG, hda1, ← hιg, sub_self]
    · funext x
      have h0 : π (ι (a1 x)) = 0 := (hex _).2 ⟨a1 x, rfl⟩
      simp [sf, hσ, h0]

/-- In a finite group `G`, `|G| • f` is a coboundary for every `(q + 1)`-cocycle `f`. -/
lemma fintype_card_nsmul_coboundary [Fintype G] {q : ℕ} {f : (Fin (q + 1) → G) → A}
    (hf : cochainDiff (q + 1) f = 0) :
    ∃ h : (Fin q → G) → A, cochainDiff q h = Fintype.card G • f := by
  let h : (Fin q → G) → A := fun y => (-1 : ℤ) ^ (q + 1) • ∑ g : G, f (Fin.snoc y g)
  refine ⟨h, funext fun x => ?_⟩
  have hsum : ∑ g : G, cochainDiff (q + 1) f (Fin.snoc x g) = 0 := by
    simp [congr_fun hf]
  dsimp only [cochainDiff, h] at hsum ⊢
  simp only [sum_add_distrib] at hsum
  have h0 : (fun g : G => (Fin.snoc x g : Fin (q + 2) → G) 0 •
      f (fun j => (Fin.snoc x g : Fin (q + 2) → G) j.succ)) =
      fun g => x 0 • f (Fin.snoc (fun j => x j.succ) g) := by
    funext g
    have hsn0 : (Fin.snoc x g : Fin (q + 2) → G) 0 = x 0 := by
      simpa using Fin.snoc_castSucc x g (0 : Fin (q + 1))
    have hsns : (fun j : Fin (q + 1) => (Fin.snoc x g : Fin (q + 2) → G) j.succ) =
        Fin.snoc (fun j => x j.succ) g := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [Fin.snoc]
      | cast j =>
        change (Fin.snoc x g : Fin (q + 2) → G) j.succ.castSucc = _
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [hsn0, hsns]
  have hmid : ∑ g : G, ∑ i : Fin (q + 1),
        (-1 : ℤ) ^ (i.1 + 1) • f (faceTuple i (Fin.snoc x g)) =
      (∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 1) • ∑ g : G, f (Fin.snoc (faceTuple i x) g)) +
        (-1 : ℤ) ^ (q + 1) • ∑ g : G, f (Fin.snoc (fun j => x j.castSucc) g) := by
    rw [sum_comm, Fin.sum_univ_castSucc]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← smul_sum]; congr 1; refine sum_congr rfl fun g _ => congr_arg f ?_
      funext j
      induction j using Fin.lastCases with
      | last =>
        have h1 : ¬ q < i.1 := by omega
        have h2 : q ≠ i.1 := by omega
        simp [faceTuple, h1, h2]
      | cast j =>
        have hcs : ∀ u : Fin (q + 1), (Fin.snoc x g : Fin (q + 2) → G) u.castSucc = x u :=
          fun u => @Fin.snoc_castSucc (q + 1) (fun _ => G) g x u
        have hcss : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [@Fin.snoc_castSucc q (fun _ => G) g (faceTuple i x) j]
        simp only [faceTuple, Fin.val_castSucc, hcss, hcs]
    · simp only [Fin.val_last, ← smul_sum]; congr 1
      have hfl : ∀ g : G, faceTuple (Fin.last q) (Fin.snoc x g) =
          Fin.snoc (fun j => x j.castSucc) (x (Fin.last q) * g) := fun g => by
        funext j
        induction j using Fin.lastCases with
        | last =>
          simp only [faceTuple, Fin.val_last, lt_irrefl, ↓reduceIte, Fin.snoc_last]
          change (Fin.snoc x g : Fin (q + 2) → G) (Fin.last q).castSucc *
            (Fin.snoc x g : Fin (q + 2) → G) (Fin.last (q + 1)) = _
          rw [Fin.snoc_castSucc, Fin.snoc_last]
        | cast j =>
          simp only [faceTuple, Fin.val_castSucc, Fin.val_last, j.isLt, ↓reduceIte,
            Fin.snoc_castSucc]
      simp_rw [hfl]
      exact Equiv.sum_comp (Equiv.mulLeft (x (Fin.last q)))
        (fun g => f (Fin.snoc (fun j => x j.castSucc) g))
  have hlast : ∑ g : G, (-1 : ℤ) ^ (q + 2) •
      f (fun j => (Fin.snoc x g : Fin (q + 2) → G) j.castSucc) =
      (-1 : ℤ) ^ (q + 2) • (Fintype.card G • f x) := by
    have : ∀ g : G, (fun j : Fin (q + 1) => (Fin.snoc x g : Fin (q + 2) → G) j.castSucc) = x := fun g => by
      funext j; exact @Fin.snoc_castSucc (q + 1) (fun _ => G) g x j
    simp only [this, sum_const, card_univ]; rw [smul_comm]
  simp only [h0, hmid, hlast, ← smul_sum] at hsum
  have hmul := congr_arg ((-1 : ℤ) ^ (q + 1) • ·) hsum
  simp only [smul_zero, zsmul_add, smul_sum, smul_comm ((-1 : ℤ) ^ (q + 1)) (x 0)] at hmul
  have hsign1 : ∀ a : A, (-1 : ℤ) ^ (q + 1) • ((-1 : ℤ) ^ (q + 1) • a) = a := fun a => by
    rw [smul_smul, ← pow_add, show q + 1 + (q + 1) = 2 * (q + 1) by omega, pow_mul]; simp
  have hsign2 : ∀ a : A, (-1 : ℤ) ^ (q + 1) • ((-1 : ℤ) ^ (q + 2) • a) = -a := fun a => by
    rw [smul_smul, ← pow_add, show q + 1 + (q + 2) = 2 * (q + 1) + 1 by omega, pow_succ, pow_mul]
    simp
  rw [hsign2] at hmul
  refine eq_of_sub_eq_zero ?_
  simp only [hsign1, neg_smul, one_smul, sub_eq_add_neg] at hmul ⊢
  convert hmul using 1
  simp only [smul_sum, smul_smul, Pi.smul_apply, hsign1]
  have hsw : ∀ (k : ℕ) (a : A), ((-1 : ℤ) ^ (q + 1) * (-1 : ℤ) ^ k) • a =
      (-1 : ℤ) ^ k • ((-1 : ℤ) ^ (q + 1) • a) := fun k a => by rw [smul_smul, mul_comm]
  have hsw' : ∀ (k : ℕ) (a : A), ((-1 : ℤ) ^ k * (-1 : ℤ) ^ (q + 1)) • a =
      (-1 : ℤ) ^ k • ((-1 : ℤ) ^ (q + 1) • a) := fun k a => by rw [smul_smul]
  simp only [show (-1 : ℤ) • (1 : ℤ) = -1 from rfl, hsw, hsw', ← smul_sum, add_comm 1]; abel

/-- Invariance of `cohomologicalDim` under a topological group isomorphism. -/
lemma cohomologicalDim_congr (p : ℕ) {G' : Type} [Group G'] [TopologicalSpace G']
    (e : G ≃* G') (hc1 : Continuous e) (hc2 : Continuous e.symm) :
    cohomologicalDim p G = cohomologicalDim p G' := by
  have htr : ∀ {H1 H2 : Type} [Group H1] [TopologicalSpace H1] [Group H2] [TopologicalSpace H2]
      (φ : H1 ≃* H2), Continuous φ → Continuous φ.symm →
      ∀ (q : ℕ) (B : Type) [AddCommGroup B] [DistribMulAction H2 B],
        IsDiscreteGModule H2 B → IsTorsionGroup B →
        (∀ (C : Type) [AddCommGroup C] [DistribMulAction H1 C],
          IsDiscreteGModule H1 C → IsTorsionGroup C → HasTrivialPPrimaryCohomology p H1 C q) →
        HasTrivialPPrimaryCohomology p H2 B q := by
    intro H1 H2 _ _ _ _ φ hφ1 hφ2 q B _ _ hBd hBt hall f hf ⟨k, hk⟩
    letI : DistribMulAction H1 B :=
      { smul := fun g b => φ g • b
        one_smul := fun b => by change φ 1 • b = b; rw [map_one, one_smul]
        mul_smul := fun g1 g2 b => by change φ (g1 * g2) • b = φ g1 • φ g2 • b; rw [map_mul, mul_smul]
        smul_zero := fun g => smul_zero _
        smul_add := fun g b1 b2 => smul_add _ _ _ }
    have hCd : IsDiscreteGModule H1 B := fun b => hφ1.isOpen_preimage _ (hBd b)
    let ψ : ∀ {r : ℕ}, (Fin r → H1) → (Fin r → H2) := fun x i => φ (x i)
    have hψ : ∀ {r : ℕ}, Continuous (ψ (r := r)) :=
      continuous_pi fun i => hφ1.comp (continuous_apply i)
    have hdiff : ∀ {r : ℕ} (u : (Fin r → H2) → B),
        cochainDiff (G := H1) r (u ∘ ψ) =
          cochainDiff (G := H2) r u ∘ fun x i => φ (x i) := by
      intro r u; funext x; dsimp [cochainDiff, ψ]
      congr 2; refine sum_congr rfl fun i _ => ?_
      congr 2; funext j; simp only [faceTuple]; split_ifs <;> simp
    have hfc : IsContCocycle H1 B q (f ∘ ψ) :=
      ⟨isContCochain_comp hf.1 hψ, by rw [hdiff, hf.2]; rfl⟩
    have hkc : IsContCoboundary H1 B q ((p ^ k) • (f ∘ ψ)) := by
      cases q with
      | zero => change (p ^ k) • f = 0 at hk; funext x; exact congr_fun hk (ψ x)
      | succ q =>
        obtain ⟨h, hh, hdh⟩ := hk
        refine ⟨h ∘ fun x i => φ (x i),
          isContCochain_comp hh (continuous_pi fun i => hφ1.comp (continuous_apply i)), ?_⟩
        rw [hdiff, hdh]; rfl
    have hres := hall B hCd hBt (f ∘ ψ) hfc ⟨k, hkc⟩
    cases q with
    | zero =>
      change f ∘ ψ = 0 at hres
      funext x
      have := congr_fun hres (fun i => φ.symm (x i))
      simpa [ψ] using this
    | succ q =>
      obtain ⟨h, hh, hdh⟩ := hres
      let ξ : (Fin q → H2) → (Fin q → H1) := fun x i => φ.symm (x i)
      refine ⟨h ∘ ξ, isContCochain_comp hh (continuous_pi fun i => hφ2.comp (continuous_apply i)),
        funext fun x => ?_⟩
      have := congr_fun hdh (fun i => φ.symm (x i))
      have hthis : cochainDiff (G := H1) q h (fun i => φ.symm (x i)) =
          f (fun i => φ (φ.symm (x i))) := this
      have hfx : f x = f (fun i => φ (φ.symm (x i))) := by simp only [MulEquiv.apply_symm_apply]
      rw [hfx, ← hthis]; dsimp [cochainDiff, ξ, ψ]
      refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_
        (sum_congr rfl fun i _ => congr_arg _ (congr_arg h (funext fun j => ?_)))) rfl
      · exact congr_arg (fun g : H2 => g • h (fun i => φ.symm (x i.succ)))
          (MulEquiv.apply_symm_apply φ (x 0)).symm
      · dsimp [faceTuple]; split_ifs <;> simp [map_mul]
  unfold cohomologicalDim; congr 1; ext n
  exact ⟨fun h q hq B _ _ h1 h2 => htr e hc1 hc2 q B h1 h2 (h q hq),
    fun h q hq B _ _ h1 h2 => htr e.symm hc2 hc1 q B h1 h2 (h q hq)⟩

/-- Invariance of `strictCohomologicalDim` under a topological group isomorphism. -/
lemma strictCohomologicalDim_congr (p : ℕ) {G' : Type} [Group G'] [TopologicalSpace G']
    (e : G ≃* G') (hc1 : Continuous e) (hc2 : Continuous e.symm) :
    strictCohomologicalDim p G = strictCohomologicalDim p G' := by
  have htr : ∀ {H1 H2 : Type} [Group H1] [TopologicalSpace H1] [Group H2] [TopologicalSpace H2]
      (φ : H1 ≃* H2), Continuous φ → Continuous φ.symm →
      ∀ (q : ℕ) (B : Type) [AddCommGroup B] [DistribMulAction H2 B],
        IsDiscreteGModule H2 B →
        (∀ (C : Type) [AddCommGroup C] [DistribMulAction H1 C],
          IsDiscreteGModule H1 C → HasTrivialPPrimaryCohomology p H1 C q) →
        HasTrivialPPrimaryCohomology p H2 B q := by
    intro H1 H2 _ _ _ _ φ hφ1 hφ2 q B _ _ hBd hall f hf ⟨k, hk⟩
    letI : DistribMulAction H1 B :=
      { smul := fun g b => φ g • b
        one_smul := fun b => by change φ 1 • b = b; rw [map_one, one_smul]
        mul_smul := fun g1 g2 b => by change φ (g1 * g2) • b = φ g1 • φ g2 • b; rw [map_mul, mul_smul]
        smul_zero := fun g => smul_zero _
        smul_add := fun g b1 b2 => smul_add _ _ _ }
    have hCd : IsDiscreteGModule H1 B := fun b => hφ1.isOpen_preimage _ (hBd b)
    let ψ : ∀ {r : ℕ}, (Fin r → H1) → (Fin r → H2) := fun x i => φ (x i)
    have hψ : ∀ {r : ℕ}, Continuous (ψ (r := r)) :=
      continuous_pi fun i => hφ1.comp (continuous_apply i)
    have hdiff : ∀ {r : ℕ} (u : (Fin r → H2) → B),
        cochainDiff (G := H1) r (u ∘ ψ) =
          cochainDiff (G := H2) r u ∘ fun x i => φ (x i) := by
      intro r u; funext x; dsimp [cochainDiff, ψ]
      congr 2; refine sum_congr rfl fun i _ => ?_
      congr 2; funext j; simp only [faceTuple]; split_ifs <;> simp
    have hfc : IsContCocycle H1 B q (f ∘ ψ) :=
      ⟨isContCochain_comp hf.1 hψ, by rw [hdiff, hf.2]; rfl⟩
    have hkc : IsContCoboundary H1 B q ((p ^ k) • (f ∘ ψ)) := by
      cases q with
      | zero => change (p ^ k) • f = 0 at hk; funext x; exact congr_fun hk (ψ x)
      | succ q =>
        obtain ⟨h, hh, hdh⟩ := hk
        refine ⟨h ∘ fun x i => φ (x i),
          isContCochain_comp hh (continuous_pi fun i => hφ1.comp (continuous_apply i)), ?_⟩
        rw [hdiff, hdh]; rfl
    have hres := hall B hCd (f ∘ ψ) hfc ⟨k, hkc⟩
    cases q with
    | zero =>
      change f ∘ ψ = 0 at hres; funext x
      simpa [ψ] using congr_fun hres (fun i => φ.symm (x i))
    | succ q =>
      obtain ⟨h, hh, hdh⟩ := hres
      let ξ : (Fin q → H2) → (Fin q → H1) := fun x i => φ.symm (x i)
      refine ⟨h ∘ ξ, isContCochain_comp hh (continuous_pi fun i => hφ2.comp (continuous_apply i)),
        funext fun x => ?_⟩
      have := congr_fun hdh (fun i => φ.symm (x i))
      have hthis : cochainDiff (G := H1) q h (fun i => φ.symm (x i)) =
          f (fun i => φ (φ.symm (x i))) := this
      have hfx : f x = f (fun i => φ (φ.symm (x i))) := by simp only [MulEquiv.apply_symm_apply]
      rw [hfx, ← hthis]; dsimp [cochainDiff, ξ, ψ]
      refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_
        (sum_congr rfl fun i _ => congr_arg _ (congr_arg h (funext fun j => ?_)))) rfl
      · exact congr_arg (fun g : H2 => g • h (fun i => φ.symm (x i.succ)))
          (MulEquiv.apply_symm_apply φ (x 0)).symm
      · dsimp [faceTuple]; split_ifs <;> simp [map_mul]
  unfold strictCohomologicalDim; congr 1; ext n
  exact ⟨fun h q hq B _ _ h1 => htr e hc1 hc2 q B h1 (h q hq),
    fun h q hq B _ _ h1 => htr e.symm hc2 hc1 q B h1 (h q hq)⟩

/-- Locally constant functions `G → A` (the coinduced discrete `G`-module). -/
def Coind (G A : Type) [TopologicalSpace G] [AddCommGroup A] : Type :=
  {u : G → A // ∀ x : G, IsOpen {y : G | u y = u x}}

instance : AddCommGroup (Coind G A) where
  zero := ⟨0, fun _ => by simpa using isOpen_univ⟩
  add u v := ⟨u.1 + v.1, fun x => isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset (((u.2 y).inter (v.2 y)).mem_nhds ⟨rfl, rfl⟩) fun z ⟨h1, h2⟩ => by
      change u.1 z + v.1 z = u.1 x + v.1 x; rw [h1, h2]; exact hy⟩
  neg u := ⟨-u.1, fun x => by simpa using u.2 x⟩
  sub u v := ⟨u.1 - v.1, fun x => isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset (((u.2 y).inter (v.2 y)).mem_nhds ⟨rfl, rfl⟩) fun z ⟨h1, h2⟩ => by
      change u.1 z - v.1 z = u.1 x - v.1 x; rw [h1, h2]; exact hy⟩
  nsmul n u := ⟨n • u.1, fun x => isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset ((u.2 y).mem_nhds rfl) fun z h1 => by
      change n • u.1 z = n • u.1 x; rw [h1]; exact hy⟩
  zsmul n u := ⟨n • u.1, fun x => isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset ((u.2 y).mem_nhds rfl) fun z h1 => by
      change n • u.1 z = n • u.1 x; rw [h1]; exact hy⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

instance [IsTopologicalGroup G] : DistribMulAction G (Coind G A) where
  smul g u := ⟨fun x => u.1 (x * g), fun x => (continuous_mul_right g).isOpen_preimage _ (u.2 _)⟩
  one_smul u := Subtype.ext (funext fun x => congr_arg u.1 (mul_one x))
  mul_smul g1 g2 u := Subtype.ext (funext fun x => congr_arg u.1 (mul_assoc x g1 g2).symm)
  smul_zero _ := Subtype.ext rfl
  smul_add _ _ _ := Subtype.ext rfl

lemma finite_range_of_locConst {X B : Type} [TopologicalSpace X] [CompactSpace X]
    {u : X → B} (hu : ∀ x, IsOpen {y | u y = u x}) : (Set.range u).Finite := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | u y = u x}) hu
    (fun x _ => Set.mem_iUnion.2 ⟨x, rfl⟩)
  refine (s.finite_toSet.image u).subset ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ y))
  exact ⟨x, hxs, hyx.symm⟩

lemma coind_discrete [IsTopologicalGroup G] [CompactSpace G] :
    IsDiscreteGModule G (Coind G A) := by
  intro u
  have h1 : ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ w ∈ W, w • u = u := by
    have hloc : ∀ x : G, ∃ V W : Set G, IsOpen V ∧ x ∈ V ∧ IsOpen W ∧ (1 : G) ∈ W ∧
        ∀ y ∈ V, ∀ w ∈ W, u.1 (y * w) = u.1 x := by
      intro x
      have hm : (x, (1 : G)) ∈ (fun p : G × G => p.1 * p.2) ⁻¹' {y | u.1 y = u.1 x} := by simp
      obtain ⟨V, W, hVo, hWo, hxV, h1W, hsub⟩ := isOpen_prod_iff.1
        (continuous_mul.isOpen_preimage _ (u.2 x)) x 1 hm
      exact ⟨V, W, hVo, hxV, hWo, h1W, fun y hy w hw => hsub (Set.mk_mem_prod hy hw)⟩
    choose V W hVo hxV hWo h1W hVW using hloc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
      (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
    refine ⟨⋂ x ∈ s, W x, s.finite_toSet.isOpen_biInter fun x _ => hWo x,
      Set.mem_iInter₂.2 fun x _ => h1W x, fun w hw => Subtype.ext (funext fun y => ?_)⟩
    obtain ⟨x, hxs, hyV⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ y))
    exact (hVW x y hyV w (Set.mem_iInter₂.1 hw x hxs)).trans (hVW x y hyV 1 (h1W x) |>.symm.trans
      (by rw [mul_one]))
  obtain ⟨W, hWo, h1W, hW⟩ := h1
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  have hgm : IsOpen ((fun z => g⁻¹ * z) ⁻¹' W) := (continuous_mul_left g⁻¹).isOpen_preimage _ hWo
  refine mem_of_superset (hgm.mem_nhds (by simp [h1W])) fun z hz => ?_
  change z • u = u
  rw [show z = g * (g⁻¹ * z) by group, mul_smul, hW _ hz, hg]

lemma coind_torsion [CompactSpace G] (hA : IsTorsionGroup A) : IsTorsionGroup (Coind G A) := by
  classical
  intro u
  choose m hmpos hm0 using hA
  let s := (finite_range_of_locConst u.2).toFinset
  refine ⟨∏ a ∈ s, m a, prod_pos fun a _ => hmpos a, Subtype.ext (funext fun x => ?_)⟩
  have hx : u.1 x ∈ s := (finite_range_of_locConst u.2).mem_toFinset.2 ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem m hx
  change (∏ a ∈ s, m a) • u.1 x = 0
  rw [hk, mul_nsmul, hm0, smul_zero]

def coindIn [IsTopologicalGroup G] (hA : IsDiscreteGModule G A) : A →+ Coind G A where
  toFun a := ⟨fun g => g • a, fun x => by
    have : {y : G | y • a = x • a} = (fun y => x⁻¹ * y) ⁻¹' {g : G | g • a = a} := by
      ext y; simp [mul_smul, inv_smul_eq_iff]
    rw [this]; exact (continuous_mul_left _).isOpen_preimage _ (hA a)⟩
  map_zero' := Subtype.ext (funext fun _ => smul_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)

lemma coindIn_smul [IsTopologicalGroup G] (hA : IsDiscreteGModule G A) (g : G) (a : A) :
    coindIn hA (g • a) = g • coindIn hA a :=
  Subtype.ext (funext fun x => (mul_smul x g a).symm)

lemma coindIn_injective [IsTopologicalGroup G] (hA : IsDiscreteGModule G A) :
    Function.Injective (coindIn (G := G) hA) := fun a b h => by
  have h1 : (1 : G) • a = (1 : G) • b := congr_fun (congr_arg Subtype.val h) 1
  simpa using h1

/-- Shapiro acyclicity: `H^{q+1}(G, Coind G A) = 0` for all `q ≥ 0`. -/
lemma coind_acyclic [IsTopologicalGroup G] [CompactSpace G] {q : ℕ}
    {f : (Fin (q + 1) → G) → Coind G A} (hf : IsContCocycle G (Coind G A) (q + 1) f) :
    IsContCoboundary G (Coind G A) (q + 1) f := by
  let h : (Fin q → G) → Coind G A := fun y =>
    ⟨fun g => (f (Fin.cons g y)).1 1, fun g => by
      let cgy : G → (Fin (q + 1) → G) := fun g' => Fin.cons g' y
      have hcgy : Continuous cgy := continuous_pi (Fin.cases continuous_id fun _ => continuous_const)
      exact isOpen_iff_mem_nhds.2 fun g' hg' =>
        mem_of_superset ((hcgy.isOpen_preimage _ (hf.1 (cgy g'))).mem_nhds rfl) fun w hw => by
          have hw' : f (cgy w) = f (cgy g') := hw
          exact (congr_fun (congr_arg Subtype.val hw') 1).trans hg'⟩
  have hhc : IsContCochain G (Coind G A) q h := by
    refine isContCochain_iff.2 fun y => ?_
    have hloc : ∀ g : G, ∃ V : Set G, ∃ U : Set (Fin q → G), IsOpen V ∧ g ∈ V ∧
        IsOpen U ∧ y ∈ U ∧ ∀ g' ∈ V, ∀ y' ∈ U, f (Fin.cons g' y') = f (Fin.cons g y) := by
      intro g
      have hopen : IsOpen ((fun p : G × (Fin q → G) => Fin.cons p.1 p.2) ⁻¹'
          {z | f z = f (Fin.cons g y)}) :=
        (continuous_pi (Fin.cases continuous_fst fun i =>
          (continuous_apply i).comp continuous_snd)).isOpen_preimage _ (hf.1 _)
      obtain ⟨V, U, hVo, hUo, hgV, hyU, hsub⟩ := isOpen_prod_iff.1 hopen g y rfl
      exact ⟨V, U, hVo, hgV, hUo, hyU, fun g' hg' y' hy' => hsub (Set.mk_mem_prod hg' hy')⟩
    choose V U hVo hgV hUo hyU hVU using hloc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
      (fun g _ => Set.mem_iUnion.2 ⟨g, hgV g⟩)
    refine ⟨⋂ g ∈ s, U g, s.finite_toSet.isOpen_biInter fun g _ => hUo g,
      Set.mem_iInter₂.2 fun g _ => hyU g, fun y' hy' => Subtype.ext (funext fun g' => ?_)⟩
    obtain ⟨g, hgs, hg'V⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ g'))
    have h1 := hVU g g' hg'V y' (Set.mem_iInter₂.1 hy' g hgs)
    have h2 := hVU g g' hg'V y (hyU g)
    change (f (Fin.cons g' y')).1 1 = (f (Fin.cons g' y)).1 1
    rw [h1, h2]
  refine ⟨h, hhc, funext fun x => Subtype.ext (funext fun g => ?_)⟩
  have h0 : (cochainDiff (q + 1) f (Fin.cons g x)).1 1 = 0 := by rw [hf.2]; rfl
  dsimp only [cochainDiff] at h0 ⊢
  have hsum_val : ∀ (u : Fin (q + 1) → Coind G A), (∑ i, u i).1 1 = ∑ i, (u i).1 1 := fun u => by
    change (AddMonoidHom.mk' (fun v : Coind G A => v.1 1) fun _ _ => rfl) (∑ i, u i) = _
    exact map_sum _ u univ
  change (g • f x).1 1 + (∑ i : Fin (q + 1), (-1 : ℤ) ^ (i.1 + 1) • f (faceTuple i (Fin.cons g x))).1 1 +
    (-1 : ℤ) ^ (q + 2) • (f (fun j => @Fin.cons (q + 1) (fun _ => G) g x j.castSucc)).1 1 = 0 at h0
  rw [hsum_val] at h0; simp only [show ∀ (c : ℤ) (v : Coind G A), (c • v).1 1 = c • v.1 1 from fun _ _ => rfl] at h0
  rw [Fin.sum_univ_succ] at h0
  have hf0 : faceTuple (0 : Fin (q + 1)) (Fin.cons g x) = Fin.cons (g * x 0) (fun j => x j.succ) := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [faceTuple]
  have hfs : ∀ i : Fin q, faceTuple i.succ (Fin.cons g x) = Fin.cons g (faceTuple i x) :=
    fun i => by
      funext j; refine Fin.cases ?_ (fun j => ?_) j
      · simp [faceTuple]
      · simp only [faceTuple, Fin.val_succ, add_lt_add_iff_right, add_left_inj, Fin.cons_succ]
        split_ifs <;> rfl
  have hfl : (fun j : Fin (q + 1) => (Fin.cons g x : Fin (q + 2) → G) j.castSucc) =
      (Fin.cons g (fun j : Fin q => x j.castSucc) : Fin (q + 1) → G) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, hf0, Fin.val_succ, hfs,
    hfl] at h0
  have hneg : ∀ (k : ℕ) (a : A), (-1 : ℤ) ^ (k + 1) • a = -((-1 : ℤ) ^ k • a) := fun k a => by
    rw [pow_succ, mul_neg, mul_one, neg_smul]
  simp only [show ∀ i : Fin q, i.1 + 1 + 1 = (i.1 + 1) + 1 from fun _ => rfl, hneg,
    sum_neg_distrib] at h0
  change (f x).1 (1 * g) + _ + _ = 0 at h0
  rw [one_mul] at h0
  have hsum_g : ∀ (u : Fin q → Coind G A), (∑ i, u i).1 g = ∑ i, (u i).1 g := fun u =>
    map_sum (AddMonoidHom.mk' (fun v : Coind G A => v.1 g) fun _ _ => rfl) u univ
  change (x 0 • h (fun j => x j.succ)).1 g +
    (∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 1) • h (faceTuple i x)).1 g +
    ((-1 : ℤ) ^ (q + 1) • h (fun j => x j.castSucc)).1 g = (f x).1 g
  rw [hsum_g]
  simp only [show ∀ (c : ℤ) (v : Coind G A), (c • v).1 g = c • v.1 g from fun _ _ => rfl]
  change (f (Fin.cons (g * x 0) (fun j => x j.succ))).1 1 +
    (∑ i : Fin q, (-1 : ℤ) ^ (i.1 + 1) • (f (Fin.cons g (faceTuple i x))).1 1) +
    (-1 : ℤ) ^ (q + 1) • (f (Fin.cons g (fun j => x j.castSucc))).1 1 = (f x).1 g
  simp only [hneg, sum_neg_distrib] at h0 ⊢
  refine eq_of_sub_eq_zero ?_
  convert neg_eq_zero.2 h0 using 1; abel

/-- Quotient of a discrete `G`-module by a `G`-invariant subgroup, with induced `G`-action. -/
def SubmodQuot {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (S : AddSubgroup M) (_hS : ∀ g : G, ∀ s ∈ S, g • s ∈ S) : Type :=
  M ⧸ S

instance {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (S : AddSubgroup M) (hS : ∀ g : G, ∀ s ∈ S, g • s ∈ S) :
    AddCommGroup (SubmodQuot S hS) :=
  inferInstanceAs (AddCommGroup (M ⧸ S))

instance {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (S : AddSubgroup M) (hS : ∀ g : G, ∀ s ∈ S, g • s ∈ S) :
    DistribMulAction G (SubmodQuot S hS) where
  smul g := QuotientAddGroup.map S S (DistribMulAction.toAddMonoidHom M g) fun x hx => hS g x hx
  one_smul q := Quotient.inductionOn' q fun x =>
    congr_arg QuotientAddGroup.mk (one_smul G x)
  mul_smul g1 g2 q := Quotient.inductionOn' q fun x =>
    congr_arg QuotientAddGroup.mk (mul_smul g1 g2 x)
  smul_zero g := congr_arg QuotientAddGroup.mk (smul_zero g)
  smul_add g q1 q2 := Quotient.inductionOn₂' q1 q2 fun x y =>
    congr_arg QuotientAddGroup.mk (smul_add g x y)

lemma submodQuot_discrete [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (hM : IsDiscreteGModule G M) (S : AddSubgroup M) (hS : ∀ g : G, ∀ s ∈ S, g • s ∈ S) :
    IsDiscreteGModule G (SubmodQuot S hS) := fun q =>
  Quotient.inductionOn' q fun x => isOpen_iff_mem_nhds.2 fun g hg =>
    mem_of_superset (((continuous_mul_left g⁻¹).isOpen_preimage _ (hM x)).mem_nhds (by simp))
      fun z hz => by
        have hzx : (g⁻¹ * z) • x = x := hz
        show QuotientAddGroup.mk (z • x) = QuotientAddGroup.mk x
        rw [show z = g * (g⁻¹ * z) by group, mul_smul, hzx]; exact hg

lemma submodQuot_torsion {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (hM : IsTorsionGroup M) (S : AddSubgroup M) (hS : ∀ g : G, ∀ s ∈ S, g • s ∈ S) :
    IsTorsionGroup (SubmodQuot S hS) := fun q =>
  Quotient.inductionOn' q fun x => by
    obtain ⟨m, hm, hmx⟩ := hM x
    exact ⟨m, hm, by change QuotientAddGroup.mk (m • x) = 0; simp [hmx]⟩

/-- Coinduction cokernel `Coind G A / A`. -/
def Coker [IsTopologicalGroup G] (hA : IsDiscreteGModule G A) : Type :=
  SubmodQuot (coindIn (G := G) hA).range (by
    rintro g _ ⟨a, rfl⟩; exact ⟨g • a, coindIn_smul hA g a⟩)

instance [IsTopologicalGroup G] (hA : IsDiscreteGModule G A) : AddCommGroup (Coker hA) := by
  unfold Coker; infer_instance

instance [IsTopologicalGroup G] (hA : IsDiscreteGModule G A) : DistribMulAction G (Coker hA) := by
  unfold Coker; infer_instance

lemma coker_discrete [IsTopologicalGroup G] [CompactSpace G] (hA : IsDiscreteGModule G A) :
    IsDiscreteGModule G (Coker hA) :=
  submodQuot_discrete coind_discrete _ _

lemma coker_torsion [IsTopologicalGroup G] [CompactSpace G] (hA : IsDiscreteGModule G A)
    (hAt : IsTorsionGroup A) : IsTorsionGroup (Coker hA) :=
  submodQuot_torsion (coind_torsion hAt) _ _

/-- Dimension shifting: `H^{q+1}(G, Coker A)(p) = 0 → H^{q+2}(G, A)(p) = 0`. -/
lemma dim_shift [IsTopologicalGroup G] [CompactSpace G] {p q : ℕ} (hA : IsDiscreteGModule G A)
    (hC : HasTrivialPPrimaryCohomology p G (Coker hA) (q + 1)) :
    HasTrivialPPrimaryCohomology p G A (q + 2) := by
  intro f hf ⟨k, hk⟩
  let π : Coind G A →+ Coker hA := QuotientAddGroup.mk' _
  have hπG : ∀ (g : G) u, π (g • u) = g • π u := fun _ _ => rfl
  have hex : ∀ u, π u = 0 ↔ ∃ a, coindIn hA a = u := fun u =>
    QuotientAddGroup.eq_zero_iff u
  obtain ⟨u, hu, hdu⟩ := coind_acyclic (f := ⇑(coindIn hA) ∘ f)
    ⟨isContCochain_post hf.1 (coindIn hA), by
      rw [cochainDiff_map (coindIn hA) (coindIn_smul hA), hf.2]; funext _; exact map_zero _⟩
  let c : (Fin (q + 1) → G) → Coker hA := π ∘ u
  have hcc : IsContCocycle G (Coker hA) (q + 1) c :=
    ⟨isContCochain_post hu π, by
      rw [cochainDiff_map π hπG, hdu]
      funext x; exact (hex _).2 ⟨f x, rfl⟩⟩
  have hck : IsContCoboundary G (Coker hA) (q + 1) ((p ^ k) • c) := by
    obtain ⟨a0, ha0, hda0⟩ := hk
    let v : (Fin (q + 1) → G) → Coind G A := (p ^ k) • u - coindIn hA ∘ a0
    have hv : IsContCocycle G (Coind G A) (q + 1) v :=
      ⟨isContCochain_sub (isContCochain_nsmul _ hu) (isContCochain_post ha0 _), by
        rw [cochainDiff_sub, cochainDiff_nsmul, hdu,
          cochainDiff_map (coindIn hA) (coindIn_smul hA), hda0]
        funext x; simp [map_nsmul]⟩
    obtain ⟨w, hw, hdw⟩ := coind_acyclic hv
    refine ⟨π ∘ w, isContCochain_post hw π, ?_⟩
    rw [cochainDiff_map π hπG, hdw]
    funext x
    have h0 : π (coindIn hA (a0 x)) = 0 := (hex _).2 ⟨a0 x, rfl⟩
    simp [c, v, map_sub, map_nsmul, h0]
  obtain ⟨w, hw, hdw⟩ := hC c hcc ⟨k, hck⟩
  choose σ hσ using (QuotientAddGroup.mk'_surjective _ : Function.Surjective π)
  let sw : (Fin q → G) → Coind G A := σ ∘ w
  have hsw : IsContCochain G (Coind G A) q sw := isContCochain_post hw σ
  have hker : ∀ x, ∃ a, coindIn hA a = (u - cochainDiff q sw) x := fun x => (hex _).1 <| by
    have h1 := congr_fun (cochainDiff_map π hπG q sw) x
    rw [show π ∘ sw = w from funext fun y => hσ (w y), hdw] at h1
    have h1' : π (cochainDiff q sw x) = π (u x) := h1.symm
    change π (u x - cochainDiff q sw x) = 0; rw [map_sub, h1']; exact sub_self _
  choose a1 ha1 using hker
  refine ⟨a1, fun x => ?_, funext fun x => coindIn_injective hA ?_⟩
  · convert isContCochain_sub hu (isContCochain_cochainDiff coind_discrete hsw) x using 1
    ext y; exact (coindIn_injective hA).eq_iff.symm.trans (by simp [ha1])
  · have := congr_fun (cochainDiff_map (coindIn hA) (coindIn_smul hA) (q + 1) a1) x
    rw [show coindIn hA ∘ a1 = u - cochainDiff q sw from funext ha1,
      cochainDiff_sub, cochainDiff_comp_zero, sub_zero, hdu] at this
    exact this.symm

end Cochains

/-! ## Section 2: Projective-limit construction of `ℤ₃`, the unit exponential `4^z`, `Q₃`, `G₃` -/

/-- Transition ring homomorphism `ZMod (3 ^ (n + 1)) →+* ZMod (3 ^ n)`. -/
def tr3 (n : ℕ) : ZMod (3 ^ (n + 1)) →+* ZMod (3 ^ n) :=
  ZMod.castHom (pow_dvd_pow 3 n.le_succ) (ZMod (3 ^ n))

/-- The ring `ℤ₃` of `3`-adic integers as the projective limit of `ZMod (3 ^ n)`. -/
def Z3 : Type :=
  {a : ∀ n : ℕ, ZMod (3 ^ n) // ∀ n : ℕ, tr3 n (a (n + 1)) = a n}

instance (n : ℕ) : TopologicalSpace (ZMod (3 ^ n)) := ⊥
instance (n : ℕ) : DiscreteTopology (ZMod (3 ^ n)) := ⟨rfl⟩
instance (n : ℕ) : NeZero (3 ^ n) := ⟨pow_ne_zero n (by decide)⟩

instance : TopologicalSpace Z3 := instTopologicalSpaceSubtype

instance : CommRing Z3 where
  zero := ⟨0, fun _ => map_zero _⟩
  one := ⟨1, fun _ => map_one _⟩
  add a b := ⟨a.1 + b.1, fun n => by simp [map_add, a.2 n, b.2 n]⟩
  neg a := ⟨-a.1, fun n => by simp [map_neg, a.2 n]⟩
  sub a b := ⟨a.1 - b.1, fun n => by simp [map_sub, a.2 n, b.2 n]⟩
  mul a b := ⟨a.1 * b.1, fun n => by simp [map_mul, a.2 n, b.2 n]⟩
  nsmul k a := ⟨k • a.1, fun n => by simp [map_nsmul, a.2 n]⟩
  zsmul k a := ⟨k • a.1, fun n => by simp [map_zsmul, a.2 n]⟩
  natCast k := ⟨fun _ => k, fun _ => map_natCast _ k⟩
  intCast k := ⟨fun _ => k, fun _ => map_intCast _ k⟩
  npow k a := ⟨fun n => a.1 n ^ k, fun n => by simp [map_pow, a.2 n]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  mul_comm _ _ := Subtype.ext (mul_comm _ _)
  left_distrib _ _ _ := Subtype.ext (left_distrib _ _ _)
  right_distrib _ _ _ := Subtype.ext (right_distrib _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  natCast_zero := Subtype.ext (funext fun _ => Nat.cast_zero)
  natCast_succ _ := Subtype.ext (funext fun _ => Nat.cast_succ _)
  intCast_ofNat _ := Subtype.ext (funext fun _ => Int.cast_natCast _)
  intCast_negSucc _ := Subtype.ext (funext fun _ => Int.cast_negSucc _)
  npow_zero _ := Subtype.ext (funext fun _ => pow_zero _)
  npow_succ _ _ := Subtype.ext (funext fun _ => pow_succ _ _)

lemma z3_proj_cont (n : ℕ) : Continuous (fun a : Z3 => a.1 n) :=
  (continuous_apply n).comp continuous_subtype_val

lemma z3_compat_le (a : Z3) {m n : ℕ} (h : m ≤ n) :
    ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)) (a.1 n) = a.1 m := by
  induction h with
  | refl => simp
  | @step k h ih =>
    rw [← ih, ← a.2 k, tr3, ← RingHom.comp_apply, ZMod.castHom_comp]

lemma z3_val_mod (a : Z3) {m n : ℕ} (h : m ≤ n) : (a.1 n).val % 3 ^ m = (a.1 m).val := by
  have h1 : ((a.1 n).val : ZMod (3 ^ m)) = a.1 m := by
    rw [← z3_compat_le a h, ZMod.castHom_apply, ZMod.cast_eq_val]
  have h2 := congr_arg ZMod.val h1
  rwa [ZMod.val_natCast] at h2

instance : CompactSpace Z3 := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have : {a : ∀ n : ℕ, ZMod (3 ^ n) | ∀ n, tr3 n (a (n + 1)) = a n} =
      ⋂ n : ℕ, {a | tr3 n (a (n + 1)) = a n} := by ext a; simp
  change IsClosed {a : ∀ n, ZMod (3 ^ n) | ∀ n, tr3 n (a (n + 1)) = a n}
  rw [this]
  exact isClosed_iInter fun n => isClosed_eq
    (continuous_bot.comp (continuous_apply (n + 1))) (continuous_apply n)

instance : ContinuousAdd Z3 :=
  ⟨Continuous.subtype_mk (continuous_pi fun n =>
    ((z3_proj_cont n).comp continuous_fst).add ((z3_proj_cont n).comp continuous_snd)) _⟩

instance : ContinuousNeg Z3 :=
  ⟨Continuous.subtype_mk (continuous_pi fun n => (z3_proj_cont n).neg) _⟩

instance : ContinuousMul Z3 :=
  ⟨Continuous.subtype_mk (continuous_pi fun n =>
    ((z3_proj_cont n).comp continuous_fst).mul ((z3_proj_cont n).comp continuous_snd)) _⟩

/-- Open subgroup neighborhoods in `Z3`: every open set containing `x` contains a congruence ball. -/
lemma z3_open_mod {U : Set Z3} (hU : IsOpen U) {x : Z3} (hx : x ∈ U) :
    ∃ r : ℕ, ∀ y : Z3, y.1 r = x.1 r → y ∈ U := by
  change @IsOpen Z3 (TopologicalSpace.induced Subtype.val Pi.topologicalSpace) U at hU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hVo, rfl⟩ := hU
  rw [isOpen_pi_iff] at hVo
  obtain ⟨I, u, hu, hsub⟩ := hVo x.1 hx
  refine ⟨I.sup id, fun y hy => hsub fun i hi => ?_⟩
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
  have : y.1 i = x.1 i := by
    rw [← z3_compat_le y hle, ← z3_compat_le x hle, hy]
  change y.1 i ∈ u i; rw [this]; exact (hu i hi).2

/-- Uniform local constancy: any locally constant function on `Fin q → G` where projections `π_r`
give a basis factors through some level `r`. -/
lemma z3_isUnit_of_mod3 (u : Z3) (hu : u.1 1 ≠ 0) : IsUnit u := by
  have hcop : ∀ n : ℕ, Nat.Coprime (u.1 n).val (3 ^ n) := fun n => by
    cases n with
    | zero => simp
    | succ n =>
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (fun hd => ?_) |>.symm.pow_right _
      have hm : (u.1 (n + 1)).val % 3 = (u.1 1).val := by
        simpa using z3_val_mod u (Nat.succ_le_succ (Nat.zero_le n))
      have h0 : (u.1 1).val = 0 := by omega
      exact hu (by rw [← ZMod.natCast_zmod_val (u.1 1), h0, Nat.cast_zero])
  let inv : ∀ n : ℕ, ZMod (3 ^ n) := fun n => ((ZMod.unitOfCoprime _ (hcop n))⁻¹ : (ZMod (3 ^ n))ˣ)
  have hmul : ∀ n, u.1 n * inv n = 1 := fun n => by
    have := Units.mul_inv (ZMod.unitOfCoprime (u.1 n).val (hcop n))
    simpa [inv, ZMod.coe_unitOfCoprime] using this
  have hinv : ∀ n, tr3 n (inv (n + 1)) = inv n := fun n => by
    have h1 := congr_arg (tr3 n) (hmul (n + 1))
    rw [map_mul, map_one, u.2 n] at h1
    calc tr3 n (inv (n + 1)) = tr3 n (inv (n + 1)) * (u.1 n * inv n) := by rw [hmul, mul_one]
      _ = (u.1 n * tr3 n (inv (n + 1))) * inv n := by ring
      _ = inv n := by rw [h1, one_mul]
  exact ⟨⟨u, ⟨inv, hinv⟩, Subtype.ext (funext hmul),
    Subtype.ext (funext fun n => by change inv n * u.1 n = 1; rw [mul_comm, hmul])⟩, rfl⟩

lemma four_pow_three_pow_mod3 (k : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u ∧ u % 3 = 1 := by
  induction k with
  | zero => exact ⟨1, by norm_num, rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨7, by norm_num, by norm_num⟩
    | succ m =>
      obtain ⟨u, hu, hmod⟩ := ih
      refine ⟨u + 3 ^ (m + 2) * u ^ 2 + 3 ^ (2 * m + 3) * u ^ 3, ?_, ?_⟩
      · have h3 : 4 ^ (3 ^ (m + 2)) = (1 + 3 ^ (m + 2) * u) ^ 3 := by
          rw [← hu, ← pow_mul, ← pow_succ]
        rw [h3]
        have hp : 3 ^ (m + 2) = 3 ^ m * 9 := by rw [pow_add]; norm_num
        have hp2 : 3 ^ (m + 3) = 3 ^ m * 27 := by rw [pow_add]; norm_num
        have hp4 : 3 ^ (2 * m + 3) = 3 ^ m * 3 ^ m * 27 := by rw [pow_add, two_mul, pow_add]; norm_num
        rw [hp, hp2, hp4]; ring
      · have h1 : (3 ^ (m + 2) * u ^ 2) % 3 = 0 :=
          Nat.dvd_iff_mod_eq_zero.1 ⟨3 ^ (m + 1) * u ^ 2, by ring⟩
        have h2 : (3 ^ (2 * m + 3) * u ^ 3) % 3 = 0 :=
          Nat.dvd_iff_mod_eq_zero.1 ⟨3 ^ (2 * m + 2) * u ^ 3, by ring⟩
        omega

lemma four_pow_eq_one_zmod (n : ℕ) : (4 : ZMod (3 ^ n)) ^ (3 ^ n) = 1 := by
  cases n with
  | zero => subsingleton
  | succ n =>
    obtain ⟨u, hu, _⟩ := four_pow_three_pow_mod3 n
    have h1 : (4 : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1 + (3 : ZMod (3 ^ (n + 1))) ^ (n + 1) * u := by
      have := congr_arg (Nat.cast : ℕ → ZMod (3 ^ (n + 1))) hu; push_cast at this; exact this
    have h0 : (3 : ZMod (3 ^ (n + 1))) ^ (n + 1) = 0 := by
      exact_mod_cast ZMod.natCast_self (3 ^ (n + 1))
    rw [h0, zero_mul, add_zero] at h1
    calc (4 : ZMod (3 ^ (n + 1))) ^ (3 ^ (n + 1))
        = ((4 : ZMod (3 ^ (n + 1))) ^ (3 ^ n)) ^ 3 := by rw [← pow_mul, ← pow_succ]
      _ = 1 := by rw [h1, one_pow]

lemma four_pow_mod_eq (n a b : ℕ) (h : a ≡ b [MOD 3 ^ n]) :
    (4 : ZMod (3 ^ n)) ^ a = (4 : ZMod (3 ^ n)) ^ b := by
  have h1 : (4 : ZMod (3 ^ n)) ^ a = (4 : ZMod (3 ^ n)) ^ (a % 3 ^ n) := by
    conv_lhs => rw [← Nat.div_add_mod a (3 ^ n)]
    rw [pow_add, pow_mul, four_pow_eq_one_zmod, one_pow, one_mul]
  have h2 : (4 : ZMod (3 ^ n)) ^ b = (4 : ZMod (3 ^ n)) ^ (b % 3 ^ n) := by
    conv_lhs => rw [← Nat.div_add_mod b (3 ^ n)]
    rw [pow_add, pow_mul, four_pow_eq_one_zmod, one_pow, one_mul]
  rw [h1, h2, h]

/-- The continuous `3`-adic exponential homomorphism `z ↦ 4 ^ z : Z3 → Z3`. -/
def exp4 (z : Z3) : Z3 :=
  ⟨fun n => (4 : ZMod (3 ^ n)) ^ (z.1 n).val, fun n => by
    rw [map_pow, map_ofNat]
    exact four_pow_mod_eq n _ _ (by change _ % _ = _; rw [z3_val_mod z n.le_succ, Nat.mod_eq_of_lt (ZMod.val_lt _)])⟩

lemma exp4_cont : Continuous exp4 :=
  Continuous.subtype_mk (continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun x : ZMod (3 ^ n) => (4 : ZMod (3 ^ n)) ^ x.val)).comp
      (z3_proj_cont n)) _

lemma exp4_zero : exp4 0 = 1 := Subtype.ext (funext fun n => by change _ ^ (0 : ZMod _).val = 1; simp)

lemma exp4_add (a b : Z3) : exp4 (a + b) = exp4 a * exp4 b :=
  Subtype.ext (funext fun n => by
    change (4 : ZMod (3 ^ n)) ^ (a.1 n + b.1 n).val =
      (4 : ZMod (3 ^ n)) ^ (a.1 n).val * (4 : ZMod (3 ^ n)) ^ (b.1 n).val
    rw [← pow_add, ZMod.val_add]
    exact four_pow_mod_eq n _ _ (Nat.mod_modEq _ _))

lemma exp4_mul_neg (a : Z3) : exp4 a * exp4 (-a) = 1 := by
  rw [← exp4_add, add_neg_cancel, exp4_zero]

lemma exp4_natCast (m : ℕ) : exp4 (m : Z3) = (4 : Z3) ^ m := by
  induction m with
  | zero => simp [exp4_zero]
  | succ m ih =>
    rw [Nat.cast_succ, exp4_add, ih, pow_succ]; congr 1
    refine Subtype.ext (funext fun n => ?_)
    change (4 : ZMod (3 ^ n)) ^ (1 : ZMod (3 ^ n)).val = 4
    cases n with
    | zero => haveI : Subsingleton (ZMod 1) := inferInstance; exact Subsingleton.elim _ _
    | succ k =>
      haveI : Fact (1 < 3 ^ (k + 1)) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
      rw [ZMod.val_one, pow_one]

lemma exp4_mod3 (z : Z3) : (exp4 z).1 1 = 1 := by
  change (4 : ZMod 3) ^ (z.1 1).val = 1
  rw [show (4 : ZMod 3) = 1 by decide, one_pow]

/-- Key `3`-adic valuation factorization: `4 ^ (-3 ^ k) - 1 = 3 ^ (k + 1) * u` with `IsUnit u`. -/
lemma exp4_neg_three_pow_sub_one (k : ℕ) :
    ∃ u : Z3, IsUnit u ∧ exp4 (-((3 : Z3) ^ k)) - 1 = (3 : Z3) ^ (k + 1) * u := by
  obtain ⟨v, hv, hvmod⟩ := four_pow_three_pow_mod3 k
  have hpos : exp4 ((3 : Z3) ^ k) - 1 = (3 : Z3) ^ (k + 1) * (v : Z3) := by
    rw [show ((3 : Z3) ^ k) = ((3 ^ k : ℕ) : Z3) by norm_cast, exp4_natCast]
    have hzv : (4 : ℤ) ^ (3 ^ k) - 1 = (3 : ℤ) ^ (k + 1) * v := by
      have := congr_arg (Nat.cast : ℕ → ℤ) hv; push_cast at this; linarith
    have := congr_arg (Int.cast : ℤ → Z3) hzv; push_cast at this; exact this
  let u : Z3 := -(v : Z3) * exp4 (-((3 : Z3) ^ k))
  refine ⟨u, ?_, ?_⟩
  · refine z3_isUnit_of_mod3 u ?_
    change -((v : ZMod 3)) * (exp4 (-((3 : Z3) ^ k))).1 1 ≠ 0
    rw [exp4_mod3, mul_one]
    have hv1 : (v : ZMod 3) = 1 := by
      rw [← Nat.div_add_mod v 3, hvmod]; push_cast
      rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, zero_add]
    rw [hv1]; decide
  · calc exp4 (-((3 : Z3) ^ k)) - 1
        = -(exp4 ((3 : Z3) ^ k) - 1) * exp4 (-((3 : Z3) ^ k)) := by
          have h := exp4_mul_neg ((3 : Z3) ^ k)
          calc exp4 (-((3 : Z3) ^ k)) - 1
              = exp4 (-((3 : Z3) ^ k)) - exp4 ((3 : Z3) ^ k) * exp4 (-((3 : Z3) ^ k)) := by rw [h]
            _ = -(exp4 ((3 : Z3) ^ k) - 1) * exp4 (-((3 : Z3) ^ k)) := by ring
      _ = (3 : Z3) ^ (k + 1) * u := by rw [hpos]; simp only [u]; ring

/-- Multiplicative wrapper for the additive profinite group `Z3`. -/
def MZ3 : Type := Z3

instance : CommGroup MZ3 where
  one := (0 : Z3)
  mul a b := show Z3 from (show Z3 from a) + (show Z3 from b)
  inv a := show Z3 from -(show Z3 from a)
  mul_assoc a b c := add_assoc (show Z3 from a) (show Z3 from b) (show Z3 from c)
  one_mul a := zero_add (show Z3 from a)
  mul_one a := add_zero (show Z3 from a)
  inv_mul_cancel a := neg_add_cancel (show Z3 from a)
  mul_comm a b := add_comm (show Z3 from a) (show Z3 from b)

instance : TopologicalSpace MZ3 := inferInstanceAs (TopologicalSpace Z3)
instance : CompactSpace MZ3 := inferInstanceAs (CompactSpace Z3)
instance : T2Space Z3 := ⟨fun x y hxy => by
  have ⟨n, hn⟩ : ∃ n, x.1 n ≠ y.1 n := not_forall.1 fun h => hxy (Subtype.ext (funext h))
  exact ⟨{z | z.1 n = x.1 n}, {z | z.1 n = y.1 n},
    (isOpen_discrete ({x.1 n} : Set _)).preimage (z3_proj_cont n),
    (isOpen_discrete ({y.1 n} : Set _)).preimage (z3_proj_cont n),
    rfl, rfl, Set.disjoint_left.2 fun z (h1 : z.1 n = x.1 n) (h2 : z.1 n = y.1 n) =>
      hn (h1.symm.trans h2)⟩⟩

instance : TotallyDisconnectedSpace Z3 := ⟨fun S _ hS x hx y hy => Subtype.ext (funext fun n => by
  let U : Set Z3 := {z | z.1 n = x.1 n}
  have hUo : IsOpen U := (isOpen_discrete ({x.1 n} : Set _)).preimage (z3_proj_cont n)
  have hUc : IsClosed U := (isClosed_discrete ({x.1 n} : Set _)).preimage (z3_proj_cont n)
  have hsub := hS U Uᶜ hUo hUc.isOpen_compl (fun z _ => em (z ∈ U)) ⟨x, hx, rfl⟩
  by_contra hne
  rcases hsub ⟨y, hy, fun (h : y.1 n = x.1 n) => hne h.symm⟩ with ⟨z, _, h1, h2⟩
  exact h2 h1)⟩

instance : T2Space MZ3 := inferInstanceAs (T2Space Z3)
instance : TotallyDisconnectedSpace MZ3 := inferInstanceAs (TotallyDisconnectedSpace Z3)
instance : IsTopologicalGroup MZ3 where
  continuous_mul := @continuous_add Z3 _ _ _
  continuous_inv := @continuous_neg Z3 _ _ _

/-- The non-unimodular `2`-dimensional pro-`3` group `Q3 = Z3 ⋊₄ Z3`. -/
def Q3 : Type := Z3 × Z3

instance : Group Q3 where
  one := (0, 0)
  mul a b := (a.1 + exp4 a.2 * b.1, a.2 + b.2)
  inv a := (-exp4 (-a.2) * a.1, -a.2)
  mul_assoc a b c := Prod.ext
    (by show (a.1 + exp4 a.2 * b.1) + exp4 (a.2 + b.2) * c.1 =
          a.1 + exp4 a.2 * (b.1 + exp4 b.2 * c.1); rw [exp4_add]; ring)
    (add_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (by show (0 : Z3) + exp4 0 * a.1 = a.1; rw [exp4_zero]; ring) (zero_add a.2)
  mul_one a := Prod.ext (by show a.1 + exp4 a.2 * 0 = a.1; ring) (add_zero a.2)
  inv_mul_cancel a := Prod.ext
    (by show -exp4 (-a.2) * a.1 + exp4 (-a.2) * a.1 = 0; ring) (neg_add_cancel a.2)

instance : TopologicalSpace Q3 := inferInstanceAs (TopologicalSpace (Z3 × Z3))
instance : CompactSpace Q3 := inferInstanceAs (CompactSpace (Z3 × Z3))
instance : T2Space Q3 := inferInstanceAs (T2Space (Z3 × Z3))
instance : TotallyDisconnectedSpace Q3 := inferInstanceAs (TotallyDisconnectedSpace (Z3 × Z3))
instance : IsTopologicalGroup Q3 where
  continuous_mul := Continuous.prodMk
    ((continuous_fst.comp continuous_fst).add
      ((exp4_cont.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_fst.comp continuous_snd)))
    ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd))
  continuous_inv := Continuous.prodMk
    ((exp4_cont.comp continuous_snd.neg).neg.mul continuous_fst)
    continuous_snd.neg

/-- The unimodular `3`-dimensional meta-abelian pro-`3` group `G3 = (Z3 × Z3) ⋊_{(4⁻¹, 4)} Z3`. -/
def G3 : Type := Z3 × Z3 × Z3

instance : Group G3 where
  one := (0, 0, 0)
  mul a b := (a.1 + exp4 (-a.2.2) * b.1, a.2.1 + exp4 a.2.2 * b.2.1, a.2.2 + b.2.2)
  inv a := (-exp4 a.2.2 * a.1, -exp4 (-a.2.2) * a.2.1, -a.2.2)
  mul_assoc a b c := Prod.ext
    (by show (a.1 + exp4 (-a.2.2) * b.1) + exp4 (-(a.2.2 + b.2.2)) * c.1 =
          a.1 + exp4 (-a.2.2) * (b.1 + exp4 (-b.2.2) * c.1)
        rw [show -(a.2.2 + b.2.2) = -a.2.2 + -b.2.2 by ring, exp4_add]; ring)
    (Prod.ext (by show (a.2.1 + exp4 a.2.2 * b.2.1) + exp4 (a.2.2 + b.2.2) * c.2.1 =
          a.2.1 + exp4 a.2.2 * (b.2.1 + exp4 b.2.2 * c.2.1); rw [exp4_add]; ring)
      (add_assoc a.2.2 b.2.2 c.2.2))
  one_mul a := Prod.ext (by show (0 : Z3) + exp4 (-0) * a.1 = a.1; rw [neg_zero, exp4_zero]; ring)
    (Prod.ext (by show (0 : Z3) + exp4 0 * a.2.1 = a.2.1; rw [exp4_zero]; ring) (zero_add a.2.2))
  mul_one a := Prod.ext (by show a.1 + exp4 (-a.2.2) * 0 = a.1; ring)
    (Prod.ext (by show a.2.1 + exp4 a.2.2 * 0 = a.2.1; ring) (add_zero a.2.2))
  inv_mul_cancel a := Prod.ext
    (by show -exp4 a.2.2 * a.1 + exp4 (-(-a.2.2)) * a.1 = 0; rw [neg_neg]; ring)
    (Prod.ext (by show -exp4 (-a.2.2) * a.2.1 + exp4 (-a.2.2) * a.2.1 = 0; ring)
      (neg_add_cancel a.2.2))

instance : TopologicalSpace G3 := inferInstanceAs (TopologicalSpace (Z3 × Z3 × Z3))
instance : CompactSpace G3 := inferInstanceAs (CompactSpace (Z3 × Z3 × Z3))
instance : T2Space G3 := inferInstanceAs (T2Space (Z3 × Z3 × Z3))
instance : TotallyDisconnectedSpace G3 :=
  inferInstanceAs (TotallyDisconnectedSpace (Z3 × Z3 × Z3))
instance : IsTopologicalGroup G3 where
  continuous_mul := Continuous.prodMk
    ((continuous_fst.comp continuous_fst).add
      ((exp4_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)).neg).mul
        (continuous_fst.comp continuous_snd)))
    (Continuous.prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_fst).add
        ((exp4_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
          ((continuous_fst.comp continuous_snd).comp continuous_snd)))
      (((continuous_snd.comp continuous_snd).comp continuous_fst).add
        ((continuous_snd.comp continuous_snd).comp continuous_snd)))
  continuous_inv := Continuous.prodMk
    ((exp4_cont.comp (continuous_snd.comp continuous_snd)).neg.mul continuous_fst)
    (Continuous.prodMk
      ((exp4_cont.comp (continuous_snd.comp continuous_snd).neg).neg.mul
        (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd).neg)

lemma isProfinite_G3 : IsProfiniteGroup G3 := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The closed normal subgroup `H3 = Z3 × {0} × {0} ≤ G3`. -/
def H3 : Subgroup G3 where
  carrier := {g : G3 | g.2 = (0, 0)}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a.2.1 + exp4 a.2.2 * b.2.1, a.2.2 + b.2.2) = (0, 0)
    have ha1 : a.2.1 = 0 := congr_arg Prod.fst ha
    have ha2 : a.2.2 = 0 := congr_arg Prod.snd ha
    have hb1 : b.2.1 = 0 := congr_arg Prod.fst hb
    have hb2 : b.2.2 = 0 := congr_arg Prod.snd hb
    simp [ha1, ha2, hb1, hb2]
  inv_mem' {a} ha := by
    change (-exp4 (-a.2.2) * a.2.1, -a.2.2) = (0, 0)
    have ha1 : a.2.1 = 0 := congr_arg Prod.fst ha
    have ha2 : a.2.2 = 0 := congr_arg Prod.snd ha
    simp [ha1, ha2]

lemma isClosed_H3 : IsClosed (H3 : Set G3) :=
  isClosed_eq continuous_snd continuous_const

/-- Projection homomorphism `π : G3 →* Q3` with kernel `H3`. -/
def g3ToQ3 : G3 →* Q3 where
  toFun g := g.2
  map_one' := rfl
  map_mul' _ _ := rfl

instance : H3.Normal := by
  have : H3 = g3ToQ3.ker := by ext g; rfl
  rw [this]; infer_instance

def h3Equiv : H3 ≃* MZ3 where
  toFun h := h.1.1
  invFun x := ⟨(x, 0, 0), rfl⟩
  left_inv h := Subtype.ext (Prod.ext rfl h.2.symm)
  right_inv _ := rfl
  map_mul' a b := by
    have ha2 : a.1.2.2 = 0 := congr_arg Prod.snd a.2
    show a.1.1 + exp4 (-a.1.2.2) * b.1.1 = a.1.1 + b.1.1
    rw [ha2, neg_zero, exp4_zero, one_mul]

lemma h3Equiv_cont : Continuous h3Equiv := continuous_fst.comp continuous_subtype_val
lemma h3Equiv_symm_cont : Continuous h3Equiv.symm :=
  Continuous.subtype_mk (Continuous.prodMk continuous_id continuous_const) _

noncomputable def g3QuotEquiv : G3 ⧸ H3 ≃* Q3 :=
  QuotientGroup.quotientKerEquivOfSurjective g3ToQ3 fun q => ⟨(0, q), rfl⟩

lemma g3QuotEquiv_cont : Continuous g3QuotEquiv :=
  continuous_quot_lift _ continuous_snd

lemma g3QuotEquiv_symm_cont : Continuous g3QuotEquiv.symm := by
  have hsec : Continuous (fun q : Q3 => (QuotientGroup.mk ((0, q) : G3) : G3 ⧸ H3)) :=
    continuous_quot_mk.comp (Continuous.prodMk continuous_const continuous_id)
  convert hsec using 1
  funext q; apply g3QuotEquiv.injective; rw [MulEquiv.apply_symm_apply]; rfl

/-! ## Section 3: Finite level-`r` quotients and uniform local-constancy factorization -/

/-- Level-`r` finite quotient of `Q3` (order `3 ^ (2 * r)`). -/
def Q3Mod (r : ℕ) : Type := ZMod (3 ^ r) × ZMod (3 ^ r)

instance (r : ℕ) : Fintype (Q3Mod r) := inferInstanceAs (Fintype (ZMod (3 ^ r) × ZMod (3 ^ r)))

instance (r : ℕ) : Group (Q3Mod r) where
  one := (0, 0)
  mul a b := (a.1 + (4 : ZMod (3 ^ r)) ^ a.2.val * b.1, a.2 + b.2)
  inv a := (-((4 : ZMod (3 ^ r)) ^ (-a.2).val) * a.1, -a.2)
  mul_assoc a b c := Prod.ext (by
    have hp : (4 : ZMod (3 ^ r)) ^ (a.2 + b.2).val =
        (4 : ZMod (3 ^ r)) ^ a.2.val * (4 : ZMod (3 ^ r)) ^ b.2.val := by
      rw [← pow_add, ZMod.val_add]; exact four_pow_mod_eq r _ _ (Nat.mod_modEq _ _)
    show (a.1 + (4 : ZMod (3 ^ r)) ^ a.2.val * b.1) + (4 : ZMod (3 ^ r)) ^ (a.2 + b.2).val * c.1 =
      a.1 + (4 : ZMod (3 ^ r)) ^ a.2.val * (b.1 + (4 : ZMod (3 ^ r)) ^ b.2.val * c.1)
    rw [hp]; ring) (add_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (by
    show (0 : ZMod (3 ^ r)) + (4 : ZMod (3 ^ r)) ^ (0 : ZMod (3 ^ r)).val * a.1 = a.1; simp)
    (zero_add a.2)
  mul_one a := Prod.ext (by
    show a.1 + (4 : ZMod (3 ^ r)) ^ a.2.val * 0 = a.1; ring) (add_zero a.2)
  inv_mul_cancel a := Prod.ext (by
    show -(4 : ZMod (3 ^ r)) ^ (-a.2).val * a.1 + (4 : ZMod (3 ^ r)) ^ (-a.2).val * a.1 = 0
    ring) (neg_add_cancel a.2)

def q3Proj (r : ℕ) : Q3 →* Q3Mod r where
  toFun g := (g.1.1 r, g.2.1 r)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma q3Proj_surj (r : ℕ) : Function.Surjective (q3Proj r) := by
  have hz : ∀ x : ZMod (3 ^ r), ∃ a : Z3, a.1 r = x := fun x =>
    ⟨(x.val : Z3), by change (x.val : ZMod (3 ^ r)) = x; exact ZMod.natCast_zmod_val x⟩
  rintro ⟨u, v⟩; obtain ⟨a, ha⟩ := hz u; obtain ⟨b, hb⟩ := hz v
  exact ⟨(a, b), Prod.ext ha hb⟩

instance (r : ℕ) : TopologicalSpace (Q3Mod r) := ⊥
instance (r : ℕ) : DiscreteTopology (Q3Mod r) := ⟨rfl⟩

lemma q3Proj_cont (r : ℕ) : Continuous (q3Proj r) :=
  continuous_def.2 fun s _ =>
    isOpen_iff_mem_nhds.2 fun (x : Q3) (hx : q3Proj r x ∈ s) => mem_of_superset
      ((IsOpen.inter
        ((isOpen_discrete ({x.1.1 r} : Set _)).preimage ((z3_proj_cont r).comp continuous_fst))
        ((isOpen_discrete ({x.2.1 r} : Set _)).preimage ((z3_proj_cont r).comp continuous_snd))).mem_nhds
        ⟨rfl, rfl⟩) fun (y : Q3) ⟨(h1 : y.1.1 r = x.1.1 r), (h2 : y.2.1 r = x.2.1 r)⟩ => by
      have he : q3Proj r y = q3Proj r x := Prod.ext h1 h2
      change q3Proj r y ∈ s; rwa [he]

/-- Level-`r` finite quotient of `G3` (order `3 ^ (3 * r)`). -/
def G3Mod (r : ℕ) : Type := ZMod (3 ^ r) × ZMod (3 ^ r) × ZMod (3 ^ r)

instance (r : ℕ) : Fintype (G3Mod r) :=
  inferInstanceAs (Fintype (ZMod (3 ^ r) × ZMod (3 ^ r) × ZMod (3 ^ r)))

instance (r : ℕ) : Group (G3Mod r) where
  one := (0, 0, 0)
  mul a b := (a.1 + (4 : ZMod (3 ^ r)) ^ (-a.2.2).val * b.1,
    a.2.1 + (4 : ZMod (3 ^ r)) ^ a.2.2.val * b.2.1, a.2.2 + b.2.2)
  inv a := (-((4 : ZMod (3 ^ r)) ^ a.2.2.val) * a.1,
    -((4 : ZMod (3 ^ r)) ^ (-a.2.2).val) * a.2.1, -a.2.2)
  mul_assoc a b c := by
    have hp : ∀ u v : ZMod (3 ^ r), (4 : ZMod (3 ^ r)) ^ (u + v).val =
        (4 : ZMod (3 ^ r)) ^ u.val * (4 : ZMod (3 ^ r)) ^ v.val := fun u v => by
      rw [← pow_add, ZMod.val_add]; exact four_pow_mod_eq r _ _ (Nat.mod_modEq _ _)
    exact Prod.ext (by
      show (a.1 + (4 : ZMod (3 ^ r)) ^ (-a.2.2).val * b.1) +
          (4 : ZMod (3 ^ r)) ^ (-(a.2.2 + b.2.2)).val * c.1 =
        a.1 + (4 : ZMod (3 ^ r)) ^ (-a.2.2).val * (b.1 + (4 : ZMod (3 ^ r)) ^ (-b.2.2).val * c.1)
      rw [show -(a.2.2 + b.2.2) = -a.2.2 + -b.2.2 by ring, hp]; ring)
      (Prod.ext (by
        show (a.2.1 + (4 : ZMod (3 ^ r)) ^ a.2.2.val * b.2.1) +
            (4 : ZMod (3 ^ r)) ^ (a.2.2 + b.2.2).val * c.2.1 =
          a.2.1 + (4 : ZMod (3 ^ r)) ^ a.2.2.val * (b.2.1 + (4 : ZMod (3 ^ r)) ^ b.2.2.val * c.2.1)
        rw [hp]; ring) (add_assoc a.2.2 b.2.2 c.2.2))
  one_mul a := Prod.ext
    (by show (0 : ZMod _) + (4 : ZMod _) ^ (-(0 : ZMod _)).val * a.1 = a.1; simp)
    (Prod.ext (by show (0 : ZMod _) + (4 : ZMod _) ^ (0 : ZMod _).val * a.2.1 = a.2.1; simp)
      (zero_add a.2.2))
  mul_one a := Prod.ext (by show a.1 + (4 : ZMod _) ^ (-a.2.2).val * 0 = a.1; ring)
    (Prod.ext (by show a.2.1 + (4 : ZMod _) ^ a.2.2.val * 0 = a.2.1; ring) (add_zero a.2.2))
  inv_mul_cancel a := by
    have h : (4 : ZMod (3 ^ r)) ^ a.2.2.val * (4 : ZMod (3 ^ r)) ^ (-a.2.2).val = 1 := by
      rw [← pow_add]
      have hm : a.2.2.val + (-a.2.2).val ≡ 0 [MOD 3 ^ r] := by
        rw [Nat.ModEq, Nat.zero_mod, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
      rw [four_pow_mod_eq r _ _ hm, pow_zero]
    exact Prod.ext (by
      show -(4 : ZMod (3 ^ r)) ^ a.2.2.val * a.1 +
          (4 : ZMod (3 ^ r)) ^ (-(-a.2.2)).val * a.1 = 0
      rw [neg_neg]; ring)
      (Prod.ext (by
        show -(4 : ZMod (3 ^ r)) ^ (-a.2.2).val * a.2.1 +
            (4 : ZMod (3 ^ r)) ^ (-a.2.2).val * a.2.1 = 0
        ring) (neg_add_cancel a.2.2))

@[simp] lemma g3mod_one_fst (r : ℕ) : (1 : G3Mod r).1 = 0 := rfl
@[simp] lemma g3mod_one_snd_fst (r : ℕ) : (1 : G3Mod r).2.1 = 0 := rfl
@[simp] lemma g3mod_one_snd_snd (r : ℕ) : (1 : G3Mod r).2.2 = 0 := rfl
@[simp] lemma g3mod_mul_fst (r : ℕ) (a b : G3Mod r) :
    (a * b).1 = a.1 + (4 : ZMod (3 ^ r)) ^ (-a.2.2).val * b.1 := rfl
@[simp] lemma g3mod_mul_snd_fst (r : ℕ) (a b : G3Mod r) :
    (a * b).2.1 = a.2.1 + (4 : ZMod (3 ^ r)) ^ a.2.2.val * b.2.1 := rfl
@[simp] lemma g3mod_mul_snd_snd (r : ℕ) (a b : G3Mod r) :
    (a * b).2.2 = a.2.2 + b.2.2 := rfl
def g3m {r : ℕ} (x y z : ZMod (3 ^ r)) : G3Mod r := (x, y, z)
@[simp] lemma g3m_fst {r : ℕ} (x y z : ZMod (3 ^ r)) : (g3m x y z).1 = x := rfl
@[simp] lemma g3m_snd_fst {r : ℕ} (x y z : ZMod (3 ^ r)) : (g3m x y z).2.1 = y := rfl
@[simp] lemma g3m_snd_snd {r : ℕ} (x y z : ZMod (3 ^ r)) : (g3m x y z).2.2 = z := rfl
lemma g3mod_ext {r : ℕ} {a b : G3Mod r}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b :=
  Prod.ext h1 (Prod.ext h2 h3)

def g3Proj (r : ℕ) : G3 →* G3Mod r where
  toFun g := (g.1.1 r, g.2.1.1 r, g.2.2.1 r)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma g3Proj_surj (r : ℕ) : Function.Surjective (g3Proj r) := by
  have hz : ∀ x : ZMod (3 ^ r), ∃ a : Z3, a.1 r = x := fun x =>
    ⟨(x.val : Z3), ZMod.natCast_zmod_val x⟩
  rintro ⟨u, v, w⟩
  obtain ⟨a, ha⟩ := hz u; obtain ⟨b, hb⟩ := hz v; obtain ⟨c, hc⟩ := hz w
  exact ⟨(a, b, c), Prod.ext ha (Prod.ext hb hc)⟩

def z3Proj (r : ℕ) : MZ3 →* Multiplicative (ZMod (3 ^ r)) where
  toFun a := Multiplicative.ofAdd ((show Z3 from a).1 r)
  map_one' := rfl
  map_mul' a b := by change Multiplicative.ofAdd ((a : Z3).1 r + (b : Z3).1 r) = _; rfl

lemma z3Proj_surj (r : ℕ) : Function.Surjective (z3Proj r) := fun x =>
  ⟨show MZ3 from (show Z3 from ((Multiplicative.toAdd x).val : Z3)),
    by change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ZMod (3 ^ r))) = x
       rw [ZMod.natCast_zmod_val, ofAdd_toAdd]⟩

/-- A projective system of finite `3`-group quotients forming a basis at `1`. -/
structure Pro3System (G : Type) [Group G] [TopologicalSpace G] where
  Quot : ℕ → Type
  grp : ∀ r, Group (Quot r)
  fin : ∀ r, Fintype (Quot r)
  proj : ∀ r, letI := grp r; G →* Quot r
  surj : ∀ r, Function.Surjective (proj r)
  card_pow : ∀ r, ∃ m : ℕ, @Fintype.card (Quot r) (fin r) = 3 ^ m
  open_proj : ∀ r (x : G), IsOpen {y : G | proj r y = proj r x}
  mono : ∀ {r s}, r ≤ s → ∀ x y, proj s x = proj s y → proj r x = proj r y
  basis : ∀ {U : Set G}, IsOpen U → ∀ x ∈ U, ∃ r, ∀ y, proj r y = proj r x → y ∈ U

def mz3Sys : Pro3System MZ3 where
  Quot r := Multiplicative (ZMod (3 ^ r))
  grp _ := inferInstance
  fin r := Fintype.ofEquiv (ZMod (3 ^ r)) Multiplicative.ofAdd
  proj := z3Proj
  surj := z3Proj_surj
  card_pow r := ⟨r, by
    convert ZMod.card (3 ^ r) using 1
    exact @Fintype.card_congr _ _ (Fintype.ofEquiv _ Multiplicative.ofAdd) _ Multiplicative.ofAdd.symm⟩
  open_proj r x := isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
    (((isOpen_discrete ({(show Z3 from y).1 r} : Set _)).preimage (z3_proj_cont r)).mem_nhds rfl)
    fun z (hz : (show Z3 from z).1 r = (show Z3 from y).1 r) => (congr_arg Multiplicative.ofAdd hz).trans hy
  mono {r s} h x y hxy := congr_arg Multiplicative.ofAdd <| by
    rw [← z3_compat_le x h, ← z3_compat_le y h, Multiplicative.ofAdd.injective hxy]
  basis hU x hx := by
    obtain ⟨r, hr⟩ := z3_open_mod hU hx
    exact ⟨r, fun y hy => hr y (Multiplicative.ofAdd.injective hy)⟩

def q3Sys : Pro3System Q3 where
  Quot := Q3Mod
  grp _ := inferInstance
  fin _ := inferInstance
  proj := q3Proj
  surj := q3Proj_surj
  card_pow r := ⟨2 * r, by
    change Fintype.card (ZMod (3 ^ r) × ZMod (3 ^ r)) = _
    rw [Fintype.card_prod, ZMod.card, ← pow_add, two_mul]⟩
  open_proj r x := isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
    ((IsOpen.inter
      ((isOpen_discrete ({y.1.1 r} : Set _)).preimage ((z3_proj_cont r).comp continuous_fst))
      ((isOpen_discrete ({y.2.1 r} : Set _)).preimage ((z3_proj_cont r).comp continuous_snd))).mem_nhds
      ⟨rfl, rfl⟩) fun z ⟨h1, h2⟩ => (Prod.ext h1 h2 : q3Proj r z = q3Proj r y).trans hy
  mono {r s} h x y hxy := Prod.ext
    (by have h1 : x.1.1 _ = y.1.1 _ := congr_arg Prod.fst hxy
        show x.1.1 _ = y.1.1 _; rw [← z3_compat_le x.1 h, ← z3_compat_le y.1 h, h1])
    (by have h2 : x.2.1 _ = y.2.1 _ := congr_arg Prod.snd hxy
        show x.2.1 _ = y.2.1 _; rw [← z3_compat_le x.2 h, ← z3_compat_le y.2 h, h2])
  basis {U} hU x hx := by
    obtain ⟨V, W, hVo, hWo, hxV, hxW, hsub⟩ := isOpen_prod_iff.1 hU x.1 x.2 hx
    obtain ⟨r1, hr1⟩ := z3_open_mod hVo hxV
    obtain ⟨r2, hr2⟩ := z3_open_mod hWo hxW
    refine ⟨max r1 r2, fun y hy => hsub (Set.mk_mem_prod (hr1 y.1 ?_) (hr2 y.2 ?_))⟩
    · rw [← z3_compat_le y.1 (le_max_left _ _), ← z3_compat_le x.1 (le_max_left _ _),
        show y.1.1 _ = x.1.1 _ from congr_arg Prod.fst hy]
    · rw [← z3_compat_le y.2 (le_max_right _ _), ← z3_compat_le x.2 (le_max_right _ _),
        show y.2.1 _ = x.2.1 _ from congr_arg Prod.snd hy]

def g3Sys : Pro3System G3 where
  Quot := G3Mod
  grp _ := inferInstance
  fin _ := inferInstance
  proj := g3Proj
  surj := g3Proj_surj
  card_pow r := ⟨3 * r, by
    change Fintype.card (ZMod (3 ^ r) × ZMod (3 ^ r) × ZMod (3 ^ r)) = _
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]; ring⟩
  open_proj r x := by
    have h1 : IsOpen {y : G3 | y.1.1 r = x.1.1 r} :=
      (isOpen_discrete ({x.1.1 r} : Set _)).preimage ((z3_proj_cont r).comp continuous_fst)
    have h2 : IsOpen {y : G3 | y.2.1.1 r = x.2.1.1 r} :=
      (isOpen_discrete ({x.2.1.1 r} : Set _)).preimage
        ((z3_proj_cont r).comp (continuous_fst.comp continuous_snd))
    have h3 : IsOpen {y : G3 | y.2.2.1 r = x.2.2.1 r} :=
      (isOpen_discrete ({x.2.2.1 r} : Set _)).preimage
        ((z3_proj_cont r).comp (continuous_snd.comp continuous_snd))
    convert h1.inter (h2.inter h3) using 1
    ext y; exact ⟨fun h => ⟨congr_arg Prod.fst h, congr_arg (Prod.fst ∘ Prod.snd) h,
      congr_arg (Prod.snd ∘ Prod.snd) h⟩, fun ⟨a, b, c⟩ => Prod.ext a (Prod.ext b c)⟩
  mono {r s} h x y hxy := by
    simp only [g3Proj, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk.injEq] at hxy ⊢
    refine g3mod_ext
      (by show x.1.1 _ = y.1.1 _; rw [← z3_compat_le x.1 h, ← z3_compat_le y.1 h, show x.1.1 _ = y.1.1 _ from congr_arg Prod.fst hxy])
      (by show x.2.1.1 _ = y.2.1.1 _; rw [← z3_compat_le x.2.1 h, ← z3_compat_le y.2.1 h, show x.2.1.1 _ = y.2.1.1 _ from congr_arg (Prod.fst ∘ Prod.snd) hxy])
      (by show x.2.2.1 _ = y.2.2.1 _; rw [← z3_compat_le x.2.2 h, ← z3_compat_le y.2.2 h, show x.2.2.1 _ = y.2.2.1 _ from congr_arg (Prod.snd ∘ Prod.snd) hxy])
  basis {U} hU x hx := by
    obtain ⟨V, W, hVo, hWo, hxV, hxW, hsub⟩ := isOpen_prod_iff.1 hU x.1 x.2 hx
    obtain ⟨W1, W2, hW1, hW2, hxW1, hxW2, hsub2⟩ := isOpen_prod_iff.1 hWo x.2.1 x.2.2 hxW
    obtain ⟨r1, hr1⟩ := z3_open_mod hVo hxV
    obtain ⟨r2, hr2⟩ := z3_open_mod hW1 hxW1
    obtain ⟨r3, hr3⟩ := z3_open_mod hW2 hxW2
    refine ⟨max r1 (max r2 r3), fun y hy => hsub (Set.mk_mem_prod (hr1 y.1 ?_)
      (hsub2 (Set.mk_mem_prod (hr2 y.2.1 ?_) (hr3 y.2.2 ?_))))⟩
    · have h : r1 ≤ max r1 (max r2 r3) := le_max_left _ _
      rw [← z3_compat_le y.1 h, ← z3_compat_le x.1 h, show y.1.1 _ = x.1.1 _ from congr_arg Prod.fst hy]
    · have h : r2 ≤ max r1 (max r2 r3) := (le_max_left _ _).trans (le_max_right _ _)
      rw [← z3_compat_le y.2.1 h, ← z3_compat_le x.2.1 h, show y.2.1.1 _ = x.2.1.1 _ from congr_arg (Prod.fst ∘ Prod.snd) hy]
    · have h : r3 ≤ max r1 (max r2 r3) := (le_max_right _ _).trans (le_max_right _ _)
      rw [← z3_compat_le y.2.2 h, ← z3_compat_le x.2.2 h, show y.2.2.1 _ = x.2.2.1 _ from congr_arg (Prod.snd ∘ Prod.snd) hy]

/-- Every continuous `q`-cochain on a compact `Pro3System` factors through some finite level `r`. -/
lemma pro3_factor_cochain {G A : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (P : Pro3System G) {q : ℕ} {f : (Fin q → G) → A} (hf : IsContCochain G A q f) :
    ∃ r : ℕ, ∀ x y : Fin q → G, (∀ i, P.proj r (x i) = P.proj r (y i)) → f x = f y := by
  have hpt : ∀ x : Fin q → G, ∃ r : ℕ, ∀ y : Fin q → G,
      (∀ i, P.proj r (y i) = P.proj r (x i)) → f y = f x := by
    intro x
    have hfx : IsOpen {y : Fin q → G | f y = f x} := hf x
    rw [isOpen_pi_iff] at hfx
    obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.1 (hf x)) x rfl
    have hi : ∀ i : Fin q, ∃ r, ∀ g, P.proj r g = P.proj r (x i) → (i ∈ I → g ∈ u i) := by
      intro i; by_cases h : i ∈ I
      · obtain ⟨r, hr⟩ := P.basis (hu i h).1 (x i) (hu i h).2
        exact ⟨r, fun g hg _ => hr g hg⟩
      · exact ⟨0, fun _ _ hi' => absurd hi' h⟩
    choose r hr using hi
    refine ⟨univ.sup r, fun y hy => hsub fun i hi =>
      hr i (y i) (P.mono (Finset.le_sup (mem_univ i)) _ _ (hy i)) hi⟩
  choose rx hrx using hpt
  let U : (Fin q → G) → Set (Fin q → G) :=
    fun x => {y | ∀ i, P.proj (rx x) (y i) = P.proj (rx x) (x i)}
  have hUo : ∀ x, IsOpen (U x) := fun x => by
    have : U x = ⋂ i : Fin q, (fun y : Fin q → G => y i) ⁻¹'
        {g | P.proj (rx x) g = P.proj (rx x) (x i)} := by ext y; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i => (continuous_apply i).isOpen_preimage _ (P.open_proj _ _)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.2 ⟨x, fun _ => rfl⟩)
  refine ⟨s.sup rx, fun x y hxy => ?_⟩
  obtain ⟨z, hzs, hxU⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  have hle : rx z ≤ s.sup rx := Finset.le_sup hzs
  have hyU : ∀ i, P.proj (rx z) (y i) = P.proj (rx z) (z i) := fun i =>
    (P.mono hle _ _ (hxy i)).symm.trans (hxU i)
  exact (hrx z x hxU).trans (hrx z y hyU).symm

/-- Every continuous `(q + 1)`-cocycle on a `Pro3System` in a discrete module factors through a
finite quotient level `r` acting on `A^{ker(proj r)}`, and is annihilated mod coboundaries by
`3 ^ m`. -/
lemma pro3_cocycle_factor {G A : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup A] [DistribMulAction G A] (P : Pro3System G) (hA : IsDiscreteGModule G A)
    {q : ℕ} {f : (Fin q → G) → A} (hf : IsContCochain G A q f) :
    ∃ r : ℕ, (∀ x y : Fin q → G, (∀ i, P.proj r (x i) = P.proj r (y i)) → f x = f y) ∧
      ∀ g : G, P.proj r g = P.proj r 1 → ∀ x, g • f x = f x := by
  classical
  obtain ⟨r1, hr1⟩ := pro3_factor_cochain P hf
  have hfin := finite_range_of_locConst hf
  have ha : ∀ a : A, ∃ r, ∀ g, P.proj r g = P.proj r 1 → g • a = a := fun a =>
    P.basis (hA a) 1 (one_smul G a)
  choose ra hra using ha
  let r := max r1 (hfin.toFinset.sup ra)
  refine ⟨r, fun x y hxy => hr1 x y fun i => P.mono (le_max_left _ _) _ _ (hxy i),
    fun g hg x => ?_⟩
  have hmem : f x ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨x, rfl⟩
  have hle : ra (f x) ≤ r := (Finset.le_sup hmem).trans (le_max_right _ _)
  exact hra (f x) g (P.mono hle _ _ hg)

lemma pro3_coboundary_pow3 {G A : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [DistribMulAction G A]
    (P : Pro3System G) (hA : IsDiscreteGModule G A)
    {q : ℕ} {f : (Fin (q + 1) → G) → A} (hf : IsContCocycle G A (q + 1) f) :
    ∃ m : ℕ, IsContCoboundary G A (q + 1) ((3 ^ m) • f) := by
  obtain ⟨r, hfac, hfix⟩ := pro3_cocycle_factor P hA hf.1
  letI : Group (P.Quot r) := P.grp r
  letI : Fintype (P.Quot r) := P.fin r
  let M : AddSubgroup A :=
    { carrier := {a : A | ∀ k : G, P.proj r k = 1 → k • a = a}
      zero_mem' := fun k _ => smul_zero k
      add_mem' := fun ha hb k hk => by rw [smul_add, ha k hk, hb k hk]
      neg_mem' := fun ha k hk => by rw [smul_neg, ha k hk] }
  have hinvM : ∀ g : G, ∀ a ∈ M, g • a ∈ M := fun g a ha k hk => by
    have hk' : P.proj r (g⁻¹ * k * g) = 1 := by
      simp [map_mul, map_inv, hk]
    have := ha (g⁻¹ * k * g) hk'
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this; exact this
  choose sec hsec using P.surj r
  letI : DistribMulAction (P.Quot r) M :=
    { smul := fun u a => ⟨sec u • a.1, hinvM (sec u) a.1 a.2⟩
      one_smul := fun a => Subtype.ext <| a.2 (sec 1) (hsec 1)
      mul_smul := fun u v a => Subtype.ext <| by
        have hk : P.proj r ((sec v)⁻¹ * (sec u)⁻¹ * sec (u * v)) = 1 := by
          simp [map_mul, map_inv, hsec]
        have := a.2 _ hk
        rw [mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff] at this
        exact this
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _) }
  have hsmul_eq : ∀ (g : G) (a : M), (P.proj r g • a).1 = g • a.1 := fun g a => by
    have hk : P.proj r (g⁻¹ * sec (P.proj r g)) = 1 := by simp [map_mul, map_inv, hsec]
    have := a.2 _ hk; rwa [mul_smul, inv_smul_eq_iff] at this
  let f0 : (Fin (q + 1) → P.Quot r) → M := fun u =>
    ⟨f (fun i => sec (u i)), fun k hk => hfix k (hk.trans (map_one (P.proj r)).symm) _⟩
  have hf0_pull : ∀ x : Fin (q + 1) → G, (f0 (fun i => P.proj r (x i))).1 = f x := fun x =>
    hfac _ _ fun i => hsec _
  have hdiff_pull : ∀ {t : ℕ} (w : (Fin t → P.Quot r) → M) (x : Fin (t + 1) → G),
      (cochainDiff t w (fun i => P.proj r (x i))).1 =
        cochainDiff t (fun y => (w (fun i => P.proj r (y i))).1) x := by
    intro t w x
    dsimp [cochainDiff]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, AddSubgroup.val_finset_sum, hsmul_eq]
    congr 2; refine sum_congr rfl fun i _ => ?_
    have hfteq : (fun j => P.proj r (faceTuple i x j)) =
        faceTuple i (fun j => P.proj r (x j)) := funext fun j => by
      letI := P.grp r
      by_cases h1 : j.1 < i.1
      · simp only [faceTuple, if_pos h1]
      · by_cases h2 : j.1 = i.1
        · simp only [faceTuple, if_neg h1, if_pos h2, map_mul]
        · simp only [faceTuple, if_neg h1, if_neg h2]
    rw [hfteq]
  have hf0d : cochainDiff (q + 1) f0 = 0 := by
    funext u; apply Subtype.ext
    have h1 := hdiff_pull f0 (fun i => sec (u i))
    simp only [hsec, hf0_pull] at h1
    rw [h1, congr_fun hf.2]; rfl
  letI : TopologicalSpace (P.Quot r) := ⊥
  obtain ⟨h0, hdh0⟩ := fintype_card_nsmul_coboundary hf0d
  obtain ⟨m, hm⟩ := P.card_pow r
  let h : (Fin q → G) → A := fun y => (h0 (fun i => P.proj r (y i))).1
  have hhc : IsContCochain G A q h := fun y => by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hU : IsOpen (⋂ i : Fin q, (fun w : Fin q → G => w i) ⁻¹'
        {g | P.proj r g = P.proj r (z i)}) :=
      isOpen_iInter_of_finite fun i => (continuous_apply i).isOpen_preimage _ (P.open_proj r _)
    refine mem_of_superset (hU.mem_nhds (Set.mem_iInter.2 fun _ => rfl)) fun w hw => ?_
    have : (fun i => P.proj r (w i)) = (fun i => P.proj r (z i)) :=
      funext fun i => Set.mem_iInter.1 hw i
    dsimp [h] at hz ⊢; rw [this, hz]
  refine ⟨m, h, hhc, funext fun x => ?_⟩
  rw [← hdiff_pull h0 x, congr_fun hdh0, hm]
  simp [Pi.smul_apply, hf0_pull]

/-! ## Section 4: `cd_3(ℤ₃) ≤ 1` and `H¹(ℤ₃, D)` for `3`-primary torsion modules -/

/-- The topological generator `σ = 1` of `MZ3 = Z3`. -/
def sig : MZ3 := (1 : Z3)

lemma mz3_nat_pow (k : ℕ) : sig ^ k = ((k : ℕ) : Z3) := by
  induction k with
  | zero => change (0 : Z3) = ((0 : ℕ) : Z3); simp
  | succ k ih =>
    rw [pow_succ]
    change (show Z3 from sig ^ k) + (1 : Z3) = ((k + 1 : ℕ) : Z3)
    rw [ih, Nat.cast_succ]

/-- Iterated geometric sum `S(k, d) = ∑_{j < k} σ^j • d`. -/
def geomSum {A : Type} [AddCommGroup A] [DistribMulAction MZ3 A] (k : ℕ) (d : A) : A :=
  ∑ j ∈ range k, (sig ^ j) • d

lemma geomSum_zero {A : Type} [AddCommGroup A] [DistribMulAction MZ3 A] (d : A) :
    geomSum 0 d = 0 := by simp [geomSum]

lemma geomSum_add {A : Type} [AddCommGroup A] [DistribMulAction MZ3 A] (a b : ℕ) (d : A) :
    geomSum (a + b) d = geomSum a d + (sig ^ a) • geomSum b d := by
  simp only [geomSum, sum_range_add, smul_sum, ← mul_smul, ← pow_add]

lemma geomSum_mul {A : Type} [AddCommGroup A] [DistribMulAction MZ3 A] (a b : ℕ) (d : A) :
    geomSum (a * b) d = ∑ i ∈ range a, (sig ^ (i * b)) • geomSum b d := by
  induction a with
  | zero => simp [geomSum]
  | succ a ih =>
    rw [Nat.succ_mul, geomSum_add, ih, sum_range_succ]

lemma geomSum_sub_one {A : Type} [AddCommGroup A] [DistribMulAction MZ3 A] (k : ℕ) (d : A) :
    geomSum k (sig • d - d) = (sig ^ k) • d - d := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    rw [geomSum_add, ih, pow_succ]; simp only [geomSum, sum_range_one, pow_zero, one_smul, smul_sub, ← mul_smul, one_mul]; abel

lemma smul_sub_mem_range {A : Type} [AddCommGroup A] [DistribMulAction MZ3 A] (k : ℕ) (d : A) :
    ∃ c : A, sig • c - c = (sig ^ k) • d - d :=
  ⟨geomSum k d, by
    induction k with
    | zero => simp [geomSum]
    | succ k ih =>
      have hstep : sig • geomSum (k + 1) d - geomSum (k + 1) d =
          (sig • geomSum k d - geomSum k d) + (sig • (sig ^ k) • d - (sig ^ k) • d) := by
        simp only [geomSum, sum_range_succ, smul_add]; abel
      rw [hstep, ih, ← mul_smul, ← pow_succ']; abel⟩

/-- Vanishing of `H^2(ℤ₃, A)` for every discrete torsion `ℤ₃`-module `A`. -/
lemma mz3_h2_torsion_trivial (A : Type) [AddCommGroup A] [DistribMulAction MZ3 A]
    (hA : IsDiscreteGModule MZ3 A) (hAt : IsTorsionGroup A) :
    HasTrivialPPrimaryCohomology 3 MZ3 A 2 := by
  classical
  intro f hf _
  obtain ⟨r, hfac, hfix⟩ := pro3_cocycle_factor mz3Sys hA hf.1
  -- Find a common positive period `m` annihilating `range f`.
  have hfin := finite_range_of_locConst hf.1
  choose per hper_pos hper0 using hAt
  let m : ℕ := ∏ a ∈ hfin.toFinset, per a
  have hm_pos : 0 < m := prod_pos fun a _ => hper_pos a
  have hm_kill : ∀ x, m • f x = 0 := fun x => by
    obtain ⟨k, hk⟩ := dvd_prod_of_mem per (hfin.mem_toFinset.2 ⟨x, rfl⟩)
    change (∏ a ∈ hfin.toFinset, per a) • f x = 0
    rw [hk, mul_nsmul, hper0, smul_zero]
  -- Factor `m = 3 ^ s * m'` with `Nat.Coprime m' 3`.
  let s : ℕ := Nat.factorization m 3
  have hpow_dvd : 3 ^ s ∣ m := Nat.ordProj_dvd m 3
  let m' : ℕ := m / 3 ^ s
  have hm_eq : m = 3 ^ s * m' := (Nat.mul_div_cancel' hpow_dvd).symm
  have hcop : Nat.Coprime m' 3 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
      (Nat.not_dvd_ordCompl Nat.prime_three hm_pos.ne') |>.symm
  -- Work on cyclic group of order `N = 3 ^ r`.
  let N : ℕ := 3 ^ r
  have hN_pos : 0 < N := pow_pos (by decide) r
  let F : ℕ → ℕ → A := fun i j => f ![sig ^ i, sig ^ j]
  have hF_mod : ∀ i j, F (i % N) (j % N) = F i j := fun i j =>
    hfac _ _ fun t => by
      fin_cases t <;>
      · refine congr_arg Multiplicative.ofAdd ?_
        simp only [mz3_nat_pow]; exact ZMod.natCast_mod _ N
  have hF_fix : ∀ j i k, (sig ^ (j * N)) • F i k = F i k := fun j i k =>
    hfix (sig ^ (j * N)) (congr_arg Multiplicative.ofAdd (by
      simp only [mz3_nat_pow]; change ((j * N : ℕ) : ZMod N) = 0
      simp [N])) _
  have hF_coc : ∀ i j k, (sig ^ i) • F j k - F (i + j) k + F i (j + k) - F i j = 0 :=
    fun i j k => by
      have := congr_fun hf.2 ![sig ^ i, sig ^ j, sig ^ k]
      dsimp [cochainDiff] at this
      rw [Fin.sum_univ_two] at this
      have hf0 : faceTuple (0 : Fin 2) ![sig ^ i, sig ^ j, sig ^ k] = ![sig ^ (i + j), sig ^ k] := by
        funext t; fin_cases t <;> simp [faceTuple, pow_add]
      have hf1 : faceTuple (1 : Fin 2) ![sig ^ i, sig ^ j, sig ^ k] = ![sig ^ i, sig ^ (j + k)] := by
        funext t; fin_cases t <;> simp [faceTuple, pow_add]
      have hs : (fun t : Fin 2 => (![sig ^ i, sig ^ j, sig ^ k] : Fin 3 → MZ3) t.succ) =
          ![sig ^ j, sig ^ k] := by funext t; fin_cases t <;> rfl
      have hc : (fun t : Fin 2 => (![sig ^ i, sig ^ j, sig ^ k] : Fin 3 → MZ3) t.castSucc) =
          ![sig ^ i, sig ^ j] := by funext t; fin_cases t <;> rfl
      simp only [Matrix.cons_val_zero, hs, Fin.val_zero, Fin.val_one, hf0, hf1, hc] at this
      dsimp [F]; convert this using 1; abel
  -- Clean exact definition: `u'(0) = F 0 0`, `u'(t + 1) = sig • u' t + F 1 t - F 1 0`?
  -- Check: for t = 0: u'(1) = sig • F 0 0 + F 1 0 - F 1 0 = sig • F 0 0 = F 1 0, then
  -- d^1 u'(1, t) = sig • u' t - u'(t+1) + u'(1) = sig • u' t - (sig • u' t + F 1 t) + u'(1);
  -- define u' 0 = F 0 0, u' 1 = F 1 0, u'(t+2) = sig • u'(t+1) + F 1 (t+1) + F 1 0.
  have hf10 : F 1 0 = sig • F 0 0 := by
    have h10 := hF_coc 1 0 0; simp only [pow_one, zero_add] at h10
    exact (sub_eq_zero.1 (show sig • F 0 0 - F 1 0 = 0 by convert h10 using 1; abel)).symm
  let u : ℕ → A := fun k =>
    Nat.rec (F 0 0) (fun t acc => if t = 0 then F 1 0 else sig • acc + F 1 0 - F 1 t) k
  -- Verify: d^1 u(1, t) = sig • u t - u(t+1) + u 1:
  -- t = 0: sig • u 0 - u 1 + u 1 = sig • F 0 0 = F 1 0.
  -- t >= 1: sig • u t - (sig • u t + F 1 0 - F 1 t) + F 1 0 = F 1 t!
  have hu_step : ∀ t, sig • u t - u (t + 1) + u 1 = F 1 t := fun t => by
    cases t with
    | zero => change sig • F 0 0 - F 1 0 + F 1 0 = F 1 0; simp [hf10]
    | succ t =>
      change sig • u (t + 1) - (sig • u (t + 1) + F 1 0 - F 1 (t + 1)) + F 1 0 = F 1 (t + 1)
      abel
  have hu_fix : ∀ k, (sig ^ N) • u k = u k := fun k => by
    induction k with
    | zero => have h := hF_fix 1 0 0; rwa [one_mul] at h
    | succ t ih =>
      cases t with
      | zero => have h := hF_fix 1 1 0; rwa [one_mul] at h
      | succ t =>
        have e1 := hF_fix 1 1 0; have e2 := hF_fix 1 1 (t + 1); rw [one_mul] at e1 e2
        show (sig ^ N) • (sig • u (t + 1) + F 1 0 - F 1 (t + 1)) =
          sig • u (t + 1) + F 1 0 - F 1 (t + 1)
        rw [smul_sub, smul_add, ← mul_smul, mul_comm (sig ^ N) sig, mul_smul, ih, e1, e2]
  have hu_kill : ∀ k, m • u k = 0 := fun k => by
    induction k with
    | zero => exact hm_kill _
    | succ t ih =>
      cases t with
      | zero => exact hm_kill _
      | succ t =>
        change m • (sig • u (t + 1) + F 1 0 - F 1 (t + 1)) = 0
        rw [smul_sub, smul_add, smul_comm m sig, ih, smul_zero, zero_add, hm_kill, hm_kill,
          sub_self]
  by_cases hr0 : r = 0
  · subst hr0
    have hN1 : N = 1 := rfl
    haveI : Subsingleton (mz3Sys.Quot 0) :=
      by haveI : Subsingleton (ZMod 1) := inferInstance
         exact (Multiplicative.toAdd (α := ZMod 1)).injective.subsingleton
    have hconst : ∀ x, f x = F 0 0 := fun x => by
      have := hfac x ![1, 1] fun _ => Subsingleton.elim _ _
      simpa [F] using this
    refine ⟨fun _ => F 0 0, isContCochain_const 1 _, funext fun x => ?_⟩
    dsimp [cochainDiff]
    rw [Fin.sum_univ_one, hconst]
    have hfx : x 0 • F 0 0 = F 0 0 := hfix (x 0) (Subsingleton.elim _ _) ![1, 1]
    simp [hfx]
  have hN_gt1 : 1 < N := one_lt_pow₀ (by decide) hr0
  let u1 : (Fin 1 → MZ3) → A := fun x => u ((x 0).1 r).val
  have hu1c : IsContCochain MZ3 A 1 u1 :=
    isContCochain_iff.2 fun x =>
      ⟨{y | (show Z3 from y 0).1 r = (show Z3 from x 0).1 r},
       (isOpen_discrete ({(show Z3 from x 0).1 r} : Set _)).preimage
         ((z3_proj_cont r).comp (continuous_apply (0 : Fin 1))),
       rfl, fun y hy => by dsimp [u1]; rw [show (y 0).1 r = (x 0).1 r from hy]⟩
  let g : (Fin 2 → MZ3) → A := f - cochainDiff 1 u1
  have hgd : cochainDiff 2 g = 0 := by
    rw [cochainDiff_sub, hf.2, cochainDiff_comp_zero, sub_self]
  let G2 : ℕ → ℕ → A := fun i j => g ![sig ^ i, sig ^ j]
  have hval_pow : ∀ i, ((sig ^ i : MZ3).1 r).val = i % N := fun i => by
    rw [mz3_nat_pow]; exact ZMod.val_natCast (n := N) i
  have hG2_eq : ∀ i j, G2 i j = F i j - ((sig ^ i) • u (j % N) - u ((i + j) % N) + u (i % N)) :=
    fun i j => by
      dsimp [G2, g, cochainDiff, u1, F]
      rw [Fin.sum_univ_one]
      have : faceTuple (0 : Fin 1) ![sig ^ i, sig ^ j] 0 = sig ^ (i + j) := by
        simp [faceTuple, pow_add]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, this, hval_pow]
      abel
  have hG2_coc : ∀ i j k, (sig ^ i) • G2 j k - G2 (i + j) k + G2 i (j + k) - G2 i j = 0 :=
    fun i j k => by
      have := congr_fun hgd ![sig ^ i, sig ^ j, sig ^ k]
      dsimp [cochainDiff] at this; rw [Fin.sum_univ_two] at this
      have hf0 : faceTuple (0 : Fin 2) ![sig ^ i, sig ^ j, sig ^ k] = ![sig ^ (i + j), sig ^ k] := by
        funext t; fin_cases t <;> simp [faceTuple, pow_add]
      have hf1 : faceTuple (1 : Fin 2) ![sig ^ i, sig ^ j, sig ^ k] = ![sig ^ i, sig ^ (j + k)] := by
        funext t; fin_cases t <;> simp [faceTuple, pow_add]
      have hs : (fun t : Fin 2 => (![sig ^ i, sig ^ j, sig ^ k] : Fin 3 → MZ3) t.succ) =
          ![sig ^ j, sig ^ k] := by funext t; fin_cases t <;> rfl
      have hc : (fun t : Fin 2 => (![sig ^ i, sig ^ j, sig ^ k] : Fin 3 → MZ3) t.castSucc) =
          ![sig ^ i, sig ^ j] := by funext t; fin_cases t <;> rfl
      simp only [Matrix.cons_val_zero, hs, Fin.val_zero, Fin.val_one, hf0, hf1, hc] at this
      dsimp [G2]; convert this using 1; abel
  let a0 : A := u 0 - u N
  have hG2_1 : ∀ j < N, G2 1 j = if 1 + j < N then 0 else a0 := fun j hj => by
    rw [hG2_eq, pow_one, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hN_gt1]
    split_ifs with h1
    · rw [Nat.mod_eq_of_lt h1, show 1 + j = j + 1 by omega, ← hu_step j]; abel
    · have hjN : j + 1 = N := by omega
      rw [show 1 + j = N by omega, Nat.mod_self, ← hu_step j, hjN]; dsimp [a0]; abel
  have ha0_fix : sig • a0 = a0 := by
    have hc := hG2_coc 1 (N - 1) 1
    have hG2_N1 : G2 N 1 = 0 := by
      rw [hG2_eq, Nat.mod_self, Nat.mod_eq_of_lt hN_gt1,
        show (N + 1) % N = 1 by rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hN_gt1],
        hu_fix]
      have : F N 1 = F 0 1 := by rw [← hF_mod N 1, Nat.mod_self, Nat.mod_eq_of_lt hN_gt1]
      have h00 := hF_coc 0 0 1; simp only [pow_zero, one_smul, zero_add] at h00
      have hf01 : F 0 1 = F 0 0 := (sub_eq_zero.1 (by convert neg_eq_zero.2 h00 using 1; abel)).symm
      rw [this, hf01]; change F 0 0 - (u 1 - u 1 + F 0 0) = 0; abel
    have h1N : G2 1 N = 0 := by
      rw [hG2_eq, pow_one, Nat.mod_self, Nat.mod_eq_of_lt hN_gt1,
        show (1 + N) % N = 1 by rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hN_gt1],
        ← hF_mod 1 N, Nat.mod_self, Nat.mod_eq_of_lt hN_gt1, hf10]
      change sig • F 0 0 - (sig • F 0 0 - u 1 + u 1) = 0; abel
    have hNm1 : G2 1 (N - 1) = a0 := by rw [hG2_1 (N - 1) (by omega), if_neg (by omega)]
    have hG2_i1 : G2 (N - 1) 1 = a0 := by
      have hind : ∀ k, k < N → G2 k 1 = if k + 1 < N then 0 else a0 := fun k => by
        induction k with
        | zero =>
          intro _; rw [if_pos hN_gt1]
          have h00 : G2 0 0 = 0 := by
            rw [hG2_eq 0 0, pow_zero, one_smul, zero_add, Nat.zero_mod, sub_self, zero_add]
            exact sub_self (F 0 0)
          have h0 := hG2_coc 0 0 1
          simp only [pow_zero, one_smul, zero_add, h00, sub_zero, sub_self, zero_add] at h0
          exact h0
        | succ k ih =>
          intro hk
          have hck := hG2_coc 1 k 1
          rw [pow_one, ih (by omega), if_pos (by omega), smul_zero,
            hG2_1 k (by omega), if_pos (by omega), hG2_1 (k + 1) hk,
            show 1 + (k + 1) = k + 1 + 1 by omega] at hck
          exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hck using 1; abel)
      rw [hind (N - 1) (by omega), if_neg (by omega)]
    rw [show 1 + (N - 1) = N by omega, show N - 1 + 1 = N by omega,
      hNm1, hG2_N1, h1N, hG2_i1, pow_one] at hc
    exact sub_eq_zero.1 (by convert hc using 1; abel)
  have ha0_pow : ∀ i, (sig ^ i) • a0 = a0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_smul, ih, ha0_fix]
  have hG2_all : ∀ i < N, ∀ j < N, G2 i j = if i + j < N then 0 else a0 := by
    intro i; induction i with
    | zero =>
      intro _ j hj
      rw [if_pos (by simpa using hj), hG2_eq, pow_zero, one_smul, zero_add, Nat.mod_eq_of_lt hj,
        show 0 % N = 0 from Nat.zero_mod N]
      have h00 := hF_coc 0 0 j; simp only [pow_zero, one_smul, zero_add] at h00
      have : F 0 j = F 0 0 := (sub_eq_zero.1 (by convert neg_eq_zero.2 h00 using 1; abel)).symm
      rw [this]; change F 0 0 - (u j - u j + F 0 0) = 0; abel
    | succ i ih =>
      intro hi j hj
      have hc := hG2_coc 1 i j
      rw [pow_one, show 1 + i = i + 1 by omega, ih (by omega) j hj,
        hG2_1 i (by omega), if_pos (show 1 + i < N by omega)] at hc
      have h1ij : G2 1 (i + j) = if 1 + (i + j) < N then 0 else
          if i + j < N then a0 else 0 := by
        by_cases hij : i + j < N
        · rw [hG2_1 (i + j) hij]; split_ifs <;> rfl
        · have hmod : (i + j) % N = i + j - N := by
            rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          have hlt : 1 + ((i + j) % N) < N := by omega
          have hG2_mod : G2 1 (i + j) = G2 1 ((i + j) % N) := by
            rw [hG2_eq, hG2_eq, Nat.mod_mod, ← hF_mod 1 (i + j), Nat.mod_eq_of_lt hN_gt1]
            congr 3; rw [Nat.add_mod 1 ((i + j) % N), Nat.mod_mod, ← Nat.add_mod]
          rw [hG2_mod, hG2_1 _ (Nat.mod_lt _ hN_pos), if_pos hlt, if_neg (by omega), if_neg hij]
      rw [h1ij] at hc
      by_cases h1 : i + 1 + j < N
      · rw [if_pos h1]; rw [if_pos (by omega), if_pos (by omega)] at hc
        rw [smul_zero] at hc; exact sub_eq_zero.1 (by convert neg_eq_zero.2 hc using 1; abel)
      · rw [if_neg h1]
        by_cases h2 : i + j < N
        · rw [if_pos h2, if_neg (by omega), if_pos h2, smul_zero] at hc
          exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hc using 1; abel)
        · rw [if_neg h2, if_neg (by omega), if_neg h2, ha0_fix] at hc
          exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hc using 1; abel)
  -- Kill the carry cocycle `g` at level `N' = 3 ^ (r + s)`.
  have ha0_kill : m • a0 = 0 := by simp [a0, smul_sub, hu_kill]
  let N' : ℕ := 3 ^ (r + s)
  have hcop' : Nat.Coprime N' m' := (hcop.symm.pow_left (r + s))
  let c : ℕ := (((ZMod.unitOfCoprime N' hcop')⁻¹ : (ZMod m')ˣ) : ZMod m').val
  have hcm : ∃ d : ℕ, N' * c = 1 + m' * d ∨ m' = 1 := by
    by_cases hm1 : m' = 1
    · exact ⟨0, Or.inr hm1⟩
    · haveI : NeZero m' := ⟨by intro h0; rw [h0] at hm_eq; simp [hm_eq] at hm_pos⟩
      have hu := congr_arg ZMod.val (Units.mul_inv (ZMod.unitOfCoprime N' hcop'))
      simp only [ZMod.coe_unitOfCoprime, Units.val_one] at hu
      have h1 : (N' * c) % m' = 1 := by
        have hm'0 : m' ≠ 0 := NeZero.ne m'
        haveI : Fact (1 < m') := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hm'0, hm1⟩⟩
        have h1val : (1 : ZMod m').val = 1 := ZMod.val_one m'
        rw [h1val] at hu
        have hmul : ((N' : ZMod m') * (c : ZMod m')).val = (N' * c) % m' := by
          rw [← Nat.cast_mul, ZMod.val_natCast]
        have hc_eq : ((ZMod.unitOfCoprime N' hcop')⁻¹ : (ZMod m')ˣ).1 = (c : ZMod m') :=
          (ZMod.natCast_zmod_val (((ZMod.unitOfCoprime N' hcop')⁻¹ : (ZMod m')ˣ) : ZMod m')).symm
        rw [hc_eq, hmul] at hu; exact hu
      exact ⟨(N' * c) / m', Or.inl (by have := Nat.div_add_mod (N' * c) m'; omega)⟩
  let b0 : A := (c * 3 ^ s) • a0
  have h3s_eq : (3 ^ s) • a0 = N' • b0 := by
    dsimp [b0]
    rw [← mul_nsmul', show N' * (c * 3 ^ s) = (N' * c) * 3 ^ s by ring]
    obtain ⟨d, hd | hm1⟩ := hcm
    · rw [hd, add_mul, one_mul, add_nsmul, mul_right_comm m' d (3 ^ s), mul_comm m' (3 ^ s),
        ← hm_eq, mul_nsmul, ha0_kill, smul_zero, add_zero]
    · have : (3 ^ s) • a0 = 0 := by simpa [hm_eq, hm1] using ha0_kill
      rw [mul_nsmul', this, smul_zero]
  have hb0_pow : ∀ i, (sig ^ i) • b0 = b0 := fun i => by
    dsimp [b0]; rw [smul_comm, ha0_pow]
  let v : (Fin 1 → MZ3) → A := fun x =>
    let I := ((x 0).1 (r + s)).val
    I • b0 - (I / N) • a0
  have hvc : IsContCochain MZ3 A 1 v :=
    isContCochain_iff.2 fun x => ⟨{y : Fin 1 → MZ3 | (show Z3 from y 0).1 (r + s) = (show Z3 from x 0).1 (r + s)},
      (isOpen_discrete ({(show Z3 from x 0).1 (r + s)} : Set _)).preimage
        ((z3_proj_cont (r + s)).comp (continuous_apply (0 : Fin 1))),
      rfl, fun y (hy : (show Z3 from y 0).1 (r + s) = (show Z3 from x 0).1 (r + s)) =>
        congr_arg (fun z : ZMod (3 ^ (r + s)) => z.val • b0 - (z.val / N) • a0) hy⟩
  have hdv : cochainDiff 1 v = g := by
    funext x
    let I := ((x 0).1 (r + s)).val
    let J := ((x 1).1 (r + s)).val
    have hI : I < N' := (x 0).1 (r + s) |>.val_lt
    have hJ : J < N' := (x 1).1 (r + s) |>.val_lt
    have hgx : g x = G2 (I % N) (J % N) := by
      have hfx : f x = F (I % N) (J % N) := hfac _ _ fun t => by
        fin_cases t
        · refine congr_arg Multiplicative.ofAdd ?_
          rw [mz3_nat_pow]; change (x 0).1 r = ((I % N : ℕ) : ZMod N)
          have hx0 : (show Z3 from x 0).1 r = ((I % N : ℕ) : ZMod N) := by
            rw [ZMod.natCast_mod, ← ZMod.natCast_zmod_val ((show Z3 from x 0).1 r),
              ← z3_val_mod (show Z3 from x 0) (Nat.le_add_right r s), ZMod.natCast_mod]
          exact hx0
        · refine congr_arg Multiplicative.ofAdd ?_
          change (show Z3 from x 1).1 r = (show Z3 from sig ^ (J % N)).1 r
          rw [mz3_nat_pow]; change (show Z3 from x 1).1 r = ((J % N : ℕ) : ZMod N)
          have hx1 : (show Z3 from x 1).1 r = ((J % N : ℕ) : ZMod N) := by
            rw [ZMod.natCast_mod, ← ZMod.natCast_zmod_val ((show Z3 from x 1).1 r),
              ← z3_val_mod (show Z3 from x 1) (Nat.le_add_right r s), ZMod.natCast_mod]
          exact hx1
      have hux : cochainDiff 1 u1 x = cochainDiff 1 u1 ![sig ^ (I % N), sig ^ (J % N)] := by
        dsimp [cochainDiff, u1]; rw [Fin.sum_univ_one, Fin.sum_univ_one]
        have hi : ((x 0).1 r).val = I % N := (z3_val_mod (x 0) (Nat.le_add_right r s)).symm
        have hj : ((x 1).1 r).val = J % N := (z3_val_mod (x 1) (Nat.le_add_right r s)).symm
        have hij : ((x 0 * x 1).1 r).val = (I % N + J % N) % N := by
          change ((x 0).1 r + (x 1).1 r).val = _; rw [ZMod.val_add, hi, hj]
        have hact : x 0 • u (J % N) = (sig ^ (I % N)) • u (J % N) := by
          have hk : ∀ a : A, (∀ k, z3Proj r k = 1 → k • a = a) → x 0 • a = (sig ^ (I % N)) • a := by
            intro a ha
            have := ha ((sig ^ (I % N))⁻¹ * x 0) (congr_arg Multiplicative.ofAdd (by
              change -((sig ^ (I % N) : MZ3).1 r) + (x 0).1 r = 0
              rw [mz3_nat_pow]; change -((I % N : ℕ) : ZMod N) + (x 0).1 r = 0
              rw [← hi, ZMod.natCast_zmod_val, neg_add_cancel]))
            rwa [mul_smul, inv_smul_eq_iff] at this
          refine hk _ fun k hk => ?_
          have huf : ∀ t, k • u t = u t := fun t => by
            induction t with
            | zero => exact hfix k hk _
            | succ t iht =>
              cases t with
              | zero => exact hfix k hk _
              | succ t =>
                show k • (sig • u (t + 1) + F 1 0 - F 1 (t + 1)) = sig • u (t + 1) + F 1 0 - F 1 (t + 1)
                rw [smul_sub, smul_add, ← mul_smul, mul_comm k sig,
                  mul_smul, iht, hfix k hk _, hfix k hk _]
          exact huf _
        have hft1 : faceTuple (0 : Fin 1) x 0 = x 0 * x 1 := by simp [faceTuple]
        have hft2 : faceTuple (0 : Fin 1) ![sig ^ (I % N), sig ^ (J % N)] 0 =
            sig ^ (I % N + J % N) := by simp [faceTuple, pow_add]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hft1, hft2, hi, hj, hij, hval_pow,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hN_pos), hact]
      exact congr_arg₂ (· - ·) hfx hux
    rw [hgx, hG2_all _ (Nat.mod_lt _ hN_pos) _ (Nat.mod_lt _ hN_pos)]
    -- Note `x 0` fixes `a0` and `b0` (since `sig` fixes `a0` and `Z3_ker r` fixes `a0`).
    have hx0_a0 : x 0 • a0 = a0 := by
      have hk : ∀ k : MZ3, z3Proj r k = 1 → k • a0 = a0 := fun k hk => by
        have huf : ∀ t, k • u t = u t := fun t => by
          induction t with
          | zero => exact hfix k hk _
          | succ t iht =>
            cases t with
            | zero => exact hfix k hk _
            | succ t =>
              show k • (sig • u (t + 1) + F 1 0 - F 1 (t + 1)) = sig • u (t + 1) + F 1 0 - F 1 (t + 1)
              rw [smul_sub, smul_add, ← mul_smul, mul_comm k sig,
                mul_smul, iht, hfix k hk _, hfix k hk _]
        simp [a0, smul_sub, huf]
      have i0 := ((x 0).1 r).val
      have h1 := hk ((sig ^ ((x 0).1 r).val)⁻¹ * x 0) (congr_arg Multiplicative.ofAdd (by
        change -((sig ^ ((x 0).1 r).val : MZ3).1 r) + (x 0).1 r = 0
        rw [mz3_nat_pow]; change -((((x 0).1 r).val : ℕ) : ZMod N) + (x 0).1 r = 0
        rw [ZMod.natCast_zmod_val, neg_add_cancel]))
      rw [mul_smul, inv_smul_eq_iff, ha0_pow] at h1; exact h1
    have hx0_b0 : x 0 • b0 = b0 := by dsimp [b0]; rw [smul_comm, hx0_a0]
    dsimp [cochainDiff, v]; rw [Fin.sum_univ_one]
    have hft : ((faceTuple (0 : Fin 1) x 0).1 (r + s)).val = (I + J) % N' := by
      simp only [faceTuple, lt_irrefl, ↓reduceIte]
      change ((x 0).1 (r + s) + (x 1).1 (r + s)).val = _; exact ZMod.val_add _ _
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, hft, smul_sub,
      smul_comm (x 0) _ a0, smul_comm (x 0) _ b0, hx0_a0, hx0_b0]
    have hNN' : N' = N * 3 ^ s := pow_add 3 r s
    have hdiv_add : (I + J) / N = I / N + J / N + if I % N + J % N < N then 0 else 1 := by
      have h1 := Nat.div_add_mod I N; have h2 := Nat.div_add_mod J N
      split_ifs with hlt
      · have hq : I + J = (I % N + J % N) + N * (I / N + J / N) := by
          rw [Nat.mul_add]; omega
        rw [hq, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt hlt, zero_add, add_zero]
      · have : I % N < N := Nat.mod_lt I hN_pos
        have : J % N < N := Nat.mod_lt J hN_pos
        have hq : I + J = (I / N + J / N + 1) * N + (I % N + J % N - N) := by
          have d1 := Nat.div_add_mod I N; have d2 := Nat.div_add_mod J N
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, mul_comm (I / N), mul_comm (J / N)]; omega
        have hr' : I % N + J % N - N < N := by omega
        rw [hq, add_comm, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt hr', zero_add]
    by_cases hsum : I + J < N'
    · rw [Nat.mod_eq_of_lt hsum, hdiv_add]
      split_ifs <;> simp only [add_nsmul, one_nsmul, zero_nsmul, add_zero] <;> abel
    · have hmod' : (I + J) % N' = I + J - N' := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      have hsub_div : (I + J - N') / N + 3 ^ s = (I + J) / N := by
        have : I + J = (I + J - N') + 3 ^ s * N := by
          have hN'eq : 3 ^ s * N = N' := by dsimp [N', N]; rw [pow_add, mul_comm]
          rw [hN'eq]; omega
        conv_rhs => rw [this, Nat.add_mul_div_right _ _ hN_pos]
      have hb_eq : J • b0 + I • b0 - (I + J - N') • b0 = N' • b0 := by
        rw [← add_nsmul, show J + I = (I + J - N') + N' by omega, add_nsmul, add_sub_cancel_left]
      have ha_eq : ((I + J - N') / N) • a0 + (3 ^ s) • a0 =
          (I / N) • a0 + (J / N) • a0 + (if I % N + J % N < N then 0 else a0) := by
        rw [← add_nsmul, hsub_div, hdiv_add]
        split_ifs <;> simp [add_nsmul]
      rw [hmod']
      have htot := congr_arg₂ (· - ·) hb_eq (h3s_eq.symm)
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at htot ⊢
      split_ifs at ha_eq ⊢
      · exact eq_of_sub_eq_zero (by
          have : J • b0 - (J / N) • a0 + -((I + J - N') • b0 - ((I + J - N') / N) • a0) +
              (I • b0 - (I / N) • a0) - 0 =
            (J • b0 + I • b0 - (I + J - N') • b0 - N' • b0) +
              (((I + J - N') / N) • a0 + (3 ^ s) • a0 - ((I / N) • a0 + (J / N) • a0 + 0)) +
              (N' • b0 - (3 ^ s) • a0) := by abel
          convert show (J • b0 + I • b0 - (I + J - N') • b0 - N' • b0) +
              (((I + J - N') / N) • a0 + (3 ^ s) • a0 - ((I / N) • a0 + (J / N) • a0 + 0)) +
              (N' • b0 - (3 ^ s) • a0) = 0 by rw [hb_eq, ha_eq, h3s_eq]; abel using 1
          change J • b0 + -((J / N) • a0) + (-((I + J - N') • b0) + ((I + J - N') / N) • a0) +
              (I • b0 + -((I / N) • a0)) - 0 = _; abel)
      · exact eq_of_sub_eq_zero (by
          convert show (J • b0 + I • b0 - (I + J - N') • b0 - N' • b0) +
              (((I + J - N') / N) • a0 + (3 ^ s) • a0 - ((I / N) • a0 + (J / N) • a0 + a0)) +
              (N' • b0 - (3 ^ s) • a0) = 0 by rw [hb_eq, ha_eq, h3s_eq]; abel using 1
          change J • b0 + -((J / N) • a0) + (-((I + J - N') • b0) + ((I + J - N') / N) • a0) +
              (I • b0 + -((I / N) • a0)) - a0 = _; abel)
  refine ⟨u1 + v, isContCochain_add hu1c hvc, ?_⟩
  rw [cochainDiff_add, hdv]; simp [g]

/-- Exact `cd_3(H3) ≤ 1` bound. -/
lemma cd3_mz3_le_one : cohomologicalDim 3 MZ3 ≤ 1 := by
  refine csInf_le (OrderBot.bddBelow _) ?_
  intro q hq
  have hq2 : 2 ≤ q := by
    have : (1 : ℕ∞) < (q : ℕ∞) := hq
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq2
  induction d with
  | zero => exact fun A _ _ hA hAt => mz3_h2_torsion_trivial A hA hAt
  | succ d ih =>
    intro A _ _ hA hAt
    exact dim_shift (p := 3) (G := MZ3) (A := A) hA
      (ih (by exact_mod_cast (show 1 < d + 2 by omega)) (by omega) (Coker hA) (coker_discrete hA) (coker_torsion hA hAt))

lemma cd3_H3_le_one : cohomologicalDim 3 H3 ≤ 1 := by
  rw [cohomologicalDim_congr 3 h3Equiv h3Equiv_cont h3Equiv_symm_cont]
  exact cd3_mz3_le_one

/-- Description of `H¹(ℤ₃, D)` when `D` is discrete `3`-primary torsion:
every `d ∈ D` is `f(sig)` for a continuous `1`-cocycle `f`, and `f` is a `1`-coboundary iff
`f(sig) ∈ range (sig • · - id)`. -/
lemma mz3_h1_of_elem {D : Type} [AddCommGroup D] [DistribMulAction MZ3 D]
    (hD : IsDiscreteGModule MZ3 D) (hD3 : ∀ a : D, ∃ s : ℕ, (3 ^ s) • a = 0) (d : D) :
    ∃ f : (Fin 1 → MZ3) → D, IsContCocycle MZ3 D 1 f ∧ f ![sig] = d := by
  obtain ⟨r, hr⟩ := mz3Sys.basis (hD d) 1 (one_smul MZ3 d)
  obtain ⟨s, hs⟩ := hD3 d
  have hfix : ∀ k, (sig ^ (k * 3 ^ r)) • d = d := fun k =>
    hr (sig ^ (k * 3 ^ r)) (congr_arg Multiplicative.ofAdd (by
      rw [mz3_nat_pow]; change ((k * 3 ^ r : ℕ) : ZMod (3 ^ r)) = 0; simp))
  have hnorm : geomSum (3 ^ (r + s)) d = 0 := by
    rw [pow_add, mul_comm (3 ^ r), geomSum_mul]
    have : ∀ i ∈ range (3 ^ s), (sig ^ (i * 3 ^ r)) • geomSum (3 ^ r) d = geomSum (3 ^ r) d := by
      intro i _; simp only [geomSum, smul_sum, ← mul_smul, ← pow_add, add_comm (i * 3 ^ r)]
      refine sum_congr rfl fun j _ => by rw [pow_add, mul_smul, hfix]
    rw [sum_congr rfl this, sum_const, card_range, geomSum, smul_sum]
    exact sum_eq_zero fun j _ => by rw [smul_comm, hs, smul_zero]
  let f : (Fin 1 → MZ3) → D := fun x => geomSum (((x 0).1 (r + s)).val) d
  have hfc : IsContCochain MZ3 D 1 f :=
    isContCochain_iff.2 fun x =>
      ⟨{y | (show Z3 from y 0).1 (r + s) = (show Z3 from x 0).1 (r + s)},
       (isOpen_discrete ({(show Z3 from x 0).1 (r + s)} : Set _)).preimage
         ((z3_proj_cont (r + s)).comp (continuous_apply (0 : Fin 1))),
       rfl, fun y hy => by dsimp [f]; rw [show (y 0).1 (r + s) = (x 0).1 (r + s) from hy]⟩
  refine ⟨f, ⟨hfc, funext fun x => ?_⟩, ?_⟩
  · dsimp [cochainDiff, f]; rw [Fin.sum_univ_one]
    let I := ((x 0).1 (r + s)).val
    let J := ((x 1).1 (r + s)).val
    have hft : ((faceTuple (0 : Fin 1) x 0).1 (r + s)).val = (I + J) % 3 ^ (r + s) := by
      simp only [faceTuple, lt_irrefl, ↓reduceIte]; exact ZMod.val_add _ _
    have hact : x 0 • geomSum J d = (sig ^ I) • geomSum J d := by
      simp only [geomSum, smul_sum]; refine sum_congr rfl fun j _ => ?_
      have hcomm : x 0 * sig ^ j = sig ^ j * x 0 := add_comm (show Z3 from x 0) (show Z3 from sig ^ j)
      rw [← mul_smul, hcomm, mul_smul, show (sig ^ I) • (sig ^ j) • d = (sig ^ j) • (sig ^ I) • d
        by rw [← mul_smul, mul_comm (sig ^ I), mul_smul]]
      congr 1
      have hk := hr ((sig ^ I)⁻¹ * x 0) (congr_arg Multiplicative.ofAdd (by
        have hval := z3_val_mod (x 0) (Nat.le_add_right r s)
        change -((sig ^ I : MZ3).1 r) + (x 0).1 r = 0
        rw [mz3_nat_pow]; change -((I : ZMod (3 ^ r))) + (x 0).1 r = 0
        rw [← ZMod.natCast_mod, hval, ZMod.natCast_zmod_val, neg_add_cancel]))
      change ((sig ^ I)⁻¹ * x 0) • d = d at hk
      rwa [mul_smul, inv_smul_eq_iff] at hk
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, hft, hact]
    -- Use hper' directly:
    have hper' : geomSum ((I + J) % 3 ^ (r + s)) d = geomSum (I + J) d := by
      conv_rhs => rw [← Nat.div_add_mod (I + J) (3 ^ (r + s))]
      generalize (I + J) / 3 ^ (r + s) = q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_comm (3 ^ (r + s) * q), add_assoc,
          geomSum_add, hnorm, zero_add, ← ih]
        simp only [geomSum, smul_sum, ← mul_smul, ← pow_add]
        refine (sum_congr rfl fun j _ => ?_).symm
        rw [add_comm (3 ^ (r + s)) j, pow_add, mul_smul]; congr 1
        exact hr (sig ^ (3 ^ (r + s))) (congr_arg Multiplicative.ofAdd (by
          rw [mz3_nat_pow, pow_add]; change (((3 ^ r * 3 ^ s : ℕ) : ZMod (3 ^ r))) = 0; simp))
    rw [hper', geomSum_add]
    change x 0 • geomSum J d + -(geomSum I d + (sig ^ I) • geomSum J d) + geomSum I d = 0
    rw [hact]; abel
  · dsimp [f]
    have h1 : ((show Z3 from sig).1 (r + s)).val = 1 % 3 ^ (r + s) := by
      rcases Nat.eq_zero_or_pos (r + s) with h0 | hpos
      · have hlt : ((show Z3 from sig).1 (r + s)).val < 3 ^ (r + s) := by
          haveI : NeZero (3 ^ (r + s)) := ⟨by positivity⟩; exact ZMod.val_lt _
        rw [h0] at hlt ⊢; omega
      · haveI : Fact (1 < 3 ^ (r + s)) := ⟨one_lt_pow₀ (by decide) hpos.ne'⟩
        change (1 : ZMod (3 ^ (r + s))).val = _; rw [ZMod.val_one, Nat.mod_eq_of_lt Fact.out]
    rw [h1]
    by_cases hrs : r + s = 0
    · simp only [hrs, pow_zero, Nat.mod_one, geomSum_zero]
      have hs0 : s = 0 := by omega
      symm; simpa [hs0] using hs
    · have : 1 < 3 ^ (r + s) := one_lt_pow₀ (by decide) hrs
      rw [Nat.mod_eq_of_lt this]; simp [geomSum]

lemma mz3_cocycle_eq_geomSum {D : Type} [AddCommGroup D] [DistribMulAction MZ3 D]
    {f : (Fin 1 → MZ3) → D} (hf : IsContCocycle MZ3 D 1 f) (k : ℕ) :
    f ![sig ^ k] = geomSum k (f ![sig]) := by
  have h1 : ∀ a b : MZ3, f ![a * b] = f ![a] + a • f ![b] := fun a b => by
    have := congr_fun hf.2 ![a, b]; dsimp [cochainDiff] at this; rw [Fin.sum_univ_one] at this
    have hft : faceTuple (0 : Fin 1) ![a, b] = ![a * b] := by funext i; fin_cases i; simp [faceTuple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
      neg_smul, one_smul, hft, show (fun j : Fin 1 => (![a, b] : Fin 2 → MZ3) j.succ) = ![b] from
        funext fun i => by fin_cases i; rfl,
      show (fun j : Fin 1 => (![a, b] : Fin 2 → MZ3) j.castSucc) = ![a] from
        funext fun i => by fin_cases i; rfl] at this
    exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 this using 1; abel)
  induction k with
  | zero =>
    have := h1 1 1; simp only [mul_one, one_smul] at this
    rw [geomSum_zero, pow_zero]; exact add_eq_left.1 this.symm
  | succ k ih => rw [pow_succ, h1, ih, geomSum_add]; simp [geomSum]

lemma mz3_h1_coboundary_iff {D : Type} [AddCommGroup D] [DistribMulAction MZ3 D]
    (hD : IsDiscreteGModule MZ3 D) {f : (Fin 1 → MZ3) → D} (hf : IsContCocycle MZ3 D 1 f) :
    IsContCoboundary MZ3 D 1 f ↔ ∃ a : D, sig • a - a = f ![sig] := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, _, hdh⟩
    refine ⟨h Fin.elim0, ?_⟩
    have := congr_fun hdh ![sig]
    dsimp [cochainDiff] at this
    have he0 : (fun j : Fin 0 => (![sig] : Fin 1 → MZ3) j.succ) = Fin.elim0 := Subsingleton.elim _ _
    have he1 : (fun j : Fin 0 => (![sig] : Fin 1 → MZ3) j.castSucc) = Fin.elim0 := Subsingleton.elim _ _
    rw [he0, he1] at this
    simpa [sub_eq_add_neg] using this
  · rintro ⟨a, ha⟩
    refine ⟨fun _ => a, isContCochain_const 0 a, funext fun x => ?_⟩
    dsimp [cochainDiff]; rw [Fin.sum_univ_zero, add_zero, neg_smul, one_smul, ← sub_eq_add_neg]
    obtain ⟨r1, hfac⟩ := pro3_factor_cochain mz3Sys hf.1
    obtain ⟨r2, hr2⟩ := mz3Sys.basis (hD a) 1 (one_smul MZ3 a)
    let r := max r1 r2
    let I := ((x 0).1 r).val
    have hfx : f x = f ![sig ^ I] := hfac _ _ fun i => by
      fin_cases i; refine congr_arg Multiplicative.ofAdd ?_
      have hle : r1 ≤ r := le_max_left _ _
      show (show Z3 from x 0).1 r1 = (show Z3 from sig ^ I).1 r1
      rw [← z3_compat_le (show Z3 from x 0) hle, ← z3_compat_le (show Z3 from sig ^ I) hle, mz3_nat_pow]
      change ZMod.castHom _ _ ((x 0).1 r) = ZMod.castHom _ _ (I : ZMod (3 ^ r))
      rw [ZMod.natCast_zmod_val]
    have hax : x 0 • a = (sig ^ I) • a := by
      have hk := hr2 ((sig ^ I)⁻¹ * x 0) (congr_arg Multiplicative.ofAdd (by
        have hle : r2 ≤ r := le_max_right _ _
        rw [← z3_compat_le ((sig ^ I)⁻¹ * x 0) hle]
        change ZMod.castHom _ _ (-((sig ^ I : MZ3).1 r) + (x 0).1 r) = 0
        rw [mz3_nat_pow]; change ZMod.castHom _ _ (-((I : ZMod (3 ^ r))) + (x 0).1 r) = 0
        rw [ZMod.natCast_zmod_val, neg_add_cancel, map_zero]))
      change ((sig ^ I)⁻¹ * x 0) • a = a at hk
      rwa [mul_smul, inv_smul_eq_iff] at hk
    rw [hfx, mz3_cocycle_eq_geomSum hf, ← ha, geomSum_sub_one, hax]

/-! ## Section 5: `cd_3(Q₃) ≠ 0` and `scd_3(Q₃) ≤ 2` -/

lemma cd3_Q3_ne_zero : cohomologicalDim 3 Q3 ≠ 0 := by
  intro h0
  have hle : cohomologicalDim 3 Q3 ≤ 0 := le_of_eq h0
  -- Since `ℕ∞` is well-ordered, `0` lies in the defining set of `cohomologicalDim 3 Q3`.
  have hmem : ∀ (A : Type) [AddCommGroup A] [DistribMulAction Q3 A],
      IsDiscreteGModule Q3 A → IsTorsionGroup A → HasTrivialPPrimaryCohomology 3 Q3 A 1 := by
    have hs := csInf_mem (s := {n : ℕ∞ | ∀ q : ℕ, n < (q : ℕ∞) →
      ∀ (A : Type) [AddCommGroup A] [DistribMulAction Q3 A],
        IsDiscreteGModule Q3 A → IsTorsionGroup A → HasTrivialPPrimaryCohomology 3 Q3 A q})
      ⟨⊤, fun q hq => absurd hq (not_lt_of_ge le_top)⟩
    change cohomologicalDim 3 Q3 ∈ _ at hs; rw [h0] at hs
    exact hs 1 (by decide)
  letI : DistribMulAction Q3 (ZMod 3) :=
    { smul := fun _ a => a
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  have hd : IsDiscreteGModule Q3 (ZMod 3) := fun _ => isOpen_iff_mem_nhds.2 fun _ _ => mem_of_superset univ_mem fun _ _ => rfl
  have ht : IsTorsionGroup (ZMod 3) := fun a => ⟨3, by decide, by rw [nsmul_eq_mul]; change (0 : ZMod 3) * a = 0; simp⟩
  let f : (Fin 1 → Q3) → ZMod 3 := fun x => (x 0).2.1 1
  have hfc : IsContCocycle Q3 (ZMod 3) 1 f :=
    ⟨fun x => (isOpen_discrete ({(x 0).2.1 1} : Set _)).preimage
        ((z3_proj_cont 1).comp (continuous_snd.comp (continuous_apply (0 : Fin 1)))),
      funext fun x => by
        dsimp [cochainDiff, f]; rw [Fin.sum_univ_one]
        have : faceTuple (0 : Fin 1) x 0 = x 0 * x 1 := by simp [faceTuple]
        simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, this]
        show (x 1).2.1 1 + -((x 0).2.1 1 + (x 1).2.1 1) + (x 0).2.1 1 = 0; ring⟩
  have h3f : IsContCoboundary Q3 (ZMod 3) 1 ((3 ^ 1) • f) :=
    ⟨0, isContCochain_zero 0, by rw [cochainDiff_zero]; funext x; simp only [pow_one, Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul]; change 0 = (0 : ZMod 3) * f x; simp⟩
  obtain ⟨h, _, hdh⟩ := hmem (ZMod 3) hd ht f hfc ⟨1, h3f⟩
  have := congr_fun hdh ![(0, 1)]
  dsimp [cochainDiff, f] at this
  have h01 : (0 : ZMod 3) = 1 := by
    have he1 : (fun j : Fin 0 => (![(0, 1)] : Fin 1 → Q3) j.succ) = Fin.elim0 := Subsingleton.elim _ _
    have he2 : (fun j : Fin 0 => (![(0, 1)] : Fin 1 → Q3) j.castSucc) = Fin.elim0 := Subsingleton.elim _ _
    rw [he1, he2, Fin.sum_univ_zero, add_zero, neg_smul, one_smul] at this
    exact (add_neg_cancel (h Fin.elim0)).symm.trans this
  exact zero_ne_one h01

/-- Restriction of a discrete `Q3`-module to `N3 = {(y, 0)} ≅ MZ3` and `B3 = {(0, z)} ≅ MZ3`. -/
def n3In : MZ3 →* Q3 where
  toFun y := (show Z3 from y, 0)
  map_one' := Prod.ext rfl rfl
  map_mul' a b := Prod.ext
    (by show (show Z3 from a) + (show Z3 from b) = (show Z3 from a) + exp4 0 * (show Z3 from b)
        rw [exp4_zero, one_mul])
    (add_zero 0).symm

def b3In : MZ3 →* Q3 where
  toFun z := (0, z)
  map_one' := rfl
  map_mul' a b := Prod.ext (by show (0 : Z3) = (0 : Z3) + exp4 a * 0; ring) rfl

lemma n3In_cont : Continuous n3In :=
  Continuous.prodMk (continuous_id : Continuous fun x : Z3 => x) continuous_const
lemma b3In_cont : Continuous b3In :=
  Continuous.prodMk continuous_const (continuous_id : Continuous fun x : Z3 => x)

/-- Fixed submodule `M^{N3}` of a discrete `Q3`-module `M`, with induced `MZ3` (`B3`) action. -/
def N3Fix (M : Type) [AddCommGroup M] [DistribMulAction Q3 M] : Type :=
  {a : M // ∀ y : MZ3, n3In y • a = a}

instance (M : Type) [AddCommGroup M] [DistribMulAction Q3 M] : AddCommGroup (N3Fix M) where
  zero := ⟨0, fun _ => smul_zero _⟩
  add a b := ⟨a.1 + b.1, fun y => by rw [smul_add, a.2 y, b.2 y]⟩
  neg a := ⟨-a.1, fun y => by rw [smul_neg, a.2 y]⟩
  sub a b := ⟨a.1 - b.1, fun y => by rw [smul_sub, a.2 y, b.2 y]⟩
  nsmul n a := ⟨n • a.1, fun y => by rw [smul_comm, a.2 y]⟩
  zsmul n a := ⟨n • a.1, fun y => by rw [smul_comm, a.2 y]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

lemma q3_conj_n3 (z y : Z3) : b3In z⁻¹ * n3In y * b3In z = n3In (exp4 (-z) * y) := by
  apply Prod.ext <;> dsimp [b3In, n3In]
  · change 0 + exp4 (-z) * y + exp4 (-z + 0) * 0 = exp4 (-z) * y; ring
  · change -z + 0 + z = 0; ring

instance (M : Type) [AddCommGroup M] [DistribMulAction Q3 M] : DistribMulAction MZ3 (N3Fix M) where
  smul z a := ⟨b3In z • a.1, fun y => by
    let y' : MZ3 := show Z3 from exp4 (-(show Z3 from z)) * (show Z3 from y)
    have hcomm : n3In y * b3In z = b3In z * n3In y' := by
      have h1 : b3In z⁻¹ * n3In y * b3In z = n3In y' := q3_conj_n3 z y
      calc n3In y * b3In z = b3In z * (b3In z⁻¹ * n3In y * b3In z) := by
            simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
        _ = b3In z * n3In y' := by rw [h1]
    rw [← mul_smul, hcomm, mul_smul, a.2]⟩
  one_smul a := Subtype.ext (by change b3In 1 • a.1 = a.1; rw [map_one, one_smul])
  mul_smul z1 z2 a := Subtype.ext (by change b3In (z1 * z2) • a.1 = b3In z1 • b3In z2 • a.1; rw [map_mul, mul_smul])
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)

/-- Pullback of a `Q3`-module along `n3In : MZ3 →* Q3`. -/
def AsN3 (M : Type) := M

instance (M : Type) [AddCommGroup M] : AddCommGroup (AsN3 M) :=
  inferInstanceAs (AddCommGroup M)

instance (M : Type) [AddCommGroup M] [DistribMulAction Q3 M] : DistribMulAction MZ3 (AsN3 M) where
  smul y a := show M from (n3In y) • (show M from a)
  one_smul a := show n3In 1 • (show M from a) = (show M from a) by rw [map_one, one_smul]
  mul_smul y1 y2 a := show n3In (y1 * y2) • (show M from a) =
      n3In y1 • (n3In y2 • (show M from a)) by rw [map_mul, mul_smul]
  smul_zero y := show n3In y • (0 : M) = (0 : M) from smul_zero (n3In y)
  smul_add y a b := show n3In y • ((show M from a) + (show M from b)) =
      n3In y • (show M from a) + n3In y • (show M from b) from
        smul_add (n3In y) (show M from a) (show M from b)

lemma asN3_discrete {M : Type} [AddCommGroup M] [DistribMulAction Q3 M]
    (hM : IsDiscreteGModule Q3 M) : IsDiscreteGModule MZ3 (AsN3 M) :=
  fun a => n3In_cont.isOpen_preimage {g : Q3 | g • (show M from a) = (show M from a)} (hM a)

/-- Continuous `1`-cohomology `H¹(N3, E)` as a discrete `MZ3` (`B3`) module. -/
def Z1N3 (E : Type) [AddCommGroup E] [DistribMulAction Q3 E] : AddSubgroup ((Fin 1 → MZ3) → AsN3 E) where
  carrier := {f | IsContCocycle MZ3 (AsN3 E) 1 f}
  zero_mem' := ⟨isContCochain_zero 1, cochainDiff_zero 1⟩
  add_mem' ha hb := ⟨isContCochain_add ha.1 hb.1, by rw [cochainDiff_add, ha.2, hb.2, add_zero]⟩
  neg_mem' ha := ⟨isContCochain_neg ha.1, by rw [cochainDiff_neg, ha.2, neg_zero]⟩

def B1N3 (E : Type) [AddCommGroup E] [DistribMulAction Q3 E]
    (hE : IsDiscreteGModule Q3 E) : AddSubgroup (Z1N3 E) where
  carrier := {f | IsContCoboundary MZ3 (AsN3 E) 1 f.1}
  zero_mem' := ⟨0, isContCochain_zero 0, cochainDiff_zero 0⟩
  add_mem' := fun {f1 f2} ⟨h1, hc1, hd1⟩ ⟨h2, hc2, hd2⟩ =>
    ⟨h1 + h2, isContCochain_add hc1 hc2, by rw [cochainDiff_add, hd1, hd2]; rfl⟩
  neg_mem' := fun {f1} ⟨h1, hc1, hd1⟩ =>
    ⟨-h1, isContCochain_neg hc1, by rw [cochainDiff_neg, hd1]; rfl⟩

def z1ConjAct {E : Type} [AddCommGroup E] [DistribMulAction Q3 E]
    (z : MZ3) (f : Z1N3 E) : Z1N3 E :=
  let mulz : MZ3 → MZ3 := fun w => show Z3 from exp4 (-(show Z3 from z)) * (show Z3 from w)
  ⟨fun x => show AsN3 E from (b3In z) • (show E from f.1 ![mulz (x 0)]), by
    have hmulc : Continuous (fun x : Fin 1 → MZ3 => (![mulz (x 0)] : Fin 1 → MZ3)) :=
      continuous_pi fun i => by
        fin_cases i
        let cz : Z3 := exp4 (-(show Z3 from z))
        exact (continuous_const.mul (continuous_id : Continuous fun w : Z3 => w) : Continuous fun w : Z3 => cz * w).comp
          (continuous_apply (0 : Fin 1))
    refine ⟨isContCochain_post (isContCochain_comp f.2.1 hmulc) (fun e : E => b3In z • e),
      funext fun x => ?_⟩
    have hf0 := congr_fun f.2.2 ![mulz (x 0), mulz (x 1)]
    have hsm : b3In z • (show E from cochainDiff (G := MZ3) (A := AsN3 E) 1 f.1 ![mulz (x 0), mulz (x 1)]) = 0 := by
      rw [show (show E from cochainDiff (G := MZ3) (A := AsN3 E) 1 f.1 ![mulz (x 0), mulz (x 1)]) = 0 from hf0, smul_zero]
    dsimp [cochainDiff] at hsm ⊢
    rw [Fin.sum_univ_one] at hsm ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
      neg_smul, one_smul] at hsm ⊢
    have hft2 : faceTuple (0 : Fin 1) ![mulz (x 0), mulz (x 1)] = ![mulz (x 0 * x 1)] := by
      funext i; fin_cases i
      simp only [faceTuple, Fin.val_zero, lt_irrefl, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      show (show Z3 from exp4 (-(show Z3 from z)) * (show Z3 from x 0) +
        exp4 (-(show Z3 from z)) * (show Z3 from x 1)) =
        exp4 (-(show Z3 from z)) * ((show Z3 from x 0) + (show Z3 from x 1))
      ring
    have hft1 : faceTuple (0 : Fin 1) x = ![x 0 * x 1] := by
      funext i; fin_cases i; simp [faceTuple]
    have hconj : b3In z * n3In (mulz (x 0)) = n3In (x 0) * b3In z := by
      rw [← q3_conj_n3]; simp [← mul_assoc, ← map_mul,
        show z * z⁻¹ = 1 from mul_inv_cancel z]
    have hs1 : (fun j : Fin 1 => (![mulz (x 0), mulz (x 1)] : Fin 2 → MZ3) j.succ) =
        ![mulz (x 1)] := funext fun j => by fin_cases j; rfl
    have hc1 : (fun j : Fin 1 => (![mulz (x 0), mulz (x 1)] : Fin 2 → MZ3) j.castSucc) =
        ![mulz (x 0)] := funext fun j => by fin_cases j; rfl
    have hs2 : (fun j : Fin 1 => x j.succ) = ![x 1] := funext fun j => by fin_cases j; rfl
    have hc2 : (fun j : Fin 1 => x j.castSucc) = ![x 0] := funext fun j => by fin_cases j; rfl
    rw [hs1, hc1, hft2] at hsm
    change b3In z • (n3In (mulz (x 0)) • (show E from f.1 ![mulz (x 1)]) +
      -(show E from f.1 ![mulz (x 0 * x 1)]) + (show E from f.1 ![mulz (x 0)])) = 0 at hsm
    rw [smul_add, smul_add, smul_neg, ← mul_smul, hconj, mul_smul] at hsm
    have hfx : faceTuple (0 : Fin 1) x 0 = x 0 * x 1 := by simp [faceTuple]
    change n3In (x 0) • (b3In z • (show E from f.1 ![mulz (x 1)])) +
      (-1 : ℤ) • (b3In z • (show E from f.1 ![mulz (faceTuple (0 : Fin 1) x 0)])) +
      (1 : ℤ) • (b3In z • (show E from f.1 ![mulz (x 0)])) = 0
    rw [hfx, neg_one_zsmul, one_zsmul]; exact hsm⟩

/-- Hochschild-Serre `H^2` vanishing on `Q3 = N3 ⋊ B3` for any discrete torsion `Q3`-module `E`:
if every continuous `1`-cocycle `f` of `N3` in `E` admits a continuous `1`-cocycle `g` with
`z1ConjAct sig g - g` cohomologous to `f` modulo `B¹(N3, E)`, then `H^2(Q3, E) = 0`. -/
lemma q3_h2_vanish_of_coinv (E : Type) [AddCommGroup E] [DistribMulAction Q3 E]
    (hE : IsDiscreteGModule Q3 E) (hEt : IsTorsionGroup E)
    (hsurj : ∀ f : Z1N3 E, ∃ g : Z1N3 E, z1ConjAct sig g - g - f ∈ B1N3 E hE) :
    HasTrivialPPrimaryCohomology 3 Q3 E 2 := by
  intro φ hφ _
  -- Step 1: Embed `E` into `I = Coind Q3 E` with quotient `C = Coker hE`.
  let I := Coind Q3 E
  let C := Coker hE
  let ι : E →+ I := coindIn hE
  let π : I →+ C := QuotientAddGroup.mk' _
  have hex : ∀ u : I, π u = 0 ↔ ∃ e, ι e = u := QuotientAddGroup.eq_zero_iff
  -- Since `H^2(Q3, I) = 0`, write `ι ∘ φ = d¹ u` with `c = π ∘ u ∈ Z¹(Q3, C)`.
  obtain ⟨u, hu, hdu⟩ := coind_acyclic (f := ι ∘ φ)
    ⟨isContCochain_post hφ.1 ι, by rw [cochainDiff_map ι (coindIn_smul hE), hφ.2]; funext _; exact map_zero _⟩
  let c : (Fin 1 → Q3) → C := π ∘ u
  have hcc : IsContCocycle Q3 C 1 c :=
    ⟨isContCochain_post hu π, by
      rw [cochainDiff_map π (fun _ _ => rfl), hdu]; funext x; exact (hex _).2 ⟨φ x, rfl⟩⟩
  -- Step 2: Restrict `c` to `N3`: since `H^2(N3, E) = 0`, `c|_{N3}` is a `1`-coboundary of `C`.
  have hcN : IsContCoboundary MZ3 (AsN3 C) 1 (fun x => c ![n3In (x 0)]) := by
    have hφN : IsContCoboundary MZ3 (AsN3 E) 2 (fun x => φ fun i => n3In (x i)) := by
      have hφNc : IsContCocycle MZ3 (AsN3 E) 2 (fun x => φ fun i => n3In (x i)) :=
        ⟨isContCochain_comp hφ.1 (continuous_pi fun i => n3In_cont.comp (continuous_apply i)),
          funext fun x => by
            have := congr_fun hφ.2 (fun i => n3In (x i))
            change cochainDiff 2 φ (fun i => n3In (x i)) = 0 at this
            show (show E from cochainDiff (G := MZ3) (A := AsN3 E) 2 (fun y => φ fun i => n3In (y i)) x) = (0 : E)
            rw [← this]
            dsimp [cochainDiff]; congr 1; congr 1
            refine sum_congr rfl fun i _ => ?_
            congr 2; funext j; simp only [faceTuple]; split_ifs <;> simp [map_mul]⟩
      exact mz3_h2_torsion_trivial (AsN3 E) (asN3_discrete hE) hEt _ hφNc
        (pro3_coboundary_pow3 mz3Sys (asN3_discrete hE) hφNc)
    obtain ⟨e1, he1, hde1⟩ := hφN
    let v : (Fin 1 → MZ3) → AsN3 I := fun x => u ![n3In (x 0)] - ι (e1 x)
    have hvc : IsContCocycle MZ3 (AsN3 I) 1 v :=
      ⟨isContCochain_sub
          (fun x => isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
            (((hu ![n3In (y 0)]).preimage (continuous_pi fun i : Fin 1 => by
              fin_cases i; exact n3In_cont.comp (continuous_apply (0 : Fin 1)))).mem_nhds
              (by change u (fun i => n3In (y 0)) = u ![n3In (y 0)]
                  congr 1; funext i; fin_cases i; rfl))
            fun z (hz : u (fun _ => n3In (z 0)) = u ![n3In (y 0)]) => by
              have hz' : u ![n3In (z 0)] = u (fun _ => n3In (z 0)) := by
                congr 1; funext i; fin_cases i; rfl
              exact (hz'.trans hz).trans hy)
          (isContCochain_post he1 ι),
        funext fun x => by
          have h1 := congr_fun hdu (fun i => n3In (x i))
          have h2 := congr_fun hde1 x
          dsimp [cochainDiff, v] at h1 h2 ⊢
          rw [Fin.sum_univ_one] at h1 h2 ⊢
          have hft : n3In (faceTuple (0 : Fin 1) x 0) =
              faceTuple (0 : Fin 1) (fun i => n3In (x i)) 0 := by simp [faceTuple, map_mul]
          simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, hft] at h1 h2 ⊢
          have hx1s : (fun j : Fin 1 => x j.succ) = ![x 1] := by funext j; fin_cases j; rfl
          have hx0c : (fun j : Fin 1 => x j.castSucc) = ![x 0] := by funext j; fin_cases j; rfl
          have hftx : faceTuple (0 : Fin 1) x = ![faceTuple (0 : Fin 1) x 0] := by funext j; fin_cases j; rfl
          rw [hx1s, hx0c, hftx]
          change (n3In (x 0)) • (u ![n3In (x 1)] - ι (show E from e1 ![x 1])) +
            (-1 : ℤ) • (u ![faceTuple (0 : Fin 1) (fun i => n3In (x i)) 0] -
              ι (show E from e1 ![faceTuple (0 : Fin 1) x 0])) +
            (1 : ℤ) • (u ![n3In (x 0)] - ι (show E from e1 ![x 0])) = 0
          rw [neg_one_zsmul, one_zsmul]
          rw [← sub_eq_add_neg]
          rw [sub_eq_add_neg]
          simp only [smul_sub, ← coindIn_smul hE]
          have h1s : (fun j : Fin 1 => n3In (x j.succ)) = ![n3In (x 1)] :=
            funext fun j => by fin_cases j; rfl
          have h1c : (fun j : Fin 1 => n3In (x j.castSucc)) = ![n3In (x 0)] :=
            funext fun j => by fin_cases j; rfl
          have h1f : faceTuple (0 : Fin 1) (fun i => n3In (x i)) =
              ![faceTuple (0 : Fin 1) (fun i => n3In (x i)) 0] :=
            funext fun j => by fin_cases j; rfl
          change n3In (x 0) • u (fun j => n3In (x j.succ)) +
            -u (faceTuple (0 : Fin 1) (fun i => n3In (x i))) +
            u (fun j => n3In (x j.castSucc)) = ι (φ (fun i => n3In (x i))) at h1
          rw [h1s, h1c, h1f] at h1
          rw [hx1s, hx0c, hftx] at h2
          have h2e : n3In (x 0) • (show E from e1 ![x 1]) +
              -(show E from e1 ![faceTuple (0 : Fin 1) x 0]) +
              (show E from e1 ![x 0]) = φ (fun i => n3In (x i)) := h2
          have h2' := congr_arg ι h2e
          rw [map_add, map_add, map_neg,
            show ι (n3In (x 0) • (show E from e1 ![x 1])) =
              n3In (x 0) • ι (show E from e1 ![x 1]) from coindIn_smul hE _ _] at h2'
          have hdiff := sub_eq_zero.2 (h1.trans h2'.symm)
          let A1 : I := n3In (x 0) • u ![n3In (x 1)]
          let A2 : I := u ![faceTuple (0 : Fin 1) (fun i => n3In (x i)) 0]
          let A3 : I := u ![n3In (x 0)]
          let B1 : I := n3In (x 0) • ι (show E from e1 ![x 1])
          let B2 : I := ι (show E from e1 ![faceTuple (0 : Fin 1) x 0])
          let B3 : I := ι (show E from e1 ![x 0])
          have hd' : (A1 + -A2 + A3) - (B1 + -B2 + B3) = 0 := hdiff
          change (A1 - B1) + -(A2 - B2) + (A3 - B3) = 0
          rw [← hd']; abel⟩
    -- `I = Coind Q3 E` is `N3`-acyclic via `(w0).1 (y, z) := (v ![y']).1 (0, z)`.
    let w0 : AsN3 I := ⟨fun q => (v ![exp4 (-q.2) * q.1]).1 (0, q.2), fun q => by
      refine isOpen_iff_mem_nhds.2 fun q' hq' => ?_
      let ymap : Q3 → (Fin 1 → MZ3) := fun p => fun _ => show MZ3 from exp4 (-p.2) * p.1
      have hymap : Continuous ymap := continuous_pi fun _ =>
        ((exp4_cont.comp continuous_snd.neg).mul continuous_fst :
          Continuous fun p : Q3 => (show MZ3 from exp4 (-p.2) * p.1))
      have hyeq : ∀ p : Q3, (![show MZ3 from exp4 (-p.2) * p.1] : Fin 1 → MZ3) = ymap p :=
        fun p => funext fun i => by fin_cases i; rfl
      let y' : Fin 1 → MZ3 := ![show MZ3 from exp4 (-q'.2) * q'.1]
      have h1 : IsOpen {p : Q3 | v ![show MZ3 from exp4 (-p.2) * p.1] = v y'} := by
        have : {p : Q3 | v ![show MZ3 from exp4 (-p.2) * p.1] = v y'} =
            ymap ⁻¹' {y | v y = v y'} := by ext p; simp [hyeq]
        rw [this]; exact hymap.isOpen_preimage _ (hvc.1 y')
      have h2 : IsOpen {p : Q3 | (v y').1 (0, p.2) = (v y').1 (0, q'.2)} :=
        (Continuous.prodMk continuous_const continuous_snd).isOpen_preimage _ ((v y').2 (0, q'.2))
      exact mem_of_superset ((h1.inter h2).mem_nhds ⟨rfl, rfl⟩) fun p ⟨hp1, hp2⟩ => by
        dsimp at hp1 hp2 hq' ⊢; rw [hp1, hp2, hq']⟩
    have hdv : ∀ y : MZ3, n3In y • (show I from w0) - (show I from w0) = (show I from v ![y]) :=
      fun y => Subtype.ext (funext fun q : Q3 => by
      let y0 : MZ3 := show MZ3 from (show Z3 from exp4 (-q.2) * q.1)
      have hq : q = (show Q3 from (0, q.2)) * n3In y0 := Prod.ext (by
        change q.1 = 0 + exp4 q.2 * (exp4 (-q.2) * q.1)
        have := exp4_mul_neg q.2; linear_combination -q.1 * this + q.1) (add_zero q.2).symm
      have hmul : q * n3In y = (show Q3 from (0, q.2)) * n3In (y0 * y) := by
        conv_lhs => rw [hq]
        rw [mul_assoc, ← map_mul]
      have hcoc := congr_arg (fun t : I => t.1 (0, q.2)) (congr_fun hvc.2 ![y0, y])
      dsimp [cochainDiff] at hcoc; rw [Fin.sum_univ_one] at hcoc
      have hft : faceTuple (0 : Fin 1) ![y0, y] = ![y0 * y] := by funext i; fin_cases i; simp [faceTuple]
      have hs0 : (fun j : Fin 1 => (![y0, y] : Fin 2 → MZ3) j.succ) = ![y] := funext fun j => by fin_cases j; rfl
      have hc0 : (fun j : Fin 1 => (![y0, y] : Fin 2 → MZ3) j.castSucc) = ![y0] := funext fun j => by fin_cases j; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
        neg_smul, one_smul, hft, hs0, hc0] at hcoc
      change (show I from v ![y]).1 ((show Q3 from (0, q.2)) * n3In y0) +
        -(show I from v ![y0 * y]).1 (0, q.2) +
        (show I from v ![y0]).1 (0, q.2) = 0 at hcoc
      rw [← sub_eq_add_neg, ← hq] at hcoc
      change (show I from v ![show MZ3 from (show Z3 from exp4 (-(q * n3In y).2) * (q * n3In y).1)]).1
        (0, (q * n3In y).2) - (show I from v ![y0]).1 (0, q.2) = (show I from v ![y]).1 q
      have h2eq : (q * n3In y).2 = q.2 := add_zero q.2
      have h1eq : exp4 (-q.2) * (q * n3In y).1 = y0 * y := by
        show exp4 (-q.2) * (q.1 + exp4 q.2 * (show Z3 from y)) = exp4 (-q.2) * q.1 + (show Z3 from y)
        rw [mul_add, ← mul_assoc, mul_comm (exp4 (-q.2)) (exp4 q.2), exp4_mul_neg, one_mul]
      rw [h2eq, h1eq]
      exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hcoc using 1; abel))
    refine ⟨fun _ => (show AsN3 C from π (show I from w0)), isContCochain_const 0 _, funext fun x => ?_⟩
    dsimp [cochainDiff]; rw [Fin.sum_univ_zero, add_zero,
      @neg_one_zsmul (AsN3 C) _ (show AsN3 C from π (show I from w0))]
    change π (n3In (x 0) • (show I from w0)) + -π (show I from w0) = π (u ![n3In (x 0)])
    rw [← map_neg, ← map_add]
    rw [← sub_eq_add_neg]
    rw [hdv]; dsimp [v]; rw [map_sub, (hex _).2 ⟨show E from e1 ![x 0], rfl⟩, sub_zero]
  -- Subtract `d⁰ c0` from `c` so that `c'` vanishes on `N3`, hence factors through `B3` in `C^{N3}`.
  obtain ⟨c0f, _, hdc0⟩ := hcN
  let c0 : C := c0f Fin.elim0
  obtain ⟨u0, hu0c⟩ := QuotientAddGroup.mk'_surjective _ c0
  let u' : (Fin 1 → Q3) → I := u - cochainDiff 0 (fun _ => u0)
  have hu'c : IsContCochain Q3 I 1 u' :=
    isContCochain_sub hu (isContCochain_cochainDiff coind_discrete (isContCochain_const 0 u0))
  have hdu' : cochainDiff 1 u' = ι ∘ φ := by
    rw [cochainDiff_sub, hdu, cochainDiff_comp_zero, sub_zero]
  let c' : (Fin 1 → Q3) → C := π ∘ u'
  have hc'c : IsContCocycle Q3 C 1 c' :=
    ⟨isContCochain_post hu'c π, by
      rw [cochainDiff_map π (fun _ _ => rfl), hdu']; funext x; exact (hex _).2 ⟨φ x, rfl⟩⟩
  have hc'1 : ∀ g1 g2 : Q3, c' ![g1 * g2] = c' ![g1] + g1 • c' ![g2] := fun g1 g2 => by
    have := congr_fun hc'c.2 ![g1, g2]; dsimp [cochainDiff] at this; rw [Fin.sum_univ_one] at this
    have hft : faceTuple (0 : Fin 1) ![g1, g2] = ![g1 * g2] := by funext i; fin_cases i; simp [faceTuple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
      neg_smul, one_smul, hft] at this
    have hs : (fun j : Fin 1 => (![g1, g2] : Fin 2 → Q3) j.succ) = ![g2] := by funext j; fin_cases j; rfl
    have hc : (fun j : Fin 1 => (![g1, g2] : Fin 2 → Q3) j.castSucc) = ![g1] := by funext j; fin_cases j; rfl
    rw [hs, hc] at this
    exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 this using 1; abel)
  have hc'N : ∀ y : MZ3, c' ![n3In y] = 0 := fun y => by
    have := congr_fun hdc0 ![y]
    dsimp [cochainDiff, c', u', c] at this ⊢
    rw [Fin.sum_univ_zero, add_zero] at this ⊢
    have hs : (fun j : Fin 0 => (![y] : Fin 1 → MZ3) j.succ) = Fin.elim0 := Subsingleton.elim _ _
    have hc : (fun j : Fin 0 => (![y] : Fin 1 → MZ3) j.castSucc) = Fin.elim0 := Subsingleton.elim _ _
    rw [hs, hc] at this
    rw [neg_one_zsmul, map_sub]
    rw [neg_one_zsmul] at this
    have hthis : n3In y • c0 + -c0 = π (u ![n3In y]) := this
    change π (u ![n3In y]) - (n3In y • π u0 + -π u0) = 0
    rw [show π u0 = c0 from hu0c, hthis, sub_self]
  have hc'fix : ∀ z : MZ3, ∀ y : MZ3, n3In y • c' ![b3In z] = c' ![b3In z] := fun z y => by
    have h1 := hc'1 (n3In y) (b3In z)
    have hcomm : n3In y * b3In z = b3In z *
        n3In (show MZ3 from (show Z3 from exp4 (-(show Z3 from z)) * (show Z3 from y))) := by
      rw [← q3_conj_n3]; simp [← mul_assoc, ← map_mul,
        show z * z⁻¹ = 1 from mul_inv_cancel z]
    rw [hcomm, hc'1, hc'N, hc'N, zero_add, smul_zero, add_zero] at h1
    exact h1.symm
  -- Step 3: Take `c' ![b3In sig] ∈ C^{N3}` lifted to `w1 := u' ![b3In sig] ∈ I`; its `N3`-coboundary
  -- `f1(y) := n3In y • w1 - w1` lies in `ι(E)`, giving `f ∈ Z¹(N3, E)`.
  let w1 : I := u' ![b3In sig]
  have hf1_mem : ∀ y : MZ3, ∃ e : E, ι e = n3In y • w1 - w1 := fun y =>
    (hex _).1 (by simp [map_sub]; exact sub_eq_zero.2 (hc'fix sig y))
  choose f1 hf1 using hf1_mem
  have hf1_coc : IsContCocycle MZ3 (AsN3 E) 1 (fun x => f1 (x 0)) := by
    refine ⟨fun x => ?_, funext fun x => coindIn_injective hE ?_⟩
    · have hmap : IsContCochain MZ3 (AsN3 I) 1 (fun x => n3In (x 0) • w1 - w1) := by
        have hcd := isContCochain_cochainDiff (G := MZ3) (A := AsN3 I) (asN3_discrete coind_discrete)
          (isContCochain_const (G := MZ3) (A := AsN3 I) 0 (show AsN3 I from w1))
        have heq : cochainDiff (G := MZ3) (A := AsN3 I) 0 (fun _ => (show AsN3 I from w1)) =
            (fun x : Fin 1 → MZ3 => (show AsN3 I from n3In (x 0) • w1 - w1)) := by
          funext z; dsimp [cochainDiff]; rw [Fin.sum_univ_zero, add_zero,
            @neg_one_zsmul (AsN3 I) _ (show AsN3 I from w1)]
          exact (sub_eq_add_neg _ _).symm
        rwa [heq] at hcd
      convert hmap x using 1
      ext x'; exact ⟨fun (h : f1 (x' 0) = f1 (x 0)) => by show n3In (x' 0) • w1 - w1 = n3In (x 0) • w1 - w1; rw [← hf1, ← hf1, h],
        fun (h : n3In (x' 0) • w1 - w1 = n3In (x 0) • w1 - w1) => coindIn_injective hE (by dsimp; rw [hf1, hf1, h])⟩
    · change coindIn hE _ = coindIn hE 0; rw [map_zero]
      have h1 : ∀ y, ι (f1 y) = n3In y • w1 - w1 := hf1
      dsimp [cochainDiff]; rw [Fin.sum_univ_one]
      have hftx : faceTuple (0 : Fin 1) x 0 = x 0 * x 1 := by simp [faceTuple]
      simp only [Fin.val_zero, zero_add, pow_one, hftx]
      change ι (n3In (x 0) • f1 (x 1) + (-1 : ℤ) • f1 (x 0 * x 1) + (1 : ℤ) • f1 (x 0)) = 0
      rw [neg_one_zsmul, one_zsmul, map_add, map_add, map_neg]
      rw [coindIn_smul hE, h1, h1, h1, smul_sub, ← mul_smul, map_mul]; abel
  -- Apply `hsurj` to `-⟨fun x => f1 (x 0), hf1_coc⟩` to adjust `w1` to an element of `I^{N3}`.
  obtain ⟨g1, hg1⟩ := hsurj ⟨fun x => f1 (x 0), hf1_coc⟩
  -- Lift `g1 ∈ Z¹(N3, E)` to `v1 ∈ I` with `n3In y • v1 - v1 = ι (g1 ![y])` (since `I` is `N3`-acyclic).
  let v1 : I := ⟨fun q => (ι (g1.1 ![exp4 (-q.2) * q.1])).1 (0, q.2), fun q => by
    refine isOpen_iff_mem_nhds.2 fun q' hq' => ?_
    let y' : Fin 1 → MZ3 := ![exp4 (-q'.2) * q'.1]
    have hyeq : ∀ p : Q3, (![show MZ3 from exp4 (-p.2) * p.1] : Fin 1 → MZ3) =
        (fun _ : Fin 1 => show MZ3 from exp4 (-p.2) * p.1) :=
      fun p => funext fun i => by fin_cases i; rfl
    have hymap : Continuous (fun p : Q3 => fun _ : Fin 1 => (show MZ3 from exp4 (-p.2) * p.1)) :=
      continuous_pi fun _ => ((exp4_cont.comp continuous_snd.neg).mul continuous_fst :
        Continuous fun p : Q3 => (show MZ3 from exp4 (-p.2) * p.1))
    have h1 : IsOpen {p : Q3 | g1.1 ![show MZ3 from exp4 (-p.2) * p.1] = g1.1 y'} := by
      have : {p : Q3 | g1.1 ![show MZ3 from exp4 (-p.2) * p.1] = g1.1 y'} =
          (fun p : Q3 => fun _ : Fin 1 => show MZ3 from exp4 (-p.2) * p.1) ⁻¹'
            {y | g1.1 y = g1.1 y'} := by ext p; dsimp; rw [hyeq]
      rw [this]; exact hymap.isOpen_preimage _ (g1.2.1 y')
    have h2 : IsOpen {p : Q3 | (ι (g1.1 y')).1 (0, p.2) = (ι (g1.1 y')).1 (0, q'.2)} :=
      (Continuous.prodMk continuous_const continuous_snd).isOpen_preimage _
        ((ι (g1.1 y')).2 (0, q'.2))
    exact mem_of_superset ((h1.inter h2).mem_nhds ⟨rfl, rfl⟩) fun p ⟨hp1, hp2⟩ => by
      dsimp at hp1 hp2 hq' ⊢; rw [hp1, hp2, hq']⟩
  have hdv1 : ∀ y : MZ3, n3In y • v1 - v1 = ι (g1.1 ![y]) := fun y => Subtype.ext (funext fun q => by
    let y0 : MZ3 := exp4 (-q.2) * q.1
    have hq : q = b3In (show MZ3 from q.2) * n3In y0 := Prod.ext (by
      show q.1 = 0 + exp4 q.2 * (exp4 (-q.2) * q.1)
      have := exp4_mul_neg q.2; linear_combination -q.1 * this + q.1) (add_zero q.2).symm
    have hcoc := congr_fun g1.2.2 ![y0, y]
    dsimp [cochainDiff] at hcoc; rw [Fin.sum_univ_one] at hcoc
    have hft : faceTuple (0 : Fin 1) ![y0, y] = ![y0 * y] := by funext i; fin_cases i; simp [faceTuple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
      neg_smul, one_smul, hft] at hcoc
    have h2eq : (q * n3In y).2 = q.2 := add_zero q.2
    have h1eq : exp4 (-q.2) * (q * n3In y).1 = y0 * y := by
      show exp4 (-q.2) * (q.1 + exp4 q.2 * (show Z3 from y)) = exp4 (-q.2) * q.1 + (show Z3 from y)
      rw [mul_add, ← mul_assoc, mul_comm (exp4 (-q.2)) (exp4 q.2), exp4_mul_neg, one_mul]
    show b3In (show MZ3 from (q * n3In y).2) • (show E from g1.1 ![show MZ3 from exp4 (-(q * n3In y).2) * (q * n3In y).1]) -
      b3In (show MZ3 from q.2) • (show E from g1.1 ![y0]) = q • (show E from g1.1 ![y])
    rw [h2eq, h1eq]; conv_rhs => rw [hq, mul_smul]
    have hs : (fun j : Fin 1 => (![y0, y] : Fin 2 → MZ3) j.succ) = ![y] := by funext j; fin_cases j; rfl
    have hc : (fun j : Fin 1 => (![y0, y] : Fin 2 → MZ3) j.castSucc) = ![y0] := by funext j; fin_cases j; rfl
    rw [hs, hc] at hcoc
    have hcoc' : n3In y0 • (show E from g1.1 ![y]) +
        -(show E from g1.1 ![y0 * y]) + (show E from g1.1 ![y0]) = 0 := hcoc
    have hsm : b3In (show MZ3 from q.2) • (n3In y0 • (show E from g1.1 ![y]) +
        -(show E from g1.1 ![y0 * y]) + (show E from g1.1 ![y0])) = 0 := by
      rw [hcoc', smul_zero]
    rw [smul_add, smul_add, smul_neg] at hsm
    exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hsm using 1; abel))
  -- Also `hg1` gives `e0 : E` with `n3In y • e0 - e0 = (z1ConjAct sig g1 - g1 - f1) y`.
  rcases (show ∃ h, _ from hg1) with ⟨e0f, _, hde0⟩
  let e0 : E := e0f Fin.elim0
  -- Modify `c'` by `- d⁰ (π v1)`: `k1 := w1 - (b3In sig • v1 - v1) + ι e0 ∈ I^{N3}`.
  let k1 : I := w1 - (b3In sig • v1 - v1) + ι e0
  have hk1_fix : ∀ y : MZ3, n3In y • k1 = k1 := fun y => by
    have hcomm : n3In y * b3In sig = b3In sig *
        n3In (show MZ3 from (show Z3 from exp4 (-(show Z3 from sig)) * (show Z3 from y))) := by
      rw [← q3_conj_n3]; simp [← mul_assoc, ← map_mul,
        show sig * sig⁻¹ = 1 from mul_inv_cancel sig]
    have hbv : n3In y • (b3In sig • v1) - b3In sig • v1 = ι ((z1ConjAct sig g1).1 ![y]) := by
      rw [← mul_smul, hcomm, mul_smul, ← smul_sub, hdv1]; exact (coindIn_smul hE _ _).symm
    have he := congr_fun hde0 ![y]
    dsimp [cochainDiff] at he
    rw [Fin.sum_univ_zero, add_zero, neg_smul, one_smul] at he
    have hs0 : (fun j : Fin 0 => (![y] : Fin 1 → MZ3) j.succ) = Fin.elim0 := Subsingleton.elim _ _
    have hc0 : (fun j : Fin 0 => (![y] : Fin 1 → MZ3) j.castSucc) = Fin.elim0 := Subsingleton.elim _ _
    rw [hs0, hc0] at he
    have he0 : n3In y • e0 - e0 =
        (show E from (z1ConjAct sig g1).1 ![y]) - (show E from g1.1 ![y]) - f1 y := by
      rw [sub_eq_add_neg]; exact he
    have he' := congr_arg ι he0
    simp only [map_sub, coindIn_smul hE] at he'
    have hkill : (n3In y • w1 - w1) - (n3In y • (b3In sig • v1) - b3In sig • v1) +
        (n3In y • v1 - v1) + (n3In y • ι e0 - ι e0) = 0 := by
      have hbv' : n3In y • (b3In sig • v1) - b3In sig • v1 =
          ι (show E from (z1ConjAct sig g1).1 ![y]) := hbv
      have hdv1' : n3In y • v1 - v1 = ι (show E from g1.1 ![y]) := hdv1 y
      have he'' : n3In y • ι e0 - ι e0 =
          ι (show E from (z1ConjAct sig g1).1 ![y]) - ι (show E from g1.1 ![y]) - ι (f1 y) := by
        have h0 := congr_arg ι he0
        rw [map_sub, map_sub, map_sub, coindIn_smul hE] at h0; exact h0
      rw [← hf1, hbv', hdv1', he'']; abel
    refine sub_eq_zero.1 ?_
    dsimp [k1]; simp only [smul_add, smul_sub]
    convert hkill using 1; abel
  -- Now set `c'' := c' - d⁰ (π v1)`: `c''|_{N3} = 0` and `c'' ![b3In z]` lifts to `K = π(I^{N3})`.
  let u'' : (Fin 1 → Q3) → I := u' - cochainDiff 0 (fun _ => v1)
  have hu''c : IsContCochain Q3 I 1 u'' :=
    isContCochain_sub hu'c (isContCochain_cochainDiff coind_discrete (isContCochain_const 0 v1))
  have hdu'' : cochainDiff 1 u'' = ι ∘ φ := by
    rw [cochainDiff_sub, hdu', cochainDiff_comp_zero, sub_zero]
  let c'' : (Fin 1 → Q3) → C := π ∘ u''
  have hc''c : IsContCocycle Q3 C 1 c'' :=
    ⟨isContCochain_post hu''c π, by
      rw [cochainDiff_map π (fun _ _ => rfl), hdu'']; funext x; exact (hex _).2 ⟨φ x, rfl⟩⟩
  have hc''N : ∀ y : MZ3, c'' ![n3In y] = 0 := fun y => by
    dsimp [c'', u'', cochainDiff]
    simp only [sum_empty, add_zero, zero_add, pow_one, neg_smul, one_smul, map_sub]
    have hdv1' : cochainDiff 0 (fun _ => v1) ![n3In y] = n3In y • v1 - v1 := by
      dsimp [cochainDiff]; simp [sub_eq_add_neg]
    rw [Fin.sum_univ_zero, add_zero, ← sub_eq_add_neg, show π (u' ![n3In y]) = c' ![n3In y] from rfl,
      hc'N, hdv1, (hex _).2 ⟨show E from g1.1 ![y], rfl⟩, sub_zero]
  have hc''_sig : c'' ![b3In sig] = π k1 := by
    dsimp [c'', u'', k1, w1, cochainDiff]
    rw [Fin.sum_univ_zero]
    simp only [add_zero, zero_add, pow_one, neg_smul, one_smul, map_add, map_sub, map_neg,
      (hex _).2 ⟨e0, rfl⟩, add_zero, ← sub_eq_add_neg]
  -- Define `kB : (Fin 1 → MZ3) → C` by `kB ![z] = c'' ![b3In z]`, a continuous `1`-cocycle with
  -- `kB ![sig] = π k1 ∈ K := π(I^{N3})`, hence ALL `kB ![z]` lie in `K`.
  let K : Type := {x : C // ∃ w : N3Fix I, π w.1 = x}
  letI : AddCommGroup K :=
    { zero := ⟨0, ⟨0, map_zero π⟩⟩
      add := fun a b => ⟨a.1 + b.1, by
        obtain ⟨wa, hwa⟩ := a.2; obtain ⟨wb, hwb⟩ := b.2; rw [← hwa, ← hwb]; exact ⟨wa + wb, map_add π _ _⟩⟩
      neg := fun a => ⟨-a.1, by obtain ⟨wa, hwa⟩ := a.2; rw [← hwa]; exact ⟨-wa, map_neg π _⟩⟩
      sub := fun a b => ⟨a.1 - b.1, by
        obtain ⟨wa, hwa⟩ := a.2; obtain ⟨wb, hwb⟩ := b.2; rw [← hwa, ← hwb]; exact ⟨wa - wb, map_sub π _ _⟩⟩
      nsmul := fun n a => ⟨n • a.1, by obtain ⟨wa, hwa⟩ := a.2; rw [← hwa]; exact ⟨n • wa, map_nsmul π _ _⟩⟩
      zsmul := fun n a => ⟨n • a.1, by obtain ⟨wa, hwa⟩ := a.2; rw [← hwa]; exact ⟨n • wa, map_zsmul π _ _⟩⟩
      add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _)
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
      nsmul_succ := fun _ _ => Subtype.ext (succ_nsmul _ _)
      zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
      zsmul_succ' := fun _ _ => Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun _ _ => Subtype.ext (SubNegMonoid.zsmul_neg' _ _) }
  letI : DistribMulAction MZ3 K :=
    { smul := fun z a => ⟨b3In z • a.1, by
        obtain ⟨wa, hwa⟩ := a.2; rw [← hwa]; exact ⟨z • wa, rfl⟩⟩
      one_smul := fun a => Subtype.ext (one_smul Q3 a.1)
      mul_smul := fun z1 z2 a => Subtype.ext (by change b3In (z1 * z2) • a.1 = b3In z1 • b3In z2 • a.1; rw [map_mul, mul_smul])
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _) }
  have hKd : IsDiscreteGModule MZ3 K := fun a =>
    isOpen_iff_mem_nhds.2 fun z hz => mem_of_superset
      (((coker_discrete hE a.1).preimage b3In_cont).mem_nhds (congr_arg Subtype.val hz))
      fun w (hw : b3In w • a.1 = a.1) => Subtype.ext hw
  have hc''B_mem : ∀ z : MZ3, ∃ w : N3Fix I, π w.1 = c'' ![b3In z] := by
    intro z
    have hcb0 : IsContCochain MZ3 C 1 (fun x => c'' ![b3In (x 0)]) :=
      fun x => isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
        (((hc''c.1 (fun i => b3In (y i))).preimage
          (continuous_pi fun i : Fin 1 => b3In_cont.comp (continuous_apply i))).mem_nhds rfl)
        fun z (hz : c'' (fun i => b3In (z i)) = c'' (fun i => b3In (y i))) => by
          have h1 : c'' ![b3In (z 0)] = c'' (fun i => b3In (z i)) := by congr 1; funext i; fin_cases i; rfl
          have h2 : c'' (fun i => b3In (y i)) = c'' ![b3In (y 0)] := by congr 1; funext i; fin_cases i; rfl
          exact (h1.trans (hz.trans h2)).trans hy
    obtain ⟨r, hfac⟩ := pro3_factor_cochain mz3Sys hcb0
    let m := (z.1 r).val
    have heq : c'' ![b3In z] = c'' ![b3In (sig ^ m)] :=
      hfac (![z] : Fin 1 → MZ3) (![sig ^ m] : Fin 1 → MZ3) fun i => by
        fin_cases i; change (show Z3 from z).1 r = (show Z3 from sig ^ m).1 r
        rw [mz3_nat_pow]; exact (ZMod.natCast_zmod_val _).symm
    rw [heq]
    have hpow : ∀ t : ℕ, ∃ w : N3Fix I, π w.1 = c'' ![b3In (sig ^ t)] := fun t => by
      induction t with
      | zero =>
        refine ⟨0, ?_⟩; change (0 : C) = c'' ![1]
        simpa using (hc''N 1).symm
      | succ t ih =>
        obtain ⟨wt, hwt⟩ := ih
        have hstep : c'' ![b3In (sig ^ (t + 1))] =
            c'' ![b3In (sig ^ t)] + b3In (sig ^ t) • c'' ![b3In sig] := by
          have := hc'1
          have hcoc1 := congr_fun hc''c.2 ![b3In (sig ^ t), b3In sig]
          dsimp [cochainDiff] at hcoc1; rw [Fin.sum_univ_one] at hcoc1
          have hft1 : faceTuple (0 : Fin 1) ![b3In (sig ^ t), b3In sig] =
              ![b3In (sig ^ (t + 1))] := by
            funext i; fin_cases i
            change b3In (sig ^ t) * b3In sig = b3In (sig ^ (t + 1))
            rw [← map_mul, ← pow_succ]
          have hs1 : (fun j : Fin 1 => (![b3In (sig ^ t), b3In sig] : Fin 2 → Q3) j.succ) =
              ![b3In sig] := funext fun j => by fin_cases j; rfl
          have hc1 : (fun j : Fin 1 => (![b3In (sig ^ t), b3In sig] : Fin 2 → Q3) j.castSucc) =
              ![b3In (sig ^ t)] := funext fun j => by fin_cases j; rfl
          simp only [Matrix.cons_val_zero, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul,
            hft1, hs1, hc1] at hcoc1
          exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hcoc1 using 1; abel)
        let k1N : N3Fix I := ⟨k1, hk1_fix⟩
        let wnext : N3Fix I := wt + (sig ^ t) • k1N
        refine ⟨wnext, ?_⟩
        change π (wt.1 + b3In (sig ^ t) • k1) = _
        rw [hstep, map_add, hwt, hc''_sig]; rfl
    exact hpow m
  -- Step 4: Exact sequence `0 → E^{N3} → I^{N3} → K → 0` of discrete `MZ3`-modules, with `I^{N3}`
  -- `MZ3`-acyclic and `H^2(MZ3, E^{N3}) = 0` (since `E^{N3}` is discrete torsion!), gives `H^1(MZ3, K) = 0`.
  let kcoc : (Fin 1 → MZ3) → K := fun x => ⟨c'' ![b3In (x 0)], hc''B_mem (x 0)⟩
  have hkcoc : IsContCocycle MZ3 K 1 kcoc :=
    ⟨fun x => by
        exact isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset
          (((hc''c.1 (fun i => b3In (y i))).preimage
            (continuous_pi fun i : Fin 1 => b3In_cont.comp (continuous_apply i))).mem_nhds rfl)
          fun z (hz : c'' (fun i => b3In (z i)) = c'' (fun i => b3In (y i))) => by
            have hz' : kcoc z = kcoc y := Subtype.ext (by
              have h1 : c'' ![b3In (z 0)] = c'' (fun i => b3In (z i)) := by congr 1; funext i; fin_cases i; rfl
              have h2 : c'' (fun i => b3In (y i)) = c'' ![b3In (y 0)] := by congr 1; funext i; fin_cases i; rfl
              exact h1.trans (hz.trans h2))
            exact hz'.trans hy,
      funext fun x => Subtype.ext <| by
        have := congr_fun hc''c.2 (fun i => b3In (x i))
        dsimp [cochainDiff, kcoc] at this ⊢; rw [Fin.sum_univ_one] at this ⊢
        have hft : b3In (faceTuple (0 : Fin 1) x 0) =
            faceTuple (0 : Fin 1) (fun i => b3In (x i)) 0 := by simp [faceTuple, map_mul]
        simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul] at this ⊢
        change b3In (x 0) • c'' ![b3In (x 1)] + -c'' ![b3In (faceTuple (0 : Fin 1) x 0)] +
          c'' ![b3In (x 0)] = 0
        have hs : (fun i : Fin 1 => b3In (x i.succ)) = ![b3In (x 1)] := funext fun i => by fin_cases i; rfl
        have hc : (fun i : Fin 1 => b3In (x i.castSucc)) = ![b3In (x 0)] := funext fun i => by fin_cases i; rfl
        have hf : faceTuple (0 : Fin 1) (fun i => b3In (x i)) = ![b3In (faceTuple (0 : Fin 1) x 0)] :=
          funext fun i => by fin_cases i; exact hft.symm
        rwa [hs, hc, hf] at this⟩
  have hENd' : IsDiscreteGModule MZ3 (N3Fix E) := fun a => by
    have : {z : MZ3 | z • a = a} = b3In ⁻¹' {g : Q3 | g • a.1 = a.1} := by
      ext z; exact Subtype.ext_iff
    rw [this]; exact b3In_cont.isOpen_preimage _ (hE a.1)
  have hENt : IsTorsionGroup (N3Fix E) := fun a => by
    obtain ⟨m, hm, hma⟩ := hEt a.1; exact ⟨m, hm, Subtype.ext hma⟩
  have hINd : IsDiscreteGModule MZ3 (N3Fix I) := fun a => by
    have : {z : MZ3 | z • a = a} = b3In ⁻¹' {g : Q3 | g • a.1 = a.1} := by
      ext z; exact Subtype.ext_iff
    rw [this]; exact b3In_cont.isOpen_preimage _ (coind_discrete a.1)
  let ιN : N3Fix E →+ N3Fix I :=
    { toFun := fun a => ⟨ι a.1, fun y => by rw [← coindIn_smul hE, a.2 y]⟩
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  let πN : N3Fix I →+ K :=
    { toFun := fun w => ⟨π w.1, ⟨w, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a b => Subtype.ext (map_add π a.1 b.1) }
  obtain ⟨g2, hg2, hg2m, hg2ex⟩ := ses_exact_step hENd' hINd ιN πN
    (fun z a => Subtype.ext (coindIn_smul hE (b3In z) a.1)) (fun _ _ => rfl)
    (fun a b h => Subtype.ext (coindIn_injective hE (congr_arg Subtype.val h)))
    (fun k => by obtain ⟨w, hw⟩ := k.2; exact ⟨w, Subtype.ext hw⟩)
    (fun w => ⟨fun h => by
        obtain ⟨e, he⟩ := (hex w.1).1 (congr_arg Subtype.val h)
        refine ⟨⟨e, fun y => coindIn_injective hE ?_⟩, Subtype.ext he⟩
        rw [coindIn_smul hE, he, w.2 y],
      fun ⟨a, ha⟩ => Subtype.ext ((hex w.1).2 ⟨a.1, congr_arg Subtype.val ha⟩)⟩) hkcoc
  obtain ⟨m2, hm2⟩ := pro3_coboundary_pow3 mz3Sys hKd hkcoc
  have hg2b : IsContCoboundary MZ3 (N3Fix E) 2 g2 :=
    mz3_h2_torsion_trivial (N3Fix E) hENd' hENt g2 hg2 ⟨m2, hg2m (3 ^ m2) hm2⟩
  obtain ⟨ib, hib, hπib⟩ := hg2ex hg2b
  -- `I^{N3} ≅ Coind MZ3 E` is `MZ3`-acyclic: `ib ![z] = z • wB - wB` with `wB.1 (y, z) = (ib ![z]).1 (0, 0)`.
  have hib_inv : ∀ (w : N3Fix I) (y z : Z3), w.1.1 (y, z) = w.1.1 (0, z) := fun w y z => by
    have hq : ((y, z) : Q3) = b3In (show MZ3 from z) * n3In (show MZ3 from exp4 (-z) * y) := Prod.ext (by
      show y = 0 + exp4 z * (exp4 (-z) * y)
      have := exp4_mul_neg z; linear_combination -y * this + y) (add_zero z).symm
    have := congr_fun (congr_arg Subtype.val (w.2 (exp4 (-z) * y))) (0, z)
    change w.1.1 (b3In (show MZ3 from z) * n3In (show MZ3 from exp4 (-z) * y)) = w.1.1 (b3In (show MZ3 from z)) at this
    rwa [← hq] at this
  let wB : N3Fix I := ⟨⟨fun q => (ib ![q.2]).1.1 (0, 0), fun q =>
    isOpen_iff_mem_nhds.2 fun (x : Q3) (hx : (ib ![x.2]).1.1 (0, 0) = (ib ![q.2]).1.1 (0, 0)) => mem_of_superset
      (((hib.1 ![show MZ3 from x.2]).preimage
        (continuous_pi fun _ : Fin 1 => (continuous_snd : Continuous fun p : Q3 => (show MZ3 from p.2)))).mem_nhds
        (by congr 1; funext i; fin_cases i; rfl))
      fun (y : Q3) (hy : ib (fun _ => show MZ3 from y.2) = ib ![show MZ3 from x.2]) => by
        have hy' : ib ![show MZ3 from y.2] = ib ![show MZ3 from x.2] :=
          (show ib ![show MZ3 from y.2] = ib (fun _ => show MZ3 from y.2) by
            congr 1; funext i; fin_cases i; rfl).trans hy
        exact (congr_fun (congr_arg Subtype.val (congr_arg Subtype.val hy')) (0, 0)).trans hx⟩,
    fun y => Subtype.ext (funext fun q => by
      change (ib ![(q * n3In y).2]).1.1 (0, 0) = (ib ![q.2]).1.1 (0, 0)
      rw [show (q * n3In y).2 = q.2 from add_zero q.2])⟩
  have hdwB : ∀ z : MZ3, z • wB - wB = ib ![z] := fun z => Subtype.ext (Subtype.ext (funext fun q => by
    have hcoc := congr_fun hib.2 ![q.2, z]
    dsimp [cochainDiff] at hcoc; rw [Fin.sum_univ_one] at hcoc
    have hft : faceTuple (0 : Fin 1) ![show MZ3 from q.2, z] = ![(show MZ3 from q.2) * z] := by
      funext i; fin_cases i; simp [faceTuple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
      neg_smul, one_smul, hft] at hcoc
    have hev := congr_fun (congr_arg Subtype.val (congr_arg Subtype.val hcoc)) (0, 0)
    have hs : (fun j : Fin 1 => (![show MZ3 from q.2, z] : Fin 2 → MZ3) j.succ) = ![z] := by funext j; fin_cases j; rfl
    have hc : (fun j : Fin 1 => (![show MZ3 from q.2, z] : Fin 2 → MZ3) j.castSucc) = ![show MZ3 from q.2] := by funext j; fin_cases j; rfl
    rw [hs, hc] at hev
    change (ib ![z]).1.1 ((1 : Q3) * b3In (show MZ3 from q.2)) +
      -(ib ![(show MZ3 from q.2) * z]).1.1 (1 : Q3) + (ib ![show MZ3 from q.2]).1.1 (1 : Q3) = 0 at hev
    rw [← sub_eq_add_neg] at hev
    rw [one_mul, show b3In (show MZ3 from q.2) = ((0, q.2) : Q3) from rfl,
      ← hib_inv (ib ![z]) q.1 q.2] at hev
    change (ib ![show MZ3 from (q * b3In z).2]).1.1 (0, 0) -
      (ib ![show MZ3 from q.2]).1.1 (0, 0) = (ib ![z]).1.1 q
    have : (show MZ3 from (q * b3In z).2) = (show MZ3 from q.2) * z := rfl
    rw [this]
    have h1q : (1 : Q3) = (0, 0) := rfl
    have hqq : ((q.1, q.2) : Q3) = q := rfl
    rw [h1q, hqq] at hev
    exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hev using 1; abel)))
  -- Hence `c'' = d⁰ (π wB.1)` on ALL of `Q3` (since every `q = b3In q.2 * n3In (exp4 (-q.2) * q.1)`).
  let u3 : (Fin 1 → Q3) → I := u'' - cochainDiff 0 (fun _ => wB.1)
  have hu3c : IsContCochain Q3 I 1 u3 :=
    isContCochain_sub hu''c (isContCochain_cochainDiff coind_discrete (isContCochain_const 0 wB.1))
  have hdu3 : cochainDiff 1 u3 = ι ∘ φ := by
    rw [cochainDiff_sub, hdu'', cochainDiff_comp_zero, sub_zero]
  have hπu3 : ∀ x, ∃ e : E, ι e = u3 x := fun x => (hex _).1 <| by
    let q := x 0
    have hq : q = b3In q.2 * n3In (exp4 (-q.2) * q.1) := Prod.ext (by
      change q.1 = 0 + exp4 q.2 * (exp4 (-q.2) * q.1)
      have := exp4_mul_neg q.2; linear_combination -q.1 * this + q.1) (add_zero q.2).symm
    have hx : x = ![q] := funext fun i => by fin_cases i; rfl
    rw [hx]; dsimp [u3, cochainDiff]
    simp only [sum_empty, add_zero, zero_add, pow_one, neg_smul, one_smul, map_sub]
    rw [Fin.sum_univ_zero, add_zero]; change c'' ![q] - (q • π wB.1 + -π wB.1) = 0
    have h1 : c'' ![q] = c'' ![b3In q.2] := by
      have hc := congr_fun hc''c.2 ![b3In q.2, n3In (exp4 (-q.2) * q.1)]
      dsimp [cochainDiff] at hc; rw [Fin.sum_univ_one] at hc
      have hft : faceTuple (0 : Fin 1) ![b3In q.2, n3In (exp4 (-q.2) * q.1)] = ![q] := by
        funext i; fin_cases i; simp [faceTuple, ← hq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
        neg_smul, one_smul, hft, hc''N, smul_zero, zero_add] at hc
      have hs : (fun j : Fin 1 => (![b3In (show MZ3 from q.2), n3In (show MZ3 from exp4 (-q.2) * q.1)] : Fin 2 → Q3) j.succ) =
          ![n3In (show MZ3 from exp4 (-q.2) * q.1)] := by funext j; fin_cases j; rfl
      have hcs : (fun j : Fin 1 => (![b3In (show MZ3 from q.2), n3In (show MZ3 from exp4 (-q.2) * q.1)] : Fin 2 → Q3) j.castSucc) =
          ![b3In (show MZ3 from q.2)] := by funext j; fin_cases j; rfl
      rw [hs, hcs, hc''N, smul_zero, zero_add] at hc
      exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hc using 1; abel)
    have h2 : q • wB.1 = b3In (show MZ3 from q.2) • wB.1 := by
      conv_lhs => rw [hq]
      rw [mul_smul, wB.2 (show MZ3 from exp4 (-q.2) * q.1)]
    have h3 : π (b3In q.2 • wB.1 - wB.1) = c'' ![b3In q.2] := by
      have := congr_arg Subtype.val (hdwB q.2)
      change b3In q.2 • wB.1 - wB.1 = (ib ![q.2]).1 at this
      rw [this]; exact congr_arg Subtype.val (congr_fun hπib ![q.2])
    rw [h1, ← sub_eq_add_neg (q • π wB.1), show q • π wB.1 - π wB.1 = π (q • wB.1 - wB.1) by rw [map_sub]; rfl, h2, h3, sub_self]
  choose ψ hψ using hπu3
  refine ⟨ψ, fun x => ?_, funext fun x => coindIn_injective hE ?_⟩
  · convert hu3c x using 1; ext y; exact ⟨fun (h : ψ y = ψ x) => by show u3 y = u3 x; rw [← hψ, ← hψ, h],
      fun (h : u3 y = u3 x) => coindIn_injective hE (by rw [hψ, hψ, h])⟩
  · have := congr_fun (cochainDiff_map ι (coindIn_smul hE) 1 ψ) x
    rw [show ι ∘ ψ = u3 from funext hψ, hdu3] at this; exact this.symm

/-- `H^3(Q3, A) = 0` for every discrete torsion `Q3`-module `A`. -/
lemma q3_h3_torsion_trivial (A : Type) [AddCommGroup A] [DistribMulAction Q3 A]
    (hA : IsDiscreteGModule Q3 A) (hAt : IsTorsionGroup A) :
    HasTrivialPPrimaryCohomology 3 Q3 A 3 := by
  refine dim_shift hA (q3_h2_vanish_of_coinv (Coker hA) (coker_discrete hA) (coker_torsion hA hAt)
    fun f => ⟨0, ?_⟩)
  -- `H¹(N3, Coker A) = 0` because `H²(N3, A) = 0`.
  have hz0 : z1ConjAct sig (0 : Z1N3 (Coker hA)) = 0 :=
    Subtype.ext (funext fun _ => show b3In sig • (0 : Coker hA) = (0 : Coker hA) from smul_zero _)
  rw [hz0, sub_zero, zero_sub]
  suffices hfB : IsContCoboundary MZ3 (AsN3 (Coker hA)) 1 f.1 by
    obtain ⟨h, hc, hd⟩ := hfB
    exact show -f ∈ B1N3 _ _ from ⟨-h, isContCochain_neg hc, by rw [cochainDiff_neg, hd]; rfl⟩
  have hIN : IsDiscreteGModule MZ3 (AsN3 (Coind Q3 A)) := asN3_discrete coind_discrete
  have hAN : IsDiscreteGModule MZ3 (AsN3 A) := asN3_discrete hA
  let ι : AsN3 A →+ AsN3 (Coind Q3 A) :=
    { toFun := fun a => show AsN3 (Coind Q3 A) from coindIn hA (show A from a)
      map_zero' := map_zero (coindIn hA)
      map_add' := fun a b => map_add (coindIn hA) a b }
  let π : AsN3 (Coind Q3 A) →+ AsN3 (Coker hA) :=
    { toFun := fun u => show AsN3 (Coker hA) from QuotientAddGroup.mk' (coindIn hA).range (show Coind Q3 A from u)
      map_zero' := rfl
      map_add' := fun u v => map_add (QuotientAddGroup.mk' (coindIn hA).range) u v }
  obtain ⟨g, hg, hgm, hgex⟩ := ses_exact_step hAN hIN ι π
    (fun y a => show coindIn hA (n3In y • (show A from a)) = n3In y • coindIn hA (show A from a) from coindIn_smul hA (n3In y) a) (fun _ _ => rfl) (coindIn_injective hA)
    (QuotientAddGroup.mk'_surjective (coindIn hA).range)
    (fun u => QuotientAddGroup.eq_zero_iff (show Coind Q3 A from u)) f.2
  obtain ⟨m, hm⟩ := pro3_coboundary_pow3 mz3Sys (asN3_discrete (coker_discrete hA)) f.2
  obtain ⟨v, hv, hπv⟩ := hgex (mz3_h2_torsion_trivial (AsN3 A) hAN hAt g hg ⟨m, hgm (3 ^ m) hm⟩)
  let w0 : AsN3 (Coind Q3 A) := ⟨fun q => (v ![exp4 (-q.2) * q.1]).1 (0, q.2), fun q => by
    refine isOpen_iff_mem_nhds.2 fun q' hq' => ?_
    let y' : Fin 1 → MZ3 := ![exp4 (-q'.2) * q'.1]
    have h1 : IsOpen {p : Q3 | v ![show MZ3 from exp4 (-p.2) * p.1] = v y'} :=
      isOpen_iff_mem_nhds.2 fun a (ha : v _ = v y') => mem_of_superset
        (((hv.1 ![show MZ3 from exp4 (-a.2) * a.1]).preimage
          (continuous_pi fun _ : Fin 1 =>
            ((exp4_cont.comp continuous_snd.neg).mul continuous_fst :
              Continuous fun p : Q3 => (show MZ3 from exp4 (-p.2) * p.1)))).mem_nhds
          (by congr 1; funext i; fin_cases i; rfl))
        fun b (hb : v _ = v _) =>
          (show v ![show MZ3 from exp4 (-b.2) * b.1] = v (fun _ => show MZ3 from exp4 (-b.2) * b.1)
            by congr 1; funext i; fin_cases i; rfl).trans (hb.trans ha)
    have h2 : IsOpen {p : Q3 | (v y').1 (0, p.2) = (v y').1 (0, q'.2)} :=
      (Continuous.prodMk continuous_const continuous_snd).isOpen_preimage _ ((v y').2 (0, q'.2))
    exact mem_of_superset ((h1.inter h2).mem_nhds ⟨rfl, rfl⟩) fun p ⟨hp1, hp2⟩ => by
      dsimp at hp1 hp2 hq' ⊢; rw [hp1, hp2, hq']⟩
  refine ⟨fun _ => π w0, isContCochain_const 0 _, funext fun x => ?_⟩
  dsimp [cochainDiff]
  simp only [sum_empty, add_zero, zero_add, pow_one, neg_smul, one_smul]
  rw [← hπv]; dsimp [cochainDiff]; rw [Fin.sum_univ_zero, add_zero, ← sub_eq_add_neg]
  show π (show AsN3 (Coind Q3 A) from n3In (x 0) • (show Coind Q3 A from w0) - (show Coind Q3 A from w0)) = π (v x)
  congr 1; apply Subtype.ext; funext q
  let y0 : MZ3 := show MZ3 from (show Z3 from exp4 (-q.2) * q.1)
  have hq : q = (show Q3 from (0, q.2)) * n3In y0 := Prod.ext (by
    change q.1 = 0 + exp4 q.2 * (exp4 (-q.2) * q.1)
    have := exp4_mul_neg q.2; linear_combination -q.1 * this + q.1) (add_zero q.2).symm
  have hcoc := congr_arg (fun t : Coind Q3 A => t.1 (0, q.2)) (congr_fun hv.2 ![y0, x 0])
  dsimp [cochainDiff] at hcoc; rw [Fin.sum_univ_one] at hcoc
  have hft : faceTuple (0 : Fin 1) ![y0, x 0] = ![y0 * x 0] := by
    funext i; fin_cases i; simp [faceTuple]
  have hx : x = ![x 0] := funext fun i => by fin_cases i; rfl
  have hs0 : (fun j : Fin 1 => (![y0, x 0] : Fin 2 → MZ3) j.succ) = ![x 0] := funext fun j => by fin_cases j; rfl
  have hc0 : (fun j : Fin 1 => (![y0, x 0] : Fin 2 → MZ3) j.castSucc) = ![y0] := funext fun j => by fin_cases j; rfl
  rw [hx]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, zero_add, pow_one,
    neg_smul, one_smul, hft, hs0, hc0] at hcoc
  change (show Coind Q3 A from v ![x 0]).1 ((show Q3 from (0, q.2)) * n3In y0) +
    -(show Coind Q3 A from v ![y0 * x 0]).1 (0, q.2) +
    (show Coind Q3 A from v ![y0]).1 (0, q.2) = 0 at hcoc
  rw [← sub_eq_add_neg, ← hq] at hcoc
  have h2eq : (q * n3In (x 0)).2 = q.2 := add_zero q.2
  have h1eq : (show MZ3 from (show Z3 from exp4 (-q.2) * (q * n3In (x 0)).1)) = y0 * x 0 := by
    show exp4 (-q.2) * (q.1 + exp4 q.2 * (show Z3 from x 0)) =
      exp4 (-q.2) * q.1 + (show Z3 from x 0)
    rw [mul_add, ← mul_assoc, mul_comm (exp4 (-q.2)) (exp4 q.2), exp4_mul_neg, one_mul]
  change (show Coind Q3 A from
      v ![show MZ3 from (show Z3 from exp4 (-(q * n3In (x 0)).2) * (q * n3In (x 0)).1)]).1
      (0, (q * n3In (x 0)).2) -
    (show Coind Q3 A from v ![y0]).1 (0, q.2) = (show Coind Q3 A from v ![x 0]).1 q
  rw [h2eq, h1eq]; exact eq_of_sub_eq_zero (by convert neg_eq_zero.2 hcoc using 1; abel)

/-! ### Triadic localization `L[1/3]` and `L[1/3] / L` for torsion-free discrete modules -/

/-- Triadic localization `L[1/3]` of any abelian group `L`. -/
def locRel (L : Type) [AddCommGroup L] (p1 p2 : L × ℕ) : Prop :=
  ∃ t : ℕ, (3 ^ (p2.2 + t)) • p1.1 = (3 ^ (p1.2 + t)) • p2.1

def loc3Setoid (L : Type) [AddCommGroup L] : Setoid (L × ℕ) where
  r := locRel L
  iseqv := ⟨fun _ => ⟨0, rfl⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun {a b c} ⟨t1, h1⟩ ⟨t2, h2⟩ => by
    refine ⟨b.2 + t1 + t2, ?_⟩
    calc (3 ^ (c.2 + (b.2 + t1 + t2))) • a.1
        = (3 ^ (c.2 + t2)) • (3 ^ (b.2 + t1)) • a.1 := by rw [← mul_nsmul, ← pow_add]; congr 2; omega
      _ = (3 ^ (a.2 + t1)) • (3 ^ (c.2 + t2)) • b.1 := by
          rw [h1, ← mul_nsmul, ← mul_nsmul, ← pow_add, ← pow_add]; congr 2; omega
      _ = (3 ^ (a.2 + (b.2 + t1 + t2))) • c.1 := by
          rw [h2, ← mul_nsmul, ← pow_add]; congr 2; omega⟩

def Loc3 (L : Type) [AddCommGroup L] : Type := Quotient (loc3Setoid L)

def loc3Mk {L : Type} [AddCommGroup L] (x : L) (r : ℕ) : Loc3 L :=
  Quotient.mk (loc3Setoid L) (x, r)

instance (L : Type) [AddCommGroup L] : AddCommGroup (Loc3 L) where
  zero := loc3Mk 0 0
  add := Quotient.lift₂ (fun a b => loc3Mk ((3 ^ b.2) • a.1 + (3 ^ a.2) • b.1) (a.2 + b.2))
    fun a1 b1 a2 b2 ⟨t1, h1⟩ ⟨t2, h2⟩ => Quotient.sound ⟨t1 + t2, by
      simp only [smul_add, ← mul_nsmul, ← pow_add]
      have e1 : (3 ^ (a2.2 + b2.2 + (t1 + t2) + b1.2)) • a1.1 =
          (3 ^ (a1.2 + b1.2 + (t1 + t2) + b2.2)) • a2.1 := by
        calc _ = (3 ^ (b2.2 + t2 + b1.2)) • (3 ^ (a2.2 + t1)) • a1.1 := by
              rw [← mul_nsmul, ← pow_add]; congr 2; omega
          _ = _ := by rw [h1, ← mul_nsmul, ← pow_add]; congr 2; omega
      have e2 : (3 ^ (a2.2 + b2.2 + (t1 + t2) + a1.2)) • b1.1 =
          (3 ^ (a1.2 + b1.2 + (t1 + t2) + a2.2)) • b2.1 := by
        calc _ = (3 ^ (a2.2 + t1 + a1.2)) • (3 ^ (b2.2 + t2)) • b1.1 := by
              rw [← mul_nsmul, ← pow_add]; congr 2; omega
          _ = _ := by rw [h2, ← mul_nsmul, ← pow_add]; congr 2; omega
      have e1' : 3 ^ (b1.2 + (a2.2 + b2.2 + (t1 + t2))) • a1.1 =
          3 ^ (b2.2 + (a1.2 + b1.2 + (t1 + t2))) • a2.1 := by
        simpa [add_comm, add_left_comm, add_assoc] using e1
      have e2' : 3 ^ (a1.2 + (a2.2 + b2.2 + (t1 + t2))) • b1.1 =
          3 ^ (a2.2 + (a1.2 + b1.2 + (t1 + t2))) • b2.1 := by
        simpa [add_comm, add_left_comm, add_assoc] using e2
      rw [e1', e2']⟩
  neg := Quotient.lift (fun a => loc3Mk (-a.1) a.2)
    fun a b ⟨t, h⟩ => Quotient.sound ⟨t, by simp [smul_neg, h]⟩
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ⟨0, by
    dsimp; simp only [smul_add, ← mul_nsmul, ← pow_add, add_assoc]
    refine congr_arg₂ (· + ·) (congr_arg (· • x.1) (by ring))
      (congr_arg₂ (· + ·) (congr_arg (· • y.1) (by ring))
        (congr_arg (· • z.1) (by ring)))⟩
  zero_add a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by simp⟩
  add_zero a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by simp⟩
  add_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨0, by
    simp only [smul_add, ← mul_nsmul, ← pow_add]
    rw [add_comm ((3 ^ _) • x.1)]
    exact congr_arg₂ (· + ·) (by congr 2; omega) (by congr 2; omega)⟩
  neg_add_cancel a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by simp [smul_neg]⟩
  nsmul n := Quotient.lift (fun a => loc3Mk (n • a.1) a.2)
    fun a b ⟨t, h⟩ => Quotient.sound ⟨t, by dsimp; rw [nsmul_left_comm, h, nsmul_left_comm]⟩
  nsmul_zero a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by simp⟩
  nsmul_succ n a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by
    simp only [add_zero, smul_add, add_nsmul, one_nsmul, ← mul_nsmul]
    refine congr_arg₂ (· + ·) (congr_arg (· • x.1) (by ring)) (congr_arg (· • x.1) (by ring))⟩
  zsmul z := Quotient.lift (fun a => loc3Mk (z • a.1) a.2)
    fun a b ⟨t, h⟩ => Quotient.sound ⟨t, by dsimp; rw [smul_comm, h, smul_comm]⟩
  zsmul_zero' a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by simp⟩
  zsmul_succ' n a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by
    dsimp
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul,
      add_zero, smul_add, ← mul_nsmul, ← pow_add, natCast_zsmul]
    refine congr_arg₂ (· + ·) (congr_arg (· • x.1) (by ring)) (congr_arg (· • x.1) (by ring))⟩
  zsmul_neg' n a := Quotient.inductionOn a fun x => Quotient.sound ⟨0, by
    dsimp; simp only [Int.negSucc_eq, neg_zsmul, smul_neg]⟩

lemma loc3Mk_nsmul {L : Type} [AddCommGroup L] (m : ℕ) (x : L) (r : ℕ) :
    m • loc3Mk x r = loc3Mk (m • x) r := rfl

lemma loc3_three_nsmul_mk {L : Type} [AddCommGroup L] (x : L) (r : ℕ) :
    3 • loc3Mk x (r + 1) = loc3Mk x r := by
  rw [loc3Mk_nsmul]; exact Quotient.sound ⟨0, by simp [← mul_nsmul, ← pow_succ']⟩

lemma loc3_pow3_inj {L : Type} [AddCommGroup L] (m : ℕ) {u v : Loc3 L}
    (h : (3 ^ m) • u = (3 ^ m) • v) : u = v := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine ih ?_
    rw [pow_succ', mul_nsmul', mul_nsmul'] at h
    generalize (3 ^ m) • u = a, (3 ^ m) • v = b at h ⊢
    refine Quotient.inductionOn₂ a b (fun x y h => ?_) h
    change 3 • loc3Mk x.1 x.2 = 3 • loc3Mk y.1 y.2 at h
    rw [loc3Mk_nsmul, loc3Mk_nsmul] at h
    obtain ⟨t, ht⟩ := Quotient.exact h
    exact Quotient.sound ⟨t + 1, by
      simpa only [← mul_nsmul, ← pow_succ', add_assoc] using ht⟩

lemma loc3_pow3_surj {L : Type} [AddCommGroup L] (m : ℕ) (u : Loc3 L) :
    ∃ v : Loc3 L, (3 ^ m) • v = u :=
  Quotient.inductionOn u fun x => ⟨loc3Mk x.1 (x.2 + m), by
    rw [loc3Mk_nsmul]; exact Quotient.sound ⟨0, by
      simp only [add_zero, ← mul_nsmul, ← pow_add]; congr 2; omega⟩⟩

instance {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L] :
    DistribMulAction G (Loc3 L) where
  smul g := Quotient.lift (fun a => loc3Mk (g • a.1) a.2)
    fun a b ⟨t, h⟩ => Quotient.sound ⟨t, by dsimp; rw [← smul_comm g, h, smul_comm g]⟩
  one_smul a := Quotient.inductionOn a fun x => by show loc3Mk (1 • x.1) x.2 = loc3Mk x.1 x.2; rw [one_smul]
  mul_smul g1 g2 a := Quotient.inductionOn a fun x => by
    change loc3Mk ((g1 * g2) • x.1) x.2 = loc3Mk (g1 • g2 • x.1) x.2; rw [mul_smul]
  smul_zero g := by change loc3Mk (g • 0) 0 = loc3Mk 0 0; rw [smul_zero]
  smul_add g a b := Quotient.inductionOn₂ a b fun x y => by
    change loc3Mk (g • _) _ = loc3Mk _ _; simp [smul_add, smul_comm g]

lemma loc3_discrete {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup L] [DistribMulAction G L] (hL : IsDiscreteGModule G L) :
    IsDiscreteGModule G (Loc3 L) := fun a =>
  Quotient.inductionOn a fun x => isOpen_iff_mem_nhds.2 fun g hg =>
    mem_of_superset (((continuous_mul_left g⁻¹).isOpen_preimage _ (hL x.1)).mem_nhds (by simp))
      fun z hz => by
        have hzx : (g⁻¹ * z) • x.1 = x.1 := hz
        change loc3Mk (z • x.1) x.2 = loc3Mk x.1 x.2
        rw [show z = g * (g⁻¹ * z) by group, mul_smul, hzx]; exact hg

def loc3In (L : Type) [AddCommGroup L] : L →+ Loc3 L where
  toFun x := loc3Mk x 0
  map_zero' := rfl
  map_add' x y := Quotient.sound ⟨0, by simp⟩

lemma loc3In_inj {L : Type} [AddCommGroup L] (htf : ∀ x : L, ∀ m : ℕ, (3 ^ m) • x = 0 → x = 0) :
    Function.Injective (loc3In L) := fun x y h => by
  obtain ⟨t, ht⟩ := Quotient.exact h
  exact eq_of_sub_eq_zero (htf (x - y) t (by simpa [smul_sub, sub_eq_zero] using ht))

/-- Every pro-`3` group has vanishing `H^{q+1}(G, Loc3 L)`. -/
lemma loc3_acyclic_pro3 {G L : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [AddCommGroup L] [DistribMulAction G L]
    (P : Pro3System G) (hL : IsDiscreteGModule G L) {q : ℕ}
    {f : (Fin (q + 1) → G) → Loc3 L} (hf : IsContCocycle G (Loc3 L) (q + 1) f) :
    IsContCoboundary G (Loc3 L) (q + 1) f := by
  obtain ⟨m, h, hhc, hdh⟩ := pro3_coboundary_pow3 P (loc3_discrete hL) hf
  let h' : (Fin q → G) → Loc3 L := fun y => Classical.choose (loc3_pow3_surj m (h y))
  have hh' : ∀ y, (3 ^ m) • h' y = h y := fun y => Classical.choose_spec (loc3_pow3_surj m (h y))
  refine ⟨h', fun y => ?_, funext fun x => loc3_pow3_inj m ?_⟩
  · convert hhc y using 1
    ext z; exact ⟨fun (e : h' z = h' y) => by dsimp; rw [← hh', ← hh', e],
      fun (e : h z = h y) => loc3_pow3_inj m (by rw [hh', hh', e])⟩
  · have := congr_fun (cochainDiff_nsmul q (3 ^ m) h') x
    have hth : (3 ^ m) • cochainDiff q h' x = cochainDiff q ((3 ^ m) • h') x := this.symm
    rw [hth, show (3 ^ m) • h' = h from funext hh', hdh]; rfl

/-- `H^3(Q3, A)(3) = 0` for every discrete `Q3`-module `A`. -/
lemma q3_h3_all_trivial (A : Type) [AddCommGroup A] [DistribMulAction Q3 A]
    (hA : IsDiscreteGModule Q3 A) :
    HasTrivialPPrimaryCohomology 3 Q3 A 3 := by
  -- Step 1: Quotient out the torsion subgroup `T` of `A` to get torsion-free `L = A / T`.
  let T : AddSubgroup A :=
    { carrier := {a | ∃ m : ℕ, 0 < m ∧ m • a = 0}
      zero_mem' := ⟨1, Nat.one_pos, smul_zero 1⟩
      add_mem' := fun ⟨m1, p1, h1⟩ ⟨m2, p2, h2⟩ =>
        ⟨m1 * m2, Nat.mul_pos p1 p2, by
          rw [smul_add, mul_nsmul, h1, smul_zero, mul_nsmul', h2, smul_zero, add_zero]⟩
      neg_mem' := fun ⟨m, p, h⟩ => ⟨m, p, by rw [smul_neg, h, neg_zero]⟩ }
  have hTinv : ∀ g : Q3, ∀ a ∈ T, g • a ∈ T := fun g a ⟨m, p, h⟩ =>
    ⟨m, p, by rw [smul_comm, h, smul_zero]⟩
  let L := SubmodQuot T hTinv
  have hLd : IsDiscreteGModule Q3 L := submodQuot_discrete hA T hTinv
  have hLtf : ∀ x : L, ∀ m : ℕ, (3 ^ m) • x = 0 → x = 0 := fun x m hx =>
    Quotient.inductionOn' x (fun a hx => by
      have hm : (3 ^ m) • a ∈ T := QuotientAddGroup.eq_zero_iff _ |>.1 hx
      obtain ⟨k, hk, hka⟩ := hm
      have haT : a ∈ T := ⟨k * 3 ^ m, Nat.mul_pos hk (pow_pos (by decide) m), by rwa [mul_nsmul']⟩
      exact (QuotientAddGroup.eq_zero_iff a).2 haT) hx
  -- Step 2: Reduce `H^3(Q3, L) = 0` to `H^2(Q3, D) = 0` where `D = Loc3 L / L`.
  have hL3 : ∀ f : (Fin 3 → Q3) → L, IsContCocycle Q3 L 3 f → IsContCoboundary Q3 L 3 f := by
    let S : AddSubgroup (Loc3 L) := (loc3In L).range
    have hSinv : ∀ g : Q3, ∀ u ∈ S, g • u ∈ S := by
      rintro g _ ⟨x, rfl⟩; exact ⟨g • x, rfl⟩
    let D := SubmodQuot S hSinv
    have hDd : IsDiscreteGModule Q3 D := submodQuot_discrete (loc3_discrete hLd) S hSinv
    have hD3 : ∀ d : D, ∃ s : ℕ, (3 ^ s) • d = 0 := fun d =>
      Quotient.inductionOn' d fun u => Quotient.inductionOn u fun ⟨x, s⟩ =>
        ⟨s, (QuotientAddGroup.eq_zero_iff _).2 ⟨x, by
          change loc3Mk x 0 = (3 ^ s) • loc3Mk x s
          rw [loc3Mk_nsmul]; exact Quotient.sound ⟨0, by simp⟩⟩⟩
    have hDt : IsTorsionGroup D := fun d => by
      obtain ⟨s, hs⟩ := hD3 d; exact ⟨3 ^ s, pow_pos (by decide) s, hs⟩
    -- Key non-unimodular coinvariant surjectivity on `H¹(N3, D)`.
    have hD2 : HasTrivialPPrimaryCohomology 3 Q3 D 2 := by
      refine q3_h2_vanish_of_coinv D hDd hDt fun f => ?_
      let w : D := f.1 ![sig]
      -- Pick representative `(x, r0)` of `w` and level `k` where `q3Proj k` fixes `x`.
      let πD : Loc3 L →+ D := QuotientAddGroup.mk' S
      obtain ⟨u0, hu0w⟩ := QuotientAddGroup.mk'_surjective S w
      obtain ⟨⟨x, r0⟩, rfl⟩ := Quotient.exists_rep u0
      have hw_rep : πD (loc3Mk x r0) = w := hu0w
      change _ at f
      obtain ⟨k, hk⟩ := q3Sys.basis (hLd x) 1 (one_smul Q3 x)
      have hk_fix : ∀ h : Q3, q3Proj k h = (1 : Q3Mod k) → h • x = x := fun h hh =>
        by letI := q3Sys.grp k; exact hk h (by rwa [map_one])
      -- `3`-adic action `z3Act a d := ((a.1 s).val) • d` on elements annihilated by `3 ^ s`,
      -- specialized directly to `u⁻¹` where `exp4 (-(3 ^ k)) - 1 = 3 ^ (k + 1) * u`.
      obtain ⟨u, hu, hexp⟩ := exp4_neg_three_pow_sub_one k
      obtain ⟨uz, rfl⟩ := hu
      let uinv : Z3 := (uz⁻¹ : Z3ˣ).1
      let s : ℕ := r0 + (k + 1)
      let w' : D := πD (loc3Mk x s)
      have hw'_pow : (3 ^ (k + 1)) • w' = πD (loc3Mk x r0) := by
        dsimp [w', s]; rw [← map_nsmul, loc3Mk_nsmul]
        congr 1; exact Quotient.sound ⟨0, by
          simp only [add_zero, ← mul_nsmul, ← pow_add]; congr 2; ring⟩
      have hw'_kill : (3 ^ s) • w' = 0 := (QuotientAddGroup.eq_zero_iff _).2
        ⟨x, by dsimp; rw [loc3Mk_nsmul]; exact Quotient.sound ⟨0, by simp⟩⟩
      let d : D := ((uinv.1 s).val) • w'
      have hd_kill : (3 ^ s) • d = 0 := by dsimp [d]; rw [smul_comm, hw'_kill, smul_zero]
      -- Both `n3In (3 ^ k)` and `b3In (3 ^ k)` fix `w'` and `d`.
      have hw'_qfix : ∀ h : Q3, q3Proj k h = 1 → h • w' = w' := fun h hh => by
        dsimp [w']; change πD (loc3Mk (h • x) s) = πD (loc3Mk x s); rw [hk_fix h hh]
      have hd_qfix : ∀ h : Q3, q3Proj k h = 1 → h • d = d := fun h hh => by
        dsimp [d]; rw [smul_comm, hw'_qfix h hh]
      -- Build continuous `1`-cocycle `g0 ∈ Z¹(N3, D)` with `g0 ![sig] = d`.
      obtain ⟨g0f, hg0c, hg0_1⟩ := mz3_h1_of_elem (asN3_discrete hDd) hD3 d
      let g0 : Z1N3 D := ⟨g0f, hg0c⟩
      -- Set `g := ∑_{j < 3 ^ k} (z1ConjAct sig)^[j] g0`, so `z1ConjAct sig g - g = z1ConjAct (3^k) g0 - g0`.
      let iter : ℕ → Z1N3 D := fun j => (z1ConjAct (E := D) sig)^[j] g0
      let g : Z1N3 D := ∑ j ∈ range (3 ^ k), iter j
      have htel : z1ConjAct sig g - g = iter (3 ^ k) - g0 := by
        have hlin : ∀ a b : Z1N3 D, z1ConjAct sig (a + b) = z1ConjAct sig a + z1ConjAct sig b :=
          fun a b => Subtype.ext (funext fun y => by
            exact smul_add (b3In sig) (show D from a.1 _) (show D from b.1 _))
        have hsum : ∀ n : ℕ, z1ConjAct sig (∑ j ∈ range n, iter j) - ∑ j ∈ range n, iter j =
            iter n - g0 := fun n => by
          induction n with
          | zero =>
            simp only [range_zero, sum_empty, sub_zero, iter, Function.iterate_zero_apply, sub_self]
            exact Subtype.ext (funext fun y => (smul_zero (b3In sig) : b3In sig • (0 : D) = 0))
          | succ n ih =>
            rw [sum_range_succ, hlin,
              show z1ConjAct sig (∑ j ∈ range n, iter j) + z1ConjAct sig (iter n) -
                  (∑ j ∈ range n, iter j + iter n) =
                (z1ConjAct sig (∑ j ∈ range n, iter j) - ∑ j ∈ range n, iter j) +
                  (z1ConjAct sig (iter n) - iter n) by abel,
              ih, show z1ConjAct sig (iter n) = iter (n + 1) from
                (Function.iterate_succ_apply' _ n g0).symm]
            abel
        exact hsum (3 ^ k)
      have hiter_eq : ∀ j : ℕ, ∀ y : MZ3,
          (show D from (iter j).1 ![y]) =
            b3In (sig ^ j) • (show D from g0.1 ![show MZ3 from exp4 (-((j : ℕ) : Z3)) * (show Z3 from y)]) := by
        intro j; induction j with
        | zero =>
          intro y
          change (show D from g0.1 ![y]) = b3In (sig ^ 0) •
            (show D from g0.1 ![show MZ3 from exp4 (-((0 : ℕ) : Z3)) * (show Z3 from y)])
          rw [pow_zero, map_one, one_smul]
          have harg : (![y] : Fin 1 → MZ3) =
              ![show MZ3 from exp4 (-((0 : ℕ) : Z3)) * (show Z3 from y)] :=
            funext fun i => by
              fin_cases i; change (show Z3 from y) = exp4 (-((0 : ℕ) : Z3)) * (show Z3 from y)
              rw [Nat.cast_zero, neg_zero, exp4_zero, one_mul]
          rw [harg]
        | succ j ih =>
          intro y
          rw [show iter (j + 1) = z1ConjAct sig (iter j) from
            Function.iterate_succ_apply' _ j g0]
          change b3In sig • (show D from (iter j).1 ![show MZ3 from exp4 (-(show Z3 from sig)) * (show Z3 from y)]) = _
          rw [ih, ← mul_smul, ← map_mul, ← pow_succ']
          refine congr_arg (b3In (sig ^ (j + 1)) • ·) (congr_arg (fun t => (show D from g0.1 t)) ?_)
          funext i; fin_cases i
          change exp4 (-((j : ℕ) : Z3)) * (exp4 (-(show Z3 from sig)) * (show Z3 from y)) =
            exp4 (-(((j + 1 : ℕ) : Z3))) * (show Z3 from y)
          rw [← mul_assoc, ← exp4_add]; congr 2
          change -((j : ℕ) : Z3) + -(1 : Z3) = -(((j + 1 : ℕ) : Z3)); push_cast; ring
      -- Evaluate `(iter (3 ^ k) - g0).1 ![sig]` modulo `(n3In sig - 1) D`.
      refine ⟨g, ?_⟩
      change IsContCoboundary MZ3 (AsN3 D) 1 (z1ConjAct sig g - g - f).1
      refine (mz3_h1_coboundary_iff (asN3_discrete hDd) (z1ConjAct sig g - g - f).2).2 ?_
      have heval : (show D from (z1ConjAct sig g - g - f).1 ![sig]) =
          (show D from (iter (3 ^ k)).1 ![sig]) - d - πD (loc3Mk x r0) := by
        have h1 : (show D from (z1ConjAct sig g - g).1 ![sig]) =
            (show D from (iter (3 ^ k)).1 ![sig]) - (show D from g0.1 ![sig]) := by
          rw [htel]; rfl
        change (show D from (z1ConjAct sig g - g).1 ![sig]) - (show D from f.1 ![sig]) = _
        rw [h1, show (show D from g0.1 ![sig]) = d from hg0_1,
          show (show D from f.1 ![sig]) = w from rfl, hw_rep]
      change ∃ a : D, n3In sig • a - a = (show D from (z1ConjAct sig g - g - f).1 ![sig])
      rw [heval, hiter_eq (3 ^ k) sig]
      -- Evaluate `g0.1 ![exp4 (-3 ^ k)]` as a geometric sum `geomSum M d`.
      let α : Z3 := exp4 (-((3 ^ k : ℕ) : Z3))
      have hα_eq : α - 1 = (3 : Z3) ^ (k + 1) * (uz : Z3) := by
        simpa [α] using hexp
      -- Express `g0.1 ![α]` as `geomSum M d` where `M := (α.1 (k + s)).val`.
      obtain ⟨rg, hrg⟩ := pro3_factor_cochain mz3Sys g0.2.1
      let K : ℕ := max rg (k + s)
      let M : ℕ := (α.1 K).val
      let gMd : D := (show D from geomSum (A := AsN3 D) M (show AsN3 D from d))
      have hg0_α : (show D from g0.1 ![show MZ3 from α]) = gMd := by
        have h1 : g0.1 ![show MZ3 from α] = g0.1 ![sig ^ M] :=
          hrg (![show MZ3 from α] : Fin 1 → MZ3) (![sig ^ M] : Fin 1 → MZ3) fun i => by
            fin_cases i
            have hle : rg ≤ K := le_max_left _ _
            change α.1 rg = (show Z3 from sig ^ M).1 rg
            rw [← z3_compat_le α hle, ← z3_compat_le (show Z3 from sig ^ M) hle, mz3_nat_pow]
            change ZMod.castHom _ _ (α.1 K) = ZMod.castHom _ _ (M : ZMod (3 ^ K))
            rw [ZMod.natCast_zmod_val]
        have h2 : g0.1 ![show MZ3 from α] = geomSum (A := AsN3 D) M (show AsN3 D from d) := by
          rw [h1, mz3_cocycle_eq_geomSum g0.2, show g0.1 ![sig] = (show AsN3 D from d) from hg0_1]
        exact h2
      have hsig1 : (show MZ3 from exp4 (-((3 ^ k : ℕ) : Z3)) * (show Z3 from sig)) =
          (show MZ3 from α) := mul_one α
      rw [hsig1, hg0_α]
      -- `b3In (sig ^ (3 ^ k))` fixes every `(n3In sig ^ j) • d` because `q3Proj k (b3In (sig ^ (3 ^ k))) = 1`
      -- and `Q3_ker k = ker (q3Proj k)` is NORMAL in `Q3`.
      have hbk_ker : q3Proj k (b3In (sig ^ (3 ^ k))) = 1 := by
        apply Prod.ext
        · rfl
        · change (sig ^ (3 ^ k) : MZ3).1 k = 0
          rw [mz3_nat_pow]; change ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0
          exact ZMod.natCast_self _
      have hbk_geom : b3In (sig ^ (3 ^ k)) • gMd = gMd := by
        change b3In (sig ^ (3 ^ k)) • (∑ j ∈ range M, n3In (sig ^ j) • d) =
          ∑ j ∈ range M, n3In (sig ^ j) • d
        rw [smul_sum]; refine sum_congr rfl fun j _ => ?_
        letI := q3Sys.grp k
        let h' : Q3 := (n3In (sig ^ j))⁻¹ * b3In (sig ^ (3 ^ k)) * n3In (sig ^ j)
        have hh' : q3Proj k h' = 1 := by
          simp only [h', map_mul, map_inv, hbk_ker, mul_one, inv_mul_cancel]
        have := hd_qfix h' hh'
        dsimp [h'] at this
        rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
      rw [hbk_geom]
      -- Modulo `(n3In sig - 1) D`, `geomSum M d ≡ M • d`, so `geomSum M d - d ≡ (M - 1) • d`.
      have hmod_M : ∃ a : D, n3In sig • a - a = gMd - M • d := by
        have hsum : gMd - M • d = ∑ j ∈ range M, (n3In (sig ^ j) • d - d) := by
          change (∑ j ∈ range M, n3In (sig ^ j) • d) - M • d = _
          simp [sum_sub_distrib]
        rw [hsum]
        choose ca hca using fun j =>
          (smul_sub_mem_range (A := AsN3 D) j (show AsN3 D from d) :
            ∃ a : D, n3In sig • a - a = n3In (sig ^ j) • d - d)
        refine ⟨∑ j ∈ range M, (show D from ca j), ?_⟩
        rw [smul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => hca j
      -- Show `M • d - d = πD (loc3Mk x r0)` using `(M - 1) * (uinv.1 s).val ≡ 3 ^ (k + 1) [MOD 3 ^ s]`.
      have hM_mul : M • d - d = πD (loc3Mk x r0) := by
        have hcong : ((M : ZMod (3 ^ s)) - 1) * uinv.1 s = (3 : ZMod (3 ^ s)) ^ (k + 1) := by
          have hKs : s ≤ K := (Nat.le_add_left s k).trans (le_max_right _ _)
          have hMs : (M : ZMod (3 ^ s)) = α.1 s := by
            rw [← ZMod.natCast_mod, z3_val_mod α hKs, ZMod.natCast_zmod_val]
          rw [hMs]
          have h1 : α.1 s - 1 = ((3 : Z3) ^ (k + 1) * (uz : Z3)).1 s :=
            congr_arg (fun z : Z3 => z.1 s) hα_eq
          have h2 : ((uz : Z3) * uinv).1 s = 1 :=
            congr_arg (fun z : Z3 => z.1 s) (show (uz : Z3) * (↑(uz⁻¹) : Z3) = 1 by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
          change (α.1 s - 1) * uinv.1 s = _
          rw [h1]; change ((3 : ZMod (3 ^ s)) ^ (k + 1) * (uz : Z3).1 s) * uinv.1 s = _
          rw [mul_assoc]; change _ * (((uz : Z3) * uinv).1 s) = _; rw [h2, mul_one]
        have hMge1 : 1 ≤ M := by
          by_contra h0
          have hM0 : M = 0 := by omega
          have h1K : 1 ≤ K := (show 1 ≤ k + s by dsimp [s]; omega).trans (le_max_right _ _)
          have := z3_val_mod α h1K
          change M % 3 ^ 1 = (α.1 1).val at this
          rw [hM0, Nat.zero_mod, exp4_mod3] at this
          exact absurd this (by decide)
        have hmod_eq : ((M - 1) * (uinv.1 s).val) % 3 ^ s = 3 ^ (k + 1) % 3 ^ s := by
          have hcast : (((M - 1) * (uinv.1 s).val : ℕ) : ZMod (3 ^ s)) =
              ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ s)) := by
            push_cast [hMge1]
            rw [ZMod.natCast_zmod_val]; exact hcong
          have hv := congr_arg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
        have hnsmul_mod : ∀ n : ℕ, n • w' = (n % 3 ^ s) • w' := fun n => by
          have hkillq : (3 ^ s * (n / 3 ^ s)) • w' = 0 := by
            rw [mul_nsmul', smul_comm, hw'_kill, smul_zero]
          conv_lhs => rw [← Nat.div_add_mod n (3 ^ s), add_nsmul, hkillq, zero_add]
        have hsub : M • d - d = (M - 1) • d := by
          conv_lhs => rw [← Nat.sub_add_cancel hMge1, add_nsmul, one_nsmul, add_sub_cancel_right]
        rw [hsub]; dsimp [d]
        rw [← mul_nsmul', hnsmul_mod, hmod_eq, ← hnsmul_mod, hw'_pow]
      obtain ⟨a, ha⟩ := hmod_M
      refine ⟨a, ?_⟩
      rw [ha, ← hM_mul]; abel
    -- Deduce `H^3(Q3, L) = 0` from `H^2(Q3, D) = 0` and `H^*(Q3, Loc3 L) = 0`.
    intro f hf
    let πD : Loc3 L →+ D := QuotientAddGroup.mk' S
    have hloc_cb := loc3_acyclic_pro3 q3Sys hLd (f := loc3In L ∘ f)
      ⟨isContCochain_post hf.1 (loc3In L), by
        rw [cochainDiff_map (loc3In L) (fun _ _ => rfl), hf.2]; rfl⟩
    obtain ⟨u, hu, hdu⟩ := hloc_cb
    have hπuc : IsContCocycle Q3 D 2 (πD ∘ u) :=
      ⟨isContCochain_post hu πD, by
        rw [cochainDiff_map πD (fun _ _ => rfl), hdu]
        funext x; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨f x, rfl⟩⟩
    obtain ⟨d1, hd1, hdd1⟩ := hD2 (πD ∘ u) hπuc (pro3_coboundary_pow3 q3Sys hDd hπuc)
    choose σD hσD using (QuotientAddGroup.mk'_surjective S : Function.Surjective πD)
    let sd1 : (Fin 1 → Q3) → Loc3 L := σD ∘ d1
    have hsd1 : IsContCochain Q3 (Loc3 L) 1 sd1 := isContCochain_post hd1 σD
    have hker : ∀ x, ∃ l : L, loc3In L l = (u - cochainDiff 1 sd1) x := fun x =>
      (QuotientAddGroup.eq_zero_iff _).1 <| by
        have h1 := congr_fun (cochainDiff_map πD (fun _ _ => rfl) 1 sd1) x
        rw [show πD ∘ sd1 = d1 from funext fun y => hσD (d1 y), hdd1] at h1
        have h1' : πD (cochainDiff 1 sd1 x) = πD (u x) := h1.symm
        change πD (u x - cochainDiff 1 sd1 x) = 0; rw [map_sub, h1']; exact sub_self _
    choose l2 hl2 using hker
    refine ⟨l2, fun x => ?_, funext fun x => loc3In_inj hLtf ?_⟩
    · convert isContCochain_sub hu (isContCochain_cochainDiff (loc3_discrete hLd) hsd1) x using 1
      ext y; exact (loc3In_inj hLtf).eq_iff.symm.trans (by simp [hl2])
    · have := congr_fun (cochainDiff_map (loc3In L) (fun _ _ => rfl) 2 l2) x
      rw [show loc3In L ∘ l2 = u - cochainDiff 1 sd1 from funext hl2,
        cochainDiff_sub, cochainDiff_comp_zero, sub_zero, hdu] at this
      exact this.symm
  -- Step 3: Combine `H^3(Q3, T) = 0` and `H^3(Q3, L) = 0` to get `H^3(Q3, A) = 0`.
  intro f hf _
  let πL : A →+ L := QuotientAddGroup.mk' T
  obtain ⟨l2, hl2, hdl2⟩ := hL3 (πL ∘ f)
    ⟨isContCochain_post hf.1 πL, by rw [cochainDiff_map πL (fun _ _ => rfl), hf.2]; rfl⟩
  choose σL hσL using (QuotientAddGroup.mk'_surjective T : Function.Surjective πL)
  let sl2 : (Fin 2 → Q3) → A := σL ∘ l2
  have hsl2 : IsContCochain Q3 A 2 sl2 := isContCochain_post hl2 σL
  let f' : (Fin 3 → Q3) → A := f - cochainDiff 2 sl2
  have hf'm : ∀ x, f' x ∈ T := fun x => (QuotientAddGroup.eq_zero_iff _).1 <| by
    have h1 := congr_fun (cochainDiff_map πL (fun _ _ => rfl) 2 sl2) x
    rw [show πL ∘ sl2 = l2 from funext fun y => hσL (l2 y), hdl2] at h1
    have h1' : πL (cochainDiff 2 sl2 x) = πL (f x) := h1.symm
    change πL (f x - cochainDiff 2 sl2 x) = 0; rw [map_sub, h1']; exact sub_self _
  letI : DistribMulAction Q3 T :=
    { smul := fun g a => ⟨g • a.1, hTinv g a.1 a.2⟩
      one_smul := fun a => Subtype.ext (one_smul Q3 a.1)
      mul_smul := fun g1 g2 a => Subtype.ext (mul_smul g1 g2 a.1)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _) }
  have hTd : IsDiscreteGModule Q3 T := fun a => by
    convert hA a.1 using 1; ext g; exact Subtype.ext_iff
  have hTt : IsTorsionGroup T := fun a => by
    obtain ⟨m, p, h⟩ := a.2; exact ⟨m, p, Subtype.ext h⟩
  let ft : (Fin 3 → Q3) → T := fun x => ⟨f' x, hf'm x⟩
  have hftc : IsContCocycle Q3 T 3 ft :=
    ⟨fun x => by
        convert isContCochain_sub hf.1 (isContCochain_cochainDiff hA hsl2) x using 1
        ext y; exact Subtype.ext_iff,
      funext fun x => Subtype.ext <| by
        have : cochainDiff 3 f' x = 0 := by
          rw [cochainDiff_sub, hf.2, cochainDiff_comp_zero, sub_self]; rfl
        change (cochainDiff 3 ft x).1 = 0
        rw [← this]; dsimp [cochainDiff, ft]
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, AddSubmonoidClass.coe_finset_sum, neg_smul, one_smul, NegMemClass.coe_neg]; rfl⟩
  obtain ⟨t2, ht2, hdt2⟩ := q3_h3_torsion_trivial T hTd hTt ft hftc
    (pro3_coboundary_pow3 q3Sys hTd hftc)
  refine ⟨sl2 + fun y => (t2 y).1,
    isContCochain_add hsl2 (isContCochain_post ht2 Subtype.val), funext fun x => ?_⟩
  rw [cochainDiff_add]
  have ht2x : cochainDiff 2 (fun y => (t2 y).1) x = f' x := by
    have : (cochainDiff 2 t2 x).1 = f' x := congr_arg Subtype.val (congr_fun hdt2 x)
    rw [← this]; dsimp [cochainDiff]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, AddSubmonoidClass.coe_finset_sum, neg_smul, one_smul, NegMemClass.coe_neg]; rfl
  simp [Pi.add_apply, ht2x, f']

lemma scd3_Q3_le_two : strictCohomologicalDim 3 Q3 ≤ 2 := by
  refine csInf_le (OrderBot.bddBelow _) ?_
  intro q hq
  have hq3 : 3 ≤ q := by
    have : (2 : ℕ∞) < (q : ℕ∞) := hq
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq3
  induction d with
  | zero => exact fun A _ _ hA => q3_h3_all_trivial A hA
  | succ d ih =>
    intro A _ _ hA
    exact dim_shift (p := 3) (G := Q3) (A := A) hA
      (ih (by exact_mod_cast (show 2 < d + 3 by omega)) (by omega) (Coker hA) (coker_discrete hA))

lemma scd3_quot_le_two : strictCohomologicalDim 3 (G3 ⧸ H3) ≤ 2 := by
  rw [strictCohomologicalDim_congr 3 g3QuotEquiv g3QuotEquiv_cont g3QuotEquiv_symm_cont]
  exact scd3_Q3_le_two

lemma cd3_quot_ne_zero : cohomologicalDim 3 (G3 ⧸ H3) ≠ 0 := by
  rw [cohomologicalDim_congr 3 g3QuotEquiv g3QuotEquiv_cont g3QuotEquiv_symm_cont]
  exact cd3_Q3_ne_zero

/-! ## Section 6: `H⁴(G₃, ℤ)(3) ≠ 0` via explicit `3`-cocycle and unnormalized `3`-cycle -/

/-! Pairing of a function `F : H × H × H → M` against the explicit `3`-cycle `ζ_s` on `G3Mod s`,
and vanishing on every trivial-action `2`-coboundary `d² u`. -/
section Cycle

variable {M : Type} [AddCommGroup M]

def d2Triv {H : Type} [Mul H] (u : H → H → M) (g1 g2 g3 : H) : M :=
  u g2 g3 - u (g1 * g2) g3 + u g1 (g2 * g3) - u g1 g2

def pairPrism {H : Type} [Mul H] (e3 : H) (φ : H → H) (F : H → H → H → M) (g1 g2 : H) : M :=
  F g1 g2 e3 - F g1 e3 (φ g2) + F e3 (φ g1) (φ g2)

lemma pairPrism_d2 {H : Type} [Group H] (e3 : H) (φ : H → H)
    (hφ : ∀ g, g * e3 = e3 * φ g) (hφm : ∀ a b, φ (a * b) = φ a * φ b)
    (u : H → H → M) (a b : H) (hab : a * b = b * a) :
    pairPrism e3 φ (d2Triv u) a b - pairPrism e3 φ (d2Triv u) b a =
      (u (φ a) (φ b) - u (φ b) (φ a)) - (u a b - u b a) := by
  dsimp [pairPrism, d2Triv]
  have hba : b * a = a * b := hab.symm
  have hφba : φ b * φ a = φ a * φ b := by rw [← hφm, hba, hφm]
  simp only [← mul_assoc, hba, hφ a, hφ b, hφ (a * b), hφm]
  simp only [mul_assoc, hφ a, hφ b, hφba]
  abel

def pairK1 {H : Type} [Group H] (F : H → H → H → M) (a b : H) (m : ℕ) : M :=
  ∑ j ∈ Ico 1 m, (F (a ^ j) a b - F (a ^ j) b a + F b (a ^ j) a)

lemma pairK1_d2 {H : Type} [Group H] (u : H → H → M) (a b : H) (hab : a * b = b * a)
    {m : ℕ} (hm : 1 ≤ m) :
    pairK1 (d2Triv u) a b m = m • (u a b - u b a) - (u (a ^ m) b - u b (a ^ m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp [pairK1]
  | succ k ih =>
    have h1 : 1 ≤ 1 + k := by omega
    have hico : Ico 1 ((1 + k) + 1) = insert (1 + k) (Ico 1 (1 + k)) := by
      ext t; simp only [mem_Ico, mem_insert]; omega
    have hni : 1 + k ∉ Ico 1 (1 + k) := by simp
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pairK1, hico, sum_insert hni, add_comm]
    change pairK1 (d2Triv u) a b (1 + k) + _ = _
    rw [ih h1]; dsimp [d2Triv]
    have hcomm : a ^ (1 + k) * b = b * a ^ (1 + k) := (Commute.pow_left hab (1 + k)).eq
    have ha1 : a ^ (1 + k) * a = a ^ (1 + k + 1) := (pow_succ a (1 + k)).symm
    have hba : b * (a ^ (1 + k) * a) = b * a ^ (1 + k + 1) := by rw [ha1]
    have hba' : b * a ^ (1 + k) * a = b * a ^ (1 + k + 1) := by rw [mul_assoc, ha1]
    have ha1b : a ^ (1 + k) * b * a = b * a ^ (1 + k + 1) := by rw [hcomm, hba']
    simp only [ha1b, hba, hba', hcomm, ha1, hab, add_nsmul, one_nsmul]; abel

def pairK0 {H : Type} [Group H] (F : H → H → H → M) (a b : H) (m : ℕ) : M :=
  (F 1 a b - F 1 b a + F b 1 a) + pairK1 F a b m

lemma pairK0_d2 {H : Type} [Group H] (u : H → H → M) (a b : H) (hab : a * b = b * a)
    {m : ℕ} (hm : 1 ≤ m) (ham : a ^ m = 1) :
    pairK0 (d2Triv u) a b m = m • (u a b - u b a) := by
  rw [pairK0, pairK1_d2 u a b hab hm, ham]
  dsimp [d2Triv]; simp only [one_mul, mul_one, hab]; abel

/-- Explicit unnormalized `3`-cycle pairing `⟨F, ζ_s⟩` on `G3Mod s` (`s ≥ 1`). -/
def pairZeta (s : ℕ) (F : G3Mod s → G3Mod s → G3Mod s → M) : M :=
  let e1 : G3Mod s := g3m 1 0 0
  let e2 : G3Mod s := g3m 0 1 0
  let e3 : G3Mod s := g3m 0 0 1
  let hcop : Nat.Coprime 4 (3 ^ s) := (show Nat.Coprime 4 3 by decide).pow_right s
  let ainv : ℕ := (((ZMod.unitOfCoprime 4 hcop)⁻¹ : (ZMod (3 ^ s))ˣ) : ZMod (3 ^ s)).val
  let q : ℕ := (4 * ainv - 1) / 3 ^ s
  let φ : G3Mod s → G3Mod s := fun g => g3m (4 * g.1) ((ainv : ZMod (3 ^ s)) * g.2.1) 0
  (pairPrism e3 φ F e1 e2 - pairPrism e3 φ F e2 e1) +
    pairK1 F e1 (e2 ^ ainv) 4 - (4 : ℕ) • pairK1 F e2 e1 ainv - q • pairK0 F e1 e2 (3 ^ s)

lemma g3mod_e1_pow (s k : ℕ) : (g3m (r := s) 1 0 0) ^ k = g3m (k : ZMod (3 ^ s)) 0 0 := by
  induction k with
  | zero => exact g3mod_ext (by simp) rfl rfl
  | succ k ih => rw [pow_succ, ih]; exact g3mod_ext (by simp [Nat.cast_succ]) (by simp) (by simp)

lemma g3mod_e2_pow (s k : ℕ) : (g3m (r := s) 0 1 0) ^ k = g3m 0 (k : ZMod (3 ^ s)) 0 := by
  induction k with
  | zero => exact g3mod_ext rfl (by simp) rfl
  | succ k ih => rw [pow_succ, ih]; exact g3mod_ext (by simp) (by simp [Nat.cast_succ]) (by simp)

lemma g3mod_ab_comm (s : ℕ) (x1 y1 x2 y2 : ZMod (3 ^ s)) :
    g3m (r := s) x1 y1 0 * g3m x2 y2 0 = g3m x2 y2 0 * g3m x1 y1 0 :=
  g3mod_ext (by simp [add_comm]) (by simp [add_comm]) (by simp)

lemma pairZeta_d2 {s : ℕ} (hs : 1 ≤ s) (u : G3Mod s → G3Mod s → M) :
    pairZeta s (d2Triv u) = 0 := by
  have h1lt : 1 < 3 ^ s := one_lt_pow₀ (by decide) (by omega)
  let hcop : Nat.Coprime 4 (3 ^ s) := (show Nat.Coprime 4 3 by decide).pow_right s
  let u4 : (ZMod (3 ^ s))ˣ := ZMod.unitOfCoprime 4 hcop
  let ainv : ℕ := ((u4⁻¹ : (ZMod (3 ^ s))ˣ) : ZMod (3 ^ s)).val
  have hainv_cast : (ainv : ZMod (3 ^ s)) = ((u4⁻¹ : (ZMod (3 ^ s))ˣ) : ZMod (3 ^ s)) :=
    ZMod.natCast_zmod_val _
  have h4ainv : (4 : ZMod (3 ^ s)) * (ainv : ZMod (3 ^ s)) = 1 := by
    rw [hainv_cast]; exact Units.mul_inv u4
  have hainv_pos : 1 ≤ ainv := by
    by_contra h0
    have : ainv = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h4ainv
    haveI : Fact (1 < 3 ^ s) := ⟨h1lt⟩; exact zero_ne_one h4ainv
  have hmod1 : (4 * ainv) % 3 ^ s = 1 := by
    haveI : Fact (1 < 3 ^ s) := ⟨h1lt⟩
    have hv := congr_arg ZMod.val h4ainv
    have h4c : (4 : ZMod (3 ^ s)) * (ainv : ZMod (3 ^ s)) = ((4 * ainv : ℕ) : ZMod (3 ^ s)) := by push_cast; rfl
    rw [h4c, ZMod.val_natCast, ZMod.val_one] at hv
    exact hv
  let q : ℕ := (4 * ainv - 1) / 3 ^ s
  have h4eq : 4 * ainv = 1 + q * 3 ^ s := by
    have h1le : 1 ≤ 4 * ainv := by omega
    have hdm := Nat.div_add_mod (4 * ainv) (3 ^ s)
    rw [hmod1] at hdm
    have hsub : 4 * ainv - 1 = (4 * ainv / 3 ^ s) * 3 ^ s := by rw [mul_comm] at hdm; omega
    have hq : q = 4 * ainv / 3 ^ s := by
      change (4 * ainv - 1) / 3 ^ s = _; rw [hsub, Nat.mul_div_cancel _ (by omega)]
    rw [hq]; omega
  let e1 : G3Mod s := g3m 1 0 0
  let e2 : G3Mod s := g3m 0 1 0
  let e3 : G3Mod s := g3m 0 0 1
  let φ : G3Mod s → G3Mod s := fun g => g3m (4 * g.1) ((ainv : ZMod (3 ^ s)) * g.2.1) 0
  have hφ_sub : ∀ x y : ZMod (3 ^ s),
      g3m (r := s) x y 0 * e3 = e3 * φ (g3m (r := s) x y 0) := fun x y => by
    have h1val : (1 : ZMod (3 ^ s)).val = 1 := by
      haveI : Fact (1 < 3 ^ s) := ⟨h1lt⟩; exact ZMod.val_one _
    have h4inv : (4 : ZMod (3 ^ s)) ^ (-(1 : ZMod (3 ^ s))).val = (ainv : ZMod (3 ^ s)) := by
      have hm : (4 : ZMod (3 ^ s)) * (4 : ZMod (3 ^ s)) ^ (-(1 : ZMod (3 ^ s))).val = 1 := by
        rw [show (4 : ZMod (3 ^ s)) * (4 : ZMod (3 ^ s)) ^ (-(1 : ZMod (3 ^ s))).val =
          (4 : ZMod (3 ^ s)) ^ (1 + (-(1 : ZMod (3 ^ s))).val) by rw [pow_add, pow_one]]
        have hme : 1 + (-(1 : ZMod (3 ^ s))).val ≡ 0 [MOD 3 ^ s] := by
          rw [Nat.ModEq, Nat.zero_mod, ← h1val, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
        rw [four_pow_mod_eq s _ _ hme, pow_zero]
      calc (4 : ZMod (3 ^ s)) ^ (-(1 : ZMod (3 ^ s))).val
          = ((ainv : ZMod (3 ^ s)) * 4) * (4 : ZMod (3 ^ s)) ^ (-(1 : ZMod (3 ^ s))).val := by
            rw [mul_comm (ainv : ZMod (3 ^ s)) 4, h4ainv, one_mul]
        _ = (ainv : ZMod (3 ^ s)) := by rw [mul_assoc, hm, mul_one]
    refine g3mod_ext ?_ ?_ (by simp [e3, φ])
    · simp only [g3mod_mul_fst, g3m_fst, g3m_snd_snd, e3, φ, h4inv]
      rw [← mul_assoc, mul_comm (ainv : ZMod _), h4ainv]; ring
    · simp only [g3mod_mul_snd_fst, g3m_snd_fst, g3m_snd_snd, e3, φ, h1val, pow_one]
      rw [← mul_assoc, h4ainv]; ring
  -- Expand each piece of `pairZeta`.
  have hp : pairPrism e3 φ (d2Triv u) e1 e2 - pairPrism e3 φ (d2Triv u) e2 e1 =
      (u (e1 ^ 4) (e2 ^ ainv) - u (e2 ^ ainv) (e1 ^ 4)) - (u e1 e2 - u e2 e1) := by
    dsimp [pairPrism, d2Triv]
    have hc1 := hφ_sub 1 0; have hc2 := hφ_sub 0 1; have hc12 := hφ_sub 1 1
    have he12 : e1 * e2 = g3m (r := s) 1 1 0 := g3mod_ext (by simp [e1, e2]) (by simp [e1, e2]) (by simp [e1, e2])
    have he21 : e2 * e1 = g3m (r := s) 1 1 0 := (g3mod_ab_comm s 0 1 1 0).trans he12
    have hφ12 : φ (g3m (r := s) 1 1 0) = φ e1 * φ e2 :=
      g3mod_ext (by simp [φ, e1, e2]) (by simp [φ, e1, e2]) (by simp [φ])
    have hφ21 : φ (g3m (r := s) 1 1 0) = φ e2 * φ e1 := hφ12.trans (g3mod_ab_comm s _ _ _ _)
    have hφ1 : φ e1 = e1 ^ 4 := by rw [g3mod_e1_pow]; dsimp [φ, e1]; simp
    have hφ2 : φ e2 = e2 ^ ainv := by rw [g3mod_e2_pow]; dsimp [φ, e2]; simp
    change (u e2 e3 - u (e1 * e2) e3 + u e1 (e2 * e3) - u e1 e2 -
        (u e3 (φ e2) - u (e1 * e3) (φ e2) + u e1 (e3 * φ e2) - u e1 e3) +
        (u (φ e1) (φ e2) - u (e3 * φ e1) (φ e2) + u e3 (φ e1 * φ e2) - u e3 (φ e1))) -
      (u e1 e3 - u (e2 * e1) e3 + u e2 (e1 * e3) - u e2 e1 -
        (u e3 (φ e1) - u (e2 * e3) (φ e1) + u e2 (e3 * φ e1) - u e2 e3) +
        (u (φ e2) (φ e1) - u (e3 * φ e2) (φ e1) + u e3 (φ e2 * φ e1) - u e3 (φ e2))) = _
    have hφe : φ e2 * φ e1 = φ e1 * φ e2 := g3mod_ab_comm s _ _ _ _
    have hc1' : e1 * e3 = e3 * φ e1 := hc1
    have hc2' : e2 * e3 = e3 * φ e2 := hc2
    rw [he12, he21, hφe, ← hφ12, hc1', hc2', hφ1, hφ2]
    abel
  have hk1 : pairK1 (d2Triv u) e1 (e2 ^ ainv) 4 =
      (4 : ℕ) • (u e1 (e2 ^ ainv) - u (e2 ^ ainv) e1) -
        (u (e1 ^ 4) (e2 ^ ainv) - u (e2 ^ ainv) (e1 ^ 4)) :=
    pairK1_d2 u e1 (e2 ^ ainv) (by dsimp [e1, e2]; rw [g3mod_e2_pow]; exact g3mod_ab_comm s _ _ _ _) (by decide)
  have hk2 : pairK1 (d2Triv u) e2 e1 ainv =
      ainv • (u e2 e1 - u e1 e2) - (u (e2 ^ ainv) e1 - u e1 (e2 ^ ainv)) :=
    pairK1_d2 u e2 e1 (g3mod_ab_comm s _ _ _ _) hainv_pos
  have hk0 : pairK0 (d2Triv u) e1 e2 (3 ^ s) = (3 ^ s) • (u e1 e2 - u e2 e1) :=
    pairK0_d2 u e1 e2 (g3mod_ab_comm s _ _ _ _) (by omega)
      (by rw [g3mod_e1_pow, ZMod.natCast_self]; rfl)
  change (pairPrism e3 φ (d2Triv u) e1 e2 - pairPrism e3 φ (d2Triv u) e2 e1) +
    pairK1 (d2Triv u) e1 (e2 ^ ainv) 4 - (4 : ℕ) • pairK1 (d2Triv u) e2 e1 ainv -
    q • pairK0 (d2Triv u) e1 e2 (3 ^ s) = 0
  rw [hp, hk1, hk2, hk0, smul_sub, smul_sub, ← mul_nsmul', ← mul_nsmul',
    show u e2 e1 - u e1 e2 = -(u e1 e2 - u e2 e1) by abel,
    show u (e2 ^ ainv) e1 - u e1 (e2 ^ ainv) = -(u e1 (e2 ^ ainv) - u (e2 ^ ainv) e1) by abel,
    smul_neg, smul_neg, h4eq, add_nsmul, one_nsmul]
  abel

lemma pairZeta_eval {s : ℕ} (hs : 1 ≤ s) (F : G3Mod s → G3Mod s → G3Mod s → M)
    (hz0 : ∀ g1 g2 g3 : G3Mod s, g3.2.2 = 0 → F g1 g2 g3 = 0)
    (hx0 : ∀ g1 g2 g3 : G3Mod s, g1.1 = 0 → F g1 g2 g3 = 0) :
    pairZeta s F = F (1, 0, 0) (0, 1, 0) (0, 0, 1) := by
  have hk1_0 : ∀ (a b : G3Mod s) (m : ℕ), a.2.2 = 0 → b.2.2 = 0 → pairK1 F a b m = 0 :=
    fun a b m ha hb => sum_eq_zero fun j _ => by simp [hz0 _ _ _ ha, hz0 _ _ _ hb]
  have hk0_0 : ∀ (a b : G3Mod s) (m : ℕ), a.2.2 = 0 → b.2.2 = 0 → pairK0 F a b m = 0 :=
    fun a b m ha hb => by simp [pairK0, hz0 _ _ _ ha, hz0 _ _ _ hb, hk1_0 a b m ha hb]
  have hzx : ∀ g1 g2 g3 : G3Mod s, g3.2.2 = 0 ∨ g1.1 = 0 → F g1 g2 g3 = 0 := by
    rintro g1 g2 g3 (h | h); exacts [hz0 g1 g2 g3 h, hx0 g1 g2 g3 h]
  unfold pairZeta
  dsimp only
  rw [hk1_0 _ _ _ rfl (by rw [g3mod_e2_pow]; rfl), hk1_0 _ _ _ rfl rfl, hk0_0 _ _ _ rfl rfl]
  simp only [smul_zero, add_zero, sub_zero, pairPrism]
  rw [hx0 (g3m 0 0 1) _ _ rfl, hz0 _ _ (g3m _ _ 0) rfl, hz0 _ _ (g3m _ _ 0) rfl,
    hx0 (g3m 0 1 0) _ _ rfl, hx0 (g3m 0 0 1) _ _ rfl]
  simp only [add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  rfl
end Cycle

/-- `H⁴(G₃, ℤ)(3) ≠ 0`, so `¬ (strictCohomologicalDim 3 G3 ≤ 3)`. -/
lemma not_scd3_G3_le_three : ¬ (strictCohomologicalDim 3 G3 ≤ 3) := by
  intro hle
  -- Extract `HasTrivialPPrimaryCohomology 3 G3 ℤ 4` (with trivial `G3`-action on `ℤ`).
  have hmem : ∀ (A : Type) [AddCommGroup A] [DistribMulAction G3 A],
      IsDiscreteGModule G3 A → HasTrivialPPrimaryCohomology 3 G3 A 4 := by
    have hs := csInf_mem (s := {n : ℕ∞ | ∀ q : ℕ, n < (q : ℕ∞) →
      ∀ (A : Type) [AddCommGroup A] [DistribMulAction G3 A],
        IsDiscreteGModule G3 A → HasTrivialPPrimaryCohomology 3 G3 A q})
      ⟨⊤, fun q hq => absurd hq (not_lt_of_ge le_top)⟩
    exact fun A _ _ hA => hs 4 (lt_of_le_of_lt hle (by decide)) A hA
  letI : DistribMulAction G3 ℤ :=
    { smul := fun _ a => a
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  have hZd : IsDiscreteGModule G3 ℤ := fun _ => isOpen_iff_mem_nhds.2 fun _ _ => mem_of_superset univ_mem fun _ _ => rfl
  have hZtf : ∀ n : ℤ, ∀ m : ℕ, (3 ^ m) • n = 0 → n = 0 := fun n m h => by
    have : ((3 : ℤ) ^ m) * n = 0 := by simpa using h
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero m (by decide))
  let S : AddSubgroup (Loc3 ℤ) := (loc3In ℤ).range
  have hSinv : ∀ g : G3, ∀ u ∈ S, g • u ∈ S := by rintro g _ ⟨n, rfl⟩; exact ⟨n, rfl⟩
  let D := SubmodQuot S hSinv
  let πD : Loc3 ℤ →+ D := QuotientAddGroup.mk' S
  -- Explicit continuous `3`-cocycle `c1(g0, g1, g2) = (x0 mod 3)(y1 mod 3)(z2 mod 3) / 3 mod ℤ`.
  let c1 : (Fin 3 → G3) → D := fun x =>
    πD (loc3Mk (((x 0).1.1 1).val * ((x 1).2.1.1 1).val * ((x 2).2.2.1 1).val : ℤ) 1)
  have hmod3_mul : ∀ a b : G3,
      ((a * b).1.1 1 = a.1.1 1 + b.1.1 1) ∧
      ((a * b).2.1.1 1 = a.2.1.1 1 + b.2.1.1 1) ∧
      ((a * b).2.2.1 1 = a.2.2.1 1 + b.2.2.1 1) := fun a b =>
    ⟨by change a.1.1 1 + (exp4 (-a.2.2)).1 1 * b.1.1 1 = _; rw [exp4_mod3, one_mul],
     by change a.2.1.1 1 + (exp4 a.2.2).1 1 * b.2.1.1 1 = _; rw [exp4_mod3, one_mul], rfl⟩
  have hmk_mod3 : ∀ m n : ℕ, m % 3 = n % 3 → πD (loc3Mk (m : ℤ) 1) = πD (loc3Mk (n : ℤ) 1) :=
    fun m n h => by
      refine sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 ?_)
      have hdvd : (3 : ℤ) ∣ (m : ℤ) - (n : ℤ) := by omega
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      change loc3Mk k 0 = loc3Mk (m : ℤ) 1 - loc3Mk (n : ℤ) 1
      rw [sub_eq_add_neg]; refine Quotient.sound ⟨0, ?_⟩
      change (3 ^ (1 + 1 + 0)) • k =
        (3 ^ (0 + 0)) • ((3 ^ 1) • (m : ℤ) + (3 ^ 1) • (-(n : ℤ)))
      simp only [nsmul_eq_mul]; push_cast; linarith
  have hc1_cont : IsContCochain G3 D 3 c1 := isContCochain_iff.2 fun x =>
    ⟨⋂ i : Fin 3, (fun y : Fin 3 → G3 => y i) ⁻¹' {g | g3Proj 1 g = g3Proj 1 (x i)},
      isOpen_iInter_of_finite fun i =>
        (continuous_apply i).isOpen_preimage _ (g3Sys.open_proj 1 _),
      Set.mem_iInter.2 fun _ => rfl, fun y hy => by
        have h0 := Set.mem_iInter.1 hy 0
        have h1 := Set.mem_iInter.1 hy 1
        have h2 := Set.mem_iInter.1 hy 2
        change g3Proj 1 (y 0) = g3Proj 1 (x 0) at h0
        change g3Proj 1 (y 1) = g3Proj 1 (x 1) at h1
        change g3Proj 1 (y 2) = g3Proj 1 (x 2) at h2
        dsimp [c1]
        have h0' : (y 0).1.1 1 = (x 0).1.1 1 := congr_arg Prod.fst h0
        have h1' : (y 1).2.1.1 1 = (x 1).2.1.1 1 := congr_arg (Prod.fst ∘ Prod.snd) h1
        have h2' : (y 2).2.2.1 1 = (x 2).2.2.1 1 := congr_arg (Prod.snd ∘ Prod.snd) h2
        rw [h0', h1', h2']⟩
  have hmk_add : ∀ a b : ℤ, πD (loc3Mk (a + b) 1) = πD (loc3Mk a 1) + πD (loc3Mk b 1) :=
    fun a b => by
      rw [← map_add]; congr 1; refine Quotient.sound ⟨0, ?_⟩
      change (3 ^ (1 + 1 + 0)) • (a + b) = (3 ^ (1 + 0)) • ((3 ^ 1) • a + (3 ^ 1) • b)
      simp only [nsmul_eq_mul]; ring
  have hc1_diff : cochainDiff 3 c1 = 0 := funext fun x => by
    dsimp [cochainDiff]; rw [Fin.sum_univ_three]
    let a0 := ((x 0).1.1 1).val; let a1 := ((x 1).1.1 1).val
    let b1 := ((x 1).2.1.1 1).val; let b2 := ((x 2).2.1.1 1).val
    let d2 := ((x 2).2.2.1 1).val; let d3 := ((x 3).2.2.1 1).val
    have ht0 : c1 (fun j => x j.succ) = πD (loc3Mk ((a1 * b2 * d3 : ℕ) : ℤ) 1) := by
      dsimp [c1]
    have htf0 : c1 (faceTuple (0 : Fin 3) x) = πD (loc3Mk (((a0 + a1) * b2 * d3 : ℕ) : ℤ) 1) := by
      have : c1 (faceTuple (0 : Fin 3) x) =
          πD (loc3Mk ((((x 0 * x 1).1.1 1).val * b2 * d3 : ℕ) : ℤ) 1) := by
        dsimp [c1, faceTuple]
      rw [this]; refine hmk_mod3 _ _ ?_
      rw [(hmod3_mul (x 0) (x 1)).1, ZMod.val_add]
      change (((a0 + a1) % 3) * b2 * d3) % 3 = ((a0 + a1) * b2 * d3) % 3
      rw [Nat.mul_mod ((a0 + a1) % 3 * b2), Nat.mul_mod ((a0 + a1) % 3), Nat.mod_mod,
        ← Nat.mul_mod (a0 + a1), ← Nat.mul_mod ((a0 + a1) * b2)]
    have htf1 : c1 (faceTuple (1 : Fin 3) x) = πD (loc3Mk ((a0 * (b1 + b2) * d3 : ℕ) : ℤ) 1) := by
      have : c1 (faceTuple (1 : Fin 3) x) =
          πD (loc3Mk ((a0 * ((x 1 * x 2).2.1.1 1).val * d3 : ℕ) : ℤ) 1) := by
        dsimp [c1, faceTuple]
      rw [this]; refine hmk_mod3 _ _ ?_
      rw [(hmod3_mul (x 1) (x 2)).2.1, ZMod.val_add]
      simp only [pow_one]
      rw [Nat.mul_mod (a0 * _), Nat.mul_mod a0, Nat.mod_mod, ← Nat.mul_mod a0, ← Nat.mul_mod]
    have htf2 : c1 (faceTuple (2 : Fin 3) x) = πD (loc3Mk ((a0 * b1 * (d2 + d3) : ℕ) : ℤ) 1) := by
      have : c1 (faceTuple (2 : Fin 3) x) =
          πD (loc3Mk ((a0 * b1 * ((x 2 * x 3).2.2.1 1).val : ℕ) : ℤ) 1) := by
        dsimp [c1, faceTuple]
      rw [this]; refine hmk_mod3 _ _ ?_
      rw [(hmod3_mul (x 2) (x 3)).2.2, ZMod.val_add]
      simp only [pow_one]
      rw [Nat.mul_mod (a0 * b1), Nat.mod_mod, ← Nat.mul_mod]
    have htl : c1 (fun j => x j.castSucc) = πD (loc3Mk ((a0 * b1 * d2 : ℕ) : ℤ) 1) := by
      dsimp [c1]
    have htriv : x 0 • c1 (fun j => x j.succ) = c1 (fun j => x j.succ) :=
      Quotient.inductionOn' (c1 (fun j => x j.succ)) fun u =>
        congr_arg QuotientAddGroup.mk (Quotient.inductionOn u fun _ => rfl)
    rw [htriv, ht0, htf0, htf1, htf2, htl]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    simp only [add_mul, mul_add, hmk_add]; abel
  -- Apply connecting homomorphism of `0 → ℤ → Loc3 ℤ → D → 0` to `c1`.
  have h3c1 : IsContCoboundary G3 D 3 ((3 : ℕ) • c1) :=
    ⟨0, isContCochain_zero 2, by
      rw [cochainDiff_zero]; funext x; symm
      change 3 • c1 x = 0; dsimp [c1]
      rw [← map_nsmul, loc3_three_nsmul_mk]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩⟩
  obtain ⟨g4, hg4, hg4m, hg4ex⟩ := ses_exact_step hZd (loc3_discrete hZd) (loc3In ℤ) πD
    (fun _ _ => rfl) (fun _ _ => rfl) (loc3In_inj hZtf)
    (QuotientAddGroup.mk'_surjective S) (QuotientAddGroup.eq_zero_iff) ⟨hc1_cont, hc1_diff⟩
  have hg4_cb : IsContCoboundary G3 ℤ 4 g4 :=
    hmem ℤ hZd g4 hg4 ⟨1, by simpa [pow_one] using hg4m 3 h3c1⟩
  obtain ⟨w, hw, hπw⟩ := hg4ex hg4_cb
  -- Since `H³(G3, Loc3 ℤ) = 0`, `w = d² b0`, hence `c1 = πD ∘ w = d² (πD ∘ b0)`.
  obtain ⟨b0, hb0, hdb0⟩ := loc3_acyclic_pro3 g3Sys hZd hw
  let b : (Fin 2 → G3) → D := πD ∘ b0
  have hbc : IsContCochain G3 D 2 b := isContCochain_post hb0 πD
  have hdb : cochainDiff 2 b = c1 := by
    rw [cochainDiff_map πD (fun _ _ => rfl), hdb0, hπw]
  -- Factor `b` through some finite quotient `G3Mod s` (`s ≥ 1`) and pair with `ζ_s`.
  obtain ⟨r, hbfac⟩ := pro3_factor_cochain g3Sys hbc
  let s : ℕ := max r 1
  have hs1 : 1 ≤ s := le_max_right r 1
  choose sec hsec using g3Proj_surj s
  let u : G3Mod s → G3Mod s → D := fun g1 g2 => b ![sec g1, sec g2]
  let C1 : G3Mod s → G3Mod s → G3Mod s → D := fun g1 g2 g3 => c1 ![sec g1, sec g2, sec g3]
  have hdu : d2Triv u = C1 := by
    funext g1 g2 g3
    have := congr_fun hdb ![sec g1, sec g2, sec g3]
    dsimp [C1]; rw [← this]
    dsimp [cochainDiff, d2Triv, u]; rw [Fin.sum_univ_two]
    have htriv : ∀ d : D, sec g1 • d = d := fun d =>
      Quotient.inductionOn' d fun v => Quotient.inductionOn v fun _ => rfl
    have hbf : ∀ x y : Fin 2 → G3, (∀ i, g3Proj s (x i) = g3Proj s (y i)) → b x = b y :=
      fun x y hxy => hbfac x y fun i => g3Sys.mono (le_max_left r 1) _ _ (hxy i)
    have hf0 : b (faceTuple (0 : Fin 2) ![sec g1, sec g2, sec g3]) = b ![sec (g1 * g2), sec g3] :=
      hbf _ _ fun i => by fin_cases i <;> simp [faceTuple, map_mul, hsec]
    have hf1 : b (faceTuple (1 : Fin 2) ![sec g1, sec g2, sec g3]) = b ![sec g1, sec (g2 * g3)] :=
      hbf _ _ fun i => by fin_cases i <;> simp [faceTuple, map_mul, hsec]
    have hs' : b (fun j => (![sec g1, sec g2, sec g3] : Fin 3 → G3) j.succ) =
        b ![sec g2, sec g3] := congr_arg b (funext fun i => by fin_cases i <;> rfl)
    have hc' : b (fun j => (![sec g1, sec g2, sec g3] : Fin 3 → G3) j.castSucc) =
        b ![sec g1, sec g2] := congr_arg b (funext fun i => by fin_cases i <;> rfl)
    simp only [Matrix.cons_val_zero, htriv, hs', Fin.val_zero, Fin.val_one, hf0, hf1, hc']
    abel
  -- `0 = pairZeta s (d2Triv u) = pairZeta s C1 = πD (loc3Mk 1 1)`, contradiction since `¬ (3 ∣ 1)`.
  have h0 : pairZeta s C1 = 0 := by rw [← hdu]; exact pairZeta_d2 hs1 u
  have hproj1 : ∀ (g : G3Mod s),
      ((sec g).1.1 1 = ZMod.castHom (pow_dvd_pow 3 hs1) (ZMod 3) g.1) ∧
      ((sec g).2.1.1 1 = ZMod.castHom (pow_dvd_pow 3 hs1) (ZMod 3) g.2.1) ∧
      ((sec g).2.2.1 1 = ZMod.castHom (pow_dvd_pow 3 hs1) (ZMod 3) g.2.2) := fun g => by
    have h := hsec g
    have h1 : (sec g).1.1 s = g.1 := congr_arg Prod.fst h
    have h2 : (sec g).2.1.1 s = g.2.1 := congr_arg (Prod.fst ∘ Prod.snd) h
    have h3 : (sec g).2.2.1 s = g.2.2 := congr_arg (Prod.snd ∘ Prod.snd) h
    exact ⟨by rw [← z3_compat_le (sec g).1 hs1, h1]; rfl,
      by rw [← z3_compat_le (sec g).2.1 hs1, h2]; rfl,
      by rw [← z3_compat_le (sec g).2.2 hs1, h3]; rfl⟩
  have hev : pairZeta s C1 = πD (loc3Mk 1 1) := by
    rw [pairZeta_eval hs1 C1
      (fun g1 g2 g3 hz => by
        dsimp [C1, c1]; rw [(hproj1 g3).2.2, hz, map_zero, ZMod.val_zero]
        simp only [Nat.cast_zero, mul_zero]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨0,
          Quotient.sound ⟨0, by simp⟩⟩)
      (fun g1 g2 g3 hx => by
        dsimp [C1, c1]; rw [(hproj1 g1).1, hx, map_zero, ZMod.val_zero]
        simp only [Nat.cast_zero, zero_mul]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨0,
          Quotient.sound ⟨0, by simp⟩⟩)]
    dsimp [C1, c1]
    rw [(hproj1 (1, 0, 0)).1, (hproj1 (0, 1, 0)).2.1, (hproj1 (0, 0, 1)).2.2]
    change πD (loc3Mk (((ZMod.castHom _ (ZMod 3) 1).val : ℤ) *
      ((ZMod.castHom _ (ZMod 3) 1).val : ℤ) * ((ZMod.castHom _ (ZMod 3) 1).val : ℤ)) 1) = _
    simp only [map_one, show (1 : ZMod 3).val = 1 from rfl, Nat.cast_one, mul_one]
  rw [hev] at h0
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  obtain ⟨t, ht⟩ := Quotient.exact hn
  have heq : (3 : ℤ) ^ (1 + t) * n = 3 ^ t := by
    simpa [nsmul_eq_mul, mul_one] using ht
  have : (3 : ℤ) * n = 1 := mul_right_cancel₀ (pow_ne_zero t (by decide : (3 : ℤ) ≠ 0)) <| by
    calc (3 : ℤ) * n * 3 ^ t = 3 ^ (1 + t) * n := by rw [pow_add, pow_one]; ring
      _ = 1 * 3 ^ t := by rw [heq, one_mul]
  omega

end MO292653

open OMA.S_mo_292653 MO292653 in
/-- Disproof of MathOverflow 292653: at `p = 3`, the unimodular meta-abelian pro-`3` group
`G3 = (ℤ₃ × ℤ₃) ⋊_{(4⁻¹, 4)} ℤ₃` and closed normal subgroup `H3 = ℤ₃ × {0} ⋊ {0}` satisfy
`cd_3(G3 / H3) ≠ 0`, `scd_3(G3 / H3) ≤ 2`, and `cd_3(H3) ≤ 1`, while `¬ (scd_3(G3) ≤ 3)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292653.main) := by
  intro hmain
  have hineq := hmain 3 Nat.prime_three G3 isProfinite_G3 H3 isClosed_H3 cd3_quot_ne_zero
  exact not_scd3_G3_le_three
    (hineq.trans (show strictCohomologicalDim 3 (G3 ⧸ H3) + cohomologicalDim 3 H3 ≤ (2 : ℕ∞) + 1
      from add_le_add scd3_quot_le_two cd3_H3_le_one))
