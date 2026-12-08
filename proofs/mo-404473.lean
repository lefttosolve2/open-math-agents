import OMAStatements.S_mo_404473
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Proof of MathOverflow 404473

Establishes the exact comparison between the homological-filtration spectral sequence `E_r`, the
raw quantum-filtration spectral sequence `E'_r`, and the half-quantum-filtration spectral sequence
`E''_r` on every mod-2 bigraded Szabo-type complex `(C, {d_i}_{i=1}^n)` whose component `d_i` has
bidegree `(i, 2i - 2)` (arXiv:1010.4252v2, Section 6).

Every `d_i` shifts the `delta`-grading `c = q - 2h` by `-2`, splitting approximate cycles,
boundaries, and pages along `c : ℤ`. On each homogeneous slice `C_c`, the affine relations
`q = 2h + c` and `Int.ediv q 2 = h + Int.ediv c 2` yield exact equality of slice submodules,
bigraded differential isomorphisms `E_r ~= E'_{2r-2}` (`r >= 1`), vanishing odd differentials
`d'_{2r-3} = 0` with `E_r ~= E'_{2r-3}` (`r >= 2`), and verbatim `E_{i+1} ~= E''_i` (`i >= 0`).
Also verifies `d_r^2 = 0`, `H(E_r, d_r) ~= E_{r+1}`, the Khovanov homology anchor
`E_2 ~= E'_1 ~= H(C, d_1)`, stabilization to `H(C, delta_Sz)` on finite-support complexes, strict
failure `finrank E_3 < finrank E'_2` whenever `d_2 != 0` on a finite-dimensional complex, and an
explicit 2-dimensional odd-quantum-parity (knot parity) witness with `d_2 != 0`.
-/

namespace OMA.S_mo_404473.Proof

open scoped BigOperators DirectSum

universe u

private abbrev k := ZMod 2

private lemma ediv_two (x : ℤ) : Int.ediv x 2 = x / 2 := rfl

private noncomputable abbrev zmod2Field : Field (ZMod 2) :=
  { (inferInstance : CommRing (ZMod 2)) with
    inv := id
    inv_zero := rfl
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩
    mul_inv_cancel := fun a ha => by
      fin_cases a
      · exact False.elim (ha rfl)
      · rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

private lemma finite_homology {W : Type u} [AddCommGroup W] [Module k W]
    [Module.Finite k W] (f : W →ₗ[k] W) : Module.Finite k (Homology f) := by
  let _ : Field k := zmod2Field
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hfinK : Module.Finite k (LinearMap.ker f) :=
    Module.Finite.of_surjective (Submodule.projectionOnto _ L hL) fun y =>
      ⟨y.1, Submodule.projectionOnto_apply_left hL y⟩
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

private def liftQAddMon {M M₂ : Type u} [AddCommGroup M] [Module k M]
    [AddCommMonoid M₂] [Module k M₂] (p : Submodule k M) (f : M →ₗ[k] M₂)
    (h : p ≤ LinearMap.ker f) : (M ⧸ p) →ₗ[k] M₂ where
  toFun q := Quotient.liftOn' (s₁ := Submodule.quotientRel p) q f fun a b hab => by
    have hmk : (Submodule.Quotient.mk a : M ⧸ p) = Submodule.Quotient.mk b := Quotient.sound' hab
    have hsub : a - b ∈ p := (Submodule.Quotient.eq p).mp hmk
    have h0 : f (a - b) = 0 := LinearMap.mem_ker.mp (h hsub)
    have ha : a = b + (a - b) := by abel
    calc f a = f (b + (a - b)) := congrArg f ha
      _ = f b + f (a - b) := map_add f b (a - b)
      _ = f b := by rw [h0, add_zero]
  map_add' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun a b => map_add f a b
  map_smul' c q := Quotient.inductionOn' q fun a => map_smul f c a

private def quotEquivOfLinearEquiv {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (p : Submodule k A) (q : Submodule k B)
    (e : A ≃ₗ[k] B) (h : ∀ x : A, x ∈ p ↔ e x ∈ q) :
    (A ⧸ p) ≃ₗ[k] (B ⧸ q) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ p (q.mkQ.comp e.toLinearMap) fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact (h x).mp hx)
    (Submodule.liftQ q (p.mkQ.comp e.symm.toLinearMap) fun y hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact (h (e.symm y)).mpr (by simpa using hy))
    (by
      apply Submodule.linearMap_qext
      ext y
      simp)
    (by
      apply Submodule.linearMap_qext
      ext x
      simp)

private def pageCast {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (δ : V →ₗ[k] V) (r : ℕ) {p q : ℤ} (h : p = q) :
    Page F δ r p ≃ₗ[k] Page F δ r q := by
  subst h; exact LinearEquiv.refl k _

private lemma pageCast_mk {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (δ : V →ₗ[k] V) (r : ℕ) {p q : ℤ} (h : p = q)
    (x : cycles F δ r p) (y : cycles F δ r q) (hxy : x.1 = y.1) :
    pageCast F δ r h ((denom F δ r p).mkQ x) = (denom F δ r q).mkQ y := by
  subst h
  simp only [pageCast, LinearEquiv.refl_apply]
  exact congrArg (denom F δ r p).mkQ (Subtype.ext hxy)

private lemma lof_single {ι : Type*} [DecidableEq ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (a : ι) (v : M a) :
    DirectSum.lof k ι M a v = DFinsupp.single a v := rfl

private lemma lof_ne {ι : Type*} [DecidableEq ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {a b : ι} (v : M a) (h : b ≠ a) :
    (DirectSum.lof k ι M a v) b = 0 :=
  DFinsupp.single_eq_of_ne h

private lemma lof_eq {ι : Type*} [DecidableEq ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (a : ι) (v : M a) :
    (DirectSum.lof k ι M a v) a = v :=
  DFinsupp.single_eq_same

private lemma lof_cast {ι : Type*} [DecidableEq ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {a b : ι} (h : a = b) (v : M a) :
    DirectSum.lof k ι M a v = DirectSum.lof k ι M b (h ▸ v) := by
  subst h; rfl

private lemma shiftMap_apply_lof {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (i : ℕ) (f : ∀ h q : ℤ, C h q →ₗ[k] C (h + i) (q + (2 * (i : ℤ) - 2)))
    (p : ℤ × ℤ) (v : C p.1 p.2) :
    shiftMap C i f (DirectSum.lof k (ℤ × ℤ) (fun a => C a.1 a.2) p v) =
      DirectSum.lof k (ℤ × ℤ) (fun a => C a.1 a.2)
        (p.1 + i, p.2 + (2 * (i : ℤ) - 2)) (f p.1 p.2 v) := by
  simp [shiftMap]

private lemma lof_mem_coordSub {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (P : ℤ × ℤ → Prop) (a : ℤ × ℤ) (v : C a.1 a.2) (ha : P a) :
    DirectSum.lof k (ℤ × ℤ) (fun b => C b.1 b.2) a v ∈ coordSub C P := by
  intro b hb
  by_cases hba : b = a
  · simpa [hba] using ha
  · exact False.elim (hb (lof_ne (fun e => C e.1 e.2) v hba))

private lemma shiftMap_coord {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (i : ℕ) (f : ∀ h q : ℤ, C h q →ₗ[k] C (h + i) (q + (2 * (i : ℤ) - 2)))
    (x : Tot C) (b : ℤ × ℤ) (hb : shiftMap C i f x b ≠ 0) :
    ∃ a : ℤ × ℤ, x a ≠ 0 ∧ b = (a.1 + i, a.2 + (2 * (i : ℤ) - 2)) := by
  induction x using DFinsupp.induction with
  | h0 => simp at hb
  | ha a v y hya hv ih =>
    have hadd : shiftMap C i f (DFinsupp.single a v + y) b =
        shiftMap C i f (DFinsupp.single a v) b + shiftMap C i f y b := by
      rw [map_add, DFinsupp.add_apply]
    by_cases hyb : shiftMap C i f y b = 0
    · rw [hadd, hyb, add_zero] at hb
      rw [← lof_single (fun e => C e.1 e.2) a v, shiftMap_apply_lof] at hb
      by_cases hbe : b = (a.1 + i, a.2 + (2 * (i : ℤ) - 2))
      · refine ⟨a, ?_, hbe⟩
        rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hya, add_zero]
        exact hv
      · exact False.elim (hb (lof_ne (fun e => C e.1 e.2) _ hbe))
    · obtain ⟨a', ha', hba'⟩ := ih hyb
      refine ⟨a', ?_, hba'⟩
      rw [DFinsupp.add_apply]
      by_cases hae : a' = a
      · rw [hae] at ha'; exact False.elim (ha' hya)
      · rw [DFinsupp.single_eq_of_ne hae, zero_add]; exact ha'

private lemma totDiff_coord {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (d : (i : ℕ) → ∀ h q : ℤ, C h q →ₗ[k] C (h + i) (q + (2 * (i : ℤ) - 2)))
    (x : Tot C) (b : ℤ × ℤ) (hb : totDiff n C d x b ≠ 0) :
    ∃ i ∈ Finset.Icc 1 n, ∃ a : ℤ × ℤ,
      x a ≠ 0 ∧ b = (a.1 + i, a.2 + (2 * (i : ℤ) - 2)) := by
  have hsum : totDiff n C d x b = ∑ i ∈ Finset.Icc 1 n, shiftMap C i (d i) x b := by
    simp [totDiff, LinearMap.sum_apply]
  rw [hsum] at hb
  have hex : ∃ i ∈ Finset.Icc 1 n, shiftMap C i (d i) x b ≠ 0 := by
    by_contra hall
    apply hb
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hne
    exact hall ⟨i, hi, hne⟩
  obtain ⟨i, hi, hbi⟩ := hex
  obtain ⟨a, ha, hba⟩ := shiftMap_coord i (d i) x b hbi
  exact ⟨i, hi, a, ha, hba⟩

private lemma coordSub_mono {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {P Q : ℤ × ℤ → Prop} (h : ∀ a, P a → Q a) :
    coordSub C P ≤ coordSub C Q :=
  fun _ hx a ha => h a (hx a ha)

private lemma homFilt_anti {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    Antitone (homFilt C) :=
  fun _ _ hab => coordSub_mono fun _ ha => le_trans hab ha

private lemma quantFilt_anti {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    Antitone (quantFilt C) :=
  fun _ _ hab => coordSub_mono fun _ ha => le_trans hab ha

private lemma halfQuantFilt_anti {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    Antitone (halfQuantFilt C) :=
  fun _ _ hab => coordSub_mono fun _ ha => le_trans hab ha

private lemma totDiff_mem_homFilt_succ {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (p : ℤ) {x : Tot C} (hx : x ∈ homFilt C p) :
    totDiff n C S.d x ∈ homFilt C (p + 1) := by
  intro b hb
  obtain ⟨i, hi, a, ha, hba⟩ := totDiff_coord S.d x b hb
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hpa : p ≤ a.1 := hx a ha
  subst hba; dsimp only; omega

private lemma totDiff_mem_homFilt {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (p : ℤ) :
    (homFilt C p).map (totDiff n C S.d) ≤ homFilt C p := by
  rintro _ ⟨x, hx, rfl⟩
  exact homFilt_anti (by omega : p ≤ p + 1) (totDiff_mem_homFilt_succ S p hx)

private lemma totDiff_mem_quantFilt {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (s : ℤ) :
    (quantFilt C s).map (totDiff n C S.d) ≤ quantFilt C s := by
  rintro _ ⟨x, hx, rfl⟩ b hb
  obtain ⟨i, hi, a, ha, hba⟩ := totDiff_coord S.d x b hb
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hsa : s ≤ a.2 := hx a ha
  subst hba; dsimp only; omega

private lemma totDiff_mem_halfQuantFilt {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (t : ℤ) :
    (halfQuantFilt C t).map (totDiff n C S.d) ≤ halfQuantFilt C t := by
  rintro _ ⟨x, hx, rfl⟩ b hb
  obtain ⟨i, hi, a, ha, hba⟩ := totDiff_coord S.d x b hb
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hta : t ≤ Int.ediv a.2 2 := hx a ha
  subst hba; dsimp only; simp only [ediv_two] at hta ⊢; omega

private lemma totDiff_mem_deltaSub {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) {x : Tot C} (hx : x ∈ deltaSub C c) :
    totDiff n C S.d x ∈ deltaSub C (c - 2) := by
  intro b hb
  obtain ⟨i, _, a, ha, hba⟩ := totDiff_coord S.d x b hb
  have hca : a.2 - 2 * a.1 = c := hx a ha
  subst hba; dsimp only; omega

/-! ### Delta-grading projection and finite-support splitting -/

private def projDelta (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (c : ℤ) : Tot C →ₗ[k] Tot C :=
  DirectSum.toModule k (ℤ × ℤ) (Tot C) fun a =>
    if a.2 - 2 * a.1 = c then
      DirectSum.lof k (ℤ × ℤ) (fun b => C b.1 b.2) a
    else 0

private lemma projDelta_apply {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (c : ℤ) (x : Tot C) (a : ℤ × ℤ) :
    projDelta C c x a = if a.2 - 2 * a.1 = c then x a else 0 := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha b v y _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, ih,
      ← lof_single (fun e => C e.1 e.2) b v]
    simp only [projDelta, DirectSum.toModule_lof]
    by_cases hbc : b.2 - 2 * b.1 = c
    · simp only [hbc, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp [hbc]
      · rw [lof_ne (fun e => C e.1 e.2) v hab]; split_ifs <;> simp
    · simp only [hbc, ↓reduceIte, LinearMap.zero_apply, DFinsupp.zero_apply, zero_add]
      by_cases hab : a = b
      · subst hab; simp [hbc]
      · rw [lof_ne (fun e => C e.1 e.2) v hab, zero_add]

private lemma projDelta_mem_deltaSub {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (c : ℤ) (x : Tot C) : projDelta C c x ∈ deltaSub C c := by
  intro a ha
  rw [projDelta_apply] at ha
  by_cases hc : a.2 - 2 * a.1 = c
  · exact hc
  · simp [hc] at ha

private lemma projDelta_eq_self {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {c : ℤ} {x : Tot C} (hx : x ∈ deltaSub C c) :
    projDelta C c x = x := by
  ext a
  rw [projDelta_apply]
  by_cases h0 : x a = 0
  · split_ifs <;> simp [h0]
  · simp [hx a h0]

private lemma projDelta_eq_zero_of_ne {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {c c' : ℤ} (hne : c ≠ c') {x : Tot C} (hx : x ∈ deltaSub C c') :
    projDelta C c x = 0 := by
  ext a
  rw [projDelta_apply, DFinsupp.zero_apply]
  by_cases h0 : x a = 0
  · split_ifs <;> simp [h0]
  · have := hx a h0
    split_ifs with h
    · exact False.elim (hne (h.symm.trans this))
    · rfl

private lemma projDelta_mem_coordSub {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {P : ℤ × ℤ → Prop} (c : ℤ) {x : Tot C} (hx : x ∈ coordSub C P) :
    projDelta C c x ∈ coordSub C P := by
  intro a ha
  rw [projDelta_apply] at ha
  split_ifs at ha with h
  · exact hx a ha
  · exact False.elim (ha rfl)

private lemma projDelta_shiftMap {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (i : ℕ) (f : ∀ h q : ℤ, C h q →ₗ[k] C (h + i) (q + (2 * (i : ℤ) - 2))) (c : ℤ) :
    (projDelta C c).comp (shiftMap C i f) =
      (shiftMap C i f).comp (projDelta C (c + 2)) := by
  apply DirectSum.linearMap_ext
  intro a; ext v
  simp only [LinearMap.comp_apply, shiftMap_apply_lof, projDelta, DirectSum.toModule_lof]
  have hiff : (a.2 + (2 * (i : ℤ) - 2)) - 2 * (a.1 + i) = c ↔ a.2 - 2 * a.1 = c + 2 := by omega
  by_cases h : a.2 - 2 * a.1 = c + 2
  · simp [h, hiff.mpr h, shiftMap_apply_lof]
  · have h' : ¬ ((a.2 + (2 * (i : ℤ) - 2)) - 2 * (a.1 + i) = c) := fun e => h (hiff.mp e)
    simp [h, h']

private lemma projDelta_totDiff {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (x : Tot C) :
    projDelta C c (totDiff n C S.d x) = totDiff n C S.d (projDelta C (c + 2) x) := by
  simp only [totDiff, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (projDelta_shiftMap i (S.d i) c) x

private def splitDelta (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    Tot C →ₗ[k] ⨁ c : ℤ, deltaSub C c :=
  DirectSum.toModule k (ℤ × ℤ) (⨁ c : ℤ, deltaSub C c) fun a =>
    (DirectSum.lof k ℤ (fun c => deltaSub C c) (a.2 - 2 * a.1)).comp
      (LinearMap.codRestrict (deltaSub C (a.2 - 2 * a.1))
        (DirectSum.lof k (ℤ × ℤ) (fun b => C b.1 b.2) a)
        (fun v => lof_mem_coordSub _ a v rfl))

private lemma splitDelta_apply_val {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (x : Tot C) (c : ℤ) : (splitDelta C x c).1 = projDelta C c x := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha a v y _ _ ih =>
    rw [map_add, map_add, DFinsupp.add_apply, Submodule.coe_add, ih,
      ← lof_single (fun e => C e.1 e.2) a v]
    congr 1
    simp only [splitDelta, projDelta, DirectSum.toModule_lof, LinearMap.comp_apply]
    by_cases h : a.2 - 2 * a.1 = c
    · subst h; simp only [↓reduceIte]; rw [lof_eq]; rfl
    · simp only [h, ↓reduceIte, LinearMap.zero_apply]
      rw [lof_ne (fun e => deltaSub C e) _ (Ne.symm h)]; rfl

private lemma finite_support_projDelta {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (x : Tot C) : (Function.support fun c : ℤ => projDelta C c x).Finite := by
  refine (DFinsupp.finite_support (splitDelta C x)).subset ?_
  intro c hc h0
  apply hc
  change projDelta C c x = 0
  rw [← splitDelta_apply_val, h0]
  rfl

private lemma projDelta_sum_self {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (x : Tot C) (T : Finset ℤ)
    (hT : ∀ c : ℤ, projDelta C c x ≠ 0 → c ∈ T) :
    ∑ c ∈ T, projDelta C c x = x := by
  ext a
  rw [DFinsupp.finsetSum_apply]
  by_cases ha0 : x a = 0
  · rw [ha0]
    apply Finset.sum_eq_zero
    intro c _
    rw [projDelta_apply]
    split_ifs <;> simp [ha0]
  · have hmem : a.2 - 2 * a.1 ∈ T := by
      apply hT
      intro h0
      have := congrArg (fun f : Tot C => f a) h0
      rw [projDelta_apply, if_pos rfl, DFinsupp.zero_apply] at this
      exact ha0 this
    rw [Finset.sum_eq_single (a.2 - 2 * a.1)]
    · rw [projDelta_apply, if_pos rfl]
    · intro c _ hc; rw [projDelta_apply, if_neg (Ne.symm hc)]
    · intro hnm; exact False.elim (hnm hmem)

/-! ### Part (1): Generic spectral sequence identities -/

private lemma pageDiff_comp_pageDiff {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (δ : V →ₗ[k] V) (hδ2 : δ.comp δ = 0)
    (r : ℕ) (p : ℤ) :
    (pageDiff F δ hδ2 r (p + r)).comp (pageDiff F δ hδ2 r p) = 0 := by
  apply Submodule.linearMap_qext
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply, pageDiff]
  change (denom F δ r (p + r + r)).mkQ ⟨δ (δ x), _⟩ = 0
  have h0 : δ (δ x) = 0 := LinearMap.congr_fun hδ2 x
  have hz : (⟨δ (δ x), ⟨by rw [h0]; exact (F _).zero_mem,
      by rw [h0, map_zero]; exact (F _).zero_mem⟩⟩ : cycles F δ r (p + r + r)) = 0 :=
    Subtype.ext h0
  rw [hz, map_zero]

private lemma totalPageDiff_comp_self {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (δ : V →ₗ[k] V) (hδ2 : δ.comp δ = 0) (r : ℕ) :
    (totalPageDiff F δ hδ2 r).comp (totalPageDiff F δ hδ2 r) = 0 := by
  apply DirectSum.linearMap_ext
  intro p; ext z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, totalPageDiff, DirectSum.toModule_lof]
  have := LinearMap.congr_fun (pageDiff_comp_pageDiff F δ hδ2 r p) z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]

private lemma totalPageDiff_apply_coord {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (δ : V →ₗ[k] V) (hδ2 : δ.comp δ = 0)
    (r : ℕ) (x : TotalPage F δ r) (q : ℤ) :
    totalPageDiff F δ hδ2 r x q =
      pageCast F δ r (sub_add_cancel q (r : ℤ)) (pageDiff F δ hδ2 r (q - r) (x (q - r))) := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha p v y _ _ ih =>
    rw [map_add, DFinsupp.add_apply, ih, DFinsupp.add_apply, map_add, map_add]
    congr 1
    rw [← lof_single (Page F δ r) p v]
    simp only [totalPageDiff, DirectSum.toModule_lof, LinearMap.comp_apply]
    by_cases hp : p = q - r
    · subst hp
      rw [lof_eq]
      rw [lof_cast (Page F δ r) (sub_add_cancel q (r : ℤ)), lof_eq]
      have hpc : ∀ {a b : ℤ} (h : a = b) (x : Page F δ r a),
          h ▸ x = pageCast F δ r h x := by rintro a _ rfl x; rfl
      exact hpc (sub_add_cancel q (r : ℤ)) _
    · have hne : q ≠ p + (r : ℤ) := fun e => hp (by omega)
      rw [lof_ne (Page F δ r) _ hne, lof_ne (Page F δ r) _ (Ne.symm hp), map_zero, map_zero]

private lemma page_homology_step {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (hF : Antitone F)
    (δ : V →ₗ[k] V) (hδ2 : δ.comp δ = 0) (r : ℕ) (p : ℤ) :
    Nonempty (((LinearMap.ker (pageDiff F δ hδ2 r p)) ⧸
      ((LinearMap.range (pageDiff F δ hδ2 r (p - r))).map
        (pageCast F δ r (sub_add_cancel p (r : ℤ))).toLinearMap).comap
        (LinearMap.ker (pageDiff F δ hδ2 r p)).subtype) ≃ₗ[k]
      Page F δ (r + 1) p) := by
  have hdd : ∀ v : V, δ (δ v) = 0 := fun v => LinearMap.congr_fun hδ2 v
  let dOut := pageDiff F δ hδ2 r p
  let dIn := pageDiff F δ hδ2 r (p - r)
  let imSub : Submodule k (Page F δ r p) :=
    (LinearMap.range dIn).map (pageCast F δ r (sub_add_cancel p (r : ℤ))).toLinearMap
  let imSub' : Submodule k (LinearMap.ker dOut) := imSub.comap (LinearMap.ker dOut).subtype
  have hz_le : cycles F δ ((r + 1 : ℕ) : ℤ) p ≤ cycles F δ (r : ℤ) p := fun x hx =>
    ⟨hx.1, hF (by omega : p + (r : ℤ) ≤ p + ((r + 1 : ℕ) : ℤ)) hx.2⟩
  let toKer : cycles F δ ((r + 1 : ℕ) : ℤ) p →ₗ[k] LinearMap.ker dOut :=
    LinearMap.codRestrict (LinearMap.ker dOut)
      ((denom F δ r p).mkQ.comp (Submodule.inclusion hz_le))
      (fun ⟨x, hx⟩ => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, dOut, pageDiff]
        change (denom F δ r (p + r)).mkQ ⟨δ x, _⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap]
        apply Submodule.mem_sup_left
        refine ⟨?_, ?_⟩
        · have he : p + (r : ℤ) + 1 = p + ((r + 1 : ℕ) : ℤ) := by omega
          rw [he]; exact hx.2
        · show δ (δ x) ∈ _; rw [hdd x]; exact (F _).zero_mem)
  have hker_kill : denom F δ (r + 1) p ≤ LinearMap.ker (imSub'.mkQ.comp toKer) := by
    intro ⟨x, hx⟩ hmem
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rw [denom, Submodule.mem_comap] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    change (denom F δ r p).mkQ ⟨x, hz_le hx⟩ ∈ imSub
    have hvz : v ∈ cycles F δ (r : ℤ) p := ⟨hv.1, by
      obtain ⟨w, _, rfl⟩ := hv.2
      rw [hdd w]; exact (F _).zero_mem⟩
    have hsplit : (denom F δ r p).mkQ ⟨x, hz_le hx⟩ = (denom F δ r p).mkQ ⟨v, hvz⟩ := by
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        denom, Submodule.mem_comap]
      apply Submodule.mem_sup_left
      have hxv : x - v = u := by
        have := congrArg (· - v) huv.symm
        simpa using this
      change x - v ∈ _
      rw [hxv]
      exact ⟨hu.1, hF (by omega : p + 1 + ((r : ℤ) - 1) ≤ p + 1 + (((r + 1 : ℕ) : ℤ) - 1)) hu.2⟩
    rw [hsplit]
    obtain ⟨w, hw, hwx⟩ := hv.2
    have hwz : w ∈ cycles F δ (r : ℤ) (p - r) :=
      ⟨by have he : p - (r : ℤ) = p - (((r + 1 : ℕ) : ℤ) - 1) := by omega
          rw [he]; exact hw,
       by rw [sub_add_cancel, hwx]; exact hv.1⟩
    refine ⟨dIn ((denom F δ r (p - r)).mkQ ⟨w, hwz⟩), ⟨_, rfl⟩, ?_⟩
    exact pageCast_mk F δ r (sub_add_cancel p (r : ℤ)) _ _ hwx
  let invMap : Page F δ (r + 1) p →ₗ[k] LinearMap.ker dOut ⧸ imSub' :=
    Submodule.liftQ (denom F δ (r + 1) p) (imSub'.mkQ.comp toKer) hker_kill
  have hbij : Function.Bijective invMap := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with | _ x =>
      rcases x with ⟨x, hx⟩
      rw [LinearMap.mem_ker] at hq
      change imSub'.mkQ (toKer ⟨x, hx⟩) = 0 at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨_, ⟨y, rfl⟩, hyx⟩ := hq
      induction y using Submodule.Quotient.induction_on with | _ y =>
      rcases y with ⟨y, hy⟩
      have hdyz : δ y ∈ cycles F δ (r : ℤ) p :=
        ⟨by have h := hy.2; rw [sub_add_cancel] at h; exact h,
         by rw [hdd y]; exact (F _).zero_mem⟩
      have hcast : pageCast F δ r (sub_add_cancel p (r : ℤ))
          (dIn ((denom F δ r (p - r)).mkQ ⟨y, hy⟩)) = (denom F δ r p).mkQ ⟨δ y, hdyz⟩ :=
        pageCast_mk F δ r (sub_add_cancel p (r : ℤ)) _ _ rfl
      rw [LinearEquiv.coe_toLinearMap, ← Submodule.mkQ_apply, hcast] at hyx
      have hsub : (denom F δ r p).mkQ ⟨x - δ y, (cycles F δ r p).sub_mem (hz_le hx) hdyz⟩ = 0 := by
        have : (⟨x - δ y, _⟩ : cycles F δ r p) = ⟨x, hz_le hx⟩ - ⟨δ y, hdyz⟩ := rfl
        rw [this, map_sub, sub_eq_zero]; exact hyx.symm
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap] at hsub
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsub
      obtain ⟨w, hw, hvw⟩ := hv.2
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap]
      have hx_eq : u + δ (y + w) = x := by
        have h1 : u + v = x - δ y := huv
        rw [map_add, hvw]
        calc u + (δ y + v) = (u + v) + δ y := by abel
          _ = (x - δ y) + δ y := by rw [h1]
          _ = x := sub_add_cancel x (δ y)
      refine Submodule.mem_sup.mpr ⟨u, ?_, δ (y + w), ?_, hx_eq⟩
      · refine ⟨hu.1, ?_⟩
        have hdu : δ u = δ x := by
          have := congrArg δ hx_eq
          rw [map_add, hdd (y + w), add_zero] at this
          exact this
        rw [hdu]
        have he : p + 1 + (((r + 1 : ℕ) : ℤ) - 1) = p + ((r + 1 : ℕ) : ℤ) := by omega
        rw [he]; exact hx.2
      · refine ⟨?_, ⟨y + w, (F _).add_mem ?_ ?_, rfl⟩⟩
        · rw [eq_sub_of_add_eq' hx_eq]
          exact (F p).sub_mem hx.1 (hF (by omega : p ≤ p + 1) hu.1)
        · have he : p - (((r + 1 : ℕ) : ℤ) - 1) = p - (r : ℤ) := by omega
          rw [he]; exact hy.1
        · exact hF (by omega : p - (((r + 1 : ℕ) : ℤ) - 1) ≤ p - ((r : ℤ) - 1)) hw
    · intro q
      induction q using Submodule.Quotient.induction_on with | _ z =>
      rcases z with ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with | _ x =>
      rcases x with ⟨x, hx⟩
      rw [LinearMap.mem_ker] at hz
      change (denom F δ r (p + r)).mkQ ⟨δ x, _⟩ = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap] at hz
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hz
      obtain ⟨y, hy, hyv⟩ := hv.2
      have hyp1 : y ∈ F (p + 1) := by
        have he : p + 1 = p + (r : ℤ) - ((r : ℤ) - 1) := by omega
        rw [he]; exact hy
      have hxy : x - y ∈ cycles F δ ((r + 1 : ℕ) : ℤ) p := by
        refine ⟨(F p).sub_mem hx.1 (hF (by omega : p ≤ p + 1) hyp1), ?_⟩
        rw [map_sub, hyv]
        have hdu : δ x - v = u := sub_eq_of_eq_add huv.symm
        rw [hdu]
        have he : p + ((r + 1 : ℕ) : ℤ) = p + (r : ℤ) + 1 := by omega
        rw [he]; exact hu.1
      refine ⟨(denom F δ (r + 1) p).mkQ ⟨x - y, hxy⟩, ?_⟩
      change imSub'.mkQ (toKer ⟨x - y, hxy⟩) = imSub'.mkQ ⟨(denom F δ r p).mkQ ⟨x, hx⟩, _⟩
      apply congrArg imSub'.mkQ
      apply Subtype.ext
      change (denom F δ r p).mkQ ⟨x - y, hz_le hxy⟩ = (denom F δ r p).mkQ ⟨x, hx⟩
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        denom, Submodule.mem_comap]
      apply Submodule.mem_sup_left
      change (x - y) - x ∈ _
      rw [show (x - y) - x = -y by abel]
      refine ⟨(F (p + 1)).neg_mem hyp1, ?_⟩
      rw [map_neg, hyv]
      have he : p + 1 + ((r : ℤ) - 1) = p + (r : ℤ) := by omega
      rw [he]; exact (F (p + r)).neg_mem hv.1
  exact ⟨(LinearEquiv.ofBijective invMap hbij).symm⟩

private lemma totalPage_homology_equiv {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (hF : Antitone F)
    (δ : V →ₗ[k] V) (hδ2 : δ.comp δ = 0) (r : ℕ) :
    Nonempty (PageHomology F δ hδ2 r ≃ₗ[k] TotalPage F δ (r + 1)) := by
  let instG : AddCommGroup (TotalPage F δ r) := inferInstance
  let instM : Module k (TotalPage F δ r) := inferInstance
  let d : @LinearMap k k _ _ (RingHom.id k) (TotalPage F δ r) (TotalPage F δ r)
      instG.toAddCommMonoid instG.toAddCommMonoid instM instM :=
    totalPageDiff F δ hδ2 r
  let K : Submodule k (TotalPage F δ r) :=
    @LinearMap.ker k k (TotalPage F δ r) (TotalPage F δ r) _ _
      instG.toAddCommMonoid instG.toAddCommMonoid instM instM (RingHom.id k) d
  let imR : Submodule k (TotalPage F δ r) :=
    @LinearMap.range k k (TotalPage F δ r) (TotalPage F δ r) _ _
      instG.toAddCommMonoid instG.toAddCommMonoid instM instM (RingHom.id k) _ d
  let _ : AddCommGroup K := @Submodule.addCommGroup k (TotalPage F δ r) _ instG instM K
  let eP (p : ℤ) := Classical.choice (page_homology_step F hF δ hδ2 r p)
  have hker_coord : ∀ (x : K) (p : ℤ),
      x.1 p ∈ LinearMap.ker (pageDiff F δ hδ2 r p) := by
    intro ⟨x, hx⟩ p
    have hx' : totalPageDiff F δ hδ2 r x = 0 := hx
    rw [LinearMap.mem_ker]
    have hc := congrArg (fun f : TotalPage F δ r => f (p + r)) hx'
    rw [DFinsupp.zero_apply, totalPageDiff_apply_coord] at hc
    have h0 := (pageCast F δ r (sub_add_cancel (p + r) (r : ℤ))).injective
      (hc.trans (map_zero _).symm)
    have hpr : p + (r : ℤ) - (r : ℤ) = p := add_sub_cancel_right p (r : ℤ)
    revert h0; rw [hpr]; intro h0; exact h0
  let coordSub (p : ℤ) : K →ₗ[k] LinearMap.ker (pageDiff F δ hδ2 r p) :=
    { toFun := fun x => ⟨x.1 p, hker_coord x p⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coordMap (p : ℤ) : K →ₗ[k] Page F δ (r + 1) p :=
    (eP p).toLinearMap.comp ((Submodule.mkQ _).comp (coordSub p))
  have hcoord0 : ∀ (x : K) (p : ℤ), x.1 p = 0 → coordMap p x = 0 := by
    intro x p h0
    change (eP p) (Submodule.mkQ _ ⟨x.1 p, hker_coord x p⟩) = 0
    have hz : (⟨x.1 p, hker_coord x p⟩ : LinearMap.ker (pageDiff F δ hδ2 r p)) = 0 :=
      Subtype.ext h0
    rw [hz, map_zero, map_zero]
  let rawFun : K → TotalPage F δ (r + 1) := fun x =>
    ∑ p ∈ (DFinsupp.finite_support x.1).toFinset,
      DirectSum.lof k ℤ (Page F δ (r + 1)) p (coordMap p x)
  have hraw : ∀ (x : K) (q : ℤ), rawFun x q = coordMap q x := by
    intro x q
    dsimp only [rawFun]
    rw [DFinsupp.finsetSum_apply]
    by_cases hq : q ∈ (DFinsupp.finite_support x.1).toFinset
    · rw [Finset.sum_eq_single q]
      · exact lof_eq (Page F δ (r + 1)) q _
      · intro p _ hpq; exact lof_ne (Page F δ (r + 1)) _ (Ne.symm hpq)
      · intro hnm; exact False.elim (hnm hq)
    · have hx0 : x.1 q = 0 := by
        by_contra hne; exact hq ((Set.Finite.mem_toFinset _).mpr hne)
      rw [hcoord0 x q hx0]
      exact Finset.sum_eq_zero fun p hp =>
        lof_ne (Page F δ (r + 1)) (coordMap p x) fun e => hq (e ▸ hp)
  let rawFwd : K →ₗ[k] TotalPage F δ (r + 1) :=
    { toFun := rawFun
      map_add' := fun x y => by
        ext p; change rawFun (x + y) p = rawFun x p + rawFun y p
        rw [hraw, hraw, hraw, map_add]
      map_smul' := fun c x => by
        ext p; change rawFun (c • x) p = c • rawFun x p
        rw [hraw, hraw, map_smul] }
  let B : Submodule k K := imR.comap K.subtype
  have hkill : B ≤ LinearMap.ker rawFwd := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [LinearMap.mem_ker]; ext p
    rw [show rawFwd ⟨x, hx⟩ p = coordMap p ⟨x, hx⟩ from hraw ⟨x, hx⟩ p, DFinsupp.zero_apply]
    change (eP p) (Submodule.mkQ _ ⟨x p, hker_coord ⟨x, hx⟩ p⟩) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
    refine ⟨pageDiff F δ hδ2 r (p - r) (y (p - r)), ⟨y (p - r), rfl⟩, ?_⟩
    have hxy : totalPageDiff F δ hδ2 r y p = x p :=
      congrArg (fun f : TotalPage F δ r => f p) hy
    change pageCast F δ r (sub_add_cancel p (r : ℤ))
      (pageDiff F δ hδ2 r (p - r) (y (p - r))) = x p
    rw [← hxy, totalPageDiff_apply_coord]
  let fwd : (K ⧸ B) →ₗ[k] TotalPage F δ (r + 1) := liftQAddMon B rawFwd hkill
  let bwdIn (p : ℤ) : LinearMap.ker (pageDiff F δ hδ2 r p) →ₗ[k] K :=
    { toFun := fun z => ⟨DirectSum.lof k ℤ (Page F δ r) p z.1, by
        change totalPageDiff F δ hδ2 r (DirectSum.lof k ℤ (Page F δ r) p z.1) = 0
        simp only [totalPageDiff, DirectSum.toModule_lof, LinearMap.comp_apply]
        rw [z.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let bwd : TotalPage F δ (r + 1) →ₗ[k] (K ⧸ B) :=
    DirectSum.toModule k ℤ (K ⧸ B) fun p =>
      (Submodule.liftQ _ ((Submodule.mkQ B).comp (bwdIn p))
        (fun z hz => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          obtain ⟨_, ⟨w, rfl⟩, hwz⟩ := hz
          refine ⟨DirectSum.lof k ℤ (Page F δ r) (p - r) w, ?_⟩
          change totalPageDiff F δ hδ2 r (DirectSum.lof k ℤ (Page F δ r) (p - r) w) =
            DirectSum.lof k ℤ (Page F δ r) p z.1
          simp only [totalPageDiff, DirectSum.toModule_lof, LinearMap.comp_apply]
          ext q
          by_cases hqp : q = p
          · subst hqp
            rw [lof_eq, lof_cast (Page F δ r) (sub_add_cancel q (r : ℤ)), lof_eq]
            have hrec : pageCast F δ r (sub_add_cancel q (r : ℤ))
                (pageDiff F δ hδ2 r (q - r) w) = z.1 := hwz
            rw [← hrec]
            have hpc : ∀ {a b : ℤ} (h : a = b) (u : Page F δ r a),
                h ▸ u = pageCast F δ r h u := by rintro a _ rfl u; rfl
            exact hpc (sub_add_cancel q (r : ℤ)) _
          · have hne : q ≠ p - (r : ℤ) + (r : ℤ) := by rw [sub_add_cancel]; exact hqp
            rw [lof_ne (Page F δ r) _ hne, lof_ne (Page F δ r) _ hqp])).comp
        (eP p).symm.toLinearMap
  have hfb : fwd.comp bwd = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro p; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, DirectSum.toModule_lof]
    generalize hq : (eP p).symm v = q
    have hv : eP p q = v := by rw [← hq, LinearEquiv.apply_symm_apply]
    induction q using Submodule.Quotient.induction_on with | _ z =>
    ext q'
    change rawFun (bwdIn p z) q' = _
    rw [hraw]
    by_cases hqp : q' = p
    · subst hqp
      rw [lof_eq]
      change (eP q') (Submodule.mkQ _ ⟨(DirectSum.lof k ℤ (Page F δ r) q' z.1) q', _⟩) = v
      have : (⟨(DirectSum.lof k ℤ (Page F δ r) q' z.1) q',
          hker_coord (bwdIn q' z) q'⟩ : LinearMap.ker (pageDiff F δ hδ2 r q')) = z :=
        Subtype.ext (lof_eq (Page F δ r) q' z.1)
      rw [this]; exact hv
    · rw [lof_ne (Page F δ (r + 1)) v hqp]
      change (eP q') (Submodule.mkQ _ ⟨(DirectSum.lof k ℤ (Page F δ r) p z.1) q', _⟩) = 0
      have : (⟨(DirectSum.lof k ℤ (Page F δ r) p z.1) q',
          hker_coord (bwdIn p z) q'⟩ : LinearMap.ker (pageDiff F δ hδ2 r q')) = 0 :=
        Subtype.ext (lof_ne (Page F δ r) z.1 hqp)
      rw [this, map_zero, map_zero]
  have hbf : ∀ q : K ⧸ B, bwd (fwd q) = q := by
    intro q
    induction q using Submodule.Quotient.induction_on with | _ xk =>
    rcases xk with ⟨x, hx⟩
    change bwd (rawFun ⟨x, hx⟩) = Submodule.mkQ B ⟨x, hx⟩
    dsimp only [rawFun]
    rw [map_sum]
    have hterm : ∀ p ∈ (DFinsupp.finite_support x).toFinset,
        bwd (DirectSum.lof k ℤ (Page F δ (r + 1)) p (coordMap p ⟨x, hx⟩)) =
          Submodule.mkQ B (bwdIn p (coordSub p ⟨x, hx⟩)) := by
      intro p _
      simp only [bwd, DirectSum.toModule_lof, LinearMap.comp_apply, coordMap,
        LinearEquiv.coe_toLinearMap]
      rw [LinearEquiv.symm_apply_apply]; rfl
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    apply congrArg (Submodule.mkQ B)
    apply Subtype.ext; ext q'
    have hcoe : (∑ p ∈ (DFinsupp.finite_support x).toFinset,
        bwdIn p (coordSub p ⟨x, hx⟩)).1 =
      ∑ p ∈ (DFinsupp.finite_support x).toFinset,
        DirectSum.lof k ℤ (Page F δ r) p (x p) :=
      @AddSubmonoidClass.coe_finsetSum _ _ _ _ _ _ _
        (fun p => bwdIn p (coordSub p ⟨x, hx⟩)) _
    rw [hcoe, DFinsupp.finsetSum_apply]
    by_cases hq : q' ∈ (DFinsupp.finite_support x).toFinset
    · rw [Finset.sum_eq_single q']
      · exact lof_eq (Page F δ r) q' (x q')
      · intro p _ hpq; exact lof_ne (Page F δ r) (x p) (Ne.symm hpq)
      · intro hnm; exact False.elim (hnm hq)
    · have hx0 : x q' = 0 := by
        by_contra hne; exact hq ((Set.Finite.mem_toFinset _).mpr hne)
      rw [hx0]
      exact Finset.sum_eq_zero fun p hp =>
        lof_ne (Page F δ r) (x p) (fun e => hq (e ▸ hp))
  exact ⟨{
    toLinearMap := fwd
    invFun := bwd
    left_inv := hbf
    right_inv := LinearMap.congr_fun hfb }⟩

/-! ### Delta-sliced page modules -/

private def cyclesD {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c r p : ℤ) :
    Submodule k (Tot C) :=
  cycles F (totDiff n C S.d) r p ⊓ deltaSub C c

private def boundariesD {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c r p : ℤ) :
    Submodule k (Tot C) :=
  boundaries F (totDiff n C S.d) r p ⊓ deltaSub C c

private def denomD {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) :
    Submodule k (cyclesD F S c r p) :=
  (cyclesD F S c ((r : ℤ) - 1) (p + 1) ⊔ boundariesD F S c ((r : ℤ) - 1) p).comap
    (cyclesD F S c r p).subtype

private abbrev SlicePage {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) : Type u :=
  cyclesD F S c r p ⧸ denomD F S c r p

private def slicePageCast {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ) {p q : ℤ} (h : p = q) :
    SlicePage F S c r p ≃ₗ[k] SlicePage F S c r q := by
  subst h; exact LinearEquiv.refl k _

private lemma projDelta_mem_cycles {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c r p : ℤ) {x : Tot C}
    (hx : x ∈ cycles F (totDiff n C S.d) r p) :
    projDelta C c x ∈ cyclesD F S c r p := by
  refine ⟨⟨hFp p c x hx.1, ?_⟩, projDelta_mem_deltaSub c x⟩
  have h := hFp (p + r) (c - 2) (totDiff n C S.d x) hx.2
  rw [projDelta_totDiff] at h
  have hc : c - 2 + 2 = c := by omega
  rw [hc] at h; exact h

private lemma projDelta_mem_boundaries {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c r p : ℤ) {x : Tot C}
    (hx : x ∈ boundaries F (totDiff n C S.d) r p) :
    projDelta C c x ∈ boundariesD F S c r p := by
  refine ⟨⟨hFp p c x hx.1, ?_⟩, projDelta_mem_deltaSub c x⟩
  obtain ⟨y, hy, rfl⟩ := hx.2
  exact ⟨projDelta C (c + 2) y, hFp (p - r) (c + 2) y hy, (projDelta_totDiff S c y).symm⟩

private lemma mem_boundariesD_iff {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c r p : ℤ) (x : Tot C) :
    x ∈ boundariesD F S c r p ↔
      x ∈ F p ∧ x ∈ deltaSub C c ∧
        ∃ y, y ∈ F (p - r) ∧ y ∈ deltaSub C (c + 2) ∧ totDiff n C S.d y = x := by
  constructor
  · intro hx
    refine ⟨hx.1.1, hx.2, ?_⟩
    obtain ⟨y, hy, hyx⟩ := hx.1.2
    refine ⟨projDelta C (c + 2) y, hFp (p - r) (c + 2) y hy, projDelta_mem_deltaSub _ y, ?_⟩
    rw [← projDelta_totDiff, hyx, projDelta_eq_self hx.2]
  · rintro ⟨hxp, hxc, y, hyp, _, rfl⟩
    exact ⟨⟨hxp, ⟨y, hyp, rfl⟩⟩, hxc⟩

private def sliceToPage {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) :
    SlicePage F S c r p →ₗ[k] Page F (totDiff n C S.d) r p :=
  Submodule.liftQ (denomD F S c r p)
    ((denom F (totDiff n C S.d) r p).mkQ.comp (Submodule.inclusion inf_le_left))
    (fun ⟨x, hx⟩ hmem => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap]
      rw [denomD, Submodule.mem_comap] at hmem
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
      exact Submodule.mem_sup.mpr ⟨u, hu.1, v, hv.1, huv⟩)

private def pageToSlice {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) :
    Page F (totDiff n C S.d) r p →ₗ[k] SlicePage F S c r p :=
  Submodule.liftQ (denom F (totDiff n C S.d) r p)
    ((denomD F S c r p).mkQ.comp
      (LinearMap.codRestrict (cyclesD F S c r p)
        ((projDelta C c).comp (cycles F (totDiff n C S.d) r p).subtype)
        (fun x => projDelta_mem_cycles hFp S c r p x.2)))
    (fun ⟨x, _⟩ hmem => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, denomD, Submodule.mem_comap]
      rw [denom, Submodule.mem_comap] at hmem
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
      change u + v = x at huv
      change projDelta C c x ∈ _
      rw [← huv, map_add]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (projDelta_mem_cycles hFp S c _ _ hu))
        (Submodule.mem_sup_right (projDelta_mem_boundaries hFp S c _ _ hv)))

private lemma pageToSlice_sliceToPage_eq {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) (z : SlicePage F S c r p) :
    pageToSlice hFp S c r p (sliceToPage F S c r p z) = z := by
  induction z using Submodule.Quotient.induction_on with | _ x =>
  apply congrArg (denomD F S c r p).mkQ
  exact Subtype.ext (projDelta_eq_self x.2.2)

private lemma pageToSlice_sliceToPage_ne {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) {c c' : ℤ} (hne : c ≠ c') (r : ℕ) (p : ℤ)
    (z : SlicePage F S c' r p) :
    pageToSlice hFp S c r p (sliceToPage F S c' r p z) = 0 := by
  induction z using Submodule.Quotient.induction_on with | _ x =>
  change (denomD F S c r p).mkQ ⟨projDelta C c x.1, _⟩ = 0
  have h0 : (⟨projDelta C c x.1, projDelta_mem_cycles hFp S c r p x.2.1⟩ :
      cyclesD F S c r p) = 0 := Subtype.ext (projDelta_eq_zero_of_ne hne x.2.2)
  rw [h0, map_zero]

private lemma finite_support_pageToSlice {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (r : ℕ) (p : ℤ) (z : Page F (totDiff n C S.d) r p) :
    {c : ℤ | pageToSlice hFp S c r p z ≠ 0}.Finite := by
  induction z using Submodule.Quotient.induction_on with | _ x =>
  refine (finite_support_projDelta x.1).subset ?_
  intro c hc h0
  apply hc
  change (denomD F S c r p).mkQ ⟨projDelta C c x.1, _⟩ = 0
  have hz : (⟨projDelta C c x.1, projDelta_mem_cycles hFp S c r p x.2⟩ :
      cyclesD F S c r p) = 0 := Subtype.ext h0
  rw [hz, map_zero]

private lemma sum_sliceToPage_pageToSlice {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (r : ℕ) (p : ℤ) (z : Page F (totDiff n C S.d) r p)
    (T : Finset ℤ) (hT : ∀ c, pageToSlice hFp S c r p z ≠ 0 → c ∈ T) :
    ∑ c ∈ T, sliceToPage F S c r p (pageToSlice hFp S c r p z) = z := by
  classical
  induction z using Submodule.Quotient.induction_on with | _ x =>
  let qx : Page F (totDiff n C S.d) r p := (denom F (totDiff n C S.d) r p).mkQ x
  let T' : Finset ℤ := T ∪ (finite_support_projDelta x.1).toFinset
  have hsub : ∑ c ∈ T, sliceToPage F S c r p (pageToSlice hFp S c r p qx) =
      ∑ c ∈ T', sliceToPage F S c r p (pageToSlice hFp S c r p qx) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro c _ hcT
    have h0 : pageToSlice hFp S c r p qx = 0 := by
      by_contra hne; exact hcT (hT c hne)
    rw [h0, map_zero]
  change ∑ c ∈ T, sliceToPage F S c r p (pageToSlice hFp S c r p qx) = qx
  rw [hsub]
  change ∑ c ∈ T', (denom F (totDiff n C S.d) r p).mkQ ⟨projDelta C c x.1, _⟩ = _
  rw [← map_sum]
  apply congrArg (denom F (totDiff n C S.d) r p).mkQ
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact projDelta_sum_self x.1 T' fun c hc =>
    Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hc)

private def slicePageDiff {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) :
    SlicePage F S c r p →ₗ[k] SlicePage F S (c - 2) r (p + r) :=
  (pageToSlice hFp S (c - 2) r (p + r)).comp
    ((pageDiff F (totDiff n C S.d) S.d_sq r p).comp (sliceToPage F S c r p))

private lemma sliceToPage_slicePageDiff {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) (z : SlicePage F S c r p) :
    sliceToPage F S (c - 2) r (p + r) (slicePageDiff hFp S c r p z) =
      pageDiff F (totDiff n C S.d) S.d_sq r p (sliceToPage F S c r p z) := by
  induction z using Submodule.Quotient.induction_on with | _ x =>
  apply congrArg (denom F (totDiff n C S.d) r (p + r)).mkQ
  exact Subtype.ext (projDelta_eq_self (totDiff_mem_deltaSub S c x.2.2))

private lemma range_sliceToPage {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (F : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (p : ℤ) :
    (LinearMap.range (sliceToPage F S c r p)).map
      (DirectSum.lof k ℤ (Page F (totDiff n C S.d) r) p) =
      pageSlice F (totDiff n C S.d) c r p := by
  ext w
  simp only [pageSlice, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using Submodule.Quotient.induction_on with | _ x =>
    exact ⟨_, ⟨⟨x.1, x.2.1⟩, x.2.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, hx⟩, hxc, rfl⟩, rfl⟩
    exact ⟨_, ⟨(denomD F S c r p).mkQ ⟨x, hx, hxc⟩, rfl⟩, rfl⟩

private def slicePageEquivOfEq {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F G : ℤ → Submodule k (Tot C)} (S : SzaboDiff n C)
    {c : ℤ} {r₁ r₂ : ℕ} {p₁ p₂ : ℤ}
    (hc : cyclesD F S c r₁ p₁ = cyclesD G S c r₂ p₂)
    (hcm : cyclesD F S c ((r₁ : ℤ) - 1) (p₁ + 1) = cyclesD G S c ((r₂ : ℤ) - 1) (p₂ + 1))
    (hb : boundariesD F S c ((r₁ : ℤ) - 1) p₁ = boundariesD G S c ((r₂ : ℤ) - 1) p₂) :
    SlicePage F S c r₁ p₁ ≃ₗ[k] SlicePage G S c r₂ p₂ :=
  quotEquivOfLinearEquiv (denomD F S c r₁ p₁) (denomD G S c r₂ p₂)
    (LinearEquiv.ofEq _ _ hc) fun x => by
      simp only [denomD, Submodule.mem_comap, Submodule.coe_subtype, hcm, hb]; rfl

private lemma homFilt_projDelta {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    ∀ p c (x : Tot C), x ∈ homFilt C p → projDelta C c x ∈ homFilt C p :=
  fun _ c _ hx => projDelta_mem_coordSub c hx

private lemma quantFilt_projDelta {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    ∀ s c (x : Tot C), x ∈ quantFilt C s → projDelta C c x ∈ quantFilt C s :=
  fun _ c _ hx => projDelta_mem_coordSub c hx

private lemma halfQuantFilt_projDelta {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)] :
    ∀ t c (x : Tot C), x ∈ halfQuantFilt C t → projDelta C c x ∈ halfQuantFilt C t :=
  fun _ c _ hx => projDelta_mem_coordSub c hx

/-! ### Exact affine filtration identities on `deltaSub C c` -/

private lemma hom_iff_quant {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {c : ℤ} {x : Tot C} (hxc : x ∈ deltaSub C c) (h : ℤ) :
    x ∈ homFilt C h ↔ x ∈ quantFilt C (2 * h + c) := by
  constructor <;> intro hx a ha
  · have := hx a ha; have := hxc a ha; omega
  · have := hx a ha; have := hxc a ha; omega

private lemma hom_succ_iff_quant {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {c : ℤ} {x : Tot C} (hxc : x ∈ deltaSub C c) (h : ℤ) :
    x ∈ homFilt C (h + 1) ↔ x ∈ quantFilt C (2 * h + c + 1) := by
  constructor <;> intro hx a ha
  · have := hx a ha; have := hxc a ha; omega
  · have := hx a ha; have := hxc a ha; omega

private lemma quant_parity_iff {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {c : ℤ} {x : Tot C} (hxc : x ∈ deltaSub C c) (s : ℤ) (hne : (s - c) % 2 ≠ 0) :
    x ∈ quantFilt C s ↔ x ∈ quantFilt C (s + 1) := by
  constructor <;> intro hx a ha
  · have := hx a ha; have := hxc a ha; omega
  · have := hx a ha; omega

private lemma hom_iff_halfQuant {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {c : ℤ} {x : Tot C} (hxc : x ∈ deltaSub C c) (h : ℤ) :
    x ∈ homFilt C h ↔ x ∈ halfQuantFilt C (h + Int.ediv c 2) := by
  constructor <;> intro hx a ha
  · have h1 := hx a ha; have h2 := hxc a ha
    change h + Int.ediv c 2 ≤ Int.ediv a.2 2
    simp only [ediv_two]; omega
  · have h1 : h + Int.ediv c 2 ≤ Int.ediv a.2 2 := hx a ha
    have h2 := hxc a ha
    simp only [ediv_two] at h1; omega

private lemma slicePage_quant_eq_zero_of_odd {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (m : ℕ) (s : ℤ) (hne : (s - c) % 2 ≠ 0)
    (z : SlicePage (quantFilt C) S c m s) : z = 0 := by
  induction z using Submodule.Quotient.induction_on with | _ x =>
  rw [Submodule.Quotient.mk_eq_zero, denomD, Submodule.mem_comap]
  apply Submodule.mem_sup_left
  have h1 : x.1 ∈ quantFilt C (s + 1) := (quant_parity_iff x.2.2 s hne).mp x.2.1.1
  have he : s + 1 + ((m : ℤ) - 1) = s + (m : ℤ) := by omega
  exact ⟨⟨h1, he.symm ▸ x.2.1.2⟩, x.2.2⟩

private lemma cyclesD_hom_eq_quant_even {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    cyclesD (homFilt C) S c r h =
      cyclesD (quantFilt C) S c ((2 * r - 2 : ℕ) : ℤ) (2 * h + c) := by
  ext x
  refine ⟨fun ⟨⟨h1, h2⟩, hc⟩ => ?_, fun ⟨⟨h1, h2⟩, hc⟩ => ?_⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    have he : 2 * (h + (r : ℤ)) + (c - 2) = 2 * h + c + ((2 * r - 2 : ℕ) : ℤ) := by omega
    exact ⟨⟨(hom_iff_quant hc h).mp h1, he ▸ (hom_iff_quant hdc (h + r)).mp h2⟩, hc⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    have he : 2 * (h + (r : ℤ)) + (c - 2) = 2 * h + c + ((2 * r - 2 : ℕ) : ℤ) := by omega
    exact ⟨⟨(hom_iff_quant hc h).mpr h1, (hom_iff_quant hdc (h + r)).mpr (he.symm ▸ h2)⟩, hc⟩

private lemma cyclesD_hom_pred_eq_quant_even {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    cyclesD (homFilt C) S c ((r : ℤ) - 1) (h + 1) =
      cyclesD (quantFilt C) S c (((2 * r - 2 : ℕ) : ℤ) - 1) (2 * h + c + 1) := by
  ext x
  have he1 : h + 1 + ((r : ℤ) - 1) = h + r := by omega
  have he2 : 2 * (h + (r : ℤ)) + (c - 2) =
      2 * h + c + 1 + (((2 * r - 2 : ℕ) : ℤ) - 1) := by omega
  refine ⟨fun ⟨⟨h1, h2⟩, hc⟩ => ?_, fun ⟨⟨h1, h2⟩, hc⟩ => ?_⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_succ_iff_quant hc h).mp h1,
      he2 ▸ (hom_iff_quant hdc (h + r)).mp (he1 ▸ h2)⟩, hc⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_succ_iff_quant hc h).mpr h1,
      he1.symm ▸ (hom_iff_quant hdc (h + r)).mpr (he2.symm ▸ h2)⟩, hc⟩

private lemma boundariesD_hom_eq_quant_even {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    boundariesD (homFilt C) S c ((r : ℤ) - 1) h =
      boundariesD (quantFilt C) S c (((2 * r - 2 : ℕ) : ℤ) - 1) (2 * h + c) := by
  ext x
  rw [mem_boundariesD_iff homFilt_projDelta, mem_boundariesD_iff quantFilt_projDelta]
  have ha : h - ((r : ℤ) - 1) = (h - r) + 1 := by omega
  have hb : 2 * h + c - (((2 * r - 2 : ℕ) : ℤ) - 1) = 2 * (h - r) + (c + 2) + 1 := by omega
  constructor
  · rintro ⟨h1, hc, y, hy1, hyc, hyx⟩
    exact ⟨(hom_iff_quant hc h).mp h1, hc, y,
      hb.symm ▸ (hom_succ_iff_quant hyc (h - r)).mp (ha ▸ hy1), hyc, hyx⟩
  · rintro ⟨h1, hc, y, hy1, hyc, hyx⟩
    exact ⟨(hom_iff_quant hc h).mpr h1, hc, y,
      ha.symm ▸ (hom_succ_iff_quant hyc (h - r)).mpr (hb ▸ hy1), hyc, hyx⟩

private lemma cyclesD_hom_eq_quant_odd {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (hr : 2 ≤ r) (h : ℤ) :
    cyclesD (homFilt C) S c r h =
      cyclesD (quantFilt C) S c ((2 * r - 3 : ℕ) : ℤ) (2 * h + c) := by
  ext x
  have he1 : h + (r : ℤ) = (h + r - 1) + 1 := by omega
  have he2 : 2 * (h + (r : ℤ) - 1) + (c - 2) + 1 =
      2 * h + c + ((2 * r - 3 : ℕ) : ℤ) := by omega
  refine ⟨fun ⟨⟨h1, h2⟩, hc⟩ => ?_, fun ⟨⟨h1, h2⟩, hc⟩ => ?_⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_iff_quant hc h).mp h1,
      he2 ▸ (hom_succ_iff_quant hdc (h + r - 1)).mp (he1 ▸ h2)⟩, hc⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_iff_quant hc h).mpr h1,
      he1.symm ▸ (hom_succ_iff_quant hdc (h + r - 1)).mpr (he2.symm ▸ h2)⟩, hc⟩

private lemma cyclesD_hom_pred_eq_quant_odd {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (hr : 2 ≤ r) (h : ℤ) :
    cyclesD (homFilt C) S c ((r : ℤ) - 1) (h + 1) =
      cyclesD (quantFilt C) S c (((2 * r - 3 : ℕ) : ℤ) - 1) (2 * h + c + 1) := by
  ext x
  have he1 : h + 1 + ((r : ℤ) - 1) = (h + r - 1) + 1 := by omega
  have he2 : 2 * (h + (r : ℤ) - 1) + (c - 2) + 1 =
      2 * h + c + 1 + (((2 * r - 3 : ℕ) : ℤ) - 1) := by omega
  refine ⟨fun ⟨⟨h1, h2⟩, hc⟩ => ?_, fun ⟨⟨h1, h2⟩, hc⟩ => ?_⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_succ_iff_quant hc h).mp h1,
      he2 ▸ (hom_succ_iff_quant hdc (h + r - 1)).mp (he1 ▸ h2)⟩, hc⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_succ_iff_quant hc h).mpr h1,
      he1.symm ▸ (hom_succ_iff_quant hdc (h + r - 1)).mpr (he2.symm ▸ h2)⟩, hc⟩

private lemma boundariesD_hom_eq_quant_odd {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c : ℤ) (r : ℕ) (hr : 2 ≤ r) (h : ℤ) :
    boundariesD (homFilt C) S c ((r : ℤ) - 1) h =
      boundariesD (quantFilt C) S c (((2 * r - 3 : ℕ) : ℤ) - 1) (2 * h + c) := by
  ext x
  rw [mem_boundariesD_iff homFilt_projDelta, mem_boundariesD_iff quantFilt_projDelta]
  have ha : h - ((r : ℤ) - 1) = h - r + 1 := by omega
  have hb : 2 * h + c - (((2 * r - 3 : ℕ) : ℤ) - 1) = 2 * (h - r + 1) + (c + 2) := by omega
  constructor
  · rintro ⟨h1, hc, y, hy1, hyc, hyx⟩
    exact ⟨(hom_iff_quant hc h).mp h1, hc, y,
      hb.symm ▸ (hom_iff_quant hyc (h - r + 1)).mp (ha ▸ hy1), hyc, hyx⟩
  · rintro ⟨h1, hc, y, hy1, hyc, hyx⟩
    exact ⟨(hom_iff_quant hc h).mpr h1, hc, y,
      ha.symm ▸ (hom_iff_quant hyc (h - r + 1)).mpr (hb ▸ hy1), hyc, hyx⟩

private lemma cyclesD_hom_eq_halfQuant {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c i h : ℤ) :
    cyclesD (homFilt C) S c (i + 1) h =
      cyclesD (halfQuantFilt C) S c i (h + Int.ediv c 2) := by
  ext x
  have he : h + (i + 1) + Int.ediv (c - 2) 2 = h + Int.ediv c 2 + i := by
    simp only [ediv_two]; omega
  refine ⟨fun ⟨⟨h1, h2⟩, hc⟩ => ?_, fun ⟨⟨h1, h2⟩, hc⟩ => ?_⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_iff_halfQuant hc h).mp h1,
      he ▸ (hom_iff_halfQuant hdc (h + (i + 1))).mp h2⟩, hc⟩
  · have hdc := totDiff_mem_deltaSub S c hc
    exact ⟨⟨(hom_iff_halfQuant hc h).mpr h1,
      (hom_iff_halfQuant hdc (h + (i + 1))).mpr (he.symm ▸ h2)⟩, hc⟩

private lemma boundariesD_hom_eq_halfQuant {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (c i h : ℤ) :
    boundariesD (homFilt C) S c i h =
      boundariesD (halfQuantFilt C) S c (i - 1) (h + Int.ediv c 2) := by
  ext x
  rw [mem_boundariesD_iff homFilt_projDelta, mem_boundariesD_iff halfQuantFilt_projDelta]
  have hb : h - i + Int.ediv (c + 2) 2 = h + Int.ediv c 2 - (i - 1) := by
    simp only [ediv_two]; omega
  constructor
  · rintro ⟨h1, hc, y, hy1, hyc, hyx⟩
    exact ⟨(hom_iff_halfQuant hc h).mp h1, hc, y,
      hb ▸ (hom_iff_halfQuant hyc (h - i)).mp hy1, hyc, hyx⟩
  · rintro ⟨h1, hc, y, hy1, hyc, hyx⟩
    exact ⟨(hom_iff_halfQuant hc h).mpr h1, hc, y,
      (hom_iff_halfQuant hyc (h - i)).mpr (hb.symm ▸ hy1), hyc, hyx⟩

/-! ### Generic total-page assembler from slice maps -/

private noncomputable def assembleFromSlices {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F G : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (r₁ r₂ : ℕ) (tgt : ℤ → ℤ → ℤ)
    (φ : ∀ c p : ℤ, SlicePage F S c r₁ p →ₗ[k] SlicePage G S c r₂ (tgt c p)) :
    TotalPage F (totDiff n C S.d) r₁ →ₗ[k] TotalPage G (totDiff n C S.d) r₂ :=
  DirectSum.toModule k ℤ (TotalPage G (totDiff n C S.d) r₂) fun p =>
    { toFun := fun z =>
        let T := (finite_support_pageToSlice hFp S r₁ p z).toFinset
        ∑ c ∈ T, DirectSum.lof k ℤ (Page G (totDiff n C S.d) r₂) (tgt c p)
          (sliceToPage G S c r₂ (tgt c p) (φ c p (pageToSlice hFp S c r₁ p z)))
      map_add' := fun z₁ z₂ => by
        classical
        let T := (finite_support_pageToSlice hFp S r₁ p z₁).toFinset ∪
          (finite_support_pageToSlice hFp S r₁ p z₂).toFinset
        have hsum : ∀ w : Page F (totDiff n C S.d) r₁ p,
            (∀ c, pageToSlice hFp S c r₁ p w ≠ 0 → c ∈ T) →
            ∑ c ∈ (finite_support_pageToSlice hFp S r₁ p w).toFinset,
              DirectSum.lof k ℤ (Page G (totDiff n C S.d) r₂) (tgt c p)
                (sliceToPage G S c r₂ (tgt c p) (φ c p (pageToSlice hFp S c r₁ p w))) =
            ∑ c ∈ T, DirectSum.lof k ℤ (Page G (totDiff n C S.d) r₂) (tgt c p)
              (sliceToPage G S c r₂ (tgt c p) (φ c p (pageToSlice hFp S c r₁ p w))) := by
          intro w hw
          apply Finset.sum_subset
          · intro c hc; exact hw c ((Set.Finite.mem_toFinset _).mp hc)
          · intro c _ hnc
            have h0 : pageToSlice hFp S c r₁ p w = 0 := by
              by_contra hne; exact hnc ((Set.Finite.mem_toFinset _).mpr hne)
            simp [h0]
        rw [hsum (z₁ + z₂) (fun c hc => by
              rw [map_add] at hc
              by_cases h1 : pageToSlice hFp S c r₁ p z₁ = 0
              · rw [h1, zero_add] at hc
                exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hc)
              · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h1)),
            hsum z₁ (fun c hc => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hc)),
            hsum z₂ (fun c hc => Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hc)),
            ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by simp only [map_add]
      map_smul' := fun a z => by
        classical
        simp only [RingHom.id_apply]
        by_cases ha : a = 0
        · subst ha
          simp
        · have ha1 : a = 1 := by
            fin_cases a
            · exact False.elim (ha rfl)
            · rfl
          subst ha1; simp }

private lemma assembleFromSlices_lof_slice {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F G : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (r₁ r₂ : ℕ) (tgt : ℤ → ℤ → ℤ)
    (φ : ∀ c p : ℤ, SlicePage F S c r₁ p →ₗ[k] SlicePage G S c r₂ (tgt c p))
    (c p : ℤ) (z : SlicePage F S c r₁ p) :
    assembleFromSlices hFp S r₁ r₂ tgt φ
      (DirectSum.lof k ℤ (Page F (totDiff n C S.d) r₁) p (sliceToPage F S c r₁ p z)) =
      DirectSum.lof k ℤ (Page G (totDiff n C S.d) r₂) (tgt c p)
        (sliceToPage G S c r₂ (tgt c p) (φ c p z)) := by
  classical
  simp only [assembleFromSlices, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero]
    exact Finset.sum_eq_zero fun _ _ => by simp
  · have hmem : c ∈ (finite_support_pageToSlice hFp S r₁ p
        (sliceToPage F S c r₁ p z)).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, pageToSlice_sliceToPage_eq]
      exact hz
    rw [Finset.sum_eq_single c]
    · rw [pageToSlice_sliceToPage_eq]
    · intro c' _ hne
      rw [pageToSlice_sliceToPage_ne hFp S hne, map_zero, map_zero, map_zero]
    · intro hnm; exact False.elim (hnm hmem)

private lemma totalPage_ext_slice {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F : ℤ → Submodule k (Tot C)}
    (hFp : ∀ p c x, x ∈ F p → projDelta C c x ∈ F p)
    (S : SzaboDiff n C) (r : ℕ) {M : Type u} [AddCommMonoid M] [Module k M]
    {f g : TotalPage F (totDiff n C S.d) r →ₗ[k] M}
    (h : ∀ p c (z : SlicePage F S c r p),
      f (DirectSum.lof k ℤ (Page F (totDiff n C S.d) r) p (sliceToPage F S c r p z)) =
      g (DirectSum.lof k ℤ (Page F (totDiff n C S.d) r) p (sliceToPage F S c r p z))) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro p; ext z
  simp only [LinearMap.comp_apply]
  have hz := sum_sliceToPage_pageToSlice hFp S r p z
    (finite_support_pageToSlice hFp S r p z).toFinset
    (fun c hc => (Set.Finite.mem_toFinset _).mpr hc)
  conv_lhs => rw [← hz, map_sum, map_sum]
  conv_rhs => rw [← hz, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => h p c _

private lemma lof_slice_eq_of_eq {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (G : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ)
    {s₁ s₂ : ℤ} (hs : s₁ = s₂)
    (z₁ : SlicePage G S c r s₁) (z₂ : SlicePage G S c r s₂)
    (hz : slicePageCast G S c r hs z₁ = z₂) :
    DirectSum.lof k ℤ (Page G (totDiff n C S.d) r) s₁ (sliceToPage G S c r s₁ z₁) =
      DirectSum.lof k ℤ (Page G (totDiff n C S.d) r) s₂ (sliceToPage G S c r s₂ z₂) := by
  subst hs
  simp only [slicePageCast, LinearEquiv.refl_apply] at hz
  rw [hz]

private lemma lof_slice_mk_eq {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (G : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (r : ℕ)
    {s₁ s₂ : ℤ} (hs : s₁ = s₂)
    (u₁ : cyclesD G S c r s₁) (u₂ : cyclesD G S c r s₂) (hu : u₁.1 = u₂.1) :
    DirectSum.lof k ℤ (Page G (totDiff n C S.d) r) s₁
        (sliceToPage G S c r s₁ ((denomD G S c r s₁).mkQ u₁)) =
      DirectSum.lof k ℤ (Page G (totDiff n C S.d) r) s₂
        (sliceToPage G S c r s₂ ((denomD G S c r s₂).mkQ u₂)) := by
  subst hs; rw [Subtype.ext hu]

/-! ### Parts (2) and (4): Main reindexing theorems -/

private lemma slicePageCast_symm_apply_cast {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    {F G : ℤ → Submodule k (Tot C)} (S : SzaboDiff n C) (c : ℤ) (r m : ℕ)
    (f : ℤ → ℤ)
    (eS : ∀ h, SlicePage F S c r h ≃ₗ[k] SlicePage G S c m (f h))
    {h h' : ℤ} (hh : h' = h) (hf : f h = f h') (z : SlicePage F S c r h) :
    slicePageCast F S c r hh ((eS h').symm (slicePageCast G S c m hf (eS h z))) = z := by
  subst hh; simp [slicePageCast]

private lemma slicePageCast_comp_self {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (G : ℤ → Submodule k (Tot C)) (S : SzaboDiff n C) (c : ℤ) (m : ℕ)
    {s₁ s₂ : ℤ} (h1 : s₁ = s₂) (h2 : s₂ = s₁) (z : SlicePage G S c m s₁) :
    slicePageCast G S c m h2 (slicePageCast G S c m h1 z) = z := by
  subst h1; rfl

private lemma slice_reindex_quant {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (r m : ℕ)
    (hc : ∀ c h, cyclesD (homFilt C) S c r h = cyclesD (quantFilt C) S c m (2 * h + c))
    (hcm : ∀ c h, cyclesD (homFilt C) S c ((r : ℤ) - 1) (h + 1) =
      cyclesD (quantFilt C) S c ((m : ℤ) - 1) (2 * h + c + 1))
    (hb : ∀ c h, boundariesD (homFilt C) S c ((r : ℤ) - 1) h =
      boundariesD (quantFilt C) S c ((m : ℤ) - 1) (2 * h + c)) :
    ∃ e : TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[k]
        TotalPage (quantFilt C) (totDiff n C S.d) m,
      (∀ c h (y : cyclesD (homFilt C) S c r h),
        e (DirectSum.lof k ℤ _ h (sliceToPage (homFilt C) S c r h ((denomD _ S c r h).mkQ y))) =
          DirectSum.lof k ℤ _ (2 * h + c) (sliceToPage (quantFilt C) S c m (2 * h + c)
            ((denomD _ S c m (2 * h + c)).mkQ ⟨y.1, (hc c h) ▸ y.2⟩))) ∧
      (∀ h q : ℤ,
        (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) r h).map e.toLinearMap =
          pageSlice (quantFilt C) (totDiff n C S.d) (q - 2 * h) m q) := by
  let eS (c h : ℤ) := slicePageEquivOfEq S (hc c h) (hcm c h) (hb c h)
  let fwd := assembleFromSlices homFilt_projDelta S r m
    (fun c h => 2 * h + c) (fun c h => (eS c h).toLinearMap)
  let bwdPhi (c s : ℤ) : SlicePage (quantFilt C) S c m s →ₗ[k]
      SlicePage (homFilt C) S c r (Int.ediv (s - c) 2) :=
    if hs : (s - c) % 2 = 0 then
      (eS c (Int.ediv (s - c) 2)).symm.toLinearMap.comp
        (slicePageCast (quantFilt C) S c m
          (by simp only [ediv_two]; omega : s = 2 * Int.ediv (s - c) 2 + c)).toLinearMap
    else 0
  let bwd := assembleFromSlices quantFilt_projDelta S m r
    (fun c s => Int.ediv (s - c) 2) bwdPhi
  have hbf : bwd.comp fwd = LinearMap.id := by
    apply totalPage_ext_slice homFilt_projDelta S r
    intro h c z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
    rw [assembleFromSlices_lof_slice, assembleFromSlices_lof_slice]
    have hmod : (2 * h + c - c) % 2 = 0 := by omega
    have hdiv : Int.ediv (2 * h + c - c) 2 = h := by simp only [ediv_two]; omega
    simp only [bwdPhi, hmod, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    apply lof_slice_eq_of_eq (homFilt C) S c r hdiv
    exact slicePageCast_symm_apply_cast S c r m (fun t => 2 * t + c) (eS c) hdiv _ z
  have hfb : fwd.comp bwd = LinearMap.id := by
    apply totalPage_ext_slice quantFilt_projDelta S m
    intro s c z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
    rw [assembleFromSlices_lof_slice]
    by_cases hmod : (s - c) % 2 = 0
    · rw [assembleFromSlices_lof_slice]
      simp only [bwdPhi, hmod, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearEquiv.apply_symm_apply]
      have hs : 2 * Int.ediv (s - c) 2 + c = s := by simp only [ediv_two]; omega
      apply lof_slice_eq_of_eq (quantFilt C) S c m hs
      exact slicePageCast_comp_self (quantFilt C) S c m _ hs z
    · rw [slicePage_quant_eq_zero_of_odd S c m s hmod z]; simp
  let e : TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[k]
      TotalPage (quantFilt C) (totDiff n C S.d) m :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := LinearMap.congr_fun hbf
      right_inv := LinearMap.congr_fun hfb }
  refine ⟨e, fun c h y => ?_, fun h q => ?_⟩
  · change fwd _ = _
    rw [assembleFromSlices_lof_slice]; rfl
  · have hq : 2 * h + (q - 2 * h) = q := by omega
    rw [← range_sliceToPage (homFilt C) S (q - 2 * h) r h,
        ← range_sliceToPage (quantFilt C) S (q - 2 * h) m q]
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
      refine ⟨sliceToPage (quantFilt C) S (q - 2 * h) m q
        (slicePageCast _ S _ m hq (eS (q - 2 * h) h z)), ⟨_, rfl⟩, ?_⟩
      change _ = fwd _
      rw [assembleFromSlices_lof_slice]
      exact (lof_slice_eq_of_eq (quantFilt C) S (q - 2 * h) m hq _ _ rfl).symm
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      let z' := (eS (q - 2 * h) h).symm (slicePageCast _ S _ m hq.symm z)
      refine ⟨_, ⟨_, ⟨z', rfl⟩, rfl⟩, ?_⟩
      change fwd _ = _
      rw [assembleFromSlices_lof_slice]
      dsimp only [z']; rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      apply lof_slice_eq_of_eq (quantFilt C) S (q - 2 * h) m hq
      exact slicePageCast_comp_self (quantFilt C) S (q - 2 * h) m hq.symm hq z

private lemma hom_equiv_quant_even {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (r : ℕ) (hr : 1 ≤ r) :
    ∃ e : TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[k]
        TotalPage (quantFilt C) (totDiff n C S.d) (2 * r - 2),
      (∀ x, e (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq r x) =
        totalPageDiff (quantFilt C) (totDiff n C S.d) S.d_sq (2 * r - 2) (e x)) ∧
      (∀ h q : ℤ,
        (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) r h).map e.toLinearMap =
          pageSlice (quantFilt C) (totDiff n C S.d) (q - 2 * h) (2 * r - 2) q) := by
  obtain ⟨e, he_mk, he_slice⟩ := slice_reindex_quant S r (2 * r - 2)
    (fun c h => cyclesD_hom_eq_quant_even S c r hr h)
    (fun c h => cyclesD_hom_pred_eq_quant_even S c r hr h)
    (fun c h => boundariesD_hom_eq_quant_even S c r hr h)
  refine ⟨e, ?_, he_slice⟩
  intro x
  have hcomm : e.toLinearMap.comp (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq r) =
      (totalPageDiff (quantFilt C) (totDiff n C S.d) S.d_sq (2 * r - 2)).comp e.toLinearMap := by
    apply totalPage_ext_slice homFilt_projDelta S r
    intro h c z
    induction z using Submodule.Quotient.induction_on with | _ y =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← Submodule.mkQ_apply]
    rw [show totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq r
          (DirectSum.lof k ℤ _ h (sliceToPage (homFilt C) S c r h ((denomD _ S c r h).mkQ y))) =
        DirectSum.lof k ℤ _ (h + r) (pageDiff (homFilt C) (totDiff n C S.d) S.d_sq r h
          (sliceToPage (homFilt C) S c r h ((denomD _ S c r h).mkQ y))) by
      simp [totalPageDiff]]
    rw [he_mk c h y]
    simp only [totalPageDiff, DirectSum.toModule_lof, LinearMap.comp_apply]
    have h1 := sliceToPage_slicePageDiff homFilt_projDelta S c r h ((denomD _ S c r h).mkQ y)
    have h2 := sliceToPage_slicePageDiff quantFilt_projDelta S c (2 * r - 2) (2 * h + c)
      ((denomD _ S c (2 * r - 2) (2 * h + c)).mkQ
        ⟨y.1, (cyclesD_hom_eq_quant_even S c r hr h).le y.2⟩)
    rw [← h1, ← h2]
    change e (DirectSum.lof k ℤ _ (h + r)
        (sliceToPage (homFilt C) S (c - 2) r (h + r) ((denomD _ S (c - 2) r (h + r)).mkQ _))) = _
    rw [he_mk (c - 2) (h + r)]
    exact lof_slice_mk_eq (quantFilt C) S (c - 2) (2 * r - 2) (by omega) _ _ rfl
  exact LinearMap.congr_fun hcomm x

private lemma hom_equiv_quant_odd {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (r : ℕ) (hr : 2 ≤ r) :
    totalPageDiff (quantFilt C) (totDiff n C S.d) S.d_sq (2 * r - 3) = 0 ∧
    ∃ e : TotalPage (homFilt C) (totDiff n C S.d) r ≃ₗ[k]
        TotalPage (quantFilt C) (totDiff n C S.d) (2 * r - 3),
      ∀ h q : ℤ,
        (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) r h).map e.toLinearMap =
          pageSlice (quantFilt C) (totDiff n C S.d) (q - 2 * h) (2 * r - 3) q := by
  constructor
  · apply totalPage_ext_slice quantFilt_projDelta S (2 * r - 3)
    intro s c z
    simp only [LinearMap.zero_apply, totalPageDiff, DirectSum.toModule_lof, LinearMap.comp_apply]
    rw [← sliceToPage_slicePageDiff quantFilt_projDelta S c (2 * r - 3) s z]
    by_cases hmod : (s - c) % 2 = 0
    · have hodd : (s + ((2 * r - 3 : ℕ) : ℤ) - (c - 2)) % 2 ≠ 0 := by omega
      have hz0 := slicePage_quant_eq_zero_of_odd S (c - 2) (2 * r - 3) _ hodd
        (slicePageDiff quantFilt_projDelta S c (2 * r - 3) s z)
      rw [hz0, map_zero, map_zero]
    · rw [slicePage_quant_eq_zero_of_odd S c (2 * r - 3) s hmod z, map_zero, map_zero, map_zero]
  · obtain ⟨e, _, he_slice⟩ := slice_reindex_quant S r (2 * r - 3)
      (fun c h => cyclesD_hom_eq_quant_odd S c r hr h)
      (fun c h => cyclesD_hom_pred_eq_quant_odd S c r hr h)
      (fun c h => boundariesD_hom_eq_quant_odd S c r hr h)
    exact ⟨e, he_slice⟩

private lemma hom_equiv_halfQuant {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (i : ℕ) :
    ∃ e : TotalPage (homFilt C) (totDiff n C S.d) (i + 1) ≃ₗ[k]
        TotalPage (halfQuantFilt C) (totDiff n C S.d) i,
      (∀ x, e (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq (i + 1) x) =
        totalPageDiff (halfQuantFilt C) (totDiff n C S.d) S.d_sq i (e x)) ∧
      (∀ h q : ℤ,
        (pageSlice (homFilt C) (totDiff n C S.d) (q - 2 * h) (i + 1) h).map e.toLinearMap =
          pageSlice (halfQuantFilt C) (totDiff n C S.d) (q - 2 * h) i (Int.ediv q 2)) := by
  have hc (c h : ℤ) : cyclesD (homFilt C) S c ((i + 1 : ℕ) : ℤ) h =
      cyclesD (halfQuantFilt C) S c (i : ℤ) (h + Int.ediv c 2) := by
    have hi : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
    rw [hi]; exact cyclesD_hom_eq_halfQuant S c (i : ℤ) h
  have hcm (c h : ℤ) : cyclesD (homFilt C) S c (((i + 1 : ℕ) : ℤ) - 1) (h + 1) =
      cyclesD (halfQuantFilt C) S c ((i : ℤ) - 1) (h + Int.ediv c 2 + 1) := by
    have hi : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) - 1 + 1 := by omega
    have ht : h + 1 + Int.ediv c 2 = h + Int.ediv c 2 + 1 := by omega
    rw [hi, ← ht]; exact cyclesD_hom_eq_halfQuant S c ((i : ℤ) - 1) (h + 1)
  have hb (c h : ℤ) : boundariesD (homFilt C) S c (((i + 1 : ℕ) : ℤ) - 1) h =
      boundariesD (halfQuantFilt C) S c ((i : ℤ) - 1) (h + Int.ediv c 2) := by
    have hi : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
    rw [hi]; exact boundariesD_hom_eq_halfQuant S c (i : ℤ) h
  let eS (c h : ℤ) := slicePageEquivOfEq S (hc c h) (hcm c h) (hb c h)
  let fwd := assembleFromSlices homFilt_projDelta S (i + 1) i
    (fun c h => h + Int.ediv c 2) (fun c h => (eS c h).toLinearMap)
  let bwd := assembleFromSlices halfQuantFilt_projDelta S i (i + 1)
    (fun c t => t - Int.ediv c 2) (fun c t =>
      (eS c (t - Int.ediv c 2)).symm.toLinearMap.comp
        (slicePageCast (halfQuantFilt C) S c i
          (by omega : t = t - Int.ediv c 2 + Int.ediv c 2)).toLinearMap)
  have hbf : bwd.comp fwd = LinearMap.id := by
    apply totalPage_ext_slice homFilt_projDelta S (i + 1)
    intro h c z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
    rw [assembleFromSlices_lof_slice, assembleFromSlices_lof_slice]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hsub : h + Int.ediv c 2 - Int.ediv c 2 = h := by omega
    apply lof_slice_eq_of_eq (homFilt C) S c (i + 1) hsub
    exact slicePageCast_symm_apply_cast S c (i + 1) i (fun x => x + Int.ediv c 2) (eS c) hsub _ z
  have hfb : fwd.comp bwd = LinearMap.id := by
    apply totalPage_ext_slice halfQuantFilt_projDelta S i
    intro t c z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
    rw [assembleFromSlices_lof_slice, assembleFromSlices_lof_slice]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply]
    have ht : t - Int.ediv c 2 + Int.ediv c 2 = t := by omega
    apply lof_slice_eq_of_eq (halfQuantFilt C) S c i ht
    exact slicePageCast_comp_self (halfQuantFilt C) S c i _ ht z
  let e : TotalPage (homFilt C) (totDiff n C S.d) (i + 1) ≃ₗ[k]
      TotalPage (halfQuantFilt C) (totDiff n C S.d) i :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := LinearMap.congr_fun hbf
      right_inv := LinearMap.congr_fun hfb }
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hcomm : fwd.comp (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq (i + 1)) =
        (totalPageDiff (halfQuantFilt C) (totDiff n C S.d) S.d_sq i).comp fwd := by
      apply totalPage_ext_slice homFilt_projDelta S (i + 1)
      intro h c z
      induction z using Submodule.Quotient.induction_on with | _ y =>
      simp only [LinearMap.comp_apply, totalPageDiff, DirectSum.toModule_lof, fwd,
        ← Submodule.mkQ_apply]
      rw [assembleFromSlices_lof_slice, DirectSum.toModule_lof, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [← sliceToPage_slicePageDiff homFilt_projDelta S c (i + 1) h ((denomD _ S _ _ _).mkQ y),
          ← sliceToPage_slicePageDiff halfQuantFilt_projDelta S c i (h + Int.ediv c 2)
            (eS c h ((denomD _ S _ _ _).mkQ y)),
          assembleFromSlices_lof_slice]
      have htgt : h + ((i + 1 : ℕ) : ℤ) + Int.ediv (c - 2) 2 =
          h + Int.ediv c 2 + (i : ℤ) := by simp only [ediv_two]; omega
      exact lof_slice_mk_eq (halfQuantFilt C) S (c - 2) i htgt _ _ rfl
    exact LinearMap.congr_fun hcomm x
  · intro h q
    have hq : h + Int.ediv (q - 2 * h) 2 = Int.ediv q 2 := by simp only [ediv_two]; omega
    rw [← range_sliceToPage (homFilt C) S (q - 2 * h) (i + 1) h,
        ← range_sliceToPage (halfQuantFilt C) S (q - 2 * h) i (Int.ediv q 2)]
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
      refine ⟨sliceToPage (halfQuantFilt C) S (q - 2 * h) i (Int.ediv q 2)
        (slicePageCast _ S _ i hq (eS (q - 2 * h) h z)), ⟨_, rfl⟩, ?_⟩
      change _ = fwd _
      rw [assembleFromSlices_lof_slice]
      exact (lof_slice_eq_of_eq (halfQuantFilt C) S (q - 2 * h) i hq _ _ rfl).symm
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      let z' := (eS (q - 2 * h) h).symm (slicePageCast _ S _ i hq.symm z)
      refine ⟨_, ⟨_, ⟨z', rfl⟩, rfl⟩, ?_⟩
      change fwd _ = _
      rw [assembleFromSlices_lof_slice]
      dsimp only [z']; rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      apply lof_slice_eq_of_eq (halfQuantFilt C) S (q - 2 * h) i hq
      exact slicePageCast_comp_self (halfQuantFilt C) S (q - 2 * h) i hq.symm hq z

/-! ### Part (3): Khovanov homology anchor `E_2 ≃ E'_1 ≃ H(C, d_1)` -/

private def projH (C : ℤ → ℤ → Type u)
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (p : ℤ) : Tot C →ₗ[k] Tot C :=
  DirectSum.toModule k (ℤ × ℤ) (Tot C) fun a =>
    if a.1 = p then DirectSum.lof k (ℤ × ℤ) (fun b => C b.1 b.2) a else 0

private lemma projH_apply {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (p : ℤ) (x : Tot C) (a : ℤ × ℤ) :
    projH C p x a = if a.1 = p then x a else 0 := by
  induction x using DFinsupp.induction with
  | h0 => simp [projH]
  | ha b v y _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, ih,
      ← lof_single (fun e => C e.1 e.2) b v]
    simp only [projH, DirectSum.toModule_lof]
    by_cases hbp : b.1 = p
    · simp only [hbp, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp [hbp]
      · rw [lof_ne (fun e => C e.1 e.2) v hab]; split_ifs <;> simp
    · simp only [hbp, ↓reduceIte, LinearMap.zero_apply, DFinsupp.zero_apply, zero_add]
      by_cases hab : a = b
      · subst hab; simp [hbp]
      · rw [lof_ne (fun e => C e.1 e.2) v hab, zero_add]

private def homPageOneEquivTot {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) :
    TotalPage (homFilt C) (totDiff n C S.d) 1 ≃ₗ[k] Tot C := by
  have hkill : ∀ p : ℤ,
      denom (homFilt C) (totDiff n C S.d) 1 p ≤
        LinearMap.ker ((projH C p).comp (cycles (homFilt C) (totDiff n C S.d) 1 p).subtype) := by
    intro p ⟨x, _⟩ hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [denom, Submodule.mem_comap] at hx
    have hxp1 : x ∈ homFilt C (p + 1) := by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      change u + v = x at huv
      rw [← huv]
      refine (homFilt C (p + 1)).add_mem hu.1 ?_
      obtain ⟨w, hw, rfl⟩ := hv.2
      have he : p - (((1 : ℕ) : ℤ) - 1) = p := by omega
      rw [he] at hw
      exact totDiff_mem_homFilt_succ S p hw
    ext a
    rw [projH_apply, DFinsupp.zero_apply]
    split_ifs with hap
    · by_contra hne; have := hxp1 a hne; omega
    · rfl
  let fwd : TotalPage (homFilt C) (totDiff n C S.d) 1 →ₗ[k] Tot C :=
    DirectSum.toModule k ℤ (Tot C) fun p =>
      Submodule.liftQ _ ((projH C p).comp (cycles _ _ 1 p).subtype) (hkill p)
  let bwd : Tot C →ₗ[k] TotalPage (homFilt C) (totDiff n C S.d) 1 :=
    DirectSum.toModule k (ℤ × ℤ) _ fun a =>
      (DirectSum.lof k ℤ (Page (homFilt C) (totDiff n C S.d) 1) a.1).comp
        ((denom (homFilt C) (totDiff n C S.d) 1 a.1).mkQ.comp
          (LinearMap.codRestrict (cycles (homFilt C) (totDiff n C S.d) 1 a.1)
            (DirectSum.lof k (ℤ × ℤ) (fun b => C b.1 b.2) a)
            (fun v => ⟨lof_mem_coordSub _ a v le_rfl,
              totDiff_mem_homFilt_succ S a.1 (lof_mem_coordSub _ a v le_rfl)⟩)))
  have hfb : fwd.comp bwd = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro a; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, fwd, DirectSum.toModule_lof]
    change projH C a.1 (DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v) =
      DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v
    ext b
    rw [projH_apply]
    by_cases hba : b = a
    · subst hba; simp
    · rw [lof_ne (fun e => C e.1 e.2) v hba]; split_ifs <;> rfl
  have hbf : bwd.comp fwd = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro p; apply LinearMap.ext; intro z
    induction z using Submodule.Quotient.induction_on with | _ qx =>
    rcases qx with ⟨x, hx⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, DirectSum.toModule_lof]
    change bwd (projH C p x) = DirectSum.lof k ℤ _ p ((denom _ _ 1 p).mkQ ⟨x, hx⟩)
    have hdiff_mem : x - projH C p x ∈ homFilt C (p + 1) := by
      intro a ha
      rw [DFinsupp.sub_apply, projH_apply] at ha
      by_cases hap : a.1 = p
      · simp [hap] at ha
      · rw [if_neg hap, sub_zero] at ha; have := hx.1 a ha; omega
    have hproj_mem : projH C p x ∈ homFilt C p := fun a ha => by
      rw [projH_apply] at ha; split_ifs at ha with h; omega; exact False.elim (ha rfl)
    have hproj_cyc : projH C p x ∈ cycles (homFilt C) (totDiff n C S.d) 1 p :=
      ⟨hproj_mem, totDiff_mem_homFilt_succ S p hproj_mem⟩
    have hbwd_eq : ∀ y : Tot C, (∀ a, y a ≠ 0 → a.1 = p) →
        ∀ hy : y ∈ cycles (homFilt C) (totDiff n C S.d) 1 p,
        bwd y = DirectSum.lof k ℤ _ p ((denom _ _ 1 p).mkQ ⟨y, hy⟩) := by
      intro y hy
      induction y using DFinsupp.induction with
      | h0 => intro _; symm; exact map_zero _
      | ha a v w hwa hv ih =>
        intro hyc
        have hap : a.1 = p := hy a (by
          rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hwa, add_zero]; exact hv)
        have hw : ∀ b, w b ≠ 0 → b.1 = p := fun b hb => hy b (by
          by_cases hba : b = a
          · rw [hba] at hb; exact False.elim (hb hwa)
          · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hba, zero_add]; exact hb)
        have hwc : w ∈ cycles (homFilt C) (totDiff n C S.d) 1 p :=
          ⟨fun b hb => (hw b hb).symm ▸ le_rfl,
            totDiff_mem_homFilt_succ S p (fun b hb => (hw b hb).symm ▸ le_rfl)⟩
        have hac : DFinsupp.single a v ∈ cycles (homFilt C) (totDiff n C S.d) 1 p :=
          ⟨hap ▸ lof_mem_coordSub _ a v le_rfl,
            totDiff_mem_homFilt_succ S p (hap ▸ lof_mem_coordSub _ a v le_rfl)⟩
        rw [map_add, ih hw hwc]
        have h1 : bwd (DFinsupp.single a v) =
            DirectSum.lof k ℤ _ p ((denom _ _ 1 p).mkQ ⟨DFinsupp.single a v, hac⟩) := by
          subst hap
          change bwd (DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v) = _
          simp only [bwd, DirectSum.toModule_lof, LinearMap.comp_apply]
          rfl
        rw [h1, ← map_add, ← map_add]; rfl
    rw [hbwd_eq (projH C p x) (fun a ha => by
      rw [projH_apply] at ha; split_ifs at ha with h; exact h; exact False.elim (ha rfl)) hproj_cyc]
    congr 1
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      denom, Submodule.mem_comap]
    apply Submodule.mem_sup_left
    change projH C p x - x ∈ _
    rw [show projH C p x - x = -(x - projH C p x) by abel]
    have hm := (homFilt C (p + 1)).neg_mem hdiff_mem
    have he : p + 1 + (((1 : ℕ) : ℤ) - 1) = p + 1 := by omega
    exact ⟨hm, he.symm ▸ homFilt_anti (by omega : p + 1 ≤ p + 1 + 1)
      (totDiff_mem_homFilt_succ S (p + 1) hm)⟩
  exact {
    toLinearMap := fwd
    invFun := bwd
    left_inv := LinearMap.congr_fun hbf
    right_inv := LinearMap.congr_fun hfb }

private lemma homPageOneEquivTot_diff {n : ℕ} {C : ℤ → ℤ → Type u}
    [∀ h q, AddCommGroup (C h q)] [∀ h q, Module k (C h q)]
    (S : SzaboDiff n C) (x : TotalPage (homFilt C) (totDiff n C S.d) 1) :
    homPageOneEquivTot S (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq 1 x) =
      khDiff C S.d (homPageOneEquivTot S x) := by
  have hsym : ∀ y : Tot C,
      homPageOneEquivTot S
        (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq 1 ((homPageOneEquivTot S).symm y)) =
        khDiff C S.d y := by
    intro y
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha a v w _ _ ih =>
      rw [map_add, map_add, map_add, map_add, ih, ← lof_single (fun e => C e.1 e.2) a v]
      congr 1
      have hfwd_lof : ∀ (p : ℤ) (z : cycles (homFilt C) (totDiff n C S.d) 1 p),
          homPageOneEquivTot S (DirectSum.lof k ℤ _ p ((denom _ _ 1 p).mkQ z)) =
            projH C p z.1 := by
        intro p z
        dsimp only [homPageOneEquivTot]
        simp only [LinearEquiv.coe_mk, DirectSum.toModule_lof]
        rfl
      have hsym_lof : (homPageOneEquivTot S).symm
          (DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v) =
          DirectSum.lof k ℤ (Page (homFilt C) (totDiff n C S.d) 1) a.1
            ((denom (homFilt C) (totDiff n C S.d) 1 a.1).mkQ
              ⟨DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v,
                ⟨lof_mem_coordSub _ a v le_rfl,
                 totDiff_mem_homFilt_succ S a.1 (lof_mem_coordSub _ a v le_rfl)⟩⟩) := by
        rw [LinearEquiv.symm_apply_eq, hfwd_lof]
        ext b; rw [projH_apply]
        by_cases hba : b = a
        · subst hba; simp
        · rw [lof_ne (fun e => C e.1 e.2) v hba]; split_ifs <;> rfl
      rw [hsym_lof]
      simp only [totalPageDiff, DirectSum.toModule_lof, LinearMap.comp_apply]
      change homPageOneEquivTot S (DirectSum.lof k ℤ _ (a.1 + (1 : ℕ))
          ((denom _ _ 1 (a.1 + (1 : ℕ))).mkQ _)) = _
      rw [hfwd_lof]
      change projH C (a.1 + (1 : ℕ))
          (totDiff n C S.d (DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v)) =
        khDiff C S.d (DirectSum.lof k (ℤ × ℤ) (fun e => C e.1 e.2) a v)
      ext b
      rw [projH_apply]
      simp only [khDiff, totDiff, LinearMap.sum_apply, shiftMap_apply_lof]
      by_cases hn : 1 ≤ n
      · have h1m : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
        by_cases hba : b.1 = a.1 + (1 : ℕ)
        · rw [if_pos hba, DFinsupp.finsetSum_apply, Finset.sum_eq_single 1]
          · intro i hi hi1
            have hi2 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
            exact lof_ne (fun e : ℤ × ℤ => C e.1 e.2) _ fun e => by
              have := congrArg Prod.fst e; dsimp only at this; omega
          · intro hnm; exact False.elim (hnm h1m)
        · rw [if_neg hba]
          have hne : b ≠ (a.1 + (1 : ℕ), a.2 + (2 * (1 : ℤ) - 2)) :=
            fun e => hba (congrArg Prod.fst e)
          exact (lof_ne (fun e : ℤ × ℤ => C e.1 e.2) ((S.d 1 a.1 a.2) v) hne).symm
      · have h0n : n = 0 := by omega
        subst h0n
        have hd1 : S.d 1 a.1 a.2 = 0 := S.d_zero 1 (Or.inr (by omega)) a.1 a.2
        simp [hd1]
  simpa using hsym (homPageOneEquivTot S x)

private def homologyEquivOfConj {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] V} {g : W →ₗ[k] W}
    (e : V ≃ₗ[k] W) (he : ∀ x, e (f x) = g (e x)) :
    Homology f ≃ₗ[k] Homology g := by
  have hker : ∀ x : V, x ∈ LinearMap.ker f ↔ e x ∈ LinearMap.ker g := fun x => by
    simp only [LinearMap.mem_ker, ← he x, LinearEquiv.map_eq_zero_iff]
  let eK : LinearMap.ker f ≃ₗ[k] LinearMap.ker g :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _ (e.toLinearMap.comp (LinearMap.ker f).subtype)
        (fun x => (hker x.1).mp x.2))
      (LinearMap.codRestrict _ (e.symm.toLinearMap.comp (LinearMap.ker g).subtype)
        (fun y => (hker (e.symm y.1)).mpr (by rw [LinearEquiv.apply_symm_apply]; exact y.2)))
      (by ext ⟨y, _⟩; exact e.apply_symm_apply y)
      (by ext ⟨x, _⟩; exact e.symm_apply_apply x)
  exact quotEquivOfLinearEquiv _ _ eK fun ⟨x, _⟩ => by
    simp only [Submodule.mem_comap, LinearMap.mem_range, Submodule.coe_subtype]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨e u, by rw [← he u]; exact congrArg e hu⟩
    · rintro ⟨v, hv⟩
      refine ⟨e.symm v, e.injective ?_⟩
      rw [he, LinearEquiv.apply_symm_apply]; exact hv

/-! ### Part (5): Stabilization on bounded (finite-support) complexes -/

private lemma bounded_filtration_split {W : Type u} [AddCommGroup W] [Module k W]
    (G : ℤ → Submodule k W) (hG : Antitone G) (a : ℤ) (m : ℕ)
    (htop : G a = ⊤) (hbot : G (a + m) = ⊥) :
    Nonempty (W ≃ₗ[k]
      ⨁ p : Fin m, (G (a + p.1) ⧸ (G (a + p.1 + 1)).comap (G (a + p.1)).subtype)) := by
  induction m generalizing a W with
  | zero =>
    have hsub : Subsingleton W := by
      have : (⊤ : Submodule k W) = ⊥ := by rw [← htop]; simpa using hbot
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ (⊥ : Submodule k W) := this ▸ trivial
      have hy : y ∈ (⊥ : Submodule k W) := this ▸ trivial
      rw [Submodule.mem_bot] at hx hy; rw [hx, hy]
    exact ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => (smul_zero _).symm
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun y => by ext i; exact Fin.elim0 i }⟩
  | succ m ih =>
    let S₁ : Submodule k W := G (a + 1)
    obtain ⟨K, hK⟩ : ∃ K : Submodule k W, IsCompl S₁ K := by
      let _ : Field k := zmod2Field
      exact Submodule.exists_isCompl S₁
    have hGK : Antitone (fun q : ℤ => (G q).comap S₁.subtype) :=
      fun _ _ hxy => Submodule.comap_mono (hG hxy)
    have htop' : (G (a + 1)).comap S₁.subtype = ⊤ := by ext ⟨x, _⟩; simp [S₁]
    have hbot' : (G (a + 1 + m)).comap S₁.subtype = ⊥ := by
      ext ⟨x, _⟩
      have he : a + 1 + (m : ℤ) = a + ((m + 1 : ℕ) : ℤ) := by omega
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
      rw [he, hbot, Submodule.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    obtain ⟨eRest⟩ := ih (fun q => (G q).comap S₁.subtype) hGK (a + 1) htop' hbot'
    let P (p : Fin (m + 1)) :=
      G (a + p.1) ⧸ (G (a + p.1 + 1)).comap (G (a + p.1)).subtype
    have hhead : (W ⧸ S₁) ≃ₗ[k] P 0 :=
      quotEquivOfLinearEquiv S₁ _
        ((LinearEquiv.ofTop (G a) htop).symm.trans (LinearEquiv.ofEq _ _ (by simp)))
        fun x => by
          have hz : a + ((0 : Fin (m + 1)).1 : ℤ) + 1 = a + 1 := by simp
          simp only [S₁, Submodule.mem_comap, Submodule.coe_subtype, hz]
          rfl
    have htail : ∀ j : Fin m,
        ((G (a + 1 + j.1)).comap S₁.subtype ⧸
          ((G (a + 1 + j.1 + 1)).comap S₁.subtype).comap
            ((G (a + 1 + j.1)).comap S₁.subtype).subtype) ≃ₗ[k] P j.succ := fun j => by
      have hle : G (a + 1 + j.1) ≤ S₁ := hG (by omega)
      have hej : a + 1 + (j.1 : ℤ) = a + ((j.succ : Fin (m + 1)).1 : ℤ) := by
        simp [Fin.val_succ]; omega
      let eSub : (G (a + 1 + j.1)).comap S₁.subtype ≃ₗ[k] G (a + (j.succ : Fin (m + 1)).1) :=
        LinearEquiv.ofLinearMap
          (LinearMap.codRestrict _ (S₁.subtype.comp (Submodule.subtype _))
            (fun ⟨⟨_, _⟩, hx⟩ => by rw [← hej]; exact hx))
          (LinearMap.codRestrict _
            (LinearMap.codRestrict S₁ (Submodule.subtype _)
              (fun ⟨_, hx⟩ => hle (by rw [hej]; exact hx)))
            (fun ⟨x, hx⟩ => by show x ∈ G (a + 1 + j.1); rw [hej]; exact hx))
          (by ext ⟨_, _⟩; rfl) (by ext ⟨⟨_, _⟩, _⟩; rfl)
      exact quotEquivOfLinearEquiv _ _ eSub fun ⟨⟨x, _⟩, _⟩ => by
        simp only [Submodule.mem_comap, Submodule.coe_subtype, eSub, hej]
        rfl
    have hWsplit : W ≃ₗ[k] (W ⧸ S₁) × S₁ :=
      (Submodule.prodEquivOfIsCompl S₁ K hK).symm.trans
        ((LinearEquiv.prodComm k S₁ K).trans
          ((Submodule.quotientEquivOfIsCompl S₁ K hK).symm.prodCongr (LinearEquiv.refl k S₁)))
    let toDS : (W ⧸ S₁) × S₁ →ₗ[k] ⨁ p : Fin (m + 1), P p :=
      LinearMap.coprod
        ((DirectSum.lof k (Fin (m + 1)) P 0).comp hhead.toLinearMap)
        ((DirectSum.toModule k (Fin m) (⨁ p : Fin (m + 1), P p) fun j =>
          (DirectSum.lof k (Fin (m + 1)) P j.succ).comp (htail j).toLinearMap).comp
          eRest.toLinearMap)
    let fromDS : (⨁ p : Fin (m + 1), P p) →ₗ[k] (W ⧸ S₁) × S₁ :=
      DirectSum.toModule k (Fin (m + 1)) ((W ⧸ S₁) × S₁) fun p =>
        Fin.cases
          ((LinearMap.inl k (W ⧸ S₁) S₁).comp hhead.symm.toLinearMap)
          (fun j => (LinearMap.inr k (W ⧸ S₁) S₁).comp
            (eRest.symm.toLinearMap.comp
              ((DirectSum.lof k (Fin m) _ j).comp (htail j).symm.toLinearMap)))
          p
    have hfb : toDS.comp fromDS = LinearMap.id := by
      apply DirectSum.linearMap_ext
      intro p
      refine Fin.cases ?_ (fun j => ?_) p
      · apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fromDS, DirectSum.toModule_lof,
          Fin.cases_zero, toDS, LinearMap.coprod_apply, LinearMap.inl_apply, map_zero, add_zero,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      · apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fromDS, DirectSum.toModule_lof,
          Fin.cases_succ, toDS, LinearMap.coprod_apply, LinearMap.inr_apply, map_zero, zero_add,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    have hbf : ∀ x : (W ⧸ S₁) × S₁, fromDS (toDS x) = x := by
      rintro ⟨u, v⟩
      have hu : fromDS (DirectSum.lof k (Fin (m + 1)) P 0 (hhead u)) = (u, 0) := by
        simp only [fromDS, DirectSum.toModule_lof, Fin.cases_zero, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.inl_apply]
      have hv : ∀ w : ⨁ j : Fin m,
          (G (a + 1 + j.1)).comap S₁.subtype ⧸
            ((G (a + 1 + j.1 + 1)).comap S₁.subtype).comap
              ((G (a + 1 + j.1)).comap S₁.subtype).subtype,
          fromDS (DirectSum.toModule k (Fin m) (⨁ p : Fin (m + 1), P p)
            (fun j => (DirectSum.lof k (Fin (m + 1)) P j.succ).comp (htail j).toLinearMap) w) =
            (0, eRest.symm w) := by
        intro w
        induction w using DFinsupp.induction with
        | h0 => simp only [map_zero]; rfl
        | ha j t y _ _ ihy =>
          rw [← lof_single (fun i : Fin m =>
                (G (a + 1 + i.1)).comap S₁.subtype ⧸
                  ((G (a + 1 + i.1 + 1)).comap S₁.subtype).comap
                    ((G (a + 1 + i.1)).comap S₁.subtype).subtype) j t,
              map_add, map_add, map_add, ihy, DirectSum.toModule_lof, LinearMap.comp_apply]
          have h1 : fromDS (DirectSum.lof k (Fin (m + 1)) P j.succ (htail j t)) =
              (0, eRest.symm (DirectSum.lof k (Fin m) _ j t)) := by
            simp only [fromDS, DirectSum.toModule_lof, Fin.cases_succ, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.inr_apply]
          rw [LinearEquiv.coe_toLinearMap, h1, Prod.mk_add_mk, zero_add]
      change fromDS (DirectSum.lof k (Fin (m + 1)) P 0 (hhead u) +
        DirectSum.toModule k (Fin m) (⨁ p : Fin (m + 1), P p)
          (fun j => (DirectSum.lof k (Fin (m + 1)) P j.succ).comp (htail j).toLinearMap)
          (eRest v)) = (u, v)
      rw [map_add, hu, hv (eRest v), LinearEquiv.symm_apply_apply, Prod.mk_add_mk, add_zero,
        zero_add]
    let eDS : ((W ⧸ S₁) × S₁) ≃ₗ[k] ⨁ p : Fin (m + 1), P p :=
      { toLinearMap := toDS
        invFun := fromDS
        left_inv := hbf
        right_inv := LinearMap.congr_fun hfb }
    exact ⟨hWsplit.trans eDS⟩

private lemma stabilization_of_bounded {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) (hF : Antitone F) (δ : V →ₗ[k] V) (hδ2 : δ.comp δ = 0)
    (a b : ℤ) (hab : a ≤ b) (htop : F a = ⊤) (hbot : F (b + 1) = ⊥) :
    let R : ℕ := (b - a + 1).toNat
    ∀ r : ℕ, R ≤ r →
      totalPageDiff F δ hδ2 r = 0 ∧
      Nonempty (TotalPage F δ r ≃ₗ[k] Homology δ) := by
  intro R r hr
  have hrZ : b - a + 1 ≤ (r : ℤ) := by omega
  have hFtop : ∀ p ≤ a, F p = ⊤ := fun p hp => eq_top_iff.mpr (htop ▸ hF hp)
  have hFbot : ∀ p ≥ b + 1, F p = ⊥ := fun p hp => eq_bot_iff.mpr (hbot ▸ hF hp)
  have hzero_out : ∀ p : ℤ, p < a ∨ b < p → Subsingleton (Page F δ r p) := by
    intro p hp
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    induction (x - y) using Submodule.Quotient.induction_on with | _ z =>
    rw [Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap]
    apply Submodule.mem_sup_left
    rcases hp with hlt | hgt
    · refine ⟨by rw [hFtop (p + 1) (by omega)]; trivial, ?_⟩
      show δ z.1 ∈ F (p + 1 + ((r : ℤ) - 1))
      have he : p + 1 + ((r : ℤ) - 1) = p + r := by omega
      rw [he]; exact z.2.2
    · have hz0 : z.1 = 0 := by
        have := z.2.1; rw [hFbot p (by omega), Submodule.mem_bot] at this; exact this
      show z.1 ∈ cycles F δ ((r : ℤ) - 1) (p + 1)
      rw [hz0]; exact (cycles _ _ _ _).zero_mem
  constructor
  · apply DirectSum.linearMap_ext
    intro p; ext z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, totalPageDiff, DirectSum.toModule_lof]
    by_cases hp : p < a ∨ b < p
    · have hz_eq : z = 0 := @Subsingleton.elim _ (hzero_out p hp) z 0
      rw [hz_eq, map_zero, map_zero]
    · have hpr : b < p + (r : ℤ) := by omega
      have : pageDiff F δ hδ2 r p z = 0 :=
        @Subsingleton.elim _ (hzero_out (p + r) (Or.inr hpr)) _ 0
      rw [this, map_zero]
  · let G (p : ℤ) : Submodule k (Homology δ) :=
      ((F p).comap (LinearMap.ker δ).subtype).map (Submodule.mkQ _)
    have hGa : Antitone G := fun _ _ hxy =>
      Submodule.map_mono (Submodule.comap_mono (hF hxy))
    have hGtop : G a = ⊤ := by
      ext z
      induction z using Submodule.Quotient.induction_on with | _ x =>
      simp [G, htop]
    have hGbot : G (a + R) = ⊥ := by
      ext z
      simp only [G, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩
        have hx0 : x = 0 := by
          rw [hFbot _ (by omega : a + (R : ℤ) ≥ b + 1), Submodule.mem_bot] at hx; exact hx
        subst hx0; rfl
      · intro hz; subst hz; exact ⟨0, by simp, rfl⟩
    obtain ⟨eSplit⟩ := bounded_filtration_split G hGa a R hGtop hGbot
    have hpiece : ∀ p : Fin R,
        Nonempty (Page F δ r (a + p.1) ≃ₗ[k]
          (G (a + p.1) ⧸ (G (a + p.1 + 1)).comap (G (a + p.1)).subtype)) := by
      intro p
      have hZ : cycles F δ r (a + p.1) = F (a + p.1) ⊓ LinearMap.ker δ := by
        ext x; simp [cycles, LinearMap.mem_ker, hFbot (a + p.1 + r) (by omega)]
      have hZm : cycles F δ ((r : ℤ) - 1) (a + p.1 + 1) = F (a + p.1 + 1) ⊓ LinearMap.ker δ := by
        ext x
        have he : a + (p.1 : ℤ) + 1 + ((r : ℤ) - 1) = a + p.1 + r := by omega
        simp [cycles, LinearMap.mem_ker, he, hFbot (a + p.1 + r) (by omega)]
      have hB : boundaries F δ ((r : ℤ) - 1) (a + p.1) = F (a + p.1) ⊓ LinearMap.range δ := by
        ext x; simp [boundaries, hFtop (a + (p.1 : ℤ) - ((r : ℤ) - 1)) (by omega)]
      let toG : cycles F δ r (a + p.1) →ₗ[k] G (a + p.1) :=
        LinearMap.codRestrict (G (a + p.1))
          ((Submodule.mkQ _).comp
            (LinearMap.codRestrict (LinearMap.ker δ) (cycles F δ r (a + p.1)).subtype
              (fun x => (hZ.le x.2).2)))
          (fun x => ⟨⟨x.1, (hZ.le x.2).2⟩, x.2.1, rfl⟩)
      have hsurj : Function.Surjective toG := by
        rintro ⟨_, ⟨⟨x, hxk⟩, hxf, rfl⟩⟩
        exact ⟨⟨x, hZ.ge ⟨hxf, hxk⟩⟩, rfl⟩
      let subG := (G (a + p.1 + 1)).comap (G (a + p.1)).subtype
      have hker : LinearMap.ker (subG.mkQ.comp toG) = denom F δ r (a + p.1) := by
        ext ⟨x, hx⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, denom, hZm, hB]
        constructor
        · rintro ⟨⟨y, hyk⟩, hyf, hyx⟩
          have hsub : x - y ∈ LinearMap.range δ := by
            have h0 : (Submodule.mkQ _ : LinearMap.ker δ →ₗ[k] Homology δ)
                ⟨x - y, (LinearMap.ker δ).sub_mem (hZ.le hx).2 hyk⟩ = 0 := by
              have : (⟨x - y, _⟩ : LinearMap.ker δ) = ⟨x, (hZ.le hx).2⟩ - ⟨y, hyk⟩ := rfl
              rw [this, map_sub, sub_eq_zero]; exact hyx.symm
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
            exact h0
          refine Submodule.mem_sup.mpr ⟨y, ⟨hyf, hyk⟩, x - y, ?_, by abel⟩
          exact ⟨(F _).sub_mem hx.1 (hF (by omega : a + (p.1 : ℤ) ≤ a + p.1 + 1) hyf), hsub⟩
        · intro hmem
          obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
          refine ⟨⟨u, hu.2⟩, hu.1, ?_⟩
          change (Submodule.mkQ _ : LinearMap.ker δ →ₗ[k] Homology δ) ⟨u, hu.2⟩ =
            Submodule.mkQ _ ⟨x, (hZ.le hx).2⟩
          rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
            Submodule.mem_comap]
          have hux : u - x = -v := eq_neg_of_add_eq_zero_left (by
            calc u - x + v = u + v - x := by abel
              _ = x - x := by rw [show u + v = x from huv]
              _ = 0 := sub_self x)
          change u - x ∈ LinearMap.range δ
          rw [hux]; exact (LinearMap.range δ).neg_mem hv.2
      exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
        ((subG.mkQ.comp toG).quotKerEquivOfSurjective
          ((Submodule.mkQ_surjective subG).comp hsurj))⟩
    let Q (p : Fin R) : Type u :=
      G (a + p.1) ⧸ (G (a + p.1 + 1)).comap (G (a + p.1)).subtype
    let eP (p : Fin R) : Page F δ r (a + p.1) ≃ₗ[k] Q p := Classical.choice (hpiece p)
    let toFin : TotalPage F δ r →ₗ[k] ⨁ p : Fin R, Q p :=
      DirectSum.toModule k ℤ (⨁ p : Fin R, Q p) fun q =>
        if hq : a ≤ q ∧ q < a + R then
          let idx : Fin R := ⟨(q - a).toNat, by omega⟩
          (DirectSum.lof k (Fin R) Q idx).comp
            ((eP idx).toLinearMap.comp
              (pageCast F δ r (by dsimp [idx]; omega : q = a + idx.1)).toLinearMap)
        else 0
    let fromFin : (⨁ p : Fin R, Q p) →ₗ[k] TotalPage F δ r :=
      DirectSum.toModule k (Fin R) (TotalPage F δ r) fun p =>
        (DirectSum.lof k ℤ (Page F δ r) (a + p.1)).comp (eP p).symm.toLinearMap
    have eTP : TotalPage F δ r ≃ₗ[k] ⨁ p : Fin R, Q p :=
      LinearEquiv.ofLinearMap toFin fromFin
        (by
          apply DirectSum.linearMap_ext; intro p; apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.id_apply, fromFin, toFin,
            DirectSum.toModule_lof]
          have hq : a ≤ a + (p.1 : ℤ) ∧ a + (p.1 : ℤ) < a + R := ⟨by omega, by omega⟩
          rw [dif_pos hq]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          have hcast : ∀ {j : Fin R} (hj : j = p) (h : a + (p.1 : ℤ) = a + (j.1 : ℤ)),
              DirectSum.lof k (Fin R) Q j (eP j (pageCast F δ r h ((eP p).symm v))) =
                DirectSum.lof k (Fin R) Q p v := by
            rintro j rfl _; simp [pageCast]
          exact hcast (Fin.ext (by dsimp only; omega)) _)
        (by
          apply DirectSum.linearMap_ext; intro q; apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toFin, DirectSum.toModule_lof]
          by_cases hq : a ≤ q ∧ q < a + R
          · rw [dif_pos hq]
            simp only [fromFin, DirectSum.toModule_lof, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap]
            rw [LinearEquiv.symm_apply_apply]
            have hcast : ∀ {q' : ℤ} (h1 : q = q') (h2 : q' = q),
                DirectSum.lof k ℤ (Page F δ r) q' (pageCast F δ r h1 v) =
                  DirectSum.lof k ℤ (Page F δ r) q v := by
              rintro q' rfl _; rfl
            exact hcast _ (by omega)
          · rw [dif_neg hq]
            simp only [LinearMap.zero_apply, map_zero]
            have : v = 0 := @Subsingleton.elim _ (hzero_out q (by omega)) v 0
            rw [this, map_zero])
    exact ⟨eTP.trans eSplit.symm⟩

/-! ### Part (6): Strict finrank drop when `d_2 ≠ 0` -/

private lemma finrank_homology_lt_of_ne_zero {W : Type u} [AddCommGroup W] [Module k W]
    [Module.Finite k W] (f : W →ₗ[k] W) (hf2 : f.comp f = 0) (hne : f ≠ 0) :
    Module.finrank k (Homology f) < Module.finrank k W := by
  let _ : Field k := zmod2Field
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun hf2 x
  have h1 : Module.finrank k (Homology f) +
      Module.finrank k ((LinearMap.range f).comap (LinearMap.ker f).subtype) =
      Module.finrank k (LinearMap.ker f) :=
    Submodule.finrank_quotient_add_finrank _
  have hrc : Module.finrank k ((LinearMap.range f).comap (LinearMap.ker f).subtype) =
      Module.finrank k (LinearMap.range f) :=
    LinearEquiv.finrank_eq
      (LinearEquiv.ofLinearMap
        (LinearMap.codRestrict _ ((LinearMap.ker f).subtype.comp (Submodule.subtype _))
          (fun x => x.2))
        (LinearMap.codRestrict _ (Submodule.inclusion hle) (fun x => x.2))
        (by ext ⟨_, _⟩; rfl) (by ext ⟨⟨_, _⟩, _⟩; rfl))
  have h2 : Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.ker f) =
      Module.finrank k W :=
    by
      rw [← LinearEquiv.finrank_eq f.quotKerEquivRange]
      exact Submodule.finrank_quotient_add_finrank _
  have hpos : 0 < Module.finrank k (LinearMap.range f) := by
    by_contra h0
    have hbot : LinearMap.range f = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    apply hne; ext x
    have hx : f x ∈ (⊥ : Submodule k W) := hbot ▸ ⟨x, rfl⟩
    exact (Submodule.mem_bot k).mp hx
  omega

/-! ### Part (7): Explicit 2-dimensional odd-quantum-parity witness with `d_2 ≠ 0` -/

private def witnessSub (h q : ℤ) : Submodule k (ULift.{u} k) :=
  if (h = 2 ∧ q = 9) ∨ (h = 4 ∧ q = 11) then ⊤ else ⊥

private abbrev WitnessC (h q : ℤ) : Type u := witnessSub.{u} h q

private def witnessD (i : ℕ) (h q : ℤ) :
    WitnessC.{u} h q →ₗ[k] WitnessC.{u} (h + i) (q + (2 * (i : ℤ) - 2)) :=
  if hi : i = 2 ∧ h = 2 ∧ q = 9 then
    { toFun := fun x => ⟨x.1, by rcases hi with ⟨rfl, rfl, rfl⟩; simp [witnessSub]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

private lemma witnessD_zero (i : ℕ) (hi : i = 0 ∨ 2 < i) (h q : ℤ) :
    witnessD.{u} i h q = 0 := by
  have hne : ¬ (i = 2 ∧ h = 2 ∧ q = 9) := by omega
  simp [witnessD, hne]

private lemma witness_totDiff_eq :
    totDiff 2 WitnessC.{u} witnessD.{u} = shiftMap WitnessC.{u} 2 (witnessD.{u} 2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
  simp only [totDiff, hIcc, Finset.sum_pair (by omega : 1 ≠ 2)]
  have h1 : shiftMap WitnessC.{u} 1 (witnessD.{u} 1) = 0 := by
    apply DirectSum.linearMap_ext; intro a; ext v
    simp [shiftMap_apply_lof, witnessD]
  rw [h1, zero_add]

private lemma witness_d_sq :
    (totDiff 2 WitnessC.{u} witnessD.{u}).comp (totDiff 2 WitnessC.{u} witnessD.{u}) = 0 := by
  rw [witness_totDiff_eq]
  apply DirectSum.linearMap_ext; intro a; ext v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, shiftMap_apply_lof]
  rcases a with ⟨ah, aq⟩
  by_cases ha : ah = 2 ∧ aq = 9
  · rcases ha with ⟨rfl, rfl⟩; simp [witnessD]
  · simp [witnessD, ha]

private def witnessS : SzaboDiff 2 WitnessC.{u} where
  d := witnessD.{u}
  d_zero := witnessD_zero.{u}
  d_sq := witness_d_sq.{u}

private lemma witness_finite : Module.Finite k (Tot WitnessC.{u}) := by
  let e1 : Tot WitnessC.{u} :=
    DirectSum.lof k (ℤ × ℤ) (fun a => WitnessC.{u} a.1 a.2) (2, 9) ⟨⟨1⟩, by simp [witnessSub]⟩
  let e2 : Tot WitnessC.{u} :=
    DirectSum.lof k (ℤ × ℤ) (fun a => WitnessC.{u} a.1 a.2) (4, 11) ⟨⟨1⟩, by simp [witnessSub]⟩
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_def]
  refine ⟨{e1, e2}, Set.toFinite _, eq_top_iff.mpr fun x _ => ?_⟩
  induction x using DFinsupp.induction with
  | h0 => exact (Submodule.span k _).zero_mem
  | ha a v y _ _ ih =>
    refine (Submodule.span k _).add_mem ?_ (ih trivial)
    by_cases h1 : a = (2, 9)
    · subst h1
      have : DFinsupp.single (2, 9) v = v.1.down • e1 := by
        ext b
        by_cases hb : b = (2, 9)
        · subst hb
          change v.1.down = v.1.down * ((e1 (2, 9)).1.down)
          simp [e1]
        · rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne hb,
            lof_ne (fun e => WitnessC.{u} e.1 e.2) _ hb, smul_zero]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e1 _))
    · by_cases h2 : a = (4, 11)
      · subst h2
        have : DFinsupp.single (4, 11) v = v.1.down • e2 := by
          ext b
          by_cases hb : b = (4, 11)
          · subst hb
            change v.1.down = v.1.down * ((e2 (4, 11)).1.down)
            simp [e2]
          · rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne hb,
              lof_ne (fun e => WitnessC.{u} e.1 e.2) _ hb, smul_zero]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem e1 rfl))
      · have hv0 : v = 0 := by
          have hm := v.2
          have : ¬ ((a.1 = 2 ∧ a.2 = 9) ∨ (a.1 = 4 ∧ a.2 = 11)) := by
            rintro (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩)
            · exact h1 (Prod.ext ha1 ha2)
            · exact h2 (Prod.ext ha1 ha2)
          simp [witnessSub, this] at hm
          exact hm
        rw [hv0, DFinsupp.single_zero]
        exact (Submodule.span k _).zero_mem

private lemma witness_d2_ne_zero :
    totalPageDiff (homFilt WitnessC.{u}) (totDiff 2 WitnessC.{u} witnessS.{u}.d)
      witnessS.{u}.d_sq 2 ≠ 0 := by
  intro h0
  let v1 : WitnessC.{u} 2 9 := ⟨⟨1⟩, by simp [witnessSub]⟩
  let e1 : Tot WitnessC.{u} :=
    DirectSum.lof k (ℤ × ℤ) (fun a => WitnessC.{u} a.1 a.2) (2, 9) v1
  let v2 : WitnessC.{u} 4 11 := ⟨⟨1⟩, by simp [witnessSub]⟩
  let e2 : Tot WitnessC.{u} :=
    DirectSum.lof k (ℤ × ℤ) (fun a => WitnessC.{u} a.1 a.2) (4, 11) v2
  have hde1 : totDiff 2 WitnessC.{u} witnessS.{u}.d e1 = e2 := by
    change totDiff 2 WitnessC.{u} witnessD.{u} e1 = e2
    rw [witness_totDiff_eq]
    exact shiftMap_apply_lof 2 (witnessD.{u} 2) (2, 9) v1
  have he1c : e1 ∈ cycles (homFilt WitnessC.{u})
      (totDiff 2 WitnessC.{u} witnessS.{u}.d) 2 2 := by
    refine ⟨lof_mem_coordSub _ (2, 9) v1 le_rfl, ?_⟩
    rw [hde1]; exact lof_mem_coordSub _ (4, 11) v2 (by omega)
  have hzero := congrArg
    (fun f => f (DirectSum.lof k ℤ _ 2 ((denom _ _ 2 2).mkQ ⟨e1, he1c⟩)) (2 + (2 : ℕ))) h0
  simp only [LinearMap.zero_apply, DFinsupp.zero_apply, totalPageDiff, DirectSum.toModule_lof,
    LinearMap.comp_apply, lof_eq] at hzero
  change (denom _ _ 2 (2 + 2)).mkQ ⟨totDiff 2 WitnessC.{u} witnessS.{u}.d e1, _⟩ = 0 at hzero
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, denom, Submodule.mem_comap] at hzero
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hzero
  have hu0 : u (4, 11) = 0 := by
    by_contra hne; have := hu.1 (4, 11) hne; dsimp only at this; omega
  have hw0 : w = 0 := by
    obtain ⟨y, hy, rfl⟩ := hw.2
    change totDiff 2 WitnessC.{u} witnessD.{u} y = 0
    rw [witness_totDiff_eq]
    have hkill : ∀ z : Tot WitnessC.{u}, (∀ c, z c ≠ 0 → 3 ≤ c.1) →
        shiftMap WitnessC.{u} 2 (witnessD.{u} 2) z = 0 := by
      intro z hz
      induction z using DFinsupp.induction with
      | h0 => simp
      | ha c t z' hzc ht ih =>
        rw [map_add, ih (fun d hd => hz d (by
          by_cases hdc : d = c
          · rw [hdc] at hd; exact False.elim (hd hzc)
          · rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hdc, zero_add]; exact hd)),
          ← lof_single (fun e => WitnessC.{u} e.1 e.2) c t, shiftMap_apply_lof]
        have hc3 : 3 ≤ c.1 := hz c (by
          rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hzc, add_zero]; exact ht)
        have hne2 : c.1 ≠ 2 := by omega
        simp [witnessD, hne2]
    exact hkill y fun c hc => by have := hy c hc; dsimp only at this; omega
  change u + w = totDiff 2 WitnessC.{u} witnessS.d e1 at huw
  have hval : (u + w) (4, 11) = e2 (4, 11) := by rw [huw, hde1]
  rw [DFinsupp.add_apply, hu0, hw0, DFinsupp.zero_apply, zero_add] at hval
  have he2 : e2 (4, 11) = v2 := lof_eq (fun e => WitnessC.{u} e.1 e.2) (4, 11) v2
  rw [he2] at hval
  exact one_ne_zero (congrArg (fun t : WitnessC.{u} 4 11 => t.1.down) hval.symm)

end OMA.S_mo_404473.Proof

theorem OMA.solution : type_of% @OMA.S_mo_404473.main := by
  open OMA.S_mo_404473 OMA.S_mo_404473.Proof in
  constructor
  · intro n C hA hM S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨homFilt_anti, quantFilt_anti, halfQuantFilt_anti⟩
    · intro p
      exact ⟨totDiff_mem_homFilt S p, totDiff_mem_quantFilt S p, totDiff_mem_halfQuantFilt S p⟩
    · intro F hF r
      refine ⟨totalPageDiff_comp_self F (totDiff n C S.d) S.d_sq r, ?_⟩
      rcases hF with rfl | rfl | rfl
      · exact totalPage_homology_equiv (homFilt C) homFilt_anti _ S.d_sq r
      · exact totalPage_homology_equiv (quantFilt C) quantFilt_anti _ S.d_sq r
      · exact totalPage_homology_equiv (halfQuantFilt C) halfQuantFilt_anti _ S.d_sq r
    · intro r hr
      exact hom_equiv_quant_even S r hr
    · intro r hr
      exact hom_equiv_quant_odd S r hr
    · obtain ⟨e2⟩ := totalPage_homology_equiv (homFilt C) homFilt_anti _ S.d_sq 1
      let e1 : PageHomology (homFilt C) (totDiff n C S.d) S.d_sq 1 ≃ₗ[ZMod 2]
          Homology (khDiff C S.d) :=
        @homologyEquivOfConj (TotalPage (homFilt C) (totDiff n C S.d) 1) (Tot C)
          inferInstance inferInstance inferInstance inferInstance
          (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq 1) (khDiff C S.d)
          (homPageOneEquivTot S) (homPageOneEquivTot_diff S)
      have he2kh : TotalPage (homFilt C) (totDiff n C S.d) 2 ≃ₗ[ZMod 2]
          Homology (khDiff C S.d) := e2.symm.trans e1
      obtain ⟨_, eq1, _⟩ := hom_equiv_quant_odd S 2 le_rfl
      exact ⟨⟨he2kh⟩, ⟨eq1.symm.trans he2kh⟩⟩
    · intro i
      exact hom_equiv_halfQuant S i
    · rintro ⟨A, hA0⟩
      classical
      by_cases hAne : A.Nonempty
      · let aMin : ℤ := min (A.inf' hAne Prod.fst) (A.inf' hAne Prod.snd)
        let aMax : ℤ := max (A.sup' hAne Prod.fst) (A.sup' hAne Prod.snd)
        have hle : aMin ≤ aMax := by
          obtain ⟨p, hp⟩ := hAne
          have h1 := Finset.inf'_le (f := Prod.fst) hp
          have h2 := Finset.le_sup' (f := Prod.fst) hp
          omega
        have hhtop : homFilt C aMin = ⊤ := by
          ext x; simp only [Submodule.mem_top, iff_true]; intro p hp
          have hpA : p ∈ A := by
            by_contra hna; exact hp (@Subsingleton.elim _ (hA0 p hna) _ _)
          exact le_trans (min_le_left _ _) (Finset.inf'_le (f := Prod.fst) hpA)
        have hhbot : homFilt C (aMax + 1) = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          constructor
          · intro hx; ext p; by_contra hne
            have hpA : p ∈ A := by
              by_contra hna; exact hne (@Subsingleton.elim _ (hA0 p hna) _ _)
            have h1 := hx p hne
            have h3 : p.1 ≤ aMax := le_trans (Finset.le_sup' (f := Prod.fst) hpA) (le_max_left _ _)
            omega
          · intro h; rw [h]; exact (homFilt C _).zero_mem
        have hqtop : quantFilt C aMin = ⊤ := by
          ext x; simp only [Submodule.mem_top, iff_true]; intro p hp
          have hpA : p ∈ A := by
            by_contra hna; exact hp (@Subsingleton.elim _ (hA0 p hna) _ _)
          exact le_trans (min_le_right _ _) (Finset.inf'_le (f := Prod.snd) hpA)
        have hqbot : quantFilt C (aMax + 1) = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          constructor
          · intro hx; ext p; by_contra hne
            have hpA : p ∈ A := by
              by_contra hna; exact hne (@Subsingleton.elim _ (hA0 p hna) _ _)
            have h1 := hx p hne
            have h3 : p.2 ≤ aMax :=
              le_trans (Finset.le_sup' (f := Prod.snd) hpA) (le_max_right _ _)
            omega
          · intro h; rw [h]; exact (quantFilt C _).zero_mem
        refine ⟨(aMax - aMin + 1).toNat, fun r hr => ?_⟩
        obtain ⟨hd1, he1⟩ := stabilization_of_bounded
          (homFilt C) homFilt_anti _ S.d_sq aMin aMax hle hhtop hhbot r hr
        obtain ⟨hd2, he2⟩ := stabilization_of_bounded
          (quantFilt C) quantFilt_anti _ S.d_sq aMin aMax hle hqtop hqbot r hr
        exact ⟨hd1, hd2, he1, he2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        subst hAne
        have hhtop : homFilt C 0 = ⊤ := by
          ext x; simp only [Submodule.mem_top, iff_true]; intro p hp
          exact False.elim (hp (@Subsingleton.elim _ (hA0 p (Finset.notMem_empty p)) _ _))
        have hhbot : homFilt C 1 = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          constructor
          · intro _; ext p; exact @Subsingleton.elim _ (hA0 p (Finset.notMem_empty p)) _ _
          · intro h; rw [h]; exact (homFilt C 1).zero_mem
        have hqtop : quantFilt C 0 = ⊤ := by
          ext x; simp only [Submodule.mem_top, iff_true]; intro p hp
          exact False.elim (hp (@Subsingleton.elim _ (hA0 p (Finset.notMem_empty p)) _ _))
        have hqbot : quantFilt C 1 = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          constructor
          · intro _; ext p; exact @Subsingleton.elim _ (hA0 p (Finset.notMem_empty p)) _ _
          · intro h; rw [h]; exact (quantFilt C 1).zero_mem
        refine ⟨1, fun r hr => ?_⟩
        obtain ⟨hd1, he1⟩ := stabilization_of_bounded
          (homFilt C) homFilt_anti _ S.d_sq 0 0 le_rfl hhtop hhbot r hr
        obtain ⟨hd2, he2⟩ := stabilization_of_bounded
          (quantFilt C) quantFilt_anti _ S.d_sq 0 0 le_rfl hqtop hqbot r hr
        exact ⟨hd1, hd2, he1, he2⟩
    · intro hFin hd2
      have hFin1 : Module.Finite (ZMod 2) (TotalPage (homFilt C) (totDiff n C S.d) 1) :=
        Module.Finite.equiv (homPageOneEquivTot S).symm
      have hFinH1 : Module.Finite (ZMod 2)
          (PageHomology (homFilt C) (totDiff n C S.d) S.d_sq 1) :=
        @finite_homology (TotalPage (homFilt C) (totDiff n C S.d) 1)
          inferInstance inferInstance hFin1
          (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq 1)
      obtain ⟨e2⟩ := totalPage_homology_equiv (homFilt C) homFilt_anti _ S.d_sq 1
      have hFin2 : Module.Finite (ZMod 2) (TotalPage (homFilt C) (totDiff n C S.d) 2) := by
        let _ : Module.Finite (ZMod 2)
          (PageHomology (homFilt C) (totDiff n C S.d) S.d_sq 1) := hFinH1
        exact Module.Finite.equiv e2
      obtain ⟨e3⟩ := totalPage_homology_equiv (homFilt C) homFilt_anti _ S.d_sq 2
      obtain ⟨eq2, _, _⟩ := hom_equiv_quant_even S 2 (by omega)
      have hlt := @finrank_homology_lt_of_ne_zero
        (TotalPage (homFilt C) (totDiff n C S.d) 2)
        inferInstance inferInstance hFin2
        (totalPageDiff (homFilt C) (totDiff n C S.d) S.d_sq 2)
        (totalPageDiff_comp_self (homFilt C) (totDiff n C S.d) S.d_sq 2) hd2
      rw [LinearEquiv.finrank_eq e3.symm, ← LinearEquiv.finrank_eq eq2]
      exact hlt
  · refine ⟨WitnessC, inferInstance, inferInstance, witnessS, witness_finite, ?_,
      witness_d2_ne_zero⟩
    intro h q ⟨x, hx⟩
    have hm := x.2
    by_cases hp : (h = 2 ∧ q = 9) ∨ (h = 4 ∧ q = 11)
    · rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨4, by omega⟩
      · exact ⟨5, by omega⟩
    · simp [witnessSub, hp] at hm
      exact False.elim (hx hm)
