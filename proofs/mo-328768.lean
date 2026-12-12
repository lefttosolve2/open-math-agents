import OMAStatements.S_mo_328768

/-!
Proof of MO 328768: for every field `K` and `n ≥ 2`, `B_n` and `C_n` are connected,
stably equivalent, not Morita equivalent, and every connected finite-dimensional
`K`-algebra stably equivalent to `B_n` is Morita equivalent to `B_n` or `C_n`.
-/

open CategoryTheory OMA.S_mo_328768
open OMA.S_mo_328768 renaming
  UpperTriangular → UT, CyclicUpperTriangular → CUT, StableModCat → SM
open Submodule.Quotient (mk_eq_zero)
open Submodule.Quotient renaming mk → Qmk
open Submodule (mkQ_surjective mem_bot mem_sup disjoint_def range_subtype ker_mkQ
  liftQ linearMap_qext mkQ_apply)
open LinearMap (ker range prodMap single proj fst snd)
open LinearMap renaming congr_fun → lmCF, ext → lmExt, zero_apply → lmZ
open ConcreteCategory renaming ext → ccExt
open FGModuleCat (ofHom)
open FGModuleCat renaming of → fgOf
open Function (Surjective Bijective)
open Function renaming Injective → fInj
open Finset (sum_congr sum_eq_single mem_univ sum_add_distrib sum_mul mul_sum sum_comm)
open CategoryTheory.Category (assoc id_comp comp_id)
open CategoryTheory.Limits (zero_comp comp_zero)
open CategoryTheory.Linear (smul_comp comp_smul)
open Matrix (single_apply)
open Matrix renaming smul_apply → mSmul, mul_apply → mMul, sum_apply → mSum
open Subalgebra (coe_smul coe_mul)
open MulOpposite (unop)
open LinearEquiv (ofInjective ofBijective ofLinearMap)
open Module.Finite (of_surjective)
open Module (projective_lifting_property finrank)
open Subtype (val_injective)

private abbrev FG0 (A : Type) [Ring A] := FGModuleCat.{0} A
private abbrev MFin := Module.Finite
private abbrev MProj := Module.Projective
private abbrev ACG := AddCommGroup
private abbrev ISim := IsSimpleModule
private abbrev IST := IsScalarTower

namespace MO328768Proof
open CategoryTheory OMA.S_mo_328768
section Helpers
lemma sum_subtype_eq_sum_univ {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : α → β)
    (h : ∀ a, ¬ p a → f a = 0) :
    (∑ x : {a : α // p a}, f x.1) = ∑ a : α, f a := by
  have h1 : (∑ x : {a : α // p a}, f x.1) = ∑ a ∈ Finset.univ.filter p, f a :=
    (Finset.sum_subtype (Finset.univ.filter p) (fun a => by simp) f).symm
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => h a (by simpa using ha))
lemma projective_split_finsupp {R P : Type*} [Ring R] [ACG P] [Module R P]
    [MProj R P] :
    ∃ s : P →ₗ[R] (P →₀ R), (Finsupp.linearCombination R (id : P → P)).comp s = LinearMap.id :=
  projective_lifting_property _ LinearMap.id
    (fun p => ⟨Finsupp.single p 1, by simp⟩)
lemma matrix_single_mul_same {K : Type} [Field K] {n : ℕ} (i j l : Fin n) :
    Matrix.single i j (1 : K) * Matrix.single j l (1 : K) = Matrix.single i l (1 : K) := by
  ext a b
  rw [mMul, sum_eq_single j]
  · simp only [single_apply]
    by_cases hi : i = a <;> by_cases hl : l = b <;> simp [hi, hl]
  · intro x _ hxj; simp [hxj.symm]
  · intro hj; exact (hj (mem_univ j)).elim
lemma matrix_single_mul_ne {K : Type} [Field K] {n : ℕ} (i j k l : Fin n) (hjk : j ≠ k) :
    Matrix.single i j (1 : K) * Matrix.single k l (1 : K) = 0 := by
  ext a b
  rw [mMul, Matrix.zero_apply, Finset.sum_eq_zero]
  intro x _
  simp only [single_apply]
  split_ifs with h1 h2
  · exfalso; exact hjk (h1.2.trans h2.1.symm)
  · simp
  · simp
  · simp
structure DescendMod (M : Type) where
  val : M
lemma DescendMod.ext {M : Type} {x y : DescendMod M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
end Helpers
section MatrixUnits
variable {K : Type} [Field K]
def utUnit {n : ℕ} (i j : Fin n) (hij : i ≤ j) : UT K n :=
  ⟨Matrix.single i j (1 : K), by
    intro a b hba
    rw [single_apply]
    split_ifs with h
    · exfalso
      rcases h with ⟨rfl, rfl⟩
      exact not_lt_of_ge hij hba
    · rfl⟩
@[simp]
lemma utUnit_val {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    (utUnit (K := K) i j hij).1 = Matrix.single i j (1 : K) := rfl
lemma utUnit_mul_eq {n : ℕ} (i j k l : Fin n) (hij : i ≤ j) (hkl : k ≤ l) (hjk : j = k) :
    utUnit (K := K) i j hij * utUnit k l hkl = utUnit i l (hij.trans (hjk ▸ hkl)) := by
  subst hjk
  apply Subtype.ext
  exact matrix_single_mul_same i j l
lemma utUnit_mul_ne {n : ℕ} (i j k l : Fin n) (hij : i ≤ j) (hkl : k ≤ l) (hjk : j ≠ k) :
    utUnit (K := K) i j hij * utUnit k l hkl = 0 := by
  apply Subtype.ext
  exact matrix_single_mul_ne i j k l hjk
lemma utUnit_mul_matrix {n : ℕ} (i j : Fin n) (hij : i ≤ j) (A : UT K n) :
    utUnit (K := K) i j hij * A =
      ∑ l : Fin n, if h : j ≤ l then A.1 j l • utUnit i l (hij.trans h) else 0 := by
  apply Subtype.ext
  ext a b
  simp only [coe_mul, utUnit_val, AddSubmonoidClass.coe_finsetSum, mSum,
    mMul]
  rw [sum_eq_single j]
  · rw [sum_eq_single b]
    · by_cases hjb : j ≤ b
      · simp only [hjb, dite_true, coe_smul, utUnit_val, mSmul,
          single_apply, smul_eq_mul]
        by_cases hia : i = a <;> simp [hia]
      · have hlt : b < j := lt_of_not_ge hjb
        simp [hjb, A.2 hlt]
    · intro l _ hlb
      split_ifs with h
      · simp [hlb]
      · rfl
    · intro hb; exact (hb (mem_univ b)).elim
  · intro x _ hxj
    simp [hxj.symm]
  · intro hj; exact (hj (mem_univ j)).elim
lemma upperTri_eq_sum_utUnit {n : ℕ} (M : UT K n) :
    M = ∑ i : Fin n, ∑ j : Fin n,
      if h : i ≤ j then M.1 i j • utUnit (K := K) i j h else 0 := by
  apply Subtype.ext
  ext a b
  simp only [AddSubmonoidClass.coe_finsetSum, mSum]
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · by_cases hab : a ≤ b
      · simp [hab]
      · have hlt : b < a := lt_of_not_ge hab
        simp [hab, M.2 hlt]
    · intro j _ hjb
      split_ifs with h
      · simp [hjb]
      · rfl
    · intro hb; exact (hb (mem_univ b)).elim
  · intro i _ hia
    rw [Finset.sum_eq_zero]
    intro j _
    split_ifs with h
    · simp [hia]
    · rfl
  · intro ha; exact (ha (mem_univ a)).elim
lemma mem_cyclicUpperTriangular_iff {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) K) :
    M ∈ CUT K n hn ↔
      M.BlockTriangular id ∧
      M ⟨0, by omega⟩ ⟨0, by omega⟩ = M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  simp only [CUT, Subalgebra.mem_map, AlgHom.mem_equalizer]
  constructor
  · rintro ⟨⟨N, hN⟩, hdiag, rfl⟩
    exact ⟨hN, hdiag⟩
  · rintro ⟨hbt, hdiag⟩
    exact ⟨⟨M, hbt⟩, hdiag, rfl⟩
def cutUnit {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i < j) : CUT K n hn :=
  ⟨Matrix.single i j (1 : K), (mem_cyclicUpperTriangular_iff hn _).mpr ⟨(utUnit i j hij.le).2, by
    have hne : i ≠ j := ne_of_lt hij
    simp only [single_apply]
    have h1 : ¬(i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩) :=
      fun ⟨hi, hj⟩ => hne (hi.trans hj.symm)
    have h2 : ¬(i = ⟨n - 1, by omega⟩ ∧ j = ⟨n - 1, by omega⟩) :=
      fun ⟨hi, hj⟩ => hne (hi.trans hj.symm)
    simp [h1, h2]⟩⟩
@[simp]
lemma cutUnit_val {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i < j) :
    (cutUnit (K := K) hn i j hij).1 = Matrix.single i j (1 : K) := rfl
def cutF0 {n : ℕ} (hn : 2 ≤ n) : CUT K n hn :=
  ⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : K) +
      Matrix.single (⟨n - 1, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ (1 : K),
    (mem_cyclicUpperTriangular_iff hn _).mpr ⟨by
      intro a b hba
      have hne : a ≠ b := ne_of_gt hba
      simp only [Matrix.add_apply, single_apply]
      have h1 : ¬((⟨0, by omega⟩ : Fin n) = a ∧ (⟨0, by omega⟩ : Fin n) = b) :=
        fun ⟨ha, hb⟩ => hne (ha.symm.trans hb)
      have h2 : ¬((⟨n - 1, by omega⟩ : Fin n) = a ∧ (⟨n - 1, by omega⟩ : Fin n) = b) :=
        fun ⟨ha, hb⟩ => hne (ha.symm.trans hb)
      simp [h1, h2], by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, hne.symm]⟩⟩
def cutFk {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk0 : 0 < k.val) (hkn : k.val < n - 1) :
    CUT K n hn :=
  ⟨Matrix.single k k (1 : K), (mem_cyclicUpperTriangular_iff hn _).mpr ⟨(utUnit k k le_rfl).2, by
    have h1 : k ≠ ⟨0, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : k ≠ ⟨n - 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, h2]⟩⟩
@[simp]
lemma cutFk_val {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk0 : 0 < k.val) (hkn : k.val < n - 1) :
    (cutFk (K := K) hn k hk0 hkn).1 = Matrix.single k k (1 : K) := rfl
lemma cutF0_mul_matrix {n : ℕ} (hn : 2 ≤ n) (A : CUT K n hn) :
    cutF0 hn * A =
      A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ • cutF0 hn +
      ∑ j : Fin n, if h : (⟨0, by omega⟩ : Fin n) < j then
        A.1 ⟨0, by omega⟩ j • cutUnit hn ⟨0, by omega⟩ j h else 0 := by
  have hmem := (mem_cyclicUpperTriangular_iff hn A.1).mp A.2
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  apply Subtype.ext
  ext a b
  simp only [coe_mul, Subalgebra.coe_add, coe_smul,
    AddSubmonoidClass.coe_finsetSum, Matrix.add_apply, mSmul, mSum,
    mMul, smul_eq_mul]
  change (∑ x : Fin n, (Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : K) a x +
      Matrix.single (⟨n - 1, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ (1 : K) a x) * A.1 x b) =
    A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ *
      (Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : K) a b +
        Matrix.single (⟨n - 1, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ (1 : K) a b) +
    ∑ j : Fin n, (if h : (⟨0, by omega⟩ : Fin n) < j then
      A.1 ⟨0, by omega⟩ j • cutUnit hn ⟨0, by omega⟩ j h else 0).1 a b
  simp only [add_mul, sum_add_distrib]
  have hs0 : (∑ x : Fin n, Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : K) a x *
      A.1 x b) = if (⟨0, by omega⟩ : Fin n) = a then A.1 ⟨0, by omega⟩ b else 0 := by
    rw [sum_eq_single ⟨0, by omega⟩]
    · simp [single_apply]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact (h (mem_univ _)).elim
  have hsn : (∑ x : Fin n, Matrix.single (⟨n - 1, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ (1 : K) a x *
      A.1 x b) = if (⟨n - 1, by omega⟩ : Fin n) = a then A.1 ⟨n - 1, by omega⟩ b else 0 := by
    rw [sum_eq_single ⟨n - 1, by omega⟩]
    · simp [single_apply]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact (h (mem_univ _)).elim
  rw [hs0, hsn]
  have hsum : (∑ j : Fin n, (if h : (⟨0, by omega⟩ : Fin n) < j then
      A.1 ⟨0, by omega⟩ j • cutUnit hn ⟨0, by omega⟩ j h else 0).1 a b) =
      if (⟨0, by omega⟩ : Fin n) = a ∧ (⟨0, by omega⟩ : Fin n) < b then
        A.1 ⟨0, by omega⟩ b else 0 := by
    rw [sum_eq_single b]
    · split_ifs with h1 h2 h3
      · simp [h2.1]
      · simp only [coe_smul, cutUnit_val, mSmul, single_apply,
          smul_eq_mul, and_true]
        split_ifs with ha
        · exact (h2 ⟨ha, h1⟩).elim
        · simp
      · exact (h1 h3.2).elim
      · rfl
    · intro j _ hjb
      split_ifs with h
      · simp [hjb]
      · rfl
    · intro hb; exact (hb (mem_univ b)).elim
  rw [hsum]
  by_cases ha0 : (⟨0, by omega⟩ : Fin n) = a
  · subst ha0
    have hna : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := h0n.symm
    by_cases hb0 : (⟨0, by omega⟩ : Fin n) = b
    · subst hb0
      simp [hna]
    · have h0b : (⟨0, by omega⟩ : Fin n) < b := by
        change 0 < b.val
        have : b.val ≠ 0 := fun h => hb0 (Fin.ext h).symm
        omega
      simp [hna, hb0, h0b]
  · by_cases han : (⟨n - 1, by omega⟩ : Fin n) = a
    · subst han
      by_cases hbn : (⟨n - 1, by omega⟩ : Fin n) = b
      · subst hbn
        simp [ha0, hmem.2]
      · have hblt : b < ⟨n - 1, by omega⟩ := by
          change b.val < n - 1
          have : b.val ≠ n - 1 := fun h => hbn (Fin.ext h).symm
          omega
        simp [ha0, hbn, hmem.1 hblt]
    · simp [ha0, han]
lemma cutUnit_mul_matrix {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i < j)
    (A : CUT K n hn) :
    cutUnit hn i j hij * A =
      ∑ l : Fin n, if h : j ≤ l then A.1 j l • cutUnit hn i l (lt_of_lt_of_le hij h) else 0 := by
  have hmem := (mem_cyclicUpperTriangular_iff hn A.1).mp A.2
  apply Subtype.ext
  ext a b
  simp only [coe_mul, cutUnit_val, AddSubmonoidClass.coe_finsetSum, mSum,
    mMul]
  rw [sum_eq_single j]
  · rw [sum_eq_single b]
    · by_cases hjb : j ≤ b
      · simp only [hjb, dite_true, coe_smul, cutUnit_val, mSmul,
          single_apply, smul_eq_mul]
        by_cases hia : i = a <;> simp [hia]
      · have hlt : b < j := lt_of_not_ge hjb
        simp [hjb, hmem.1 hlt]
    · intro l _ hlb
      split_ifs with h
      · simp [hlb]
      · rfl
    · intro hb; exact (hb (mem_univ b)).elim
  · intro x _ hxj; simp [hxj.symm]
  · intro hj; exact (hj (mem_univ j)).elim
lemma cutUnit_mul_eq {n : ℕ} (hn : 2 ≤ n) (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hjk : j = k) :
    cutUnit (K := K) hn i j hij * cutUnit hn k l hkl = cutUnit hn i l (hij.trans (hjk ▸ hkl)) := by
  subst hjk
  apply Subtype.ext
  exact matrix_single_mul_same i j l
lemma cutUnit_mul_ne {n : ℕ} (hn : 2 ≤ n) (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hjk : j ≠ k) :
    cutUnit (K := K) hn i j hij * cutUnit hn k l hkl = 0 := by
  apply Subtype.ext
  exact matrix_single_mul_ne i j k l hjk
lemma strict_upper_pow_eq_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    have hne : i ≠ j := fun heq => by subst heq; omega
    simp [hne]
  | succ k ih =>
    intro i j h
    rw [pow_succ, mMul]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m.val < i.val + k
    · rw [ih i m hm, zero_mul]
    · have hjm : j ≤ m := by
        change j.val ≤ m.val; omega
      rw [hN m j hjm, mul_zero]
lemma strict_upper_nilpotent {n : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : N ^ n = 0 := by
  ext i j
  exact strict_upper_pow_eq_zero N hN n i j (by omega)
lemma upper_idemp_const_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hbt : M.BlockTriangular id) (hid : M * M = M) (c : K)
    (hdiag : ∀ i : Fin n, M i i = c) : M = 0 ∨ M = 1 := by
  by_cases hn0 : n = 0
  · subst hn0; left; ext i; exact Fin.elim0 i
  have hc : c * c = c := by
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    have h00 := congrArg (fun X : Matrix (Fin n) (Fin n) K => X i0 i0) hid
    have hmul : (M * M) i0 i0 = M i0 i0 * M i0 i0 := by
      rw [mMul, sum_eq_single i0]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hbt hlt, zero_mul]
        · rw [hbt hgt, mul_zero]
      · intro hi; exact (hi (mem_univ i0)).elim
    rw [hmul, hdiag i0] at h00
    exact h00
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let N : Matrix (Fin n) (Fin n) K := M - c • (1 : Matrix (Fin n) (Fin n) K)
  have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := by
    intro i j hji
    rcases lt_or_eq_of_le hji with hlt | rfl
    · simp [N, hbt hlt, Matrix.one_apply_ne (ne_of_gt hlt)]
    · simp [N, hdiag j]
  have hNnil : N ^ n = 0 := strict_upper_nilpotent N hN
  rcases hc01 with rfl | rfl
  · left
    have hNM : N = M := by simp [N]
    have hMp : ∀ k : ℕ, 1 ≤ k → M ^ k = M := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [pow_succ, ih (by omega), hid]
    have hMn : M ^ n = 0 := hNM ▸ hNnil
    rw [hMp n (Nat.pos_of_ne_zero hn0)] at hMn
    exact hMn
  · right
    have hMN : M = 1 + N := by simp [N]
    have hN2 : N * N = -N := by
      have h1 : (1 + N) * (1 + N) = 1 + N := by rw [← hMN]; exact hid
      have h2 : 1 + N + N + N * N = 1 + N := by
        simpa [add_mul, mul_add, add_assoc] using h1
      calc N * N = (1 + N + N + N * N) - (1 + N + N) := by abel
        _ = (1 + N) - (1 + N + N) := by rw [h2]
        _ = -N := by abel
    have hNp : ∀ k : ℕ, N ^ (k + 1) = (-1 : K) ^ k • N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Matrix.smul_mul, hN2, pow_succ, mul_smul]
        simp
    have h0 : N ^ n = 0 := hNnil
    have hpos : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn0
    rcases hpos with ⟨m, rfl⟩
    rw [hNp m] at h0
    have hunit : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hN0 : N = 0 := (smul_eq_zero.mp h0).resolve_left hunit
    rw [hMN, hN0, add_zero]
lemma isConnected_upperTriangular (n : ℕ) (hn : 2 ≤ n) :
    IsConnected (UT K n) := by
  refine ⟨⟨⟨0, ⟨1, by
    intro h
    have := congrArg (fun M : UT K n =>
      M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
    simp at this⟩⟩⟩, ?_⟩
  intro e hcomm hid
  let i0 : Fin n := ⟨0, by omega⟩
  have hdiag : ∀ j : Fin n, e.1 j j = e.1 i0 i0 := by
    intro j
    have h0j : i0 ≤ j := Nat.zero_le j.val
    let E0j := utUnit (K := K) i0 j h0j
    have hc := congrArg (fun X : UT K n => X.1 i0 j) (hcomm E0j)
    change (e.1 * Matrix.single i0 j (1 : K)) i0 j = (Matrix.single i0 j (1 : K) * e.1) i0 j at hc
    rw [mMul, mMul] at hc
    rw [sum_eq_single i0, sum_eq_single j] at hc
    · simp at hc; exact hc.symm
    · intro x _ hx; simp [hx.symm]
    · intro h; exact (h (mem_univ _)).elim
    · intro x _ hx; simp [hx.symm]
    · intro h; exact (h (mem_univ _)).elim
  have hidM : e.1 * e.1 = e.1 := congrArg Subtype.val hid
  rcases upper_idemp_const_diag e.1 e.2 hidM (e.1 i0 i0) hdiag with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h
lemma isConnected_cyclicUpperTriangular (n : ℕ) (hn : 2 ≤ n) :
    IsConnected (CUT K n hn) := by
  refine ⟨⟨⟨0, ⟨1, by
    intro h
    have := congrArg (fun M : CUT K n hn =>
      M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
    simp at this⟩⟩⟩, ?_⟩
  intro e hcomm hid
  have hmem := (mem_cyclicUpperTriangular_iff hn e.1).mp e.2
  let i0 : Fin n := ⟨0, by omega⟩
  have hdiag : ∀ j : Fin n, e.1 j j = e.1 i0 i0 := by
    intro j
    by_cases hj : j.val = 0
    · have : j = i0 := Fin.ext hj; rw [this]
    · have h0j : i0 < j := by change 0 < j.val; omega
      let E0j := cutUnit (K := K) hn i0 j h0j
      have hc := congrArg (fun X : CUT K n hn => X.1 i0 j) (hcomm E0j)
      change (e.1 * Matrix.single i0 j (1 : K)) i0 j =
        (Matrix.single i0 j (1 : K) * e.1) i0 j at hc
      rw [mMul, mMul] at hc
      rw [sum_eq_single i0, sum_eq_single j] at hc
      · simp at hc; exact hc.symm
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (mem_univ _)).elim
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (mem_univ _)).elim
  have hidM : e.1 * e.1 = e.1 := congrArg Subtype.val hid
  rcases upper_idemp_const_diag e.1 hmem.1 hidM (e.1 i0 i0) hdiag with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h
end MatrixUnits
section StableBasics
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
lemma factorsThroughProj_zero (M N : FG0 A) :
    FactorsThroughProj A (0 : M ⟶ N) := by
  let P0 : FG0 A := fgOf A PUnit
  have hP0 : MProj A P0.obj :=
    Module.Projective.of_split (M := A) 0 0 (lmExt fun _ => PUnit.ext _ _)
  exact ⟨P0, hP0, 0, 0, by simp⟩
lemma factorsThroughProj_add {M N : FG0 A} {f1 f2 : M ⟶ N}
    (h1 : FactorsThroughProj A f1) (h2 : FactorsThroughProj A f2) :
    FactorsThroughProj A (f1 + f2) := by
  rcases h1 with ⟨P1, inst1, g1, k1, rfl⟩
  rcases h2 with ⟨P2, inst2, g2, k2, rfl⟩
  let P : FG0 A := fgOf A (P1.obj × P2.obj)
  have instP : MProj A P.obj := by
    dsimp [P]; infer_instance
  let g : M ⟶ P := ofHom (g1.hom.hom.prod g2.hom.hom)
  let k : P ⟶ N := ofHom (k1.hom.hom.coprod k2.hom.hom)
  refine ⟨P, instP, g, k, ?_⟩
  ext x
  rfl
lemma factorsThroughProj_smul {M N : FG0 A} (c : K) {f : M ⟶ N}
    (hf : FactorsThroughProj A f) : FactorsThroughProj A (c • f) := by
  rcases hf with ⟨P, instP, g, k, rfl⟩
  exact ⟨P, instP, c • g, k, by simp [smul_comp]⟩
lemma mem_projSubmodule_iff {M N : FG0 A} (f : M ⟶ N) :
    f ∈ projSubmodule K A M N ↔ FactorsThroughProj A f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx; exact hx
    · exact factorsThroughProj_zero M N
    · intro x y _ _ hx hy; exact factorsThroughProj_add hx hy
    · intro c x _ hx; exact factorsThroughProj_smul c hx
  · exact fun hf => Submodule.subset_span hf
def stableIsoOfProdProj {M P N : FG0 A} (hP : MProj A P.obj)
    (e : M.obj ≃ₗ[A] P.obj × N.obj) :
    (⟨M⟩ : SM K A) ≅ ⟨N⟩ where
  hom := Qmk (ofHom ((snd A P.obj N.obj).comp e.toLinearMap))
  inv := Qmk
    (ofHom (e.symm.toLinearMap.comp (LinearMap.inr A P.obj N.obj)))
  hom_inv_id := by
    change Qmk _ = Qmk (𝟙 M)
    rw [Submodule.Quotient.eq, mem_projSubmodule_iff]
    let g : M ⟶ P := ofHom (-((fst A P.obj N.obj).comp e.toLinearMap))
    let h : P ⟶ M := ofHom (e.symm.toLinearMap.comp (LinearMap.inl A P.obj N.obj))
    refine ⟨P, hP, g, h, ?_⟩
    ext x
    change e.symm (-(e x).1, 0) = e.symm (0, (e x).2) - x
    have hsum : e.symm (0, (e x).2) + e.symm ((e x).1, 0) = x := by
      rw [← map_add]
      have : ((0 : P.obj), (e x).2) + ((e x).1, (0 : N.obj)) = e x :=
        Prod.ext (by simp) (by simp)
      rw [this, e.symm_apply_apply]
    have hneg : e.symm (-(e x).1, 0) = -e.symm ((e x).1, 0) := by
      rw [← map_neg]; congr 1; exact Prod.ext rfl (by simp)
    have hsub : e.symm (0, (e x).2) - x = -e.symm ((e x).1, 0) := by
      calc e.symm (0, (e x).2) - x
          = e.symm (0, (e x).2) - (e.symm (0, (e x).2) + e.symm ((e x).1, 0)) := by rw [hsum]
        _ = -e.symm ((e x).1, 0) := by abel
    rw [hneg, hsub]
  inv_hom_id := by
    change Qmk _ = Qmk (𝟙 N)
    congr 1
    ext x
    change (e (e.symm (0, x))).2 = x
    simp
lemma equivalence_inverse_linear {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear K C] [Linear K D]
    (e : C ≌ D) [e.functor.Linear K] : e.inverse.Linear K where
  map_smul {X Y} f c := by
    apply e.functor.map_injective
    have h1 : e.functor.map (e.inverse.map (c • f)) =
        e.counitIso.hom.app X ≫ (c • f) ≫ e.counitIso.inv.app Y := by
      have hn := e.counitIso.hom.naturality (c • f)
      dsimp at hn
      have h := congrArg (fun φ => φ ≫ e.counitIso.inv.app Y) hn
      dsimp at h
      rw [assoc, Iso.hom_inv_id_app] at h
      dsimp at h
      rw [comp_id, assoc] at h
      exact h
    have h2 : e.functor.map (e.inverse.map f) =
        e.counitIso.hom.app X ≫ f ≫ e.counitIso.inv.app Y := by
      have hn := e.counitIso.hom.naturality f
      dsimp at hn
      have h := congrArg (fun φ => φ ≫ e.counitIso.inv.app Y) hn
      dsimp at h
      rw [assoc, Iso.hom_inv_id_app] at h
      dsimp at h
      rw [comp_id, assoc] at h
      exact h
    rw [h1, Functor.map_smul, h2]
    simp
lemma equivalence_trans_linear {C D E : Type*} [Category C] [Category D] [Category E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear K C] [Linear K D] [Linear K E]
    (e1 : C ≌ D) (e2 : D ≌ E) [e1.functor.Linear K] [e2.functor.Linear K] :
    (e1.trans e2).functor.Linear K where
  map_smul {X Y} f c := by
    change e2.functor.map (e1.functor.map (c • f)) = c • e2.functor.map (e1.functor.map f)
    rw [Functor.map_smul, Functor.map_smul]
lemma exists_linear_functional_eq_one {V : Type*} [ACG V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[K] K, φ v = 1 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K ({v} : Set V))
  let p : V →ₗ[K] Submodule.span K ({v} : Set V) := Submodule.projectionOnto _ W hW
  let q : Submodule.span K ({v} : Set V) →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K V v hv).symm.toLinearMap
  refine ⟨q.comp p, ?_⟩
  have hmem : v ∈ Submodule.span K ({v} : Set V) := Submodule.subset_span rfl
  have hp : p v = ⟨v, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨v, hmem⟩
  change q (p v) = 1
  rw [hp]
  have h1 : LinearEquiv.toSpanNonzeroSingleton K V v hv 1 = ⟨v, hmem⟩ := by
    ext; simp [LinearEquiv.toSpanNonzeroSingleton]
  rw [← h1]
  exact (LinearEquiv.toSpanNonzeroSingleton K V v hv).symm_apply_apply 1
lemma exists_linear_functional_one_zero {V : Type*} [ACG V] [Module K V]
    {v w : V} (hli : ∀ a b : K, a • v + b • w = 0 → a = 0 ∧ b = 0) :
    ∃ φ : V →ₗ[K] K, φ v = 1 ∧ φ w = 0 := by
  let S : Submodule K V := Submodule.span K ({w} : Set V)
  have hv_not : v ∉ S := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 : (1 : K) • v + (-c) • w = 0 := by
      rw [one_smul, neg_smul, hc, add_neg_cancel]
    exact one_ne_zero (hli 1 (-c) h0).1
  have hqv : S.mkQ v ≠ 0 := fun h => hv_not ((mk_eq_zero S).mp h)
  obtain ⟨ψ, hψ⟩ := exists_linear_functional_eq_one (K := K) hqv
  refine ⟨ψ.comp S.mkQ, hψ, ?_⟩
  change ψ (S.mkQ w) = 0
  have hw : S.mkQ w = 0 := (mk_eq_zero S).mpr (Submodule.subset_span rfl)
  rw [hw, map_zero]
end StableBasics
section IntervalAndEquiv
variable {K : Type} [Field K]
structure IntervalMod (K : Type) [Field K] (n : ℕ) (a b : Fin n) where
  val : {i : Fin n // a ≤ i ∧ i ≤ b} → K
namespace IntervalMod
instance (n : ℕ) (a b : Fin n) : ACG (IntervalMod K n a b) :=
  Equiv.addCommGroup ⟨IntervalMod.val, IntervalMod.mk, fun _ => rfl, fun _ => rfl⟩
instance (n : ℕ) (a b : Fin n) : Module K (IntervalMod K n a b) :=
  Equiv.module K ⟨IntervalMod.val, IntervalMod.mk, fun _ => rfl, fun _ => rfl⟩
lemma ext {n : ℕ} {a b : Fin n} {x y : IntervalMod K n a b}
    (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i
@[simp] lemma zero_val {n : ℕ} {a b : Fin n} (i : {i : Fin n // a ≤ i ∧ i ≤ b}) :
    (0 : IntervalMod K n a b).val i = 0 := rfl
@[simp] lemma add_val {n : ℕ} {a b : Fin n} (x y : IntervalMod K n a b)
    (i : {i : Fin n // a ≤ i ∧ i ≤ b}) : (x + y).val i = x.val i + y.val i := rfl
@[simp] lemma smul_k_val {n : ℕ} {a b : Fin n} (c : K) (x : IntervalMod K n a b)
    (i : {i : Fin n // a ≤ i ∧ i ≤ b}) : (c • x).val i = c * x.val i := rfl
instance instModuleUT (n : ℕ) (a b : Fin n) :
    Module (UT K n) (IntervalMod K n a b) where
  smul M x := ⟨fun i => ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, M.1 i.1 j.1 * x.val j⟩
  one_smul x := by
    apply IntervalMod.ext; intro i
    change ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, (1 : Matrix (Fin n) (Fin n) K) i.1 j.1 * x.val j =
      x.val i
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
      simp [Matrix.one_apply_ne hne]
    · intro hi; exact (hi (mem_univ i)).elim
  mul_smul M N x := by
    apply IntervalMod.ext; intro i
    change ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, (M.1 * N.1) i.1 j.1 * x.val j =
      ∑ l : {l : Fin n // a ≤ l ∧ l ≤ b}, M.1 i.1 l.1 *
        ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, N.1 l.1 j.1 * x.val j
    have hsplit : ∀ j : {j : Fin n // a ≤ j ∧ j ≤ b},
        (∑ l : {l : Fin n // a ≤ l ∧ l ≤ b}, M.1 i.1 l.1 * (N.1 l.1 j.1 * x.val j)) =
        ∑ l : Fin n, M.1 i.1 l * (N.1 l j.1 * x.val j) := by
      intro j
      refine sum_subtype_eq_sum_univ (fun l : Fin n => a ≤ l ∧ l ≤ b)
        (fun l => M.1 i.1 l * (N.1 l j.1 * x.val j)) ?_
      intro l hl
      rw [not_and_or, not_le, not_le] at hl
      rcases hl with hlt | hgt
      · have hli : l < i.1 := lt_of_lt_of_le hlt i.2.1
        rw [M.2 hli, zero_mul]
      · have hjl : j.1 < l := lt_of_le_of_lt j.2.2 hgt
        rw [N.2 hjl, zero_mul, mul_zero]
    calc ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, (M.1 * N.1) i.1 j.1 * x.val j
        = ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b},
            ∑ l : Fin n, M.1 i.1 l * (N.1 l j.1 * x.val j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [mMul, sum_mul]
          exact sum_congr rfl fun l _ => mul_assoc _ _ _
      _ = ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b},
            ∑ l : {l : Fin n // a ≤ l ∧ l ≤ b}, M.1 i.1 l.1 * (N.1 l.1 j.1 * x.val j) :=
          sum_congr rfl fun j _ => (hsplit j).symm
      _ = ∑ l : {l : Fin n // a ≤ l ∧ l ≤ b},
            ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, M.1 i.1 l.1 * (N.1 l.1 j.1 * x.val j) :=
          sum_comm
      _ = ∑ l : {l : Fin n // a ≤ l ∧ l ≤ b}, M.1 i.1 l.1 *
            ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, N.1 l.1 j.1 * x.val j :=
          sum_congr rfl fun l _ => (mul_sum _ _ _).symm
  smul_zero M := by
    apply IntervalMod.ext; intro i
    change ∑ (j : {j : Fin n // a ≤ j ∧ j ≤ b}), M.1 i.1 j.1 * 0 = 0; simp
  smul_add M x y := by
    apply IntervalMod.ext; intro i
    change ∑ j, M.1 i.1 j.1 * (x.val j + y.val j) =
      (∑ j, M.1 i.1 j.1 * x.val j) + (∑ j, M.1 i.1 j.1 * y.val j)
    simp_rw [mul_add, sum_add_distrib]
  add_smul M N x := by
    apply IntervalMod.ext; intro i
    change ∑ j, (M.1 i.1 j.1 + N.1 i.1 j.1) * x.val j =
      (∑ j, M.1 i.1 j.1 * x.val j) + (∑ j, N.1 i.1 j.1 * x.val j)
    simp_rw [add_mul, sum_add_distrib]
  zero_smul x := by apply IntervalMod.ext; intro i; change ∑ j, (0 : K) * x.val j = 0; simp
@[simp]
lemma smul_ut_val {n : ℕ} {a b : Fin n} (M : UT K n) (x : IntervalMod K n a b)
    (i : {i : Fin n // a ≤ i ∧ i ≤ b}) :
    (M • x).val i = ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, M.1 i.1 j.1 * x.val j := rfl
instance (n : ℕ) (a b : Fin n) : IST K (UT K n) (IntervalMod K n a b) where
  smul_assoc c M x := by
    apply IntervalMod.ext; intro i
    simp [smul_ut_val, mul_sum, mul_assoc]
instance (n : ℕ) (a b : Fin n) : MFin K (IntervalMod K n a b) := by
  let e : IntervalMod K n a b ≃ₗ[K] ({i : Fin n // a ≤ i ∧ i ≤ b} → K) :=
    { toFun := IntervalMod.val
      invFun := IntervalMod.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm
instance (n : ℕ) (a b : Fin n) : MFin (UT K n) (IntervalMod K n a b) :=
  Module.Finite.of_restrictScalars_finite K (UT K n) (IntervalMod K n a b)
def toRingZero {n : ℕ} (hn : 0 < n) (k : Fin n) :
    IntervalMod K n ⟨0, hn⟩ k →ₗ[UT K n] UT K n :=
  let i0 : Fin n := ⟨0, hn⟩
  { toFun := fun v => ∑ i : {i : Fin n // i0 ≤ i ∧ i ≤ k}, v.val i • utUnit i.1 k i.2.2
    map_add' := fun u v => by
      simp only [add_val, add_smul, sum_add_distrib]
    map_smul' := fun M v => by
      have hto : ∀ (w : IntervalMod K n i0 k) (a b : Fin n),
          (∑ i : {i : Fin n // i0 ≤ i ∧ i ≤ k}, w.val i • utUnit i.1 k i.2.2).1 a b =
          if h : a ≤ k ∧ b = k then w.val ⟨a, Nat.zero_le a.val, h.1⟩ else 0 := by
        intro w a b
        simp only [AddSubmonoidClass.coe_finsetSum, coe_smul, mSum,
          mSmul, smul_eq_mul, utUnit_val, single_apply]
        by_cases hak : a ≤ k
        · rw [sum_eq_single ⟨a, Nat.zero_le a.val, hak⟩]
          · by_cases hbk : b = k
            · rw [hbk]; simp [hak]
            · have : k ≠ b := fun h => hbk h.symm
              simp [this, hbk]
          · intro i _ hia
            have hne : i.1 ≠ a := fun h => hia (Subtype.ext h)
            simp [hne]
          · intro ha; exact (ha (mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · simp [hak]
          · intro i _
            have hne : i.1 ≠ a := fun h => hak (h ▸ i.2.2)
            simp [hne]
      apply Subtype.ext; ext a b
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [hto (M • v) a b, coe_mul, mMul]
      simp_rw [hto v _ b]
      by_cases hbk : b = k
      · rw [hbk]
        by_cases hak : a ≤ k
        · have hak' : a ≤ k ∧ k = k := ⟨hak, rfl⟩
          rw [dif_pos hak', smul_ut_val]
          have h1 : (∑ j : {j : Fin n // i0 ≤ j ∧ j ≤ k}, M.1 a j.1 * v.val j) =
              ∑ j : {j : Fin n // i0 ≤ j ∧ j ≤ k},
                M.1 a j.1 *
                  if h : j.1 ≤ k ∧ k = k then v.val ⟨j.1, Nat.zero_le j.1.val, h.1⟩ else 0 :=
            sum_congr rfl fun j _ => by simp [j.2.2]
          rw [h1]
          refine sum_subtype_eq_sum_univ (fun j : Fin n => i0 ≤ j ∧ j ≤ k)
            (fun j => M.1 a j *
              if h : j ≤ k ∧ k = k then v.val ⟨j, Nat.zero_le j.val, h.1⟩ else 0) ?_
          intro j hj
          rw [not_and_or, not_le, not_le] at hj
          rcases hj with hlt | hgt
          · exfalso; exact not_lt_of_ge (Nat.zero_le j.val) hlt
          · simp [not_le_of_gt hgt]
        · simp only [hak, false_and, dite_false]
          symm
          rw [Finset.sum_eq_zero]; intro x _
          by_cases hxk : x ≤ k
          · have hxa : x < a := lt_of_le_of_lt hxk (lt_of_not_ge hak)
            rw [M.2 hxa, zero_mul]
          · simp [hxk]
      · simp [hbk] }
lemma toRingZero_apply {n : ℕ} (hn : 0 < n) (k : Fin n) (v : IntervalMod K n ⟨0, hn⟩ k) :
    toRingZero hn k v =
      ∑ i : {i : Fin n // (⟨0, hn⟩ : Fin n) ≤ i ∧ i ≤ k}, v.val i • utUnit i.1 k i.2.2 := rfl
lemma projective_zero {n : ℕ} (hn : 0 < n) (k : Fin n) :
    MProj (UT K n) (IntervalMod K n ⟨0, hn⟩ k) := by
  let i0 : Fin n := ⟨0, hn⟩
  let fromB : UT K n →ₗ[UT K n] IntervalMod K n i0 k :=
    { toFun := fun M => ⟨fun i => M.1 i.1 k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun M N => by
        apply IntervalMod.ext; intro i
        change (M.1 * N.1) i.1 k = ∑ j : {j : Fin n // i0 ≤ j ∧ j ≤ k}, M.1 i.1 j.1 * N.1 j.1 k
        rw [mMul]
        symm
        refine sum_subtype_eq_sum_univ (fun j : Fin n => i0 ≤ j ∧ j ≤ k)
          (fun j => M.1 i.1 j * N.1 j k) ?_
        intro j hj
        rw [not_and_or, not_le, not_le] at hj
        rcases hj with hlt | hgt
        · exfalso; exact not_lt_of_ge (Nat.zero_le j.val) hlt
        · rw [N.2 hgt, mul_zero] }
  refine Module.Projective.of_split (toRingZero hn k) fromB ?_
  apply lmExt; intro v; apply IntervalMod.ext; intro i
  change (toRingZero hn k v).1 i.1 k = v.val i
  rw [toRingZero_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, coe_smul, mSum,
    mSmul, smul_eq_mul, utUnit_val, single_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
    simp [hne]
  · intro hi; exact (hi (mem_univ i)).elim
def basisVec {n : ℕ} {a b : Fin n} (i : {i : Fin n // a ≤ i ∧ i ≤ b}) : IntervalMod K n a b :=
  ⟨fun j => if j = i then 1 else 0⟩
@[simp]
lemma basisVec_val {n : ℕ} {a b : Fin n} (i j : {i : Fin n // a ≤ i ∧ i ≤ b}) :
    (basisVec (K := K) i).val j = if j = i then 1 else 0 := rfl
lemma utUnit_smul_val {n : ℕ} {a b : Fin n} (p q : Fin n) (hpq : p ≤ q)
    (x : IntervalMod K n a b) (i : {i : Fin n // a ≤ i ∧ i ≤ b}) :
    (utUnit (K := K) p q hpq • x).val i =
      if h : p = i.1 ∧ a ≤ q ∧ q ≤ b then x.val ⟨q, h.2.1, h.2.2⟩ else 0 := by
  rw [smul_ut_val]
  by_cases hq : a ≤ q ∧ q ≤ b
  · rw [sum_eq_single ⟨q, hq⟩]
    · simp only [utUnit_val, single_apply, hq, and_true]
      by_cases hp : p = i.1 <;> simp [hp]
    · intro j _ hjq
      have hne : q ≠ j.1 := fun h => hjq (Subtype.ext h.symm)
      simp [utUnit_val, hne]
    · intro h; exact (h (mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · simp [hq]
    · intro j _
      have hne : q ≠ j.1 := fun h => hq (h ▸ j.2)
      simp [utUnit_val, hne]
lemma utUnit_smul_basisVec_top {n : ℕ} {a b : Fin n} (hab : a ≤ b)
    (i : {i : Fin n // a ≤ i ∧ i ≤ b}) :
    utUnit (K := K) i.1 b i.2.2 • basisVec (K := K) ⟨b, hab, le_rfl⟩ = basisVec (K := K) i := by
  apply IntervalMod.ext; intro j
  rw [utUnit_smul_val, basisVec_val]
  by_cases hji : j = i
  · subst hji; simp [hab]
  · have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    simp [hne, hji]
lemma eq_sum_utUnit_basisVec_top {n : ℕ} {a b : Fin n} (hab : a ≤ b)
    (v : IntervalMod K n a b) :
    v = ∑ i : {i : Fin n // a ≤ i ∧ i ≤ b},
      (algebraMap K (UT K n) (v.val i) * utUnit i.1 b i.2.2) •
        basisVec ⟨b, hab, le_rfl⟩ := by
  have hsum_val : ∀ j : {i : Fin n // a ≤ i ∧ i ≤ b},
      (∑ i : {i : Fin n // a ≤ i ∧ i ≤ b},
        (algebraMap K (UT K n) (v.val i) * utUnit i.1 b i.2.2) •
          basisVec (K := K) ⟨b, hab, le_rfl⟩).val j = v.val j := by
    intro j
    have hval_sum : ∀ (s : Finset {i : Fin n // a ≤ i ∧ i ≤ b})
        (g : {i : Fin n // a ≤ i ∧ i ≤ b} → IntervalMod K n a b),
        (∑ i ∈ s, g i).val j = ∑ i ∈ s, (g i).val j := by
      intro s g
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, add_val, ih]
    rw [hval_sum, sum_eq_single j]
    · rw [mul_smul, utUnit_smul_basisVec_top hab j, algebraMap_smul, smul_k_val, basisVec_val]
      simp
    · intro i _ hij
      rw [mul_smul, utUnit_smul_basisVec_top hab i, algebraMap_smul, smul_k_val, basisVec_val,
        if_neg (Ne.symm hij), mul_zero]
    · intro hj; exact (hj (mem_univ j)).elim
  apply IntervalMod.ext; intro j
  exact (hsum_val j).symm
def intervalCanonHom {n : ℕ} (a b c d : Fin n) (hac : a ≤ c) (_hcb : c ≤ b) (hbd : b ≤ d) :
    IntervalMod K n a b →ₗ[UT K n] IntervalMod K n c d where
  toFun v := ⟨fun i => if h : i.1 ≤ b then v.val ⟨i.1, hac.trans i.2.1, h⟩ else 0⟩
  map_add' u v := by
    apply IntervalMod.ext; intro i; dsimp; split_ifs <;> simp
  map_smul' M v := by
    apply IntervalMod.ext; intro i
    simp only [RingHom.id_apply, smul_ut_val]
    by_cases hib : i.1 ≤ b
    · rw [dif_pos hib]
      have hL : (∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, M.1 i.1 j.1 * v.val j) =
          ∑ j : Fin n, if h : a ≤ j ∧ j ≤ b then M.1 i.1 j * v.val ⟨j, h⟩ else 0 := by
        have h1 : (∑ j : {j : Fin n // a ≤ j ∧ j ≤ b}, M.1 i.1 j.1 * v.val j) =
            ∑ j : {j : Fin n // a ≤ j ∧ j ≤ b},
              if h : a ≤ j.1 ∧ j.1 ≤ b then M.1 i.1 j.1 * v.val ⟨j.1, h⟩ else 0 :=
          sum_congr rfl fun j _ => by simp [j.2]
        rw [h1]
        refine sum_subtype_eq_sum_univ (fun j : Fin n => a ≤ j ∧ j ≤ b)
          (fun j => if h : a ≤ j ∧ j ≤ b then M.1 i.1 j * v.val ⟨j, h⟩ else 0)
          (fun j hj => by simp [hj])
      have hR : (∑ j : {j : Fin n // c ≤ j ∧ j ≤ d}, M.1 i.1 j.1 *
            if h : j.1 ≤ b then v.val ⟨j.1, hac.trans j.2.1, h⟩ else 0) =
          ∑ j : Fin n, if h : c ≤ j ∧ j ≤ d then
            M.1 i.1 j * if h' : j ≤ b then v.val ⟨j, hac.trans h.1, h'⟩ else 0 else 0 := by
        have h1 : (∑ j : {j : Fin n // c ≤ j ∧ j ≤ d}, M.1 i.1 j.1 *
              if h : j.1 ≤ b then v.val ⟨j.1, hac.trans j.2.1, h⟩ else 0) =
            ∑ j : {j : Fin n // c ≤ j ∧ j ≤ d}, if h : c ≤ j.1 ∧ j.1 ≤ d then
              M.1 i.1 j.1 * if h' : j.1 ≤ b then v.val ⟨j.1, hac.trans h.1, h'⟩ else 0 else 0 :=
          sum_congr rfl fun j _ => by simp [j.2]
        rw [h1]
        refine sum_subtype_eq_sum_univ (fun j : Fin n => c ≤ j ∧ j ≤ d)
          (fun j => if h : c ≤ j ∧ j ≤ d then
            M.1 i.1 j * if h' : j ≤ b then v.val ⟨j, hac.trans h.1, h'⟩ else 0 else 0)
          (fun j hj => by simp [hj])
      rw [hL, hR]
      refine sum_congr rfl fun j _ => ?_
      by_cases hjb : j ≤ b
      · by_cases hcj : c ≤ j
        · have haj : a ≤ j := hac.trans hcj
          have hjd : j ≤ d := hjb.trans hbd
          simp [haj, hjb, hcj, hjd]
        · have hji : j < i.1 := lt_of_lt_of_le (lt_of_not_ge hcj) i.2.1
          simp [hcj, M.2 hji]
      · simp [hjb]
    · rw [dif_neg hib]
      symm
      rw [Finset.sum_eq_zero]
      intro j _
      by_cases hjb : j.1 ≤ b
      · have hji : j.1 < i.1 := lt_of_le_of_lt hjb (lt_of_not_ge hib)
        simp [hjb, M.2 hji]
      · simp [hjb]
lemma intervalCanonHom_basisVec_top {n : ℕ} (a b c d : Fin n)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    intervalCanonHom (K := K) a b c d hac hcb hbd (basisVec ⟨b, hac.trans hcb, le_rfl⟩) =
      basisVec ⟨b, hcb, hbd⟩ := by
  apply IntervalMod.ext; intro i
  change (if h : i.1 ≤ b then (basisVec ⟨b, hac.trans hcb, le_rfl⟩).val ⟨i.1, hac.trans i.2.1, h⟩
    else 0) = if i = ⟨b, hcb, hbd⟩ then 1 else 0
  by_cases hib : i.1 ≤ b
  · rw [dif_pos hib, basisVec_val]
    by_cases h : i.1 = b
    · have hi : i = ⟨b, hcb, hbd⟩ := Subtype.ext h
      have hi' : (⟨i.1, hac.trans i.2.1, hib⟩ : {j : Fin n // a ≤ j ∧ j ≤ b}) =
          ⟨b, hac.trans hcb, le_rfl⟩ := Subtype.ext h
      simp [hi]
    · have hi : i ≠ ⟨b, hcb, hbd⟩ := fun heq => h (congrArg Subtype.val heq)
      have hi' : (⟨i.1, hac.trans i.2.1, hib⟩ : {j : Fin n // a ≤ j ∧ j ≤ b}) ≠
          ⟨b, hac.trans hcb, le_rfl⟩ := fun heq => h (congrArg Subtype.val heq)
      simp [hi, hi']
  · have hi : i ≠ ⟨b, hcb, hbd⟩ := fun heq => hib (heq ▸ le_rfl)
    simp [hib, hi]
lemma intervalCanonHom_ne_zero {n : ℕ} (a b c d : Fin n)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    intervalCanonHom (K := K) a b c d hac hcb hbd ≠ 0 := by
  intro h0
  have hv := lmCF h0 (basisVec ⟨b, hac.trans hcb, le_rfl⟩)
  rw [intervalCanonHom_basisVec_top] at hv
  have h1 := congrArg (fun x : IntervalMod K n c d => x.val ⟨b, hcb, hbd⟩) hv
  simp at h1
lemma intervalCanonHom_comp {n : ℕ} (a b c d e f : Fin n)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d)
    (hce : c ≤ e) (heb : e ≤ b) (hdf : d ≤ f) :
    (intervalCanonHom (K := K) c d e f hce (heb.trans hbd) hdf).comp
      (intervalCanonHom a b c d hac hcb hbd) =
    intervalCanonHom a b e f (hac.trans hce) heb (hbd.trans hdf) := by
  apply lmExt; intro v; apply IntervalMod.ext; intro i
  change (if h1 : i.1 ≤ d then
    if h2 : i.1 ≤ b then v.val ⟨i.1, hac.trans (hce.trans i.2.1), h2⟩ else 0 else 0) =
    if h2 : i.1 ≤ b then v.val ⟨i.1, (hac.trans hce).trans i.2.1, h2⟩ else 0
  by_cases h2 : i.1 ≤ b
  · have h1 : i.1 ≤ d := h2.trans hbd
    simp [h1, h2]
  · simp [h2]
lemma hom_eq_zero_of_not_le {n : ℕ} {a b c d : Fin n} (hab : a ≤ b) (hcd : c ≤ d)
    (hnot : ¬(a ≤ c ∧ c ≤ b ∧ b ≤ d))
    (f : IntervalMod K n a b →ₗ[UT K n] IntervalMod K n c d) : f = 0 := by
  have hw0 : f (basisVec ⟨b, hab, le_rfl⟩) = 0 := by
    let w := f (basisVec ⟨b, hab, le_rfl⟩)
    have hw_fix : utUnit (K := K) b b le_rfl • w = w := by
      dsimp [w]
      rw [← f.map_smul, utUnit_smul_basisVec_top hab ⟨b, hab, le_rfl⟩]
    by_cases hcbd : c ≤ b ∧ b ≤ d
    · have hca : c < a := by
        by_contra h
        exact hnot ⟨le_of_not_gt h, hcbd.1, hcbd.2⟩
      have hw_only_b : ∀ i : {i : Fin n // c ≤ i ∧ i ≤ d}, i.1 ≠ b → w.val i = 0 := by
        intro i hi
        have := congrArg (fun x : IntervalMod K n c d => x.val i) hw_fix.symm
        rw [utUnit_smul_val] at this
        have hne : ¬(b = i.1 ∧ c ≤ b ∧ b ≤ d) := fun h => hi h.1.symm
        simpa [hne] using this
      have hcb_lt : c ≤ b := hcbd.1
      have hzero_in : utUnit (K := K) c b hcb_lt • basisVec (K := K) ⟨b, hab, le_rfl⟩ = 0 := by
        apply IntervalMod.ext; intro i
        rw [utUnit_smul_val, zero_val]
        have hci : c ≠ i.1 := ne_of_lt (lt_of_lt_of_le hca i.2.1)
        simp [hci]
      have hzero_out : utUnit (K := K) c b hcb_lt • w = 0 := by
        dsimp [w]; rw [← f.map_smul, hzero_in, map_zero]
      have hwb : w.val ⟨b, hcbd.1, hcbd.2⟩ = 0 := by
        have := congrArg (fun x : IntervalMod K n c d => x.val ⟨c, le_rfl, hcd⟩) hzero_out
        rw [utUnit_smul_val, zero_val] at this
        simpa [hcbd.1, hcbd.2] using this
      apply IntervalMod.ext; intro i
      by_cases hi : i.1 = b
      · have : i = ⟨b, hcbd.1, hcbd.2⟩ := Subtype.ext hi
        rw [this, hwb, zero_val]
      · rw [hw_only_b i hi, zero_val]
    · apply IntervalMod.ext; intro i
      have := congrArg (fun x : IntervalMod K n c d => x.val i) hw_fix.symm
      rw [utUnit_smul_val] at this
      have hfalse : ¬(b = i.1 ∧ c ≤ b ∧ b ≤ d) := fun h => hcbd ⟨h.2.1, h.2.2⟩
      simpa [hfalse] using this
  apply lmExt; intro v; apply IntervalMod.ext; intro i
  rw [eq_sum_utUnit_basisVec_top hab v, map_sum, lmZ]
  have h0 : (∑ j : {j : Fin n // a ≤ j ∧ j ≤ b},
      f ((algebraMap K (UT K n) (v.val j) * utUnit j.1 b j.2.2) •
        basisVec ⟨b, hab, le_rfl⟩)) = 0 := by
    rw [Finset.sum_eq_zero]
    intro j _
    rw [f.map_smul, hw0, smul_zero]
  rw [h0]
lemma hom_eq_smul_canon {n : ℕ} {a b c d : Fin n} (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d)
    (f : IntervalMod K n a b →ₗ[UT K n] IntervalMod K n c d) :
    ∃ lam : K, f = lam • intervalCanonHom a b c d hac hcb hbd := by
  have hab : a ≤ b := hac.trans hcb
  let w := f (basisVec ⟨b, hab, le_rfl⟩)
  let lam : K := w.val ⟨b, hcb, hbd⟩
  have hw_fix : utUnit (K := K) b b le_rfl • w = w := by
    dsimp [w]
    rw [← f.map_smul, utUnit_smul_basisVec_top hab ⟨b, hab, le_rfl⟩]
  have hw_eq : w = lam • basisVec ⟨b, hcb, hbd⟩ := by
    apply IntervalMod.ext; intro i
    by_cases hi : i.1 = b
    · have hieq : i = ⟨b, hcb, hbd⟩ := Subtype.ext hi
      rw [hieq, smul_k_val, basisVec_val, if_pos rfl, mul_one]
    · have := congrArg (fun x : IntervalMod K n c d => x.val i) hw_fix.symm
      rw [utUnit_smul_val] at this
      have hne : ¬(b = i.1 ∧ c ≤ b ∧ b ≤ d) := fun h => hi h.1.symm
      have hi' : i ≠ ⟨b, hcb, hbd⟩ := fun h => hi (congrArg Subtype.val h)
      rw [smul_k_val, basisVec_val, if_neg hi', mul_zero]
      simpa [hne] using this
  refine ⟨lam, ?_⟩
  apply lmExt; intro v; apply IntervalMod.ext; intro i
  rw [eq_sum_utUnit_basisVec_top hab v, map_sum, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul]
  change (algebraMap K (UT K n) (v.val j) * utUnit j.1 b j.2.2) • w =
    (algebraMap K (UT K n) (v.val j) * utUnit j.1 b j.2.2) •
      (lam • intervalCanonHom a b c d hac hcb hbd (basisVec ⟨b, hab, le_rfl⟩))
  rw [intervalCanonHom_basisVec_top, hw_eq]
lemma eq_of_equiv {n : ℕ} {a b c d : Fin n} (hab : a ≤ b) (hcd : c ≤ d)
    (e : IntervalMod K n a b ≃ₗ[UT K n] IntervalMod K n c d) :
    a = c ∧ b = d := by
  have h1 : a ≤ c ∧ c ≤ b ∧ b ≤ d := by
    by_contra hnot
    have h0 := hom_eq_zero_of_not_le hab hcd hnot e.toLinearMap
    have hv := lmCF h0 (basisVec ⟨b, hab, le_rfl⟩)
    have hbv : basisVec (K := K) ⟨b, hab, le_rfl⟩ = 0 := e.injective (hv.trans (map_zero e).symm)
    have := congrArg (fun x : IntervalMod K n a b => x.val ⟨b, hab, le_rfl⟩) hbv
    simp at this
  have h2 : c ≤ a ∧ a ≤ d ∧ d ≤ b := by
    by_contra hnot
    have h0 := hom_eq_zero_of_not_le hcd hab hnot e.symm.toLinearMap
    have hv := lmCF h0 (basisVec ⟨d, hcd, le_rfl⟩)
    have hbv : basisVec (K := K) ⟨d, hcd, le_rfl⟩ = 0 :=
      e.symm.injective (hv.trans (map_zero e.symm).symm)
    have := congrArg (fun x : IntervalMod K n c d => x.val ⟨d, hcd, le_rfl⟩) hbv
    simp at this
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2.2 h2.2.2⟩
lemma isIndecomp {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    Nontrivial (IntervalMod K n a b) ∧
    ∀ N1 N2 : Submodule (UT K n) (IntervalMod K n a b),
      IsCompl N1 N2 → N1 = ⊥ ∨ N2 = ⊥ := by
  refine ⟨⟨⟨0, basisVec ⟨b, hab, le_rfl⟩, fun h => by
    have := congrArg (fun x : IntervalMod K n a b => x.val ⟨b, hab, le_rfl⟩) h
    simp at this⟩⟩, fun N1 N2 hcomp => ?_⟩
  let p1 : Module.End (UT K n) (IntervalMod K n a b) :=
    N1.subtype.comp (Submodule.projectionOnto N1 N2 hcomp)
  obtain ⟨c, hc⟩ := hom_eq_smul_canon le_rfl hab le_rfl p1
  have hcanon_id : intervalCanonHom (K := K) a b a b le_rfl hab le_rfl = LinearMap.id := by
    apply lmExt; intro v; apply IntervalMod.ext; intro i; simp [intervalCanonHom, i.2.2]
  rw [hcanon_id] at hc
  have hidemp : p1.comp p1 = p1 := by
    apply lmExt; intro x
    change (Submodule.projectionOnto N1 N2 hcomp (Submodule.projectionOnto N1 N2 hcomp x).1).1 =
      (Submodule.projectionOnto N1 N2 hcomp x).1
    rw [Submodule.projectionOnto_apply_left hcomp]
  have hc2 : c * c = c := by
    have h1 := lmCF hidemp (basisVec ⟨b, hab, le_rfl⟩)
    rw [hc] at h1
    have h2 := congrArg (fun x : IntervalMod K n a b => x.val ⟨b, hab, le_rfl⟩) h1
    simpa [mul_assoc] using h2
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc01 with rfl | rfl
  · left
    rw [eq_bot_iff]; intro x hx
    have : p1 x = x := congrArg Subtype.val (Submodule.projectionOnto_apply_left hcomp ⟨x, hx⟩)
    rw [hc, zero_smul, lmZ] at this
    exact (mem_bot _).mpr this.symm
  · right
    rw [eq_bot_iff]; intro x hx
    have h0 : p1 x = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_right hcomp ⟨x, hx⟩)
    rw [hc, one_smul, LinearMap.id_apply] at h0
    exact (mem_bot _).mpr h0
end IntervalMod
def qB (n : ℕ) (hn : 2 ≤ n) : UT K n →ₐ[K] UT K (n - 1) where
  toFun M := ⟨fun i j => M.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩, by
    intro a b hba
    have hlt : (⟨b.val + 1, by omega⟩ : Fin n) < ⟨a.val + 1, by omega⟩ := by
      change b.val + 1 < a.val + 1; exact Nat.add_lt_add_right hba 1
    exact M.2 hlt⟩
  map_one' := by
    apply Subtype.ext; ext i j
    change (1 : Matrix (Fin n) (Fin n) K) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) K) i j
    simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' M N := by
    apply Subtype.ext; ext i j
    change (M.1 * N.1) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      ∑ k : Fin (n - 1), M.1 ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
        N.1 ⟨k.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
    rw [mMul]
    have h0 : M.1 ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 :=
      M.2 (by change 0 < i.val + 1; omega)
    let e : Fin (n - 1) ↪ Fin n :=
      ⟨fun k => ⟨k.val + 1, by omega⟩, fun a b h => by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)⟩
    have hmap : (∑ k : Fin (n - 1), M.1 ⟨i.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ *
        N.1 ⟨k.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
        ∑ x ∈ Finset.univ.map e, M.1 ⟨i.val + 1, by omega⟩ x * N.1 x ⟨j.val + 1, by omega⟩ :=
      (Finset.sum_map Finset.univ e
        (fun x => M.1 ⟨i.val + 1, by omega⟩ x * N.1 x ⟨j.val + 1, by omega⟩)).symm
    rw [hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    by_cases hx0 : x.val = 0
    · have : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [this, h0, zero_mul]
    · exfalso
      apply hx
      rw [Finset.mem_map]
      refine ⟨⟨x.val - 1, by omega⟩, mem_univ _, ?_⟩
      apply Fin.ext; change x.val - 1 + 1 = x.val; omega
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    apply Subtype.ext; ext i j
    change (algebraMap K (Matrix (Fin n) (Fin n) K) r) ⟨i.val + 1, by omega⟩
        ⟨j.val + 1, by omega⟩ =
      (algebraMap K (Matrix (Fin (n - 1)) (Fin (n - 1)) K) r) i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Fin.ext_iff]
lemma qB_surjective (n : ℕ) (hn : 2 ≤ n) : Surjective (qB (K := K) n hn) := by
  intro N
  let M : Matrix (Fin n) (Fin n) K := fun i j =>
    if hi : 0 < i.val then
      if hj : 0 < j.val then N.1 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0
    else 0
  have hM : M.BlockTriangular id := by
    intro a b hba
    dsimp [M]
    split_ifs with ha hb
    · apply N.2
      change b.val - 1 < a.val - 1; change b.val < a.val at hba; omega
    · rfl
    · rfl
  refine ⟨⟨M, hM⟩, ?_⟩
  apply Subtype.ext; ext i j
  change M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = N.1 i j
  simp [M]
structure RestrictQB (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (M : Type) where
  val : M
namespace RestrictQB
lemma ext {n : ℕ} {hn : 2 ≤ n} {M : Type} {x y : RestrictQB K n hn M} (h : x.val = y.val) :
    x = y := by cases x; cases y; congr
instance (n : ℕ) (hn : 2 ≤ n) (M : Type) [ACG M] :
    ACG (RestrictQB K n hn M) :=
  Equiv.addCommGroup ⟨RestrictQB.val, RestrictQB.mk, fun _ => rfl, fun _ => rfl⟩
@[simp] lemma zero_val {n : ℕ} {hn : 2 ≤ n} {M : Type} [ACG M] :
    (0 : RestrictQB K n hn M).val = 0 := rfl
@[simp] lemma add_val {n : ℕ} {hn : 2 ≤ n} {M : Type} [ACG M]
    (x y : RestrictQB K n hn M) : (x + y).val = x.val + y.val := rfl
instance (n : ℕ) (hn : 2 ≤ n) (M : Type) [ACG M] [Module (UT K (n - 1)) M] :
    Module (UT K n) (RestrictQB K n hn M) where
  smul a x := ⟨qB n hn a • x.val⟩
  one_smul x := by apply ext; change qB n hn 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul a b x := by
    apply ext; change qB n hn (a * b) • x.val = qB n hn a • (qB n hn b • x.val)
    rw [map_mul, mul_smul]
  smul_zero a := by apply ext; change qB n hn a • (0 : M) = 0; rw [smul_zero]
  smul_add a x y := by
    apply ext; change qB n hn a • (x.val + y.val) = qB n hn a • x.val + qB n hn a • y.val
    rw [smul_add]
  add_smul a b x := by
    apply ext; change qB n hn (a + b) • x.val = qB n hn a • x.val + qB n hn b • x.val
    rw [map_add, add_smul]
  zero_smul x := by apply ext; change qB n hn 0 • x.val = 0; rw [map_zero, zero_smul]
@[simp] lemma smul_val {n : ℕ} {hn : 2 ≤ n} {M : Type} [ACG M]
    [Module (UT K (n - 1)) M] (a : UT K n) (x : RestrictQB K n hn M) :
    (a • x).val = qB n hn a • x.val := rfl
instance (n : ℕ) (hn : 2 ≤ n) (M : Type) [ACG M] [Module (UT K (n - 1)) M]
    [MFin (UT K (n - 1)) M] :
    MFin (UT K n) (RestrictQB K n hn M) := by
  classical
  rcases Module.Finite.fg_top (R := UT K (n - 1)) (M := M) with ⟨S, hS⟩
  let fmk : M → RestrictQB K n hn M := RestrictQB.mk
  refine ⟨⟨S.image fmk, ?_⟩⟩
  rw [eq_top_iff]; intro x _
  have hx : x.val ∈ Submodule.span (UT K (n - 1)) (S : Set M) := by rw [hS]; trivial
  have hmem : ∀ m : M, m ∈ Submodule.span (UT K (n - 1)) (S : Set M) →
      (⟨m⟩ : RestrictQB K n hn M) ∈
        Submodule.span (UT K n) ((S.image fmk : Finset _) : Set _) := by
    intro m hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro s hs
      exact Submodule.subset_span (by simpa [fmk] using Finset.mem_image_of_mem fmk hs)
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      obtain ⟨r', rfl⟩ := qB_surjective n hn r
      exact Submodule.smul_mem _ r' ha
  exact hmem x.val hx
end RestrictQB
lemma exists_restrictQB_iso (n : ℕ) (hn : 2 ≤ n) (M : FG0 (UT K n))
    (h0 : ∀ x : M.obj, utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl • x = 0) :
    ∃ X : FG0 (UT K (n - 1)),
      Nonempty (fgOf (UT K n) (RestrictQB K n hn X.obj) ≅ M) := by
  classical
  have hker : ∀ A : UT K n, qB n hn A = 0 → ∀ x : M.obj, A • x = 0 := by
    intro A hA x
    rw [upperTri_eq_sum_utUnit A, Finset.sum_smul, Finset.sum_eq_zero]
    intro i _
    rw [Finset.sum_smul, Finset.sum_eq_zero]
    intro j _
    split_ifs with hij
    · by_cases hi0 : i.val = 0
      · have h0n : 0 < n := by omega
        have hi : i = (⟨0, h0n⟩ : Fin n) := Fin.ext hi0
        subst hi
        have h0j : (⟨0, h0n⟩ : Fin n) ≤ j := Nat.zero_le j.val
        have hmul : utUnit (K := K) (⟨0, h0n⟩ : Fin n) j h0j =
            utUnit (⟨0, h0n⟩ : Fin n) ⟨0, h0n⟩ le_rfl *
              utUnit (⟨0, h0n⟩ : Fin n) j h0j :=
          (utUnit_mul_eq (⟨0, h0n⟩ : Fin n) ⟨0, h0n⟩ ⟨0, h0n⟩ j le_rfl h0j rfl).symm
        have h0x : utUnit (K := K) (⟨0, h0n⟩ : Fin n) j h0j • x = 0 := by
          rw [hmul, mul_smul, h0]
        rw [Algebra.smul_def, mul_smul, h0x, smul_zero]
      · have hj0 : j.val ≠ 0 := by
          intro h; have : i.val ≤ j.val := hij; omega
        have hval := congrArg (fun X : UT K (n - 1) =>
          X.1 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩) hA
        have hij_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        have hjj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        change A.1 ⟨i.val - 1 + 1, by omega⟩ ⟨j.val - 1 + 1, by omega⟩ = 0 at hval
        rw [hij_eq, hjj_eq] at hval
        rw [hval, zero_smul, zero_smul]
    · simp
  let lift : UT K (n - 1) → UT K n :=
    fun b => (qB_surjective n hn b).choose
  have hlift : ∀ b, qB n hn (lift b) = b := fun b => (qB_surjective n hn b).choose_spec
  have hwd : ∀ a1 a2 : UT K n, qB n hn a1 = qB n hn a2 →
      ∀ x : M.obj, a1 • x = a2 • x := by
    intro a1 a2 h x
    have := hker (a1 - a2) (by rw [map_sub, h, sub_self]) x
    rw [sub_smul, sub_eq_zero] at this; exact this
  let instAdd : ACG (DescendMod M.obj) :=
    Equiv.addCommGroup ⟨DescendMod.val, DescendMod.mk, fun _ => rfl, fun _ => rfl⟩
  let instMod : Module (UT K (n - 1)) (DescendMod M.obj) :=
    { smul := fun b x => ⟨lift b • x.val⟩
      one_smul := fun x => by
        apply DescendMod.ext; change lift 1 • x.val = x.val
        rw [hwd (lift 1) 1 (by rw [hlift, map_one]), one_smul]
      mul_smul := fun b1 b2 x => by
        apply DescendMod.ext; change lift (b1 * b2) • x.val = lift b1 • (lift b2 • x.val)
        rw [← mul_smul]
        exact hwd (lift (b1 * b2)) (lift b1 * lift b2) (by rw [hlift, map_mul, hlift, hlift]) _
      smul_zero := fun b => by apply DescendMod.ext; change lift b • (0 : M.obj) = 0; rw [smul_zero]
      smul_add := fun b x y => by
        apply DescendMod.ext
        change lift b • (x.val + y.val) = lift b • x.val + lift b • y.val; rw [smul_add]
      add_smul := fun b1 b2 x => by
        apply DescendMod.ext
        change lift (b1 + b2) • x.val = lift b1 • x.val + lift b2 • x.val
        rw [← add_smul]
        exact hwd (lift (b1 + b2)) (lift b1 + lift b2) (by rw [hlift, map_add, hlift, hlift]) _
      zero_smul := fun x => by
        apply DescendMod.ext; change lift 0 • x.val = 0
        rw [hwd (lift 0) 0 (by rw [hlift, map_zero]), zero_smul] }
  let dmk : M.obj → DescendMod M.obj := DescendMod.mk
  have instFin : MFin (UT K (n - 1)) (DescendMod M.obj) := by
    rcases Module.Finite.fg_top (R := UT K n) (M := M.obj) with ⟨S, hS⟩
    refine ⟨⟨S.image dmk, ?_⟩⟩
    rw [eq_top_iff]; intro x _
    have hx : x.val ∈ Submodule.span (UT K n) (S : Set M.obj) := by rw [hS]; trivial
    have hmem : ∀ m : M.obj, m ∈ Submodule.span (UT K n) (S : Set M.obj) →
        (⟨m⟩ : DescendMod M.obj) ∈
          Submodule.span (UT K (n - 1)) ((S.image dmk : Finset _) : Set _) := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · intro s hs
        exact Submodule.subset_span (by simpa [dmk] using Finset.mem_image_of_mem dmk hs)
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have heq : (⟨r • a⟩ : DescendMod M.obj) = qB n hn r • (⟨a⟩ : DescendMod M.obj) := by
          apply DescendMod.ext; exact hwd r (lift (qB n hn r)) (hlift _).symm a
        rw [heq]; exact Submodule.smul_mem _ (qB n hn r) ha
    exact hmem x.val hx
  let X : FG0 (UT K (n - 1)) :=
    fgOf (UT K (n - 1)) (DescendMod M.obj)
  refine ⟨X, ⟨?_⟩⟩
  let e : RestrictQB K n hn X.obj ≃ₗ[UT K n] M.obj :=
    { toFun := fun x => x.val.val
      invFun := fun m => ⟨⟨m⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change lift (qB n hn a) • x.val.val = a • x.val.val
        exact hwd (lift (qB n hn a)) a (hlift _) _ }
  exact { hom := ofHom
            (V := fgOf (UT K n) (RestrictQB K n hn X.obj))
            (W := M) e.toLinearMap
          inv := ofHom (V := M)
            (W := fgOf (UT K n) (RestrictQB K n hn X.obj)) e.symm.toLinearMap
          hom_inv_id := by ext x; rfl
          inv_hom_id := by ext x; rfl }
lemma ut_split_proj_of_e0_ne_zero {n : ℕ} (hn : 0 < n)
    (M : FG0 (UT K n))
    (hne : ∃ x : M.obj, utUnit (K := K) ⟨0, hn⟩ ⟨0, hn⟩ le_rfl • x ≠ 0) :
    ∃ (k : Fin n) (N : FG0 (UT K n)),
      Nonempty (M.obj ≃ₗ[UT K n] IntervalMod K n ⟨0, hn⟩ k × N.obj) := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    ∃ x : M.obj, utUnit (K := K) i0 k (Nat.zero_le k.val) • x ≠ 0
  have hS : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  let k : Fin n := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hk_max : ∀ j : Fin n, k < j → ∀ x : M.obj,
      utUnit (K := K) i0 j (Nat.zero_le j.val) • x = 0 := by
    intro j hkj x
    by_contra hx
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, ⟨x, hx⟩⟩
    exact not_lt_of_ge (Finset.le_max' S j hj) hkj
  rcases (Finset.mem_filter.mp hk_mem).2 with ⟨w, hw⟩
  let _instKM : Module K M.obj := Module.compHom M.obj (algebraMap K (UT K n))
  have _instST : IST K (UT K n) M.obj :=
    ⟨fun c A x => by
      change (c • A) • x = algebraMap K (UT K n) c • (A • x)
      rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨lam, hlam⟩ := exists_linear_functional_eq_one (K := K) hw
  let ρ : M.obj →ₗ[UT K n] IntervalMod K n i0 k :=
    { toFun := fun x => ⟨fun i => lam (utUnit (K := K) i0 i.1 i.2.1 • x)⟩
      map_add' := fun x y => by
        apply IntervalMod.ext; intro i
        change lam (utUnit (K := K) i0 i.1 i.2.1 • (x + y)) =
          lam (utUnit (K := K) i0 i.1 i.2.1 • x) + lam (utUnit (K := K) i0 i.1 i.2.1 • y)
        rw [smul_add, lam.map_add]
      map_smul' := fun A x => by
        apply IntervalMod.ext; intro i
        change lam (utUnit i0 i.1 i.2.1 • (A • x)) =
          ∑ j : {j : Fin n // i0 ≤ j ∧ j ≤ k}, A.1 i.1 j.1 * lam (utUnit i0 j.1 j.2.1 • x)
        rw [← mul_smul, utUnit_mul_matrix i0 i.1 i.2.1 A, Finset.sum_smul, map_sum]
        symm
        refine (sum_subtype_eq_sum_univ (fun j : Fin n => i0 ≤ j ∧ j ≤ k)
          (fun j => A.1 i.1 j * lam (utUnit i0 j (Nat.zero_le j.val) • x)) ?_).trans ?_
        · intro j hj
          rw [not_and_or, not_le, not_le] at hj
          rcases hj with hlt | hgt
          · exfalso; exact not_lt_of_ge (Nat.zero_le j.val) hlt
          · rw [hk_max j hgt x, map_zero, mul_zero]
        · refine sum_congr rfl fun j _ => ?_
          split_ifs with hij
          · symm
            change lam ((A.1 i.1 j • utUnit (K := K) i0 j (i.2.1.trans hij)) • x) =
              A.1 i.1 j * lam (utUnit (K := K) i0 j (Nat.zero_le j.val) • x)
            have hsm : (A.1 i.1 j • utUnit (K := K) i0 j (i.2.1.trans hij)) • x =
                A.1 i.1 j • (utUnit (K := K) i0 j (Nat.zero_le j.val) • x) := by
              rw [Algebra.smul_def, mul_smul]; rfl
            rw [hsm, lam.map_smul, smul_eq_mul]
          · have hlt : j < i.1 := lt_of_not_ge hij
            rw [A.2 hlt, zero_mul, zero_smul, map_zero] }
  let σ : IntervalMod K n i0 k →ₗ[UT K n] M.obj :=
    { toFun := fun u => IntervalMod.toRingZero hn k u • w
      map_add' := fun u v => by rw [map_add, add_smul]
      map_smul' := fun A u => by
        simp only [RingHom.id_apply]
        rw [map_smul, smul_eq_mul, mul_smul] }
  have hcomp : ρ.comp σ = LinearMap.id := by
    apply lmExt; intro u; apply IntervalMod.ext; intro i
    change lam (utUnit i0 i.1 i.2.1 • (IntervalMod.toRingZero hn k u • w)) = u.val i
    rw [IntervalMod.toRingZero_apply, ← mul_smul, mul_sum, Finset.sum_smul, map_sum]
    rw [sum_eq_single i]
    · rw [mul_smul_comm, utUnit_mul_eq i0 i.1 i.1 k i.2.1 i.2.2 rfl, smul_assoc, lam.map_smul,
        hlam, smul_eq_mul, mul_one]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
      rw [mul_smul_comm, utUnit_mul_ne i0 i.1 j.1 k i.2.1 j.2.2 hne, smul_zero, zero_smul, map_zero]
    · intro hi; exact (hi (mem_univ i)).elim
  let Nsub : Submodule (UT K n) M.obj := ker ρ
  let e : M.obj ≃ₗ[UT K n] IntervalMod K n i0 k × Nsub :=
    { toFun := fun x => (ρ x, ⟨x - σ (ρ x), by
        change ρ (x - σ (ρ x)) = 0
        rw [map_sub, show ρ (σ (ρ x)) = ρ x from lmCF hcomp (ρ x), sub_self]⟩)
      invFun := fun p => σ p.1 + p.2.1
      left_inv := fun x => by dsimp; abel
      right_inv := fun ⟨u, ⟨y, hy⟩⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change ρ (σ u + y) = u
          rw [map_add, hy, add_zero]
          exact lmCF hcomp u
        · change σ u + y - σ (ρ (σ u + y)) = y
          rw [map_add, hy, add_zero, show ρ (σ u) = u from lmCF hcomp u]
          abel
      map_add' := fun x y => by
        refine Prod.ext (map_add ρ x y) (Subtype.ext ?_)
        change (x + y) - σ (ρ (x + y)) = (x - σ (ρ x)) + (y - σ (ρ y))
        rw [map_add, map_add]; abel
      map_smul' := fun A x => by
        refine Prod.ext (map_smul ρ A x) (Subtype.ext ?_)
        change A • x - σ (ρ (A • x)) = A • (x - σ (ρ x))
        rw [map_smul, map_smul, smul_sub] }
  have _instFinN : MFin (UT K n) Nsub :=
    of_surjective ((snd _ _ _).comp e.toLinearMap)
      (fun y => ⟨e.symm (0, y), by simp⟩)
  exact ⟨k, fgOf (UT K n) Nsub, ⟨e⟩⟩
lemma ut_decompose_proj_and_e0_zero (n : ℕ) (hn : 2 ≤ n)
    (M : FG0 (UT K n)) :
    ∃ (P N : FG0 (UT K n)),
      MProj (UT K n) P.obj ∧
      (∀ x : N.obj, utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl • x = 0) ∧
      Nonempty (M.obj ≃ₗ[UT K n] P.obj × N.obj) := by
  let _instKM : Module K M.obj := Module.compHom M.obj (algebraMap K (UT K n))
  have _instST : IST K (UT K n) M.obj :=
    ⟨fun c A x => by
      change (c • A) • x = algebraMap K (UT K n) c • (A • x)
      rw [Algebra.smul_def, mul_smul]⟩
  have _instFinK : MFin K M.obj := Module.Finite.trans (UT K n) M.obj
  suffices ∀ d : ℕ, ∀ (M : FG0 (UT K n)),
      (@finrank K M.obj _ _ (Module.compHom M.obj (algebraMap K (UT K n)))) ≤ d →
      ∃ (P N : FG0 (UT K n)),
        MProj (UT K n) P.obj ∧
        (∀ x : N.obj, utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl • x = 0) ∧
        Nonempty (M.obj ≃ₗ[UT K n] P.obj × N.obj) by
    exact this (finrank K M.obj) M le_rfl
  intro d
  induction d with
  | zero =>
    intro M hd
    let _instK : Module K M.obj := Module.compHom M.obj (algebraMap K (UT K n))
    have _instS : IST K (UT K n) M.obj :=
      ⟨fun c A x => by
        change (c • A) • x = algebraMap K (UT K n) c • (A • x)
        rw [Algebra.smul_def, mul_smul]⟩
    have _instF : MFin K M.obj := Module.Finite.trans (UT K n) M.obj
    have hsub : Subsingleton M.obj :=
      (Module.finrank_zero_iff (R := K) (M := M.obj)).mp (Nat.eq_zero_of_le_zero hd)
    let P0 : FG0 (UT K n) := fgOf (UT K n) PUnit
    have hP0 : MProj (UT K n) P0.obj :=
      Module.Projective.of_split (M := UT K n) 0 0
        (lmExt fun _ => PUnit.ext _ _)
    refine ⟨P0, M, hP0, fun x => Subsingleton.elim _ _, ⟨?_⟩⟩
    exact { toFun := fun x => (PUnit.unit, x)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, _⟩ => Prod.ext (PUnit.ext _ _) rfl
            map_add' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl
            map_smul' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl }
  | succ d ih =>
    intro M hd
    by_cases hne : ∃ x : M.obj,
        utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl • x ≠ 0
    · obtain ⟨k, N1, ⟨e1⟩⟩ := ut_split_proj_of_e0_ne_zero (by omega) M hne
      let instKM : Module K M.obj := Module.compHom M.obj (algebraMap K (UT K n))
      let instKN1 : Module K N1.obj := Module.compHom N1.obj (algebraMap K (UT K n))
      have _instSM : IST K (UT K n) M.obj :=
        ⟨fun c A x => by
          change (c • A) • x = algebraMap K (UT K n) c • (A • x)
          rw [Algebra.smul_def, mul_smul]⟩
      have _instSN1 : IST K (UT K n) N1.obj :=
        ⟨fun c A x => by
          change (c • A) • x = algebraMap K (UT K n) c • (A • x)
          rw [Algebra.smul_def, mul_smul]⟩
      have _instFM : MFin K M.obj := Module.Finite.trans (UT K n) M.obj
      have _instFN1 : MFin K N1.obj := Module.Finite.trans (UT K n) N1.obj
      let eK : M.obj ≃ₗ[K] IntervalMod K n ⟨0, by omega⟩ k × N1.obj :=
        { toFun := e1
          invFun := e1.symm
          left_inv := e1.left_inv
          right_inv := e1.right_inv
          map_add' := e1.map_add
          map_smul' := fun c x => by
            have h := e1.map_smul (algebraMap K (UT K n) c) x
            simpa [algebraMap_smul] using h }
      have hfin : @finrank K M.obj _ _ instKM =
          finrank K (IntervalMod K n ⟨0, by omega⟩ k) +
            @finrank K N1.obj _ _ instKN1 := by
        rw [LinearEquiv.finrank_eq eK, Module.finrank_prod]
      have hpos : 0 < finrank K (IntervalMod K n ⟨0, by omega⟩ k) := by
        apply Module.finrank_pos_iff.mpr
        refine ⟨⟨⟨fun _ => 0⟩, ⟨⟨fun _ => 1⟩, fun h => ?_⟩⟩⟩
        have := congrArg (fun v : IntervalMod K n ⟨0, by omega⟩ k =>
          v.val ⟨k, Nat.zero_le k.val, le_rfl⟩) h
        exact zero_ne_one this
      have hN1 : @finrank K N1.obj _ _ instKN1 ≤ d := by omega
      obtain ⟨P2, N2, hP2, hN2, ⟨e2⟩⟩ := ih N1 hN1
      let Q : FG0 (UT K n) :=
        fgOf (UT K n) (IntervalMod K n ⟨0, by omega⟩ k × P2.obj)
      have hQ : MProj (UT K n) Q.obj := by
        have _i1 := IntervalMod.projective_zero (K := K) (by omega) k
        have _i2 := hP2
        dsimp [Q]; infer_instance
      refine ⟨Q, N2, hQ, hN2, ⟨?_⟩⟩
      exact e1.trans (((LinearEquiv.refl _ _).prodCongr e2).trans
        (LinearEquiv.prodAssoc _ _ _ _).symm)
    · have h0 : ∀ x : M.obj,
          utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl • x = 0 := by
        intro x; by_contra hx; exact hne ⟨x, hx⟩
      let P0 : FG0 (UT K n) := fgOf (UT K n) PUnit
      have hP0 : MProj (UT K n) P0.obj :=
        Module.Projective.of_split (M := UT K n) 0 0
          (lmExt fun _ => PUnit.ext _ _)
      refine ⟨P0, M, hP0, h0, ⟨?_⟩⟩
      exact { toFun := fun x => (PUnit.unit, x)
              invFun := fun p => p.2
              left_inv := fun _ => rfl
              right_inv := fun ⟨_, _⟩ => Prod.ext (PUnit.ext _ _) rfl
              map_add' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl
              map_smul' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl }
lemma hom_restrictQB_to_proj_eq_zero (n : ℕ) (hn : 2 ≤ n)
    (X : FG0 (UT K (n - 1)))
    (P : FG0 (UT K n)) (hP : MProj (UT K n) P.obj)
    (f : fgOf (UT K n) (RestrictQB K n hn X.obj) ⟶ P) : f = 0 := by
  have he0 : ∀ x : RestrictQB K n hn X.obj,
      utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl • x = 0 := by
    intro x
    apply RestrictQB.ext
    rw [RestrictQB.smul_val, RestrictQB.zero_val]
    have hq : qB n hn (utUnit (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ le_rfl) = 0 := by
      apply Subtype.ext; ext i j
      change Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : K)
        (⟨i.val + 1, by omega⟩ : Fin n) (⟨j.val + 1, by omega⟩ : Fin n) = 0
      rw [single_apply]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    rw [hq, zero_smul]
  have hfree : ∀ g : RestrictQB K n hn X.obj →ₗ[UT K n] UT K n, g = 0 := by
    intro g
    ext x a b
    change (g x).1 a b = 0
    by_cases hab : a ≤ b
    · have h0a : (⟨0, by omega⟩ : Fin n) ≤ a := Nat.zero_le a.val
      have h0x : utUnit (K := K) (⟨0, by omega⟩ : Fin n) a h0a • x = 0 := by
        have hmul := utUnit_mul_eq (K := K) (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ ⟨0, by omega⟩ a
          le_rfl h0a rfl
        rw [← hmul, mul_smul, he0]
      have hgx : utUnit (K := K) (⟨0, by omega⟩ : Fin n) a h0a * g x = 0 := by
        change utUnit (K := K) (⟨0, by omega⟩ : Fin n) a h0a • g x = 0
        rw [← map_smul, h0x, map_zero]
      have hval := congrArg (fun M : UT K n => M.1 ⟨0, by omega⟩ b) hgx
      rw [utUnit_mul_matrix] at hval
      simp only [AddSubmonoidClass.coe_finsetSum, mSum, Subalgebra.coe_zero,
        Matrix.zero_apply] at hval
      rw [sum_eq_single b] at hval
      · simp [hab] at hval
        exact hval
      · intro l _ hlb
        split_ifs with h
        · simp [hlb]
        · rfl
      · intro hb; exact (hb (mem_univ b)).elim
    · exact (g x).2 (lt_of_not_ge hab)
  have _instP := hP
  obtain ⟨s, hsr⟩ := projective_split_finsupp (R := UT K n) (P := P.obj)
  ext x
  change f.hom.hom x = 0
  have hsf : s.comp f.hom.hom = 0 := by
    apply lmExt; intro y; apply Finsupp.ext; intro i
    change ((Finsupp.lapply i).comp (s.comp f.hom.hom)) y = 0
    rw [hfree ((Finsupp.lapply i).comp (s.comp f.hom.hom))]
    rfl
  have := lmCF
    (congrArg (fun φ => (Finsupp.linearCombination (UT K n) id).comp φ) hsf) x
  have h1 : Finsupp.linearCombination (UT K n) id (s (f.hom.hom x)) = f.hom.hom x :=
    lmCF hsr (f.hom.hom x)
  simpa [h1] using this
lemma exists_stableEquivUpperTriangular (n : ℕ) (hn : 2 ≤ n) :
    ∃ (e : FG0 (UT K (n - 1)) ≌ SM K (UT K n)),
      e.functor.Linear K := by
  let F : FG0 (UT K (n - 1)) ⥤ SM K (UT K n) :=
    { obj := fun X => ⟨fgOf (UT K n) (RestrictQB K n hn X.obj)⟩
      map := fun {X Y} f =>
        Qmk (ofHom
          (V := fgOf (UT K n) (RestrictQB K n hn X.obj))
          (W := fgOf (UT K n) (RestrictQB K n hn Y.obj))
          { toFun := fun x => ⟨f.hom.hom x.val⟩
            map_add' := fun x y => by apply RestrictQB.ext; exact f.hom.hom.map_add x.val y.val
            map_smul' := fun A x => by
              apply RestrictQB.ext; exact f.hom.hom.map_smul (qB n hn A) x.val })
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hF_lin : F.Linear K :=
    { map_smul := fun {X Y} f c => by
        change Qmk _ = Qmk (c • _)
        congr 1
        apply ccExt; apply lmExt; intro x; apply RestrictQB.ext
        change algebraMap K (UT K (n - 1)) c • f.hom.hom x.val =
          qB n hn (algebraMap K (UT K n) c) • f.hom.hom x.val
        rw [(qB n hn).commutes] }
  have hF_faith : F.Faithful := ⟨by
    intro X Y f1 f2 h
    change Qmk _ = Qmk _ at h
    rw [Submodule.Quotient.eq, mem_projSubmodule_iff] at h
    rcases h with ⟨P, hP, g, k, hgk⟩
    have hg0 : g = 0 := hom_restrictQB_to_proj_eq_zero n hn X P hP g
    rw [hg0, zero_comp] at hgk
    ext x
    have := congrArg (fun φ : fgOf (UT K n) (RestrictQB K n hn X.obj) ⟶
        fgOf (UT K n) (RestrictQB K n hn Y.obj) => (φ.hom.hom ⟨x⟩).val) hgk
    exact sub_eq_zero.mp this.symm⟩
  have hF_full : F.Full := ⟨by
    intro X Y q
    refine Submodule.Quotient.induction_on _ q fun f0 => ?_
    let f : X ⟶ Y := ofHom
      { toFun := fun x => (f0.hom.hom ⟨x⟩).val
        map_add' := fun x y => congrArg RestrictQB.val (f0.hom.hom.map_add ⟨x⟩ ⟨y⟩)
        map_smul' := fun N x => by
          obtain ⟨A, rfl⟩ := qB_surjective n hn N
          exact congrArg RestrictQB.val (f0.hom.hom.map_smul A ⟨x⟩) }
    exact ⟨f, rfl⟩⟩
  have hF_ess : F.EssSurj := ⟨by
    intro M
    obtain ⟨P, N, hP, hN0, ⟨e⟩⟩ := ut_decompose_proj_and_e0_zero n hn M.as
    obtain ⟨X, ⟨eX⟩⟩ := exists_restrictQB_iso n hn N hN0
    refine ⟨X, ⟨?_⟩⟩
    let isoN : (⟨fgOf (UT K n) (RestrictQB K n hn X.obj)⟩ :
        SM K (UT K n)) ≅ ⟨N⟩ :=
      { hom := Qmk eX.hom
        inv := Qmk eX.inv
        hom_inv_id := by
          change Qmk (eX.hom ≫ eX.inv) = Qmk (𝟙 _)
          rw [eX.hom_inv_id]
        inv_hom_id := by
          change Qmk (eX.inv ≫ eX.hom) = Qmk (𝟙 _)
          rw [eX.inv_hom_id] }
    exact isoN.trans (stableIsoOfProdProj hP e).symm⟩
  have _iEq : F.IsEquivalence := { full := hF_full, faithful := hF_faith, essSurj := hF_ess }
  exact ⟨F.asEquivalence, hF_lin⟩
def qC (n : ℕ) (hn : 2 ≤ n) : CUT K n hn →ₐ[K] UT K (n - 1) :=
  (qB n hn).comp
    { toFun := fun M => ⟨M.1, ((mem_cyclicUpperTriangular_iff hn M.1).mp M.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
lemma qC_surjective (n : ℕ) (hn : 2 ≤ n) : Surjective (qC (K := K) n hn) := by
  intro N
  let M : Matrix (Fin n) (Fin n) K := fun i j =>
    if hi : 0 < i.val then
      if hj : 0 < j.val then N.1 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0
    else
      if hj : j.val = 0 then N.1 ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ else 0
  have hM : M ∈ CUT K n hn := by
    rw [mem_cyclicUpperTriangular_iff]
    refine ⟨?_, ?_⟩
    · intro a b hba
      dsimp [M]
      split_ifs with ha hb
      · apply N.2
        change b.val - 1 < a.val - 1; change b.val < a.val at hba; omega
      · rfl
      · exfalso; change b.val < a.val at hba; omega
      · rfl
    · dsimp [M]
      have h1 : 0 < n - 1 := by omega
      have h2 : n - 1 - 1 = n - 2 := by omega
      simp [h1, h2]
  refine ⟨⟨M, hM⟩, ?_⟩
  apply Subtype.ext; ext i j
  change M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = N.1 i j
  simp [M]
structure RestrictQC (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (M : Type) where
  val : M
namespace RestrictQC
lemma ext {n : ℕ} {hn : 2 ≤ n} {M : Type} {x y : RestrictQC K n hn M} (h : x.val = y.val) :
    x = y := by cases x; cases y; congr
instance (n : ℕ) (hn : 2 ≤ n) (M : Type) [ACG M] :
    ACG (RestrictQC K n hn M) :=
  Equiv.addCommGroup ⟨RestrictQC.val, RestrictQC.mk, fun _ => rfl, fun _ => rfl⟩
@[simp] lemma zero_val {n : ℕ} {hn : 2 ≤ n} {M : Type} [ACG M] :
    (0 : RestrictQC K n hn M).val = 0 := rfl
@[simp] lemma add_val {n : ℕ} {hn : 2 ≤ n} {M : Type} [ACG M]
    (x y : RestrictQC K n hn M) : (x + y).val = x.val + y.val := rfl
instance (n : ℕ) (hn : 2 ≤ n) (M : Type) [ACG M] [Module (UT K (n - 1)) M] :
    Module (CUT K n hn) (RestrictQC K n hn M) where
  smul a x := ⟨qC n hn a • x.val⟩
  one_smul x := by apply ext; change qC n hn 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul a b x := by
    apply ext; change qC n hn (a * b) • x.val = qC n hn a • (qC n hn b • x.val)
    rw [map_mul, mul_smul]
  smul_zero a := by apply ext; change qC n hn a • (0 : M) = 0; rw [smul_zero]
  smul_add a x y := by
    apply ext; change qC n hn a • (x.val + y.val) = qC n hn a • x.val + qC n hn a • y.val
    rw [smul_add]
  add_smul a b x := by
    apply ext; change qC n hn (a + b) • x.val = qC n hn a • x.val + qC n hn b • x.val
    rw [map_add, add_smul]
  zero_smul x := by apply ext; change qC n hn 0 • x.val = 0; rw [map_zero, zero_smul]
@[simp] lemma smul_val {n : ℕ} {hn : 2 ≤ n} {M : Type} [ACG M]
    [Module (UT K (n - 1)) M] (a : CUT K n hn)
    (x : RestrictQC K n hn M) : (a • x).val = qC n hn a • x.val := rfl
instance (n : ℕ) (hn : 2 ≤ n) (M : Type) [ACG M] [Module (UT K (n - 1)) M]
    [MFin (UT K (n - 1)) M] :
    MFin (CUT K n hn) (RestrictQC K n hn M) := by
  classical
  rcases Module.Finite.fg_top (R := UT K (n - 1)) (M := M) with ⟨S, hS⟩
  let fmk : M → RestrictQC K n hn M := RestrictQC.mk
  refine ⟨⟨S.image fmk, ?_⟩⟩
  rw [eq_top_iff]; intro x _
  have hx : x.val ∈ Submodule.span (UT K (n - 1)) (S : Set M) := by rw [hS]; trivial
  have hmem : ∀ m : M, m ∈ Submodule.span (UT K (n - 1)) (S : Set M) →
      (⟨m⟩ : RestrictQC K n hn M) ∈
        Submodule.span (CUT K n hn) ((S.image fmk : Finset _) : Set _) := by
    intro m hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro s hs
      exact Submodule.subset_span (by simpa [fmk] using Finset.mem_image_of_mem fmk hs)
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      obtain ⟨r', rfl⟩ := qC_surjective n hn r
      exact Submodule.smul_mem _ r' ha
  exact hmem x.val hx
end RestrictQC
lemma exists_restrictQC_iso (n : ℕ) (hn : 2 ≤ n)
    (M : FG0 (CUT K n hn))
    (h0 : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (x : M.obj),
      cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x = 0) :
    ∃ X : FG0 (UT K (n - 1)),
      Nonempty (fgOf (CUT K n hn) (RestrictQC K n hn X.obj) ≅ M) := by
  classical
  have hker : ∀ A : CUT K n hn, qC n hn A = 0 → ∀ x : M.obj, A • x = 0 := by
    intro A hA x
    have hmem := (mem_cyclicUpperTriangular_iff hn A.1).mp A.2
    have hA_eq : A = ∑ j : Fin n, if h : (⟨0, by omega⟩ : Fin n) < j then
        A.1 ⟨0, by omega⟩ j • cutUnit hn ⟨0, by omega⟩ j h else 0 := by
      apply Subtype.ext; ext a b
      simp only [AddSubmonoidClass.coe_finsetSum, mSum]
      have hpos : ∀ a' b' : Fin n, 0 < a'.val → 0 < b'.val → A.1 a' b' = 0 := by
        intro a' b' ha' hb'
        have hval := congrArg (fun X : UT K (n - 1) =>
          X.1 ⟨a'.val - 1, by omega⟩ ⟨b'.val - 1, by omega⟩) hA
        have ha_eq : (⟨a'.val - 1 + 1, by omega⟩ : Fin n) = a' := Fin.ext (by dsimp; omega)
        have hb_eq : (⟨b'.val - 1 + 1, by omega⟩ : Fin n) = b' := Fin.ext (by dsimp; omega)
        change A.1 ⟨a'.val - 1 + 1, by omega⟩ ⟨b'.val - 1 + 1, by omega⟩ = 0 at hval
        rw [ha_eq, hb_eq] at hval; exact hval
      rw [sum_eq_single b]
      · split_ifs with hb
        · simp only [coe_smul, cutUnit_val, mSmul, single_apply,
            smul_eq_mul]
          by_cases ha0 : (⟨0, by omega⟩ : Fin n) = a
          · rw [← ha0]; simp
          · have ha_pos : 0 < a.val := by
              have : a.val ≠ 0 := fun h => ha0 (Fin.ext h).symm; omega
            have hb_pos : 0 < b.val := hb
            simp [ha0, hpos a b ha_pos hb_pos]
        · have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by
            change ¬(0 < b.val) at hb; dsimp; omega)
          rw [hb0]
          by_cases ha0 : a.val = 0
          · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [ha, hmem.2]
            exact hpos (⟨n - 1, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n)
              (by dsimp; omega) (by dsimp; omega)
          · exact hmem.1 (by change 0 < a.val; omega)
      · intro j _ hjb
        split_ifs with h
        · simp [hjb]
        · rfl
      · intro hb; exact (hb (mem_univ b)).elim
    rw [hA_eq, Finset.sum_smul, Finset.sum_eq_zero]
    intro j _
    split_ifs with hj
    · rw [Algebra.smul_def, mul_smul, h0 j hj x, smul_zero]
    · simp
  let lift : UT K (n - 1) → CUT K n hn :=
    fun b => (qC_surjective n hn b).choose
  have hlift : ∀ b, qC n hn (lift b) = b := fun b => (qC_surjective n hn b).choose_spec
  have hwd : ∀ a1 a2 : CUT K n hn, qC n hn a1 = qC n hn a2 →
      ∀ x : M.obj, a1 • x = a2 • x := by
    intro a1 a2 h x
    have := hker (a1 - a2) (by rw [map_sub, h, sub_self]) x
    rw [sub_smul, sub_eq_zero] at this; exact this
  let instAdd : ACG (DescendMod M.obj) :=
    Equiv.addCommGroup ⟨DescendMod.val, DescendMod.mk, fun _ => rfl, fun _ => rfl⟩
  let instMod : Module (UT K (n - 1)) (DescendMod M.obj) :=
    { smul := fun b x => ⟨lift b • x.val⟩
      one_smul := fun x => by
        apply DescendMod.ext; change lift 1 • x.val = x.val
        rw [hwd (lift 1) 1 (by rw [hlift, map_one]), one_smul]
      mul_smul := fun b1 b2 x => by
        apply DescendMod.ext; change lift (b1 * b2) • x.val = lift b1 • (lift b2 • x.val)
        rw [← mul_smul]
        exact hwd (lift (b1 * b2)) (lift b1 * lift b2) (by rw [hlift, map_mul, hlift, hlift]) _
      smul_zero := fun b => by apply DescendMod.ext; change lift b • (0 : M.obj) = 0; rw [smul_zero]
      smul_add := fun b x y => by
        apply DescendMod.ext
        change lift b • (x.val + y.val) = lift b • x.val + lift b • y.val; rw [smul_add]
      add_smul := fun b1 b2 x => by
        apply DescendMod.ext
        change lift (b1 + b2) • x.val = lift b1 • x.val + lift b2 • x.val
        rw [← add_smul]
        exact hwd (lift (b1 + b2)) (lift b1 + lift b2) (by rw [hlift, map_add, hlift, hlift]) _
      zero_smul := fun x => by
        apply DescendMod.ext; change lift 0 • x.val = 0
        rw [hwd (lift 0) 0 (by rw [hlift, map_zero]), zero_smul] }
  let dmk : M.obj → DescendMod M.obj := DescendMod.mk
  have instFin : MFin (UT K (n - 1)) (DescendMod M.obj) := by
    rcases Module.Finite.fg_top (R := CUT K n hn) (M := M.obj) with ⟨S, hS⟩
    refine ⟨⟨S.image dmk, ?_⟩⟩
    rw [eq_top_iff]; intro x _
    have hx : x.val ∈ Submodule.span (CUT K n hn) (S : Set M.obj) := by
      rw [hS]; trivial
    have hmem : ∀ m : M.obj, m ∈ Submodule.span (CUT K n hn) (S : Set M.obj) →
        (⟨m⟩ : DescendMod M.obj) ∈
          Submodule.span (UT K (n - 1)) ((S.image dmk : Finset _) : Set _) := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · intro s hs
        exact Submodule.subset_span (by simpa [dmk] using Finset.mem_image_of_mem dmk hs)
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have heq : (⟨r • a⟩ : DescendMod M.obj) = qC n hn r • (⟨a⟩ : DescendMod M.obj) := by
          apply DescendMod.ext; exact hwd r (lift (qC n hn r)) (hlift _).symm a
        rw [heq]; exact Submodule.smul_mem _ (qC n hn r) ha
    exact hmem x.val hx
  let X : FG0 (UT K (n - 1)) :=
    fgOf (UT K (n - 1)) (DescendMod M.obj)
  refine ⟨X, ⟨?_⟩⟩
  let e : RestrictQC K n hn X.obj ≃ₗ[CUT K n hn] M.obj :=
    { toFun := fun x => x.val.val
      invFun := fun m => ⟨⟨m⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change lift (qC n hn a) • x.val.val = a • x.val.val
        exact hwd (lift (qC n hn a)) a (hlift _) _ }
  exact { hom := ofHom
            (V := fgOf (CUT K n hn) (RestrictQC K n hn X.obj))
            (W := M) e.toLinearMap
          inv := ofHom (V := M)
            (W := fgOf (CUT K n hn) (RestrictQC K n hn X.obj))
            e.symm.toLinearMap
          hom_inv_id := by ext x; rfl
          inv_hom_id := by ext x; rfl }
structure CutCol (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (k : Fin n) where
  val : {i : Fin n // i ≤ k} → K
namespace CutCol
instance (n : ℕ) (hn : 2 ≤ n) (k : Fin n) : ACG (CutCol K n hn k) :=
  Equiv.addCommGroup ⟨CutCol.val, CutCol.mk, fun _ => rfl, fun _ => rfl⟩
instance (n : ℕ) (hn : 2 ≤ n) (k : Fin n) : Module K (CutCol K n hn k) :=
  Equiv.module K ⟨CutCol.val, CutCol.mk, fun _ => rfl, fun _ => rfl⟩
lemma ext {n : ℕ} {hn : 2 ≤ n} {k : Fin n} {x y : CutCol K n hn k}
    (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i
@[simp] lemma zero_val {n : ℕ} {hn : 2 ≤ n} {k : Fin n} (i : {i : Fin n // i ≤ k}) :
    (0 : CutCol K n hn k).val i = 0 := rfl
@[simp] lemma add_val {n : ℕ} {hn : 2 ≤ n} {k : Fin n} (x y : CutCol K n hn k)
    (i : {i : Fin n // i ≤ k}) : (x + y).val i = x.val i + y.val i := rfl
@[simp] lemma smul_k_val {n : ℕ} {hn : 2 ≤ n} {k : Fin n} (c : K) (x : CutCol K n hn k)
    (i : {i : Fin n // i ≤ k}) : (c • x).val i = c * x.val i := rfl
instance instModuleCUT (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    Module (CUT K n hn) (CutCol K n hn k) where
  smul M x := ⟨fun i => ∑ j : {j : Fin n // j ≤ k}, M.1 i.1 j.1 * x.val j⟩
  one_smul x := by
    apply CutCol.ext; intro i
    change ∑ j : {j : Fin n // j ≤ k}, (1 : Matrix (Fin n) (Fin n) K) i.1 j.1 * x.val j = x.val i
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
      simp [Matrix.one_apply_ne hne]
    · intro hi; exact (hi (mem_univ i)).elim
  mul_smul M N x := by
    apply CutCol.ext; intro i
    have hN := ((mem_cyclicUpperTriangular_iff hn N.1).mp N.2).1
    change ∑ j : {j : Fin n // j ≤ k}, (M.1 * N.1) i.1 j.1 * x.val j =
      ∑ l : {l : Fin n // l ≤ k}, M.1 i.1 l.1 *
        ∑ j : {j : Fin n // j ≤ k}, N.1 l.1 j.1 * x.val j
    have hsplit : ∀ j : {j : Fin n // j ≤ k},
        (∑ l : {l : Fin n // l ≤ k}, M.1 i.1 l.1 * (N.1 l.1 j.1 * x.val j)) =
        ∑ l : Fin n, M.1 i.1 l * (N.1 l j.1 * x.val j) := by
      intro j
      refine sum_subtype_eq_sum_univ (fun l : Fin n => l ≤ k)
        (fun l => M.1 i.1 l * (N.1 l j.1 * x.val j)) ?_
      intro l hl
      have hjl : j.1 < l := lt_of_le_of_lt j.2 (lt_of_not_ge hl)
      rw [hN hjl, zero_mul, mul_zero]
    calc ∑ j : {j : Fin n // j ≤ k}, (M.1 * N.1) i.1 j.1 * x.val j
        = ∑ j : {j : Fin n // j ≤ k},
            ∑ l : Fin n, M.1 i.1 l * (N.1 l j.1 * x.val j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [mMul, sum_mul]
          exact sum_congr rfl fun l _ => mul_assoc _ _ _
      _ = ∑ j : {j : Fin n // j ≤ k},
            ∑ l : {l : Fin n // l ≤ k}, M.1 i.1 l.1 * (N.1 l.1 j.1 * x.val j) :=
          sum_congr rfl fun j _ => (hsplit j).symm
      _ = ∑ l : {l : Fin n // l ≤ k},
            ∑ j : {j : Fin n // j ≤ k}, M.1 i.1 l.1 * (N.1 l.1 j.1 * x.val j) :=
          sum_comm
      _ = ∑ l : {l : Fin n // l ≤ k}, M.1 i.1 l.1 *
            ∑ j : {j : Fin n // j ≤ k}, N.1 l.1 j.1 * x.val j :=
          sum_congr rfl fun l _ => (mul_sum _ _ _).symm
  smul_zero M := by
    apply CutCol.ext; intro i
    change ∑ (j : {j : Fin n // j ≤ k}), M.1 i.1 j.1 * 0 = 0; simp
  smul_add M x y := by
    apply CutCol.ext; intro i
    change ∑ j, M.1 i.1 j.1 * (x.val j + y.val j) =
      (∑ j, M.1 i.1 j.1 * x.val j) + (∑ j, M.1 i.1 j.1 * y.val j)
    simp_rw [mul_add, sum_add_distrib]
  add_smul M N x := by
    apply CutCol.ext; intro i
    change ∑ j, (M.1 i.1 j.1 + N.1 i.1 j.1) * x.val j =
      (∑ j, M.1 i.1 j.1 * x.val j) + (∑ j, N.1 i.1 j.1 * x.val j)
    simp_rw [add_mul, sum_add_distrib]
  zero_smul x := by apply CutCol.ext; intro i; change ∑ j, (0 : K) * x.val j = 0; simp
@[simp]
lemma smul_cut_val {n : ℕ} {hn : 2 ≤ n} {k : Fin n} (M : CUT K n hn)
    (x : CutCol K n hn k) (i : {i : Fin n // i ≤ k}) :
    (M • x).val i = ∑ j : {j : Fin n // j ≤ k}, M.1 i.1 j.1 * x.val j := rfl
instance (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    IST K (CUT K n hn) (CutCol K n hn k) where
  smul_assoc c M x := by
    apply CutCol.ext; intro i; simp [smul_cut_val, mul_sum, mul_assoc]
instance (n : ℕ) (hn : 2 ≤ n) (k : Fin n) : MFin K (CutCol K n hn k) := by
  let e : CutCol K n hn k ≃ₗ[K] ({i : Fin n // i ≤ k} → K) :=
    { toFun := CutCol.val
      invFun := CutCol.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm
instance (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    MFin (CUT K n hn) (CutCol K n hn k) :=
  Module.Finite.of_restrictScalars_finite K (CUT K n hn) (CutCol K n hn k)
def toRing {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk0 : 0 < k.val) :
    CutCol K n hn k →ₗ[CUT K n hn] CUT K n hn :=
  let diag : CUT K n hn :=
    if hkn : k.val < n - 1 then cutFk hn k hk0 hkn else cutF0 hn
  { toFun := fun v =>
      v.val ⟨k, le_rfl⟩ • diag +
      ∑ i : {i : Fin n // i ≤ k}, if h : i.1 < k then v.val i • cutUnit hn i.1 k h else 0
    map_add' := fun u v => by
      have hsum : (∑ i : {i : Fin n // i ≤ k},
          if h : i.1 < k then (u.val i + v.val i) • cutUnit (K := K) hn i.1 k h else 0) =
          (∑ i : {i : Fin n // i ≤ k},
            if h : i.1 < k then u.val i • cutUnit (K := K) hn i.1 k h else 0) +
          (∑ i : {i : Fin n // i ≤ k},
            if h : i.1 < k then v.val i • cutUnit (K := K) hn i.1 k h else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [add_smul]
      simp only [add_val]
      rw [add_smul, hsum]; abel
    map_smul' := fun A v => by
      have hA := (mem_cyclicUpperTriangular_iff hn A.1).mp A.2
      have hdiag_val : ∀ a b : Fin n, diag.1 a b =
          (if a = k ∧ b = k then 1 else 0) +
          if k.val = n - 1 ∧ a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ then 1 else 0 := by
        intro a b
        dsimp [diag]
        by_cases hkn : k.val < n - 1
        · have hne : k.val ≠ n - 1 := by omega
          rw [dif_pos hkn]
          simp only [cutFk_val, single_apply, hne, false_and, ite_false, add_zero]
          by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb, Ne.symm]
        · have hklt : k.val < n := k.isLt
          have hk_val : k.val = n - 1 := by omega
          have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hk_val
          rw [dif_neg hkn]
          simp only [cutF0, Matrix.add_apply, single_apply, hk_val, true_and]
          rw [add_comm]
          congr 1
          · rw [hk_eq]
            by_cases ha : a = ⟨n - 1, by omega⟩ <;> by_cases hb : b = ⟨n - 1, by omega⟩ <;>
              simp [ha, hb, Ne.symm]
          · by_cases ha : a = ⟨0, by omega⟩ <;> by_cases hb : b = ⟨0, by omega⟩ <;>
              simp [ha, hb, Ne.symm]
      have hto : ∀ (w : CutCol K n hn k) (a b : Fin n),
          (w.val ⟨k, le_rfl⟩ • diag +
            ∑ i : {i : Fin n // i ≤ k},
              if h : i.1 < k then w.val i • cutUnit hn i.1 k h else 0).1 a b =
          (if h : a ≤ k ∧ b = k then w.val ⟨a, h.1⟩ else 0) +
          if k.val = n - 1 ∧ a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ then
            w.val ⟨k, le_rfl⟩ else 0 := by
        intro w a b
        simp only [Subalgebra.coe_add, coe_smul, AddSubmonoidClass.coe_finsetSum,
          Matrix.add_apply, mSmul, mSum, smul_eq_mul, hdiag_val]
        have hsum : (∑ i : {i : Fin n // i ≤ k},
            (if h : i.1 < k then w.val i • cutUnit hn i.1 k h else 0).1 a b) =
            if h : a < k ∧ b = k then w.val ⟨a, h.1.le⟩ else 0 := by
          by_cases hak : a < k
          · rw [sum_eq_single ⟨a, hak.le⟩]
            · simp only [hak, dite_true, coe_smul, cutUnit_val, mSmul,
                single_apply, smul_eq_mul, true_and]
              by_cases hbk : b = k
              · rw [hbk]; simp
              · have : k ≠ b := fun h => hbk h.symm
                simp [this, hbk]
            · intro i _ hia
              split_ifs with h
              · have hne : i.1 ≠ a := fun h' => hia (Subtype.ext h')
                simp [hne]
              · rfl
            · intro ha; exact (ha (mem_univ _)).elim
          · rw [Finset.sum_eq_zero]
            · simp [hak]
            · intro i _
              split_ifs with h
              · have hne : i.1 ≠ a := fun h' => hak (h' ▸ h)
                simp [hne]
              · rfl
        rw [hsum, mul_add]
        by_cases hbk : b = k
        · rw [hbk]
          have h0k : (⟨0, by omega⟩ : Fin n) ≠ k := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : ¬(k.val = n - 1 ∧ a = ⟨0, by omega⟩ ∧ k = ⟨0, by omega⟩) :=
            fun h => h0k h.2.2.symm
          by_cases hak : a = k
          · rw [hak]; simp
          · by_cases hlt : a < k
            · simp [hak, hlt, hlt.le, h2]
            · have hle : ¬(a ≤ k) := fun h => hlt (lt_of_le_of_ne h hak)
              simp [hak, hlt, hle, h2]
        · simp [hbk]
      apply Subtype.ext; ext a b
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [coe_mul, mMul, hto (A • v) a b]
      simp_rw [hto v _ b]
      by_cases hbk : b = k
      · rw [hbk]
        have h0k : (⟨0, by omega⟩ : Fin n) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : ∀ x : Fin n, ¬(k.val = n - 1 ∧ x = ⟨0, by omega⟩ ∧ k = ⟨0, by omega⟩) :=
          fun x h => h0k h.2.2.symm
        simp only [h2, ite_false, add_zero]
        by_cases hak : a ≤ k
        · simp only [hak, and_true, dite_true, smul_cut_val]
          have h1 : (∑ j : {j : Fin n // j ≤ k}, A.1 a j.1 * v.val j) =
              ∑ j : {j : Fin n // j ≤ k},
                A.1 a j.1 * if h : j.1 ≤ k then v.val ⟨j.1, h⟩ else 0 :=
            sum_congr rfl fun j _ => by simp [j.2]
          rw [h1]
          refine sum_subtype_eq_sum_univ (fun j : Fin n => j ≤ k)
            (fun j => A.1 a j * if h : j ≤ k then v.val ⟨j, h⟩ else 0) ?_
          intro x hx; simp [hx]
        · simp only [hak, false_and, dite_false]
          symm
          rw [Finset.sum_eq_zero]; intro x _
          by_cases hxk : x ≤ k
          · have hxa : x < a := lt_of_le_of_lt hxk (lt_of_not_ge hak)
            rw [hA.1 hxa, zero_mul]
          · simp [hxk]
      · simp only [hbk, and_false, dite_false, zero_add]
        by_cases hcond : k.val = n - 1 ∧ a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩
        · rcases hcond with ⟨hkn, ha0, hb0⟩
          rw [ha0, hb0]
          have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hkn, true_and, ite_true, smul_cut_val]
          symm
          rw [sum_eq_single ⟨0, by omega⟩]
          · simp only [true_and, ite_true]
            rw [sum_eq_single ⟨k, le_rfl⟩]
            · have hAk : A.1 k k = A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
                rw [hA.2]
                exact congrArg (fun idx => A.1 idx idx) hk_eq
              rw [hAk]
            · intro j _ hjk
              have hlt : j.1 < k := lt_of_le_of_ne j.2 (fun h => hjk (Subtype.ext h))
              rw [hA.1 hlt, zero_mul]
            · intro hk; exact (hk (mem_univ _)).elim
          · intro x _ hx0; simp [hx0]
          · intro h0; exact (h0 (mem_univ _)).elim
        · simp only [hcond, ite_false]
          symm
          rw [Finset.sum_eq_zero]; intro x _
          by_cases hxcond : k.val = n - 1 ∧ x = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩
          · rcases hxcond with ⟨hkn, hx0, hb0⟩
            rw [hx0, hb0]
            have ha0 : a ≠ ⟨0, by omega⟩ := fun h => hcond ⟨hkn, h, hb0⟩
            have h0a : (⟨0, by omega⟩ : Fin n) < a := by
              change 0 < a.val
              have : a.val ≠ 0 := fun h => ha0 (Fin.ext h); omega
            rw [hA.1 h0a, zero_mul]
          · simp [hxcond] }
lemma toRing_apply {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk0 : 0 < k.val) (v : CutCol K n hn k) :
    toRing hn k hk0 v =
      v.val ⟨k, le_rfl⟩ • (if hkn : k.val < n - 1 then cutFk hn k hk0 hkn else cutF0 hn) +
      ∑ i : {i : Fin n // i ≤ k}, if h : i.1 < k then v.val i • cutUnit hn i.1 k h else 0 := rfl
lemma projective {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk0 : 0 < k.val) :
    MProj (CUT K n hn) (CutCol K n hn k) := by
  let fromC : CUT K n hn →ₗ[CUT K n hn] CutCol K n hn k :=
    { toFun := fun M => ⟨fun i => M.1 i.1 k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun M N => by
        have hN := ((mem_cyclicUpperTriangular_iff hn N.1).mp N.2).1
        apply CutCol.ext; intro i
        change (M.1 * N.1) i.1 k = ∑ j : {j : Fin n // j ≤ k}, M.1 i.1 j.1 * N.1 j.1 k
        rw [mMul]
        symm
        refine sum_subtype_eq_sum_univ (fun j : Fin n => j ≤ k) (fun j => M.1 i.1 j * N.1 j k) ?_
        intro j hj; rw [hN (lt_of_not_ge hj), mul_zero] }
  refine Module.Projective.of_split (toRing hn k hk0) fromC ?_
  apply lmExt; intro v; apply CutCol.ext; intro i
  change (toRing hn k hk0 v).1 i.1 k = v.val i
  have h0k : (⟨0, by omega⟩ : Fin n) ≠ k := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [toRing_apply]
  simp only [Subalgebra.coe_add, coe_smul, AddSubmonoidClass.coe_finsetSum,
    Matrix.add_apply, mSmul, mSum, smul_eq_mul]
  by_cases hik : i.1 = k
  · have hi : i = ⟨k, le_rfl⟩ := Subtype.ext hik
    rw [hi]
    have hsum : (∑ j : {j : Fin n // j ≤ k},
        (if h : j.1 < k then v.val j • cutUnit (K := K) hn j.1 k h else 0).1 k k) = 0 := by
      rw [Finset.sum_eq_zero]; intro j _
      split_ifs with h
      · simp [ne_of_lt h]
      · rfl
    rw [hsum, add_zero]
    split_ifs with hkn
    · simp
    · have hklt : k.val < n := k.isLt
      have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [cutF0, Matrix.add_apply, single_apply, h0k, and_self, ite_false, zero_add]
      simp [hk_eq.symm]
  · have hlt : i.1 < k := lt_of_le_of_ne i.2 hik
    have hd : (if hkn : k.val < n - 1 then cutFk (K := K) hn k hk0 hkn else cutF0 hn).1 i.1 k =
        0 := by
      split_ifs with hkn
      · simp [ne_of_gt hlt]
      · have hne : i.1 ≠ k := hik
        have h1 : ¬((⟨0, by omega⟩ : Fin n) = i.1 ∧ (⟨0, by omega⟩ : Fin n) = k) :=
          fun h => h0k h.2
        have h2 : ¬((⟨n - 1, by omega⟩ : Fin n) = i.1 ∧ (⟨n - 1, by omega⟩ : Fin n) = k) :=
          fun h => hne (h.1.symm.trans h.2)
        simp [cutF0, h1, h2]
    rw [hd, mul_zero, zero_add]
    rw [sum_eq_single i]
    · simp [hlt]
    · intro j _ hji
      split_ifs with h
      · have hne : j.1 ≠ i.1 := fun h' => hji (Subtype.ext h')
        simp [hne]
      · rfl
    · intro hi; exact (hi (mem_univ i)).elim
end CutCol
lemma cutF0_mul_cutF0 {n : ℕ} (hn : 2 ≤ n) :
    cutF0 (K := K) hn * cutF0 hn = cutF0 hn := by
  apply Subtype.ext
  let i0 : Fin n := ⟨0, by omega⟩
  let iN : Fin n := ⟨n - 1, by omega⟩
  have h0n : i0 ≠ iN := by
    intro h; have := congrArg Fin.val h; dsimp [i0, iN] at this; omega
  change (Matrix.single i0 i0 (1 : K) + Matrix.single iN iN (1 : K)) *
    (Matrix.single i0 i0 (1 : K) + Matrix.single iN iN (1 : K)) =
    Matrix.single i0 i0 (1 : K) + Matrix.single iN iN (1 : K)
  rw [add_mul, mul_add, mul_add, matrix_single_mul_same, matrix_single_mul_same,
    matrix_single_mul_ne _ _ _ _ h0n, matrix_single_mul_ne _ _ _ _ h0n.symm, add_zero, zero_add]
lemma cutF0_mul_cutFk {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk0 : 0 < k.val) (hkn : k.val < n - 1) :
    cutF0 (K := K) hn * cutFk hn k hk0 hkn = 0 := by
  apply Subtype.ext
  let i0 : Fin n := ⟨0, by omega⟩
  let iN : Fin n := ⟨n - 1, by omega⟩
  have h1 : i0 ≠ k := by
    intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
  have h2 : iN ≠ k := by
    intro h; have := congrArg Fin.val h; dsimp [iN] at this; omega
  change (Matrix.single i0 i0 (1 : K) + Matrix.single iN iN (1 : K)) * Matrix.single k k (1 : K) = 0
  rw [add_mul, matrix_single_mul_ne _ _ _ _ h1, matrix_single_mul_ne _ _ _ _ h2, add_zero]
lemma cutF0_mul_cutUnit_zero {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (hk : (⟨0, by omega⟩ : Fin n) < k) :
    cutF0 (K := K) hn * cutUnit hn ⟨0, by omega⟩ k hk = cutUnit hn ⟨0, by omega⟩ k hk := by
  apply Subtype.ext
  let i0 : Fin n := ⟨0, by omega⟩
  let iN : Fin n := ⟨n - 1, by omega⟩
  have hni0 : iN ≠ i0 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, iN] at this; omega
  change (Matrix.single i0 i0 (1 : K) + Matrix.single iN iN (1 : K)) *
    Matrix.single i0 k (1 : K) = Matrix.single i0 k (1 : K)
  rw [add_mul, matrix_single_mul_same, matrix_single_mul_ne _ _ _ _ hni0, add_zero]
lemma cutF0_mul_cutUnit_pos {n : ℕ} (hn : 2 ≤ n) (j k : Fin n)
    (hj0 : (⟨0, by omega⟩ : Fin n) ≠ j) (hjk : j < k) :
    cutF0 (K := K) hn * cutUnit hn j k hjk = 0 := by
  apply Subtype.ext
  let i0 : Fin n := ⟨0, by omega⟩
  let iN : Fin n := ⟨n - 1, by omega⟩
  have hj_nen : iN ≠ j := by
    intro h; have hv := congrArg Fin.val h; have h1 : j.val < k.val := hjk
    have h2 : k.val < n := k.isLt; dsimp [iN] at hv; omega
  change (Matrix.single i0 i0 (1 : K) + Matrix.single iN iN (1 : K)) *
    Matrix.single j k (1 : K) = 0
  rw [add_mul, matrix_single_mul_ne _ _ _ _ hj0, matrix_single_mul_ne _ _ _ _ hj_nen, add_zero]
def cutRetractionMk {n : ℕ} (hn : 2 ≤ n) {M : Type} [ACG M]
    [Module (CUT K n hn) M]
    (k : Fin n) (hk_lt : (⟨0, by omega⟩ : Fin n) < k)
    (hk_max : ∀ j : Fin n, (hkj : k < j) → ∀ x : M,
      cutUnit (K := K) hn ⟨0, by omega⟩ j (lt_trans hk_lt hkj) • x = 0)
    (lam : @LinearMap K K _ _ (RingHom.id K) M K _ _
      (Module.compHom M (algebraMap K (CUT K n hn))) _) :
    M →ₗ[CUT K n hn] CutCol K n hn k :=
  letI : Module K M := Module.compHom M (algebraMap K (CUT K n hn))
  let i0 : Fin n := ⟨0, by omega⟩
  { toFun := fun x => ⟨fun i =>
      if h : i0 < i.1 then lam (cutUnit (K := K) hn i0 i.1 h • x)
      else lam (cutF0 (K := K) hn • x)⟩
    map_add' := fun x y => by
      apply CutCol.ext; intro i
      change (if h : i0 < i.1 then lam (cutUnit (K := K) hn i0 i.1 h • (x + y))
        else lam (cutF0 (K := K) hn • (x + y))) =
        (if h : i0 < i.1 then lam (cutUnit (K := K) hn i0 i.1 h • x)
          else lam (cutF0 (K := K) hn • x)) +
        (if h : i0 < i.1 then lam (cutUnit (K := K) hn i0 i.1 h • y)
          else lam (cutF0 (K := K) hn • y))
      by_cases hi : i0 < i.1 <;> simp only [hi, dite_true, dite_false, smul_add, lam.map_add]
    map_smul' := fun A x => by
      have hA := (mem_cyclicUpperTriangular_iff hn A.1).mp A.2
      apply CutCol.ext; intro i
      change (if h : i0 < i.1 then lam (cutUnit (K := K) hn i0 i.1 h • (A • x))
        else lam (cutF0 (K := K) hn • (A • x))) =
        ∑ j : {j : Fin n // j ≤ k}, A.1 i.1 j.1 *
          if h : i0 < j.1 then lam (cutUnit (K := K) hn i0 j.1 h • x)
          else lam (cutF0 (K := K) hn • x)
      by_cases hi : i0 < i.1
      · simp only [hi, dite_true]
        rw [← mul_smul, cutUnit_mul_matrix hn i0 i.1 hi A, Finset.sum_smul, map_sum]
        symm
        refine (sum_subtype_eq_sum_univ (fun j : Fin n => j ≤ k)
          (fun j => A.1 i.1 j *
            if h : i0 < j then lam (cutUnit (K := K) hn i0 j h • x)
            else lam (cutF0 (K := K) hn • x)) ?_).trans ?_
        · intro j hj
          have hkj : k < j := lt_of_not_ge hj
          have h0j : i0 < j := lt_trans hk_lt hkj
          rw [dif_pos h0j, hk_max j hkj x, lam.map_zero, mul_zero]
        · refine sum_congr rfl fun j _ => ?_
          split_ifs with h1 h2 h3
          · symm
            have hsm : (A.1 i.1 j • cutUnit (K := K) hn i0 j (lt_of_lt_of_le hi h2)) • x =
                A.1 i.1 j • (cutUnit (K := K) hn i0 j h1 • x) := by
                  rw [Algebra.smul_def, mul_smul]; rfl
            rw [hsm, lam.map_smul, smul_eq_mul]
          · have hlt : j < i.1 := lt_of_not_ge h2
            rw [hA.1 hlt, zero_mul, zero_smul, lam.map_zero]
          · exfalso; exact h1 (lt_of_lt_of_le hi h3)
          · have hlt : j < i.1 := lt_of_not_ge h3
            rw [hA.1 hlt, zero_mul, zero_smul, lam.map_zero]
      · have hi_eq : i.1 = i0 := Fin.ext (by change ¬(0 < i.1.val) at hi; dsimp [i0]; omega)
        have hAi : ∀ j : Fin n, A.1 i.1 j = A.1 i0 j := fun j => congrArg (fun r => A.1 r j) hi_eq
        simp only [hi, dite_false, hAi]
        rw [← mul_smul, cutF0_mul_matrix hn A, add_smul, lam.map_add, Finset.sum_smul, map_sum]
        have hsm0 : (A.1 i0 i0 • cutF0 (K := K) hn) • x = A.1 i0 i0 • (cutF0 (K := K) hn • x) := by
          rw [Algebra.smul_def, mul_smul]; rfl
        rw [hsm0, lam.map_smul, smul_eq_mul]
        symm
        refine (sum_subtype_eq_sum_univ (fun j : Fin n => j ≤ k)
          (fun j => A.1 i0 j *
            if h : i0 < j then lam (cutUnit (K := K) hn i0 j h • x)
            else lam (cutF0 (K := K) hn • x)) ?_).trans ?_
        · intro j hj
          have hkj : k < j := lt_of_not_ge hj
          have h0j : i0 < j := lt_trans hk_lt hkj
          rw [dif_pos h0j, hk_max j hkj x, lam.map_zero, mul_zero]
        · have h0_in : i0 ∈ (Finset.univ : Finset (Fin n)) := mem_univ i0
          rw [← Finset.add_sum_erase _ _ h0_in]
          simp only [lt_irrefl, dite_false]
          congr 1
          rw [← Finset.add_sum_erase _ _ h0_in]
          rw [dif_neg (lt_irrefl i0), zero_smul, lam.map_zero, zero_add]
          refine sum_congr rfl fun j hj => ?_
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
          have h0j : i0 < j := by
            change 0 < j.val; have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
          symm
          have hsmj : (A.1 i0 j • cutUnit (K := K) hn i0 j h0j) • x =
              A.1 i0 j • (cutUnit (K := K) hn i0 j h0j • x) := by
            rw [Algebra.smul_def, mul_smul]; rfl
          rw [dif_pos h0j, dif_pos h0j, hsmj, lam.map_smul, smul_eq_mul] }
lemma cut_split_proj_of_I0_ne_zero (n : ℕ) (hn : 2 ≤ n)
    (M : FG0 (CUT K n hn))
    (hne : ∃ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (x : M.obj),
      cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x ≠ 0) :
    ∃ (k : Fin n) (_hk0 : 0 < k.val) (N : FG0 (CUT K n hn)),
      Nonempty (M.obj ≃ₗ[CUT K n hn] CutCol K n hn k × N.obj) := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    ∃ (hk : i0 < k) (x : M.obj), cutUnit (K := K) hn i0 k hk • x ≠ 0
  have hS : S.Nonempty := by
    rcases hne with ⟨j, hj, x, hx⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, ⟨hj, x, hx⟩⟩⟩
  let k : Fin n := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  rcases (Finset.mem_filter.mp hk_mem).2 with ⟨hk_lt, w0, hw0⟩
  have hk0 : 0 < k.val := hk_lt
  have hk_max : ∀ j : Fin n, (hkj : k < j) → ∀ x : M.obj,
      cutUnit (K := K) hn i0 j (lt_trans hk_lt hkj) • x = 0 := by
    intro j hkj x
    by_contra hx
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, ⟨lt_trans hk_lt hkj, x, hx⟩⟩
    exact not_lt_of_ge (Finset.le_max' S j hj) hkj
  let diag : CUT K n hn :=
    if hkn : k.val < n - 1 then cutFk hn k hk0 hkn else cutF0 hn
  have h0k_diag : cutUnit (K := K) hn i0 k hk_lt * diag = cutUnit hn i0 k hk_lt := by
    apply Subtype.ext
    dsimp [diag]
    split_ifs with hkn
    · exact matrix_single_mul_same i0 k k
    · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h0k : k ≠ i0 := ne_of_gt hk_lt
      change Matrix.single i0 k (1 : K) *
        (Matrix.single i0 i0 (1 : K) + Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ (1 : K)) =
        Matrix.single i0 k (1 : K)
      rw [mul_add, matrix_single_mul_ne i0 k i0 i0 h0k, ← hk_eq, matrix_single_mul_same, zero_add]
  let w : M.obj := diag • w0
  have hw : cutUnit (K := K) hn i0 k hk_lt • w ≠ 0 := by
    dsimp [w]; rw [← mul_smul, h0k_diag]; exact hw0
  have hdiag_sq : diag * diag = diag := by
    dsimp [diag]
    split_ifs with hkn
    · apply Subtype.ext; exact matrix_single_mul_same k k k
    · exact cutF0_mul_cutF0 hn
  have hdiag_w : diag • w = w := by
    dsimp [w]; rw [← mul_smul, hdiag_sq]
  let _instKM : Module K M.obj :=
    Module.compHom M.obj (algebraMap K (CUT K n hn))
  have _instST : IST K (CUT K n hn) M.obj :=
    ⟨fun c A x => by
      change (c • A) • x = algebraMap K (CUT K n hn) c • (A • x)
      rw [Algebra.smul_def, mul_smul]⟩
  have hli : ∀ a b : K, a • (cutUnit (K := K) hn i0 k hk_lt • w) + b • w = 0 →
      a = 0 ∧ b = 0 := by
    intro a b hab
    have hmul0 : cutUnit (K := K) hn i0 k hk_lt * cutUnit hn i0 k hk_lt = 0 :=
      cutUnit_mul_ne hn i0 k i0 k hk_lt hk_lt (ne_of_gt hk_lt)
    have h1 := congrArg (fun z => cutUnit (K := K) hn i0 k hk_lt • z) hab
    have hcomm : ∀ (c : K) (z : M.obj),
        cutUnit (K := K) hn i0 k hk_lt • (c • z) = c • (cutUnit (K := K) hn i0 k hk_lt • z) := by
      intro c z
      change cutUnit (K := K) hn i0 k hk_lt •
          (algebraMap K (CUT K n hn) c • z) =
        algebraMap K (CUT K n hn) c •
          (cutUnit (K := K) hn i0 k hk_lt • z)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]
    rw [smul_add, smul_zero, hcomm, hcomm, ← mul_smul, hmul0, zero_smul, smul_zero, zero_add] at h1
    have hb : b = 0 := (smul_eq_zero.mp h1).resolve_right hw
    rw [hb, zero_smul, add_zero] at hab
    have ha : a = 0 := (smul_eq_zero.mp hab).resolve_right hw
    exact ⟨ha, hb⟩
  obtain ⟨lam, hlam_v, hlam_w⟩ := exists_linear_functional_one_zero (K := K) hli
  let ρ : M.obj →ₗ[CUT K n hn] CutCol K n hn k :=
    cutRetractionMk hn k hk_lt hk_max lam
  let σ : CutCol K n hn k →ₗ[CUT K n hn] M.obj :=
    { toFun := fun u => CutCol.toRing hn k hk0 u • w
      map_add' := fun u v => by rw [map_add, add_smul]
      map_smul' := fun A u => by
        simp only [RingHom.id_apply]
        rw [map_smul, smul_eq_mul, mul_smul] }
  have hsmul_lam : ∀ (c : K) (A : CUT K n hn) (z : M.obj),
      lam ((c • A) • z) = c * lam (A • z) := fun c A z => by
    have h : (c • A) • z = c • (A • z) := by
      rw [Algebra.smul_def, mul_smul]; rfl
    rw [h, lam.map_smul, smul_eq_mul]
  have hcomp : ρ.comp σ = LinearMap.id := by
    apply lmExt; intro u; apply CutCol.ext; intro i
    change (if h : i0 < i.1 then lam (cutUnit hn i0 i.1 h • (CutCol.toRing hn k hk0 u • w))
      else lam (cutF0 hn • (CutCol.toRing hn k hk0 u • w))) = u.val i
    rw [CutCol.toRing_apply]
    by_cases hi : i0 < i.1
    · simp only [hi, dite_true]
      rw [← mul_smul (cutUnit (K := K) hn i0 i.1 hi)]
      rw [mul_add, add_smul, map_add, mul_smul_comm, mul_sum, Finset.sum_smul, map_sum]
      by_cases hik : i.1 = k
      · have hi_eq : i = ⟨k, le_rfl⟩ := Subtype.ext hik
        subst hi_eq
        have hsum0 : (∑ j : {j : Fin n // j ≤ k},
            lam ((cutUnit (K := K) hn i0 k hk_lt *
              if h : j.1 < k then u.val j • cutUnit (K := K) hn j.1 k h else 0) • w)) = 0 := by
          rw [Finset.sum_eq_zero]; intro j _
          by_cases h : j.1 < k
          · rw [dif_pos h, mul_smul_comm, cutUnit_mul_ne hn i0 k j.1 k hk_lt h (ne_of_gt h),
              smul_zero, zero_smul, lam.map_zero]
          · rw [dif_neg h, mul_zero, zero_smul, lam.map_zero]
        rw [hsum0, add_zero, h0k_diag, hsmul_lam, hlam_v, mul_one]
      · have hlt : i.1 < k := lt_of_le_of_ne i.2 hik
        have hd0 : cutUnit (K := K) hn i0 i.1 hi * diag = 0 := by
          apply Subtype.ext
          dsimp [diag]
          split_ifs with hkn
          · exact matrix_single_mul_ne i0 i.1 k k hik
          · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi_ne0 : i.1 ≠ i0 := ne_of_gt hi
            change Matrix.single i0 i.1 (1 : K) *
              (Matrix.single i0 i0 (1 : K) +
                Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ (1 : K)) = 0
            rw [mul_add, matrix_single_mul_ne i0 i.1 i0 i0 hi_ne0, ← hk_eq,
              matrix_single_mul_ne i0 i.1 k k hik, add_zero]
        rw [hd0, smul_zero, zero_smul, lam.map_zero, zero_add]
        rw [sum_eq_single i]
        · rw [dif_pos hlt, mul_smul_comm, cutUnit_mul_eq hn i0 i.1 i.1 k hi hlt rfl,
            hsmul_lam, hlam_v, mul_one]
        · intro j _ hji
          by_cases h : j.1 < k
          · have hne : i.1 ≠ j.1 := fun h' => hji (Subtype.ext h').symm
            rw [dif_pos h, mul_smul_comm, cutUnit_mul_ne hn i0 i.1 j.1 k hi h hne,
              smul_zero, zero_smul, lam.map_zero]
          · rw [dif_neg h, mul_zero, zero_smul, lam.map_zero]
        · intro hi'; exact (hi' (mem_univ i)).elim
    · have hi_eq : i = ⟨i0, Nat.zero_le k.val⟩ :=
        Subtype.ext (Fin.ext (by change ¬(0 < i.1.val) at hi; dsimp [i0]; omega))
      rw [hi_eq]
      simp only [lt_irrefl, dite_false]
      rw [← mul_smul (cutF0 (K := K) hn)]
      rw [mul_add, add_smul, map_add, mul_smul_comm, mul_sum, Finset.sum_smul, map_sum]
      have hd_term : lam ((u.val ⟨k, le_rfl⟩ • (cutF0 hn * diag)) • w) = 0 := by
        by_cases hkn : k.val < n - 1
        · have h0 : cutF0 (K := K) hn * diag = 0 := by
            dsimp [diag]; rw [dif_pos hkn]; exact cutF0_mul_cutFk hn k hk0 hkn
          rw [h0, smul_zero, zero_smul, lam.map_zero]
        · have hdiag_eq : diag = cutF0 hn := by dsimp [diag]; rw [dif_neg hkn]
          rw [← hdiag_eq, hdiag_sq, hsmul_lam, hdiag_w, hlam_w, mul_zero]
      rw [hd_term, zero_add]
      rw [sum_eq_single ⟨i0, Nat.zero_le k.val⟩]
      · rw [dif_pos hk_lt, mul_smul_comm, cutF0_mul_cutUnit_zero hn k hk_lt, hsmul_lam, hlam_v,
          mul_one]
      · intro j _ hj0
        by_cases h : j.1 < k
        · have hj_ne0 : i0 ≠ j.1 := fun h' => hj0 (Subtype.ext h'.symm)
          rw [dif_pos h, mul_smul_comm, cutF0_mul_cutUnit_pos hn j.1 k hj_ne0 h,
            smul_zero, zero_smul, lam.map_zero]
        · rw [dif_neg h, mul_zero, zero_smul, lam.map_zero]
      · intro h0; exact (h0 (mem_univ _)).elim
  let Nsub : Submodule (CUT K n hn) M.obj := ker ρ
  let e : M.obj ≃ₗ[CUT K n hn] CutCol K n hn k × Nsub :=
    { toFun := fun x => (ρ x, ⟨x - σ (ρ x), by
        change ρ (x - σ (ρ x)) = 0
        rw [map_sub, show ρ (σ (ρ x)) = ρ x from lmCF hcomp (ρ x), sub_self]⟩)
      invFun := fun p => σ p.1 + p.2.1
      left_inv := fun x => by dsimp; abel
      right_inv := fun ⟨u, ⟨y, hy⟩⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change ρ (σ u + y) = u
          rw [map_add, hy, add_zero]; exact lmCF hcomp u
        · change σ u + y - σ (ρ (σ u + y)) = y
          rw [map_add, hy, add_zero, show ρ (σ u) = u from lmCF hcomp u]; abel
      map_add' := fun x y => by
        refine Prod.ext (map_add ρ x y) (Subtype.ext ?_)
        change (x + y) - σ (ρ (x + y)) = (x - σ (ρ x)) + (y - σ (ρ y))
        rw [map_add, map_add]; abel
      map_smul' := fun A x => by
        refine Prod.ext (map_smul ρ A x) (Subtype.ext ?_)
        change A • x - σ (ρ (A • x)) = A • (x - σ (ρ x))
        rw [map_smul, map_smul, smul_sub] }
  have _instFinN : MFin (CUT K n hn) Nsub :=
    of_surjective ((snd _ _ _).comp e.toLinearMap)
      (fun y => ⟨e.symm (0, y), by simp⟩)
  exact ⟨k, hk0, fgOf (CUT K n hn) Nsub, ⟨e⟩⟩
lemma cut_decompose_proj_and_I0_zero (n : ℕ) (hn : 2 ≤ n)
    (M : FG0 (CUT K n hn)) :
    ∃ (P N : FG0 (CUT K n hn)),
      MProj (CUT K n hn) P.obj ∧
      (∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (x : N.obj),
        cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x = 0) ∧
      Nonempty (M.obj ≃ₗ[CUT K n hn] P.obj × N.obj) := by
  let _instKM : Module K M.obj :=
    Module.compHom M.obj (algebraMap K (CUT K n hn))
  have _instST : IST K (CUT K n hn) M.obj :=
    ⟨fun c A x => by
      change (c • A) • x = algebraMap K (CUT K n hn) c • (A • x)
      rw [Algebra.smul_def, mul_smul]⟩
  have _instFinK : MFin K M.obj := Module.Finite.trans (CUT K n hn) M.obj
  suffices ∀ d : ℕ, ∀ (M : FG0 (CUT K n hn)),
      (@finrank K M.obj _ _
        (Module.compHom M.obj (algebraMap K (CUT K n hn)))) ≤ d →
      ∃ (P N : FG0 (CUT K n hn)),
        MProj (CUT K n hn) P.obj ∧
        (∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (x : N.obj),
          cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x = 0) ∧
        Nonempty (M.obj ≃ₗ[CUT K n hn] P.obj × N.obj) by
    exact this (finrank K M.obj) M le_rfl
  intro d
  induction d with
  | zero =>
    intro M hd
    let _instK : Module K M.obj :=
      Module.compHom M.obj (algebraMap K (CUT K n hn))
    have _instS : IST K (CUT K n hn) M.obj :=
      ⟨fun c A x => by
        change (c • A) • x = algebraMap K (CUT K n hn) c • (A • x)
        rw [Algebra.smul_def, mul_smul]⟩
    have _instF : MFin K M.obj := Module.Finite.trans (CUT K n hn) M.obj
    have hsub : Subsingleton M.obj :=
      (Module.finrank_zero_iff (R := K) (M := M.obj)).mp (Nat.eq_zero_of_le_zero hd)
    let P0 : FG0 (CUT K n hn) :=
      fgOf (CUT K n hn) PUnit
    have hP0 : MProj (CUT K n hn) P0.obj :=
      Module.Projective.of_split (M := CUT K n hn) 0 0
        (lmExt fun _ => PUnit.ext _ _)
    refine ⟨P0, M, hP0, fun _ _ _ => Subsingleton.elim _ _, ⟨?_⟩⟩
    exact { toFun := fun x => (PUnit.unit, x)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, _⟩ => Prod.ext (PUnit.ext _ _) rfl
            map_add' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl
            map_smul' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl }
  | succ d ih =>
    intro M hd
    by_cases hne : ∃ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (x : M.obj),
        cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x ≠ 0
    · obtain ⟨k, hk0, N1, ⟨e1⟩⟩ := cut_split_proj_of_I0_ne_zero n hn M hne
      let instKM : Module K M.obj :=
        Module.compHom M.obj (algebraMap K (CUT K n hn))
      let instKN1 : Module K N1.obj :=
        Module.compHom N1.obj (algebraMap K (CUT K n hn))
      have _instSM : IST K (CUT K n hn) M.obj :=
        ⟨fun c A x => by
          change (c • A) • x = algebraMap K (CUT K n hn) c • (A • x)
          rw [Algebra.smul_def, mul_smul]⟩
      have _instSN1 : IST K (CUT K n hn) N1.obj :=
        ⟨fun c A x => by
          change (c • A) • x = algebraMap K (CUT K n hn) c • (A • x)
          rw [Algebra.smul_def, mul_smul]⟩
      have _instFM : MFin K M.obj :=
        Module.Finite.trans (CUT K n hn) M.obj
      have _instFN1 : MFin K N1.obj :=
        Module.Finite.trans (CUT K n hn) N1.obj
      let eK : M.obj ≃ₗ[K] CutCol K n hn k × N1.obj :=
        { toFun := e1
          invFun := e1.symm
          left_inv := e1.left_inv
          right_inv := e1.right_inv
          map_add' := e1.map_add
          map_smul' := fun c x => by
            have h := e1.map_smul (algebraMap K (CUT K n hn) c) x
            simpa [algebraMap_smul] using h }
      have hfin : @finrank K M.obj _ _ instKM =
          finrank K (CutCol K n hn k) + @finrank K N1.obj _ _ instKN1 := by
        rw [LinearEquiv.finrank_eq eK, Module.finrank_prod]
      have hpos : 0 < finrank K (CutCol K n hn k) := by
        apply Module.finrank_pos_iff.mpr
        refine ⟨⟨⟨fun _ => 0⟩, ⟨⟨fun _ => 1⟩, fun h => ?_⟩⟩⟩
        have := congrArg (fun v : CutCol K n hn k => v.val ⟨k, le_rfl⟩) h
        exact zero_ne_one this
      have hN1 : @finrank K N1.obj _ _ instKN1 ≤ d := by omega
      obtain ⟨P2, N2, hP2, hN2, ⟨e2⟩⟩ := ih N1 hN1
      let Q : FG0 (CUT K n hn) :=
        fgOf (CUT K n hn) (CutCol K n hn k × P2.obj)
      have hQ : MProj (CUT K n hn) Q.obj := by
        have _i1 := CutCol.projective (K := K) hn k hk0
        have _i2 := hP2
        dsimp [Q]; infer_instance
      refine ⟨Q, N2, hQ, hN2, ⟨?_⟩⟩
      exact e1.trans (((LinearEquiv.refl _ _).prodCongr e2).trans
        (LinearEquiv.prodAssoc _ _ _ _).symm)
    · have h0 : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (x : M.obj),
          cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x = 0 := by
        intro j hj x; by_contra hx; exact hne ⟨j, hj, x, hx⟩
      let P0 : FG0 (CUT K n hn) :=
        fgOf (CUT K n hn) PUnit
      have hP0 : MProj (CUT K n hn) P0.obj :=
        Module.Projective.of_split (M := CUT K n hn) 0 0
          (lmExt fun _ => PUnit.ext _ _)
      refine ⟨P0, M, hP0, h0, ⟨?_⟩⟩
      exact { toFun := fun x => (PUnit.unit, x)
              invFun := fun p => p.2
              left_inv := fun _ => rfl
              right_inv := fun ⟨_, _⟩ => Prod.ext (PUnit.ext _ _) rfl
              map_add' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl
              map_smul' := fun _ _ => Prod.ext (PUnit.ext _ _) rfl }
lemma proj_comp_restrictQC_eq_zero (n : ℕ) (hn : 2 ≤ n)
    (X Y : FG0 (UT K (n - 1)))
    (P : FG0 (CUT K n hn))
    (hP : MProj (CUT K n hn) P.obj)
    (g : fgOf (CUT K n hn) (RestrictQC K n hn X.obj) ⟶ P)
    (h : P ⟶ fgOf (CUT K n hn) (RestrictQC K n hn Y.obj)) :
    g ≫ h = 0 := by
  have hI0_X : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j)
      (x : RestrictQC K n hn X.obj),
      cutUnit (K := K) hn ⟨0, by omega⟩ j hj • x = 0 := by
    intro j hj x
    apply RestrictQC.ext
    rw [RestrictQC.smul_val, RestrictQC.zero_val]
    have hq : qC n hn (cutUnit (K := K) hn ⟨0, by omega⟩ j hj) = 0 := by
      apply Subtype.ext; ext a b
      change Matrix.single (⟨0, by omega⟩ : Fin n) j (1 : K)
        ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = 0
      rw [single_apply]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨a.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    rw [hq, zero_smul]
  have hfree : ∀ (u : RestrictQC K n hn X.obj →ₗ[CUT K n hn]
        CUT K n hn) (x : RestrictQC K n hn X.obj),
      qC n hn (u x) = 0 := by
    intro u x
    apply Subtype.ext; ext a b
    change (u x).1 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = 0
    have hmem := (mem_cyclicUpperTriangular_iff hn (u x).1).mp (u x).2
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    let b' : Fin n := ⟨b.val + 1, by omega⟩
    by_cases hab : a' ≤ b'
    · have h0a : (⟨0, by omega⟩ : Fin n) < a' := by change 0 < a.val + 1; omega
      have hux : cutUnit (K := K) hn ⟨0, by omega⟩ a' h0a * u x = 0 := by
        change cutUnit (K := K) hn ⟨0, by omega⟩ a' h0a • u x = 0
        rw [← map_smul, hI0_X a' h0a x, map_zero]
      have hval := congrArg (fun M : CUT K n hn => M.1 ⟨0, by omega⟩ b') hux
      rw [cutUnit_mul_matrix hn ⟨0, by omega⟩ a' h0a (u x)] at hval
      simp only [AddSubmonoidClass.coe_finsetSum, mSum, Subalgebra.coe_zero,
        Matrix.zero_apply] at hval
      rw [sum_eq_single b'] at hval
      · simp [hab] at hval; exact hval
      · intro l _ hlb; split_ifs with h'
        · simp [hlb]
        · rfl
      · intro hb; exact (hb (mem_univ b')).elim
    · exact hmem.1 (lt_of_not_ge hab)
  have hker_kill : ∀ (A : CUT K n hn), qC n hn A = 0 →
      ∀ y : RestrictQC K n hn Y.obj, A • y = 0 := by
    intro A hA y
    apply RestrictQC.ext
    rw [RestrictQC.smul_val, RestrictQC.zero_val, hA, zero_smul]
  have _instP := hP
  obtain ⟨s, hsr⟩ := projective_split_finsupp (R := CUT K n hn) (P := P.obj)
  apply ccExt; apply lmExt; intro x
  change h.hom.hom (g.hom.hom x) = 0
  have h1 : g.hom.hom x = Finsupp.linearCombination (CUT K n hn) id
      (s (g.hom.hom x)) := (lmCF hsr (g.hom.hom x)).symm
  rw [h1, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_zero]
  intro p _
  rw [map_smul]
  exact hker_kill _ (hfree ((Finsupp.lapply p).comp (s.comp g.hom.hom)) x) _
lemma exists_stableEquivCyclicUpperTriangular (n : ℕ) (hn : 2 ≤ n) :
    ∃ (e : FG0 (UT K (n - 1)) ≌
        SM K (CUT K n hn)),
      e.functor.Linear K := by
  let F : FG0 (UT K (n - 1)) ⥤
      SM K (CUT K n hn) :=
    { obj := fun X => ⟨fgOf (CUT K n hn) (RestrictQC K n hn X.obj)⟩
      map := fun {X Y} f =>
        Qmk (ofHom
          (V := fgOf (CUT K n hn) (RestrictQC K n hn X.obj))
          (W := fgOf (CUT K n hn) (RestrictQC K n hn Y.obj))
          { toFun := fun x => ⟨f.hom.hom x.val⟩
            map_add' := fun x y => by apply RestrictQC.ext; exact f.hom.hom.map_add x.val y.val
            map_smul' := fun A x => by
              apply RestrictQC.ext; exact f.hom.hom.map_smul (qC n hn A) x.val })
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hF_lin : F.Linear K :=
    { map_smul := fun {X Y} f c => by
        change Qmk _ = Qmk (c • _)
        congr 1
        apply ccExt; apply lmExt; intro x; apply RestrictQC.ext
        change algebraMap K (UT K (n - 1)) c • f.hom.hom x.val =
          qC n hn (algebraMap K (CUT K n hn) c) • f.hom.hom x.val
        rw [(qC n hn).commutes] }
  have hF_faith : F.Faithful := ⟨by
    intro X Y f1 f2 h
    change Qmk _ = Qmk _ at h
    rw [Submodule.Quotient.eq, mem_projSubmodule_iff] at h
    rcases h with ⟨P, hP, g, k, hgk⟩
    have hcomp0 : g ≫ k = 0 := proj_comp_restrictQC_eq_zero n hn X Y P hP g k
    rw [hcomp0] at hgk
    ext x
    have := congrArg (fun φ :
        fgOf (CUT K n hn) (RestrictQC K n hn X.obj) ⟶
        fgOf (CUT K n hn) (RestrictQC K n hn Y.obj) =>
        (φ.hom.hom ⟨x⟩).val) hgk
    exact sub_eq_zero.mp this.symm⟩
  have hF_full : F.Full := ⟨by
    intro X Y q
    refine Submodule.Quotient.induction_on _ q fun f0 => ?_
    let f : X ⟶ Y := ofHom
      { toFun := fun x => (f0.hom.hom ⟨x⟩).val
        map_add' := fun x y => congrArg RestrictQC.val (f0.hom.hom.map_add ⟨x⟩ ⟨y⟩)
        map_smul' := fun N x => by
          obtain ⟨A, rfl⟩ := qC_surjective n hn N
          exact congrArg RestrictQC.val (f0.hom.hom.map_smul A ⟨x⟩) }
    exact ⟨f, rfl⟩⟩
  have hF_ess : F.EssSurj := ⟨by
    intro M
    obtain ⟨P, N, hP, hN0, ⟨e⟩⟩ := cut_decompose_proj_and_I0_zero n hn M.as
    obtain ⟨X, ⟨eX⟩⟩ := exists_restrictQC_iso n hn N hN0
    refine ⟨X, ⟨?_⟩⟩
    let isoN : (⟨fgOf (CUT K n hn) (RestrictQC K n hn X.obj)⟩ :
        SM K (CUT K n hn)) ≅ ⟨N⟩ :=
      { hom := Qmk eX.hom
        inv := Qmk eX.inv
        hom_inv_id := by
          change Qmk (eX.hom ≫ eX.inv) = Qmk (𝟙 _)
          rw [eX.hom_inv_id]
        inv_hom_id := by
          change Qmk (eX.inv ≫ eX.hom) = Qmk (𝟙 _)
          rw [eX.inv_hom_id] }
    exact isoN.trans (stableIsoOfProdProj hP e).symm⟩
  have _iEq : F.IsEquivalence := { full := hF_full, faithful := hF_faith, essSurj := hF_ess }
  exact ⟨F.asEquivalence, hF_lin⟩
lemma isStablyEquiv_cyclic_upper (n : ℕ) (hn : 2 ≤ n) :
    IsStablyEquiv K (CUT K n hn) (UT K n) := by
  obtain ⟨e1, _i1⟩ := exists_stableEquivCyclicUpperTriangular (K := K) n hn
  obtain ⟨e2, _i2⟩ := exists_stableEquivUpperTriangular (K := K) n hn
  have _i3 : e1.symm.functor.Linear K := equivalence_inverse_linear e1
  exact ⟨e1.symm.trans e2, equivalence_trans_linear e1.symm e2⟩
end IntervalAndEquiv
section NonMorita
variable {K : Type} [Field K]
def IsCatSimpleProj {A : Type} [Ring A] (X : FG0 A) : Prop :=
  (𝟙 X ≠ 0) ∧
  (∀ (Y : FG0 A) (f : X ⟶ Y), f ≠ 0 → Mono f) ∧
  (∀ (Y Z : FG0 A) (p : Y ⟶ Z) [Epi p] (f : X ⟶ Z), ∃ g : X ⟶ Y, g ≫ p = f)
lemma isCatSimpleProj_preserved {A B : Type} [Ring A] [Ring B]
    (e : FG0 A ≌ FG0 B) {X : FG0 A}
    (hX : IsCatSimpleProj X) : IsCatSimpleProj (e.functor.obj X) := by
  rcases hX with ⟨h0, hmono, hproj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply h0
    apply e.functor.map_injective
    simp [h]
  · intro Y f hf
    have hne : e.inverse.map f ≠ 0 := by
      intro hz
      apply hf
      have hn := e.counitIso.hom.naturality f
      dsimp at hn
      rw [hz, e.functor.map_zero, zero_comp] at hn
      have h2 := congrArg (fun φ => e.counitIso.inv.app (e.functor.obj X) ≫ φ) hn
      simp at h2
      exact h2.symm
    have hmono' : Mono (e.unitIso.hom.app X ≫ e.inverse.map f) :=
      hmono (e.inverse.obj Y) (e.unitIso.hom.app X ≫ e.inverse.map f) (by
        intro hz
        apply hne
        have := congrArg (fun φ => e.unitIso.inv.app X ≫ φ) hz
        simpa [assoc] using this)
    have hmono_inv : Mono (e.inverse.map f) := by
      have : e.inverse.map f = e.unitIso.inv.app X ≫ (e.unitIso.hom.app X ≫ e.inverse.map f) := by
        simp
      rw [this]
      exact mono_comp _ _
    have _im : Mono (e.functor.map (e.inverse.map f)) := inferInstance
    have hf_eq : f = e.counitIso.inv.app (e.functor.obj X) ≫
        e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app Y := by
      have hn := e.counitIso.hom.naturality f
      dsimp at hn
      calc f = 𝟙 _ ≫ f := (id_comp f).symm
        _ = (e.counitIso.inv.app (e.functor.obj X) ≫
              e.counitIso.hom.app (e.functor.obj X)) ≫ f := by
          rw [Iso.inv_hom_id_app]; rfl
        _ = e.counitIso.inv.app (e.functor.obj X) ≫ (e.counitIso.hom.app (e.functor.obj X) ≫ f) :=
          assoc _ _ _
        _ = e.counitIso.inv.app (e.functor.obj X) ≫
            e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app Y := by rw [← hn]
    rw [hf_eq]
    exact mono_comp _ _
  · intro Y Z p _ f
    have _ie : Epi (e.inverse.map p) := inferInstance
    obtain ⟨g0, hg0⟩ := hproj (e.inverse.obj Y) (e.inverse.obj Z) (e.inverse.map p)
      (e.unitIso.hom.app X ≫ e.inverse.map f)
    let g : e.functor.obj X ⟶ Y :=
      e.counitIso.inv.app (e.functor.obj X) ≫
        e.functor.map (e.unitIso.inv.app X ≫ g0) ≫ e.counitIso.hom.app Y
    refine ⟨g, ?_⟩
    dsimp [g]
    have hn := e.counitIso.hom.naturality p
    dsimp at hn
    have hnf := e.counitIso.hom.naturality f
    dsimp at hnf
    calc e.counitIso.inv.app (e.functor.obj X) ≫
          e.functor.map (e.unitIso.inv.app X ≫ g0) ≫ e.counitIso.hom.app Y ≫ p
        = e.counitIso.inv.app (e.functor.obj X) ≫
          e.functor.map (e.unitIso.inv.app X ≫ g0) ≫
            (e.functor.map (e.inverse.map p) ≫ e.counitIso.hom.app Z) := by
          rw [← hn]
      _ = e.counitIso.inv.app (e.functor.obj X) ≫
          e.functor.map (e.unitIso.inv.app X ≫ (g0 ≫ e.inverse.map p)) ≫
            e.counitIso.hom.app Z := by
          simp [assoc]
      _ = e.counitIso.inv.app (e.functor.obj X) ≫
          e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app Z := by
          rw [hg0]; simp [assoc]
      _ = f := by
          rw [hnf, ← assoc, Iso.inv_hom_id_app, id_comp]
lemma not_isMoritaEquiv_upper_cyclic (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsMoritaEquiv K (UT K n) (CUT K n hn) := by
  rintro ⟨e, _⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let S0 : FG0 (UT K n) :=
    fgOf (UT K n) (IntervalMod K n i0 i0)
  have hS0 : IsCatSimpleProj S0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg (fun φ : S0 ⟶ S0 => (φ.hom.hom ⟨fun _ => 1⟩).val ⟨i0, le_rfl, le_rfl⟩) h
      exact one_ne_zero this
    · intro Y f hf
      have hinj : fInj f.hom.hom := by
        have hker : ker f.hom.hom = ⊥ := by
          by_contra hne
          have hne' : ∃ v : IntervalMod K n i0 i0, v ∈ ker f.hom.hom ∧ v ≠ 0 := by
            by_contra hall
            apply hne
            rw [eq_bot_iff]; intro v hv
            by_contra hv0; exact hall ⟨v, hv, hv0⟩
          rcases hne' with ⟨v, hv, hv0⟩
          have hc : v.val ⟨i0, le_rfl, le_rfl⟩ ≠ 0 := by
            intro h0; apply hv0; apply IntervalMod.ext; intro j
            have hj : j = ⟨i0, le_rfl, le_rfl⟩ := Subtype.ext (le_antisymm j.2.2 j.2.1)
            rw [hj, h0]; rfl
          apply hf
          ext w
          have hw : w = (w.val ⟨i0, le_rfl, le_rfl⟩ * (v.val ⟨i0, le_rfl, le_rfl⟩)⁻¹) • v := by
            apply IntervalMod.ext; intro j
            have hj : j = ⟨i0, le_rfl, le_rfl⟩ := Subtype.ext (le_antisymm j.2.2 j.2.1)
            rw [hj, IntervalMod.smul_k_val, mul_assoc, inv_mul_cancel₀ hc, mul_one]
          change f.hom.hom w = 0
          rw [hw]
          have hsmul : ∀ (c : K) (u : IntervalMod K n i0 i0),
              c • u = algebraMap K (UT K n) c • u := fun c u => by
            rw [algebraMap_smul]
          rw [hsmul, map_smul, LinearMap.mem_ker.mp hv, smul_zero]
        exact LinearMap.ker_eq_bot.mp hker
      refine ⟨fun {W} g1 g2 h => ?_⟩
      apply ccExt; apply lmExt; intro w; apply IntervalMod.ext; intro i
      exact congrArg (fun v : IntervalMod K n i0 i0 => v.val i)
        (hinj (congrArg (fun φ : W ⟶ Y => φ.hom.hom w) h))
    · intro Y Z p hp f
      have _ip : MProj (UT K n) S0.obj :=
        IntervalMod.projective_zero (by omega) i0
      have hsurj : Surjective p.hom.hom := by
        let Q : FG0 (UT K n) :=
          fgOf (UT K n) (Z.obj ⧸ range p.hom.hom)
        let q : Z ⟶ Q := ofHom (range p.hom.hom).mkQ
        have hcomp : p ≫ q = 0 := by
          ext y
          exact (mk_eq_zero _).mpr ⟨y, rfl⟩
        have hq0 : q = 0 := hp.left_cancellation q 0 (by rw [hcomp, comp_zero])
        intro z
        have hz : (range p.hom.hom).mkQ z = 0 :=
          congrArg (fun φ : Z ⟶ Q => φ.hom.hom z) hq0
        exact (mk_eq_zero _).mp hz
      obtain ⟨g, hg⟩ := projective_lifting_property p.hom.hom f.hom.hom hsurj
      exact ⟨ofHom g, by ext x; exact lmCF hg x⟩
  have hT := isCatSimpleProj_preserved e hS0
  rcases hT with ⟨hT0, hTmono, hTproj⟩
  let T := e.functor.obj S0
  have hT_proj : MProj (CUT K n hn) T.obj := by
    classical
    rcases (Module.Finite.fg_top (R := CUT K n hn) (M := T.obj)) with ⟨S, hS⟩
    let F : FG0 (CUT K n hn) :=
      fgOf (CUT K n hn) (S → CUT K n hn)
    let p_lin : (S → CUT K n hn) →ₗ[CUT K n hn] T.obj :=
      { toFun := fun c => ∑ s : S, c s • s.1
        map_add' := fun c1 c2 => by simp [add_smul, sum_add_distrib]
        map_smul' := fun A c => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
    have hp_surj : Surjective p_lin := by
      intro t
      have ht : t ∈ Submodule.span (CUT K n hn) (S : Set T.obj) := by
        rw [hS]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
      · intro s hs
        refine ⟨fun s' => if s'.1 = s then 1 else 0, ?_⟩
        change ∑ s' : S, (if s'.1 = s then (1 : CUT K n hn) else 0) • s'.1 = s
        rw [sum_eq_single ⟨s, hs⟩]
        · simp
        · intro s' _ hs'; have : s'.1 ≠ s := fun h => hs' (Subtype.ext h); simp [this]
        · intro h; exact (h (mem_univ _)).elim
      · exact ⟨0, by simp [p_lin]⟩
      · rintro a b _ _ ⟨c1, hc1⟩ ⟨c2, hc2⟩
        exact ⟨c1 + c2, by rw [map_add, hc1, hc2]⟩
      · rintro A a _ ⟨c, hc⟩
        exact ⟨A • c, by rw [map_smul, hc]⟩
    let p : F ⟶ T := ofHom p_lin
    have _ie : Epi p := ⟨fun {W} f1 f2 h => by
      ext t
      obtain ⟨c, rfl⟩ := hp_surj t
      exact congrArg (fun φ : F ⟶ W => φ.hom.hom c) h⟩
    obtain ⟨g, hg⟩ := hTproj F T p (𝟙 T)
    have hcomp : p_lin.comp g.hom.hom = LinearMap.id := by
      ext t; exact congrArg (fun φ : T ⟶ T => φ.hom.hom t) hg
    exact Module.Projective.of_split g.hom.hom p_lin hcomp
  have hI0_T : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (t : T.obj),
      cutUnit (K := K) hn ⟨0, by omega⟩ j hj • t = 0 := by
    let I0T : Submodule (CUT K n hn) T.obj :=
      Submodule.span (CUT K n hn)
        {y : T.obj | ∃ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j) (t : T.obj),
          y = cutUnit (K := K) hn ⟨0, by omega⟩ j hj • t}
    have hI0_kill_I0T : ∀ y ∈ I0T, ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j),
        cutUnit (K := K) hn ⟨0, by omega⟩ j hj • y = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j', hj', t, rfl⟩ j hj
        rw [← mul_smul, cutUnit_mul_ne hn _ j _ j' hj hj' (ne_of_gt hj), zero_smul]
      · intro j hj; exact smul_zero _
      · intro a b _ _ ha hb j hj; rw [smul_add, ha j hj, hb j hj, add_zero]
      · intro A a _ ha j hj
        rw [← mul_smul, cutUnit_mul_matrix hn ⟨0, by omega⟩ j hj A, Finset.sum_smul,
          Finset.sum_eq_zero]
        intro l _
        split_ifs with hjl
        · rw [Algebra.smul_def, mul_smul, ha l (lt_of_lt_of_le hj hjl), smul_zero]
        · simp
    let Q : FG0 (CUT K n hn) :=
      fgOf (CUT K n hn) (T.obj ⧸ I0T)
    let q : T ⟶ Q := ofHom I0T.mkQ
    by_cases hq : q = 0
    · intro j hj t
      have ht : t ∈ I0T :=
        (mk_eq_zero I0T).mp (congrArg (fun φ : T ⟶ Q => φ.hom.hom t) hq)
      exact hI0_kill_I0T t ht j hj
    · have hmono_q : Mono q := hTmono Q q hq
      let _ik : Module K T.obj :=
        Module.compHom T.obj (algebraMap K (CUT K n hn))
      have _is : IST K (CUT K n hn) T.obj :=
        ⟨fun c A x => by
          change (c • A) • x = algebraMap K (CUT K n hn) c • (A • x)
          rw [Algebra.smul_def, mul_smul]⟩
      have _if : MFin K T.obj := Module.Finite.trans (CUT K n hn) T.obj
      have _if2 : MFin K I0T := by
        let S_K : Submodule K T.obj := I0T.restrictScalars K
        exact inferInstanceAs (MFin K S_K)
      have _if3 : MFin (CUT K n hn) I0T :=
        Module.Finite.of_restrictScalars_finite K (CUT K n hn) I0T
      let U : FG0 (CUT K n hn) :=
        fgOf (CUT K n hn) I0T
      let ι : U ⟶ T := ofHom I0T.subtype
      have hcomp : ι ≫ q = 0 := by
        ext u
        exact (mk_eq_zero I0T).mpr u.2
      have hι0 : ι = 0 := hmono_q.right_cancellation ι 0 (by rw [hcomp, zero_comp])
      intro j hj t
      have hmem : cutUnit (K := K) hn ⟨0, by omega⟩ j hj • t ∈ I0T :=
        Submodule.subset_span ⟨j, hj, t, rfl⟩
      exact congrArg (fun φ : U ⟶ T => φ.hom.hom ⟨_, hmem⟩) hι0
  obtain ⟨X, ⟨eX⟩⟩ := exists_restrictQC_iso n hn T hI0_T
  have hzero : eX.hom ≫ eX.inv = 0 := proj_comp_restrictQC_eq_zero n hn X X T hT_proj eX.hom eX.inv
  rw [eX.hom_inv_id] at hzero
  apply hT0
  have : 𝟙 T = eX.inv ≫
      𝟙 (fgOf (CUT K n hn) (RestrictQC K n hn X.obj)) ≫ eX.hom := by
    rw [id_comp, eX.inv_hom_id]
  rw [this, hzero, zero_comp, comp_zero]
end NonMorita
section GabrielUT
variable {K : Type} [Field K]
def restrictQB_intervalEquiv {n : ℕ} (hn : 2 ≤ n) (a b : Fin (n - 1)) :
    RestrictQB K n hn (IntervalMod K (n - 1) a b) ≃ₗ[UT K n]
      IntervalMod K n ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ :=
  let shift : {i : Fin (n - 1) // a ≤ i ∧ i ≤ b} ≃
      {i : Fin n // (⟨a.val + 1, by omega⟩ : Fin n) ≤ i ∧ i ≤ ⟨b.val + 1, by omega⟩} :=
    { toFun := fun i => ⟨⟨i.1.val + 1, by omega⟩,
        by change a.val + 1 ≤ i.1.val + 1; have : a.val ≤ i.1.val := i.2.1; omega,
        by change i.1.val + 1 ≤ b.val + 1; have : i.1.val ≤ b.val := i.2.2; omega⟩
      invFun := fun i => ⟨⟨i.1.val - 1, by omega⟩,
        by change a.val ≤ i.1.val - 1; have : a.val + 1 ≤ i.1.val := i.2.1; omega,
        by change i.1.val - 1 ≤ b.val; have : i.1.val ≤ b.val + 1 := i.2.2; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_cancel i.1.val 1))
      right_inv := fun i => Subtype.ext (Fin.ext (by
        have : a.val + 1 ≤ i.1.val := i.2.1; dsimp; omega)) }
  { toFun := fun x => ⟨fun i => x.val.val (shift.symm i)⟩
    invFun := fun y => ⟨⟨fun i => y.val (shift i)⟩⟩
    left_inv := fun x => by
      apply RestrictQB.ext; apply IntervalMod.ext; intro i; dsimp; rw [shift.symm_apply_apply]
    right_inv := fun y => by apply IntervalMod.ext; intro i; dsimp; rw [shift.apply_symm_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun M x => by
      apply IntervalMod.ext; intro i
      change (qB n hn M • x.val).val (shift.symm i) =
        ∑ j : {j : Fin n // (⟨a.val + 1, by omega⟩ : Fin n) ≤ j ∧ j ≤ ⟨b.val + 1, by omega⟩},
          M.1 i.1 j.1 * x.val.val (shift.symm j)
      rw [IntervalMod.smul_ut_val]
      refine Fintype.sum_equiv shift _ _ fun j => ?_
      have hi : (⟨(shift.symm i).1.val + 1, by omega⟩ : Fin n) = i.1 :=
        congrArg Subtype.val (shift.apply_symm_apply i)
      change M.1 ⟨(shift.symm i).1.val + 1, by omega⟩ (shift j).1 * x.val.val j =
        M.1 i.1 (shift j).1 * x.val.val (shift.symm (shift j))
      rw [hi, shift.symm_apply_apply] }
lemma ut_indecomp_iso_interval (m : ℕ) (M : FG0 (UT K m))
    (hM : Nontrivial M.obj ∧ ∀ N1 N2 : Submodule (UT K m) M.obj,
      IsCompl N1 N2 → N1 = ⊥ ∨ N2 = ⊥) :
    ∃ (a b : Fin m), a ≤ b ∧ Nonempty (M.obj ≃ₗ[UT K m] IntervalMod K m a b) := by
  induction m with
  | zero =>
    exfalso
    rcases hM.1.exists_pair_ne with ⟨x, y, hxy⟩
    have h10 : (1 : UT K 0) = 0 := Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    have hx : x = 0 := by rw [← one_smul (UT K 0) x, h10, zero_smul]
    have hy : y = 0 := by rw [← one_smul (UT K 0) y, h10, zero_smul]
    exact hxy (hx.trans hy.symm)
  | succ m' ih =>
    have hm_pos : 0 < m' + 1 := Nat.succ_pos m'
    by_cases hne : ∃ x : M.obj,
        utUnit (K := K) (⟨0, hm_pos⟩ : Fin (m' + 1)) ⟨0, hm_pos⟩ le_rfl • x ≠ 0
    · obtain ⟨k, N, ⟨e⟩⟩ := ut_split_proj_of_e0_ne_zero hm_pos M hne
      let U1 : Submodule (UT K (m' + 1)) M.obj :=
        (range (LinearMap.inl (UT K (m' + 1))
          (IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k) N.obj)).map e.symm.toLinearMap
      let U2 : Submodule (UT K (m' + 1)) M.obj :=
        (range (LinearMap.inr (UT K (m' + 1))
          (IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k) N.obj)).map e.symm.toLinearMap
      have hcomp : IsCompl U1 U2 := by
        refine ⟨?_, ?_⟩
        · rw [disjoint_def]
          rintro x ⟨_, ⟨u, rfl⟩, hux⟩ ⟨_, ⟨v, rfl⟩, hvx⟩
          have huv : ((u, (0 : N.obj)) : IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k × N.obj) = (0, v) :=
            e.symm.injective (hux.trans hvx.symm)
          have hu0 : u = 0 := congrArg Prod.fst huv
          rw [← hux, hu0]; exact map_zero e.symm
        · rw [codisjoint_iff, eq_top_iff]; intro x _
          rw [mem_sup]
          refine ⟨e.symm ((e x).1, 0), ⟨_, ⟨(e x).1, rfl⟩, rfl⟩,
                  e.symm (0, (e x).2), ⟨_, ⟨(e x).2, rfl⟩, rfl⟩, ?_⟩
          rw [← map_add]
          have : (((e x).1, (0 : N.obj)) + ((0 : IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k), (e x).2)) =
              e x := Prod.ext (add_zero _) (zero_add _)
          rw [this, e.symm_apply_apply]
      rcases hM.2 U1 U2 hcomp with h1 | h2
      · exfalso
        let v1 : IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k := ⟨fun _ => 1⟩
        have hv1 : e.symm (v1, 0) ∈ U1 := ⟨(v1, 0), ⟨v1, rfl⟩, rfl⟩
        rw [h1] at hv1
        have h0 : (v1, (0 : N.obj)) = 0 :=
          e.symm.injective (((mem_bot _).mp hv1).trans (map_zero e.symm).symm)
        have := congrArg (fun p : IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k × N.obj =>
          p.1.val ⟨k, Nat.zero_le k.val, le_rfl⟩) h0
        exact one_ne_zero this
      · refine ⟨⟨0, hm_pos⟩, k, Nat.zero_le k.val, ⟨?_⟩⟩
        have hN0 : ∀ y : N.obj, y = 0 := by
          intro y
          have hy : e.symm (0, y) ∈ U2 := ⟨(0, y), ⟨y, rfl⟩, rfl⟩
          rw [h2] at hy
          have h0 : ((0 : IntervalMod K (m' + 1) ⟨0, hm_pos⟩ k), y) = 0 :=
            e.symm.injective (((mem_bot _).mp hy).trans (map_zero e.symm).symm)
          exact congrArg Prod.snd h0
        exact { toFun := fun x => (e x).1
                invFun := fun u => e.symm (u, 0)
                left_inv := fun x => by
                  dsimp only
                  have : ((e x).1, (0 : N.obj)) = e x := Prod.ext rfl (hN0 (e x).2).symm
                  rw [this, e.symm_apply_apply]
                right_inv := fun u => by dsimp only; rw [e.apply_symm_apply]
                map_add' := fun x y => by rw [map_add]; rfl
                map_smul' := fun A x => by rw [map_smul]; rfl }
    · by_cases hm' : m' = 0
      · subst hm'
        exfalso
        have h1 : utUnit (K := K)
            (⟨0, Nat.zero_lt_one⟩ : Fin 1) ⟨0, Nat.zero_lt_one⟩ le_rfl = 1 := by
          apply Subtype.ext; ext i j
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [hi, hj]; simp
        rcases hM.1.exists_pair_ne with ⟨x, y, hxy⟩
        have hx : x = 0 := by
          by_contra hx0; apply hne; refine ⟨x, ?_⟩; rw [h1, one_smul]; exact hx0
        have hy : y = 0 := by
          by_contra hy0; apply hne; refine ⟨y, ?_⟩; rw [h1, one_smul]; exact hy0
        exact hxy (hx.trans hy.symm)
      · have hn2 : 2 ≤ m' + 1 := by omega
        have h0 : ∀ x : M.obj,
            utUnit (K := K) (⟨0, by omega⟩ : Fin (m' + 1)) ⟨0, by omega⟩ le_rfl • x = 0 :=
          fun x => by by_contra hx; exact hne ⟨x, hx⟩
        obtain ⟨X, ⟨eX⟩⟩ := exists_restrictQB_iso (m' + 1) hn2 M h0
        let eqX : RestrictQB K (m' + 1) hn2 X.obj ≃ₗ[UT K (m' + 1)] M.obj :=
          { toFun := eX.hom.hom.hom
            invFun := eX.inv.hom.hom
            left_inv := fun x => congrArg (fun φ => φ.hom.hom x) eX.hom_inv_id
            right_inv := fun x => congrArg (fun φ => φ.hom.hom x) eX.inv_hom_id
            map_add' := eX.hom.hom.hom.map_add
            map_smul' := eX.hom.hom.hom.map_smul }
        have hXind : Nontrivial X.obj ∧ ∀ N1 N2 : Submodule (UT K m') X.obj,
            IsCompl N1 N2 → N1 = ⊥ ∨ N2 = ⊥ := by
          refine ⟨?_, ?_⟩
          · rcases hM.1.exists_pair_ne with ⟨x, y, hxy⟩
            exact ⟨⟨(eqX.symm x).val, (eqX.symm y).val, fun h =>
              hxy (eqX.symm.injective (RestrictQB.ext h))⟩⟩
          · intro N1 N2 hcomp
            let liftSub : Submodule (UT K m') X.obj →
                Submodule (UT K (m' + 1)) M.obj := fun U =>
              { carrier := {m : M.obj | (eqX.symm m).val ∈ U}
                zero_mem' := by change (eqX.symm 0).val ∈ U; rw [map_zero]; exact U.zero_mem
                add_mem' := fun {a b} ha hb => by
                  change (eqX.symm (a + b)).val ∈ U; rw [map_add]; exact U.add_mem ha hb
                smul_mem' := fun A {a} ha => by
                  change (eqX.symm (A • a)).val ∈ U
                  rw [map_smul, RestrictQB.smul_val]; exact U.smul_mem (qB (m' + 1) hn2 A) ha }
            have hcompM : IsCompl (liftSub N1) (liftSub N2) := by
              refine ⟨?_, ?_⟩
              · rw [disjoint_def]
                intro x hx1 hx2
                have h0x : (eqX.symm x).val = 0 :=
                  (Submodule.disjoint_def.mp hcomp.disjoint) _ hx1 hx2
                have h0e : eqX.symm x = 0 := RestrictQB.ext h0x
                exact eqX.symm.injective (h0e.trans (map_zero eqX.symm).symm)
              · rw [codisjoint_iff, eq_top_iff]; intro x _
                have hx : (eqX.symm x).val ∈ N1 ⊔ N2 := by
                  rw [hcomp.codisjoint.eq_top]; trivial
                rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
                rw [mem_sup]
                refine ⟨eqX ⟨a⟩, ?_, eqX ⟨b⟩, ?_, ?_⟩
                · change (eqX.symm (eqX ⟨a⟩)).val ∈ N1; rw [eqX.symm_apply_apply]; exact ha
                · change (eqX.symm (eqX ⟨b⟩)).val ∈ N2; rw [eqX.symm_apply_apply]; exact hb
                · rw [← map_add]
                  have hsum : (⟨a⟩ : RestrictQB K (m' + 1) hn2 X.obj) + ⟨b⟩ = eqX.symm x :=
                    RestrictQB.ext hab
                  rw [hsum, eqX.apply_symm_apply]
            rcases hM.2 (liftSub N1) (liftSub N2) hcompM with h1 | h2
            · left; rw [eq_bot_iff]; intro x hx
              have hxU : eqX ⟨x⟩ ∈ liftSub N1 := by
                change (eqX.symm (eqX ⟨x⟩)).val ∈ N1; rw [eqX.symm_apply_apply]; exact hx
              rw [h1] at hxU
              have h0x : (⟨x⟩ : RestrictQB K (m' + 1) hn2 X.obj) = 0 :=
                eqX.injective (((mem_bot _).mp hxU).trans (map_zero eqX).symm)
              exact (mem_bot _).mpr (congrArg RestrictQB.val h0x)
            · right; rw [eq_bot_iff]; intro x hx
              have hxU : eqX ⟨x⟩ ∈ liftSub N2 := by
                change (eqX.symm (eqX ⟨x⟩)).val ∈ N2; rw [eqX.symm_apply_apply]; exact hx
              rw [h2] at hxU
              have h0x : (⟨x⟩ : RestrictQB K (m' + 1) hn2 X.obj) = 0 :=
                eqX.injective (((mem_bot _).mp hxU).trans (map_zero eqX).symm)
              exact (mem_bot _).mpr (congrArg RestrictQB.val h0x)
        obtain ⟨a', b', hab', ⟨eI⟩⟩ := ih X hXind
        let eRestrict : RestrictQB K (m' + 1) hn2 X.obj ≃ₗ[UT K (m' + 1)]
            RestrictQB K (m' + 1) hn2 (IntervalMod K (m' + 1 - 1) a' b') :=
          { toFun := fun x => ⟨eI x.val⟩
            invFun := fun y => ⟨eI.symm y.val⟩
            left_inv := fun x => RestrictQB.ext (eI.symm_apply_apply x.val)
            right_inv := fun y => RestrictQB.ext (eI.apply_symm_apply y.val)
            map_add' := fun x y => RestrictQB.ext (eI.map_add x.val y.val)
            map_smul' := fun A x => RestrictQB.ext (eI.map_smul (qB (m' + 1) hn2 A) x.val) }
        refine ⟨⟨a'.val + 1, by omega⟩, ⟨b'.val + 1, by omega⟩,
          by change a'.val + 1 ≤ b'.val + 1; have : a'.val ≤ b'.val := hab'; omega,
          ⟨(eqX.symm.trans eRestrict).trans (restrictQB_intervalEquiv hn2 a' b')⟩⟩
end GabrielUT
end MO328768Proof
namespace StageB
open CategoryTheory OMA.S_mo_328768
section FiniteDimModules
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A] [MFin K A]
def IsIndecomp (A : Type) [Ring A] (M : Type) [ACG M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N1 N2 : Submodule A M, IsCompl N1 N2 → N1 = ⊥ ∨ N2 = ⊥
noncomputable def kDim (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [ACG M] [Module A M] : ℕ :=
  letI : Module K M := Module.compHom M (algebraMap K A)
  finrank K M
omit [MFin K A] in
lemma kDim_eq_of_equiv {M N : Type} [ACG M] [Module A M] [ACG N] [Module A N]
    (e : M ≃ₗ[A] N) : kDim K A M = kDim K A N := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  let _iN : Module K N := Module.compHom N (algebraMap K A)
  let eK : M ≃ₗ[K] N :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c x => e.map_smul (algebraMap K A c) x }
  exact LinearEquiv.finrank_eq eK
lemma kDim_pos_iff {M : Type} [ACG M] [Module A M] [MFin A M] :
    0 < kDim K A M ↔ Nontrivial M := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iS : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iF : MFin K M := Module.Finite.trans A M
  exact Module.finrank_pos_iff
lemma kDim_add_of_exact {U M V : Type} [ACG U] [Module A U] [MFin A U]
    [ACG M] [Module A M] [MFin A M]
    [ACG V] [Module A V] [MFin A V]
    (f : U →ₗ[A] M) (g : M →ₗ[A] V) (hf : fInj f) (hg : Surjective g)
    (hex : range f = ker g) :
    kDim K A M = kDim K A U + kDim K A V := by
  let _iU : Module K U := Module.compHom U (algebraMap K A)
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  let _iV : Module K V := Module.compHom V (algebraMap K A)
  have _iSU : IST K A U :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iSV : IST K A V :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFU : MFin K U := Module.Finite.trans A U
  have _iFM : MFin K M := Module.Finite.trans A M
  have _iFV : MFin K V := Module.Finite.trans A V
  let fK : U →ₗ[K] M :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
  let gK : M →ₗ[K] V :=
    { toFun := g, map_add' := g.map_add, map_smul' := fun c x => g.map_smul (algebraMap K A c) x }
  have hrk := LinearMap.finrank_range_add_finrank_ker gK
  have hrg : finrank K (range gK) = finrank K V := by
    have : range gK = ⊤ := LinearMap.range_eq_top.mpr hg
    rw [this, finrank_top]
  have hker : finrank K (ker gK) = finrank K U := by
    have hker_eq : ker gK = range fK := by
      ext x
      change g x = 0 ↔ x ∈ Set.range f
      have : x ∈ ker g ↔ x ∈ range f := by rw [hex]
      exact this
    rw [hker_eq]
    exact LinearEquiv.finrank_eq (ofInjective fK hf).symm
  dsimp [kDim]
  omega
lemma isIndecomp_of_equiv {M N : Type} [ACG M] [Module A M]
    [ACG N] [Module A N] (e : M ≃ₗ[A] N) (hM : IsIndecomp A M) : IsIndecomp A N := by
  refine ⟨⟨⟨e hM.1.exists_pair_ne.choose, ⟨e hM.1.exists_pair_ne.choose_spec.choose,
    fun h => hM.1.exists_pair_ne.choose_spec.choose_spec (e.injective h)⟩⟩⟩, ?_⟩
  intro U V hUV
  have hUV' : IsCompl (U.map e.symm.toLinearMap) (V.map e.symm.toLinearMap) :=
    hUV.map (Submodule.orderIsoMapComap e.symm)
  rcases hM.2 _ _ hUV' with h1 | h2
  · left
    rw [eq_bot_iff]; intro x hx
    have : e.symm x ∈ (⊥ : Submodule A M) := h1 ▸ ⟨x, hx, rfl⟩
    rw [mem_bot] at this ⊢
    simpa using congrArg e this
  · right
    rw [eq_bot_iff]; intro x hx
    have : e.symm x ∈ (⊥ : Submodule A M) := h2 ▸ ⟨x, hx, rfl⟩
    rw [mem_bot] at this ⊢
    simpa using congrArg e this
include K in
lemma end_bijective_of_injective {M : Type} [ACG M] [Module A M] [MFin A M]
    (f : Module.End A M) (hf : fInj f) : Bijective f := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFM : MFin K M := Module.Finite.trans A M
  let fK : Module.End K M :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
  exact ⟨hf, (LinearMap.injective_iff_surjective (f := fK)).mp hf⟩
include K in
lemma end_bijective_of_surjective {M : Type} [ACG M] [Module A M] [MFin A M]
    (f : Module.End A M) (hf : Surjective f) : Bijective f := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFM : MFin K M := Module.Finite.trans A M
  let fK : Module.End K M :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
  exact ⟨(LinearMap.injective_iff_surjective (f := fK)).mpr hf, hf⟩
include K in
lemma fitting_lemma {M : Type} [ACG M] [Module A M] [MFin A M]
    (f : Module.End A M) :
    ∃ k : ℕ, 1 ≤ k ∧ IsCompl (ker (f ^ k)) (range (f ^ k)) := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFM : MFin K M := Module.Finite.trans A M
  let fK : Module.End K M :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
  have hpow : ∀ m : ℕ, ∀ x : M, (fK ^ m) x = (f ^ m) x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih x]
      rfl
  have hmono : ∀ m : ℕ, ker (fK ^ m) ≤ ker (fK ^ (m + 1)) := by
    intro m x hx
    rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hex_eq : ∃ k : ℕ, ker (fK ^ k) = ker (fK ^ (k + 1)) := by
    by_contra hall
    have hlt : ∀ m : ℕ, finrank K (ker (fK ^ m)) <
        finrank K (ker (fK ^ (m + 1))) := by
      intro m
      have hne : ker (fK ^ m) ≠ ker (fK ^ (m + 1)) := fun h => hall ⟨m, h⟩
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono m) hne)
    have hge : ∀ m : ℕ, m ≤ finrank K (ker (fK ^ m)) := by
      intro m
      induction m with
      | zero => omega
      | succ m ih => have := hlt m; omega
    have hle : finrank K (ker (fK ^ (finrank K M + 1))) ≤
        finrank K M := Submodule.finrank_le _
    have := hge (finrank K M + 1)
    omega
  rcases hex_eq with ⟨k0, hk0⟩
  have hker_stab : ∀ r : ℕ, ker (fK ^ (k0 + r)) = ker (fK ^ k0) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have h1 : (fK ^ r) x ∈ ker (fK ^ (k0 + 1)) := by
          rw [LinearMap.mem_ker]
          have : (fK ^ (k0 + 1)) ((fK ^ r) x) = (fK ^ (k0 + (r + 1))) x := by
            rw [← Module.End.mul_apply, ← pow_add]; congr 2; omega
          rw [this, hx]
        rw [← hk0, LinearMap.mem_ker] at h1
        have h2 : x ∈ ker (fK ^ (k0 + r)) := by
          rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
          exact h1
        rw [ih] at h2; exact h2
      · rw [← ih]; exact hmono (k0 + r)
  let k := k0 + 1
  have hker_stab_k : ker (fK ^ (k + k)) = ker (fK ^ k) := by
    change ker (fK ^ (k0 + 1 + (k0 + 1))) = ker (fK ^ (k0 + 1))
    rw [show k0 + 1 + (k0 + 1) = k0 + (k0 + 2) by omega, hker_stab (k0 + 2), hker_stab 1]
  refine ⟨k, by omega, ?_⟩
  have hdisj : Disjoint (ker (f ^ k)) (range (f ^ k)) := by
    rw [disjoint_def]
    intro x hxk hxr
    rcases hxr with ⟨y, rfl⟩
    have hy : y ∈ ker (fK ^ (k + k)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply, hpow k y, hpow k ((f ^ k) y)]
      exact LinearMap.mem_ker.mp hxk
    rw [hker_stab_k, LinearMap.mem_ker, hpow k y] at hy
    exact hy
  have hcodisj : Codisjoint (ker (f ^ k)) (range (f ^ k)) := by
    rw [codisjoint_iff]
    let K1 : Submodule K M := (ker (f ^ k)).restrictScalars K
    let R1 : Submodule K M := (range (f ^ k)).restrictScalars K
    have hK1 : K1 = ker (fK ^ k) := by
      ext x; change (f ^ k) x = 0 ↔ (fK ^ k) x = 0; rw [hpow k x]
    have hR1 : R1 = range (fK ^ k) := by
      ext x; change (∃ y, (f ^ k) y = x) ↔ (∃ y, (fK ^ k) y = x); simp_rw [hpow k]
    have hdisjK : Disjoint K1 R1 := by
      rw [disjoint_def]
      intro x hx1 hx2
      exact (Submodule.disjoint_def.mp hdisj) x hx1 hx2
    have hsum : finrank K (K1 ⊔ R1 : Submodule K M) = finrank K M := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq K1 R1
      rw [hdisjK.eq_bot, finrank_bot, add_zero] at h1
      rw [h1, hK1, hR1, add_comm]
      exact LinearMap.finrank_range_add_finrank_ker (fK ^ k)
    have htopK : K1 ⊔ R1 = ⊤ := Submodule.eq_top_of_finrank_eq hsum
    rw [eq_top_iff]; intro x _
    have hx : x ∈ K1 ⊔ R1 := by rw [htopK]; trivial
    rw [mem_sup] at hx ⊢
    exact hx
  exact ⟨hdisj, hcodisj⟩
include K in
lemma isIndecomp_end_bijective_or_nilpotent {M : Type} [ACG M] [Module A M]
    [MFin A M] (hM : IsIndecomp A M) (f : Module.End A M) :
    Bijective f ∨ ∃ k : ℕ, f ^ k = 0 := by
  obtain ⟨k, hk1, hcomp⟩ := fitting_lemma (K := K) f
  rcases hM.2 _ _ hcomp with hker | hrange
  · left
    apply end_bijective_of_injective (K := K) f
    intro x y hxy
    have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hk0 : (f ^ (k' + 1)) (x - y) = 0 := by
      rw [pow_succ, Module.End.mul_apply, hsub, map_zero]
    have : x - y ∈ ker (f ^ (k' + 1)) := hk0
    rw [hker, mem_bot] at this
    exact sub_eq_zero.mp this
  · right
    refine ⟨k, ?_⟩
    ext x
    have : (f ^ k) x ∈ range (f ^ k) := ⟨x, rfl⟩
    rw [hrange, mem_bot] at this
    exact this
include K in
lemma isIndecomp_end_local {M : Type} [ACG M] [Module A M] [MFin A M]
    (hM : IsIndecomp A M) (f g : Module.End A M) (hfg : f + g = 1) :
    Bijective f ∨ Bijective g := by
  rcases isIndecomp_end_bijective_or_nilpotent (K := K) hM f with hf | ⟨k, hfk⟩
  · exact Or.inl hf
  · right
    have hg : g = 1 - f := eq_sub_of_add_eq' hfg
    let inv : Module.End A M := ∑ i ∈ Finset.range k, f ^ i
    have hmul : inv * g = 1 := by
      rw [hg, mul_sub, mul_one]
      have h1 : inv * f = ∑ i ∈ Finset.range k, f ^ (i + 1) := by
        dsimp [inv]; rw [sum_mul]
        refine sum_congr rfl fun i _ => (pow_succ f i).symm
      rw [h1]
      have hteles : (∑ i ∈ Finset.range k, f ^ i) - (∑ i ∈ Finset.range k, f ^ (i + 1)) =
          f ^ 0 - f ^ k := by
        clear hfk hg hfg inv h1
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          calc (∑ i ∈ Finset.range k, f ^ i) + f ^ k -
                ((∑ i ∈ Finset.range k, f ^ (i + 1)) + f ^ (k + 1))
              = ((∑ i ∈ Finset.range k, f ^ i) - (∑ i ∈ Finset.range k, f ^ (i + 1))) +
                f ^ k - f ^ (k + 1) := by abel
            _ = (f ^ 0 - f ^ k) + f ^ k - f ^ (k + 1) := by rw [ih]
            _ = f ^ 0 - f ^ (k + 1) := by abel
      rw [hteles, pow_zero, hfk, sub_zero]
    apply end_bijective_of_injective (K := K) g
    intro x y hxy
    have := congrArg inv hxy
    change (inv * g) x = (inv * g) y at this
    rw [hmul] at this; exact this
omit [MFin K A] in
lemma mem_projSubmodule_iff_local {M N : FG0 A} (f : M ⟶ N) :
    f ∈ projSubmodule K A M N ↔ FactorsThroughProj A f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx; exact hx
    · let P0 : FG0 A := fgOf A PUnit
      have hP0 : MProj A P0.obj :=
        Module.Projective.of_split (M := A) 0 0 (lmExt fun _ => PUnit.ext _ _)
      exact ⟨P0, hP0, 0, 0, by simp⟩
    · rintro x y _ _ ⟨P1, inst1, g1, k1, rfl⟩ ⟨P2, inst2, g2, k2, rfl⟩
      let P : FG0 A := fgOf A (P1.obj × P2.obj)
      have _i1 := inst1; have _i2 := inst2
      have instP : MProj A P.obj := by dsimp [P]; infer_instance
      exact ⟨P, instP, ofHom (g1.hom.hom.prod g2.hom.hom),
        ofHom (k1.hom.hom.coprod k2.hom.hom), by ext x; rfl⟩
    · rintro c x _ ⟨P, instP, g, k, rfl⟩
      exact ⟨P, instP, c • g, k, by simp [smul_comp]⟩
  · exact fun hf => Submodule.subset_span hf
lemma iso_of_stableIso_indecomp {M N : FG0 A}
    (hM : IsIndecomp A M.obj) (hN : IsIndecomp A N.obj)
    (hMp : ¬ MProj A M.obj) (hNp : ¬ MProj A N.obj)
    (e : (⟨M⟩ : SM K A) ≅ ⟨N⟩) : Nonempty (M.obj ≃ₗ[A] N.obj) := by
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ e.hom
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ e.inv
  have h1 : 𝟙 M - f ≫ g ∈ projSubmodule K A M M := by
    have hhom := e.hom_inv_id
    rw [← hf, ← hg] at hhom
    change Qmk (f ≫ g) = Qmk (𝟙 M) at hhom
    rw [Submodule.Quotient.eq] at hhom
    have : 𝟙 M - f ≫ g = -(f ≫ g - 𝟙 M) := by abel
    rw [this]; exact Submodule.neg_mem _ hhom
  have h2 : 𝟙 N - g ≫ f ∈ projSubmodule K A N N := by
    have hinv := e.inv_hom_id
    rw [← hf, ← hg] at hinv
    change Qmk (g ≫ f) = Qmk (𝟙 N) at hinv
    rw [Submodule.Quotient.eq] at hinv
    have : 𝟙 N - g ≫ f = -(g ≫ f - 𝟙 N) := by abel
    rw [this]; exact Submodule.neg_mem _ hinv
  have hgf_bij : Bijective (g.hom.hom.comp f.hom.hom) := by
    have hsum : (LinearMap.id - g.hom.hom.comp f.hom.hom) + g.hom.hom.comp f.hom.hom = 1 := by
      ext x; simp
    rcases isIndecomp_end_local (K := K) hM _ _ hsum with hbad | hgood
    · exfalso
      let u : M.obj ≃ₗ[A] M.obj := ofBijective _ hbad
      have hmem : 𝟙 M ∈ projSubmodule K A M M := by
        have hcomp : (𝟙 M - f ≫ g) ≫ ofHom u.symm.toLinearMap = 𝟙 M := by
          ext x
          change u.symm (u x) = x
          exact u.symm_apply_apply x
        have hproj : ∀ (φ : M ⟶ M), φ ∈ projSubmodule K A M M →
            ∀ (ψ : M ⟶ M), φ ≫ ψ ∈ projSubmodule K A M M := by
          intro φ hφ ψ
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
          · rintro _ ⟨P, hP, a, b, rfl⟩
            exact Submodule.subset_span ⟨P, hP, a, b ≫ ψ, by rw [assoc]⟩
          · rw [zero_comp]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [smul_comp]; exact Submodule.smul_mem _ c hx
        rw [← hcomp]
        exact hproj _ h1 _
      rcases (mem_projSubmodule_iff_local (K := K) (𝟙 M)).mp hmem with ⟨P, hP, a, b, hab⟩
      have : b.hom.hom.comp a.hom.hom = LinearMap.id := by
        ext x; exact congrArg (fun φ : M ⟶ M => φ.hom.hom x) hab
      exact hMp (Module.Projective.of_split a.hom.hom b.hom.hom this)
    · exact hgood
  have hfg_bij : Bijective (f.hom.hom.comp g.hom.hom) := by
    have hsum : (LinearMap.id - f.hom.hom.comp g.hom.hom) + f.hom.hom.comp g.hom.hom = 1 := by
      ext x; simp
    rcases isIndecomp_end_local (K := K) hN _ _ hsum with hbad | hgood
    · exfalso
      let u : N.obj ≃ₗ[A] N.obj := ofBijective _ hbad
      have hmem : 𝟙 N ∈ projSubmodule K A N N := by
        have hcomp : (𝟙 N - g ≫ f) ≫ ofHom u.symm.toLinearMap = 𝟙 N := by
          ext x; change u.symm (u x) = x; exact u.symm_apply_apply x
        have hproj : ∀ (φ : N ⟶ N), φ ∈ projSubmodule K A N N →
            ∀ (ψ : N ⟶ N), φ ≫ ψ ∈ projSubmodule K A N N := by
          intro φ hφ ψ
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
          · rintro _ ⟨P, hP, a, b, rfl⟩
            exact Submodule.subset_span ⟨P, hP, a, b ≫ ψ, by rw [assoc]⟩
          · rw [zero_comp]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [smul_comp]; exact Submodule.smul_mem _ c hx
        rw [← hcomp]; exact hproj _ h2 _
      rcases (mem_projSubmodule_iff_local (K := K) (𝟙 N)).mp hmem with ⟨P, hP, a, b, hab⟩
      have : b.hom.hom.comp a.hom.hom = LinearMap.id := by
        ext x; exact congrArg (fun φ : N ⟶ N => φ.hom.hom x) hab
      exact hNp (Module.Projective.of_split a.hom.hom b.hom.hom this)
    · exact hgood
  have hfinj : fInj f.hom.hom :=
    Function.Injective.of_comp (f := g.hom.hom) hgf_bij.1
  have hfsurj : Surjective f.hom.hom :=
    Function.Surjective.of_comp (g := g.hom.hom) hfg_bij.2
  exact ⟨ofBijective f.hom.hom ⟨hfinj, hfsurj⟩⟩
include K in
lemma exists_indecomp_decomp (M : Type) [ACG M] [Module A M] [MFin A M] :
    ∃ (r : ℕ) (S : Fin r → Submodule A M),
      (∀ i, IsIndecomp A (S i)) ∧
      Nonempty (M ≃ₗ[A] (i : Fin r) → S i) := by
  suffices ∀ d : ℕ, ∀ (M : Type) [ACG M] [Module A M] [MFin A M],
      kDim K A M ≤ d →
      ∃ (r : ℕ) (S : Fin r → Submodule A M),
        (∀ i, IsIndecomp A (S i)) ∧
        Nonempty (M ≃ₗ[A] (i : Fin r) → S i) by
    exact this (kDim K A M) M le_rfl
  intro d
  induction d with
  | zero =>
    intro M _ _ _ hd
    have hsub : Subsingleton M := by
      by_contra h
      have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp h
      have := (kDim_pos_iff (K := K) (A := A) (M := M)).mpr hnt
      omega
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ⟨?_⟩⟩
    exact { toFun := fun _ i => Fin.elim0 i
            invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun f => funext fun i => Fin.elim0 i
            map_add' := fun _ _ => funext fun i => Fin.elim0 i
            map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
  | succ d ih =>
    intro M _ _ _ hd
    by_cases hnt : Nontrivial M
    · by_cases hind : IsIndecomp A M
      · refine ⟨1, fun _ => ⊤, fun _ => isIndecomp_of_equiv Submodule.topEquiv.symm hind, ⟨?_⟩⟩
        exact { toFun := fun x _ => ⟨x, trivial⟩
                invFun := fun f => (f 0).1
                left_inv := fun _ => rfl
                right_inv := fun f => funext fun i => by
                  have : i = 0 := Fin.ext (by omega)
                  rw [this]
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
      · have hsplit : ∃ N1 N2 : Submodule A M, IsCompl N1 N2 ∧ N1 ≠ ⊥ ∧ N2 ≠ ⊥ := by
          by_contra hall
          apply hind
          refine ⟨hnt, fun N1 N2 hcomp => ?_⟩
          by_contra hboth
          rw [not_or] at hboth
          exact hall ⟨N1, N2, hcomp, hboth.1, hboth.2⟩
        rcases hsplit with ⟨N1, N2, hcomp, hN1, hN2⟩
        let e12 : M ≃ₗ[A] N1 × N2 :=
          (Submodule.prodEquivOfIsCompl N1 N2 hcomp).symm
        have _iF1 : MFin A N1 :=
          of_surjective ((fst A N1 N2).comp e12.toLinearMap)
            (fun x => ⟨e12.symm (x, 0), by simp⟩)
        have _iF2 : MFin A N2 :=
          of_surjective ((snd A N1 N2).comp e12.toLinearMap)
            (fun x => ⟨e12.symm (0, x), by simp⟩)
        have hdim : kDim K A M = kDim K A N1 + kDim K A N2 := by
          have hex := kDim_add_of_exact (K := K) (A := A) N1.subtype
            ((snd A N1 N2).comp e12.toLinearMap) val_injective
            (fun y => ⟨e12.symm (0, y), by simp⟩) (by
              ext x
              change (∃ a : N1, a.1 = x) ↔ (e12 x).2 = 0
              constructor
              · rintro ⟨a, rfl⟩
                have : e12 a.1 = (a, 0) := by
                  apply e12.symm.injective
                  rw [e12.symm_apply_apply]
                  change a.1 = a.1 + 0; simp
                rw [this]
              · intro h
                have hsum : (e12 x).1.1 + (e12 x).2.1 = x := e12.symm_apply_apply x
                rw [h] at hsum
                exact ⟨(e12 x).1, by simpa using hsum⟩)
          exact hex
        have hnt1 : Nontrivial N1 := by
          rw [Submodule.nontrivial_iff_ne_bot]; exact hN1
        have hnt2 : Nontrivial N2 := by
          rw [Submodule.nontrivial_iff_ne_bot]; exact hN2
        have hp1 : 0 < kDim K A N1 := (kDim_pos_iff (K := K) (A := A)).mpr hnt1
        have hp2 : 0 < kDim K A N2 := (kDim_pos_iff (K := K) (A := A)).mpr hnt2
        obtain ⟨r1, S1, hS1, ⟨eq1⟩⟩ := ih N1 (by omega)
        obtain ⟨r2, S2, hS2, ⟨eq2⟩⟩ := ih N2 (by omega)
        let S : Fin (r1 + r2) → Submodule A M := fun i =>
          if h : i.val < r1 then (S1 ⟨i.val, h⟩).map N1.subtype
          else (S2 ⟨i.val - r1, by omega⟩).map N2.subtype
        have hSind : ∀ i, IsIndecomp A (S i) := by
          intro i
          by_cases h : i.val < r1
          · have hSi : S i = (S1 ⟨i.val, h⟩).map N1.subtype := dif_pos h
            let e' : S1 ⟨i.val, h⟩ ≃ₗ[A] S i :=
              (Submodule.equivMapOfInjective N1.subtype val_injective (S1 ⟨i.val, h⟩)).trans
                (LinearEquiv.ofEq _ _ hSi.symm)
            exact isIndecomp_of_equiv e' (hS1 ⟨i.val, h⟩)
          · have hSi : S i = (S2 ⟨i.val - r1, by omega⟩).map N2.subtype := dif_neg h
            let e' : S2 ⟨i.val - r1, by omega⟩ ≃ₗ[A] S i :=
              (Submodule.equivMapOfInjective N2.subtype val_injective _).trans
                (LinearEquiv.ofEq _ _ hSi.symm)
            exact isIndecomp_of_equiv e' (hS2 ⟨i.val - r1, by omega⟩)
        refine ⟨r1 + r2, S, hSind, ⟨?_⟩⟩
        let eProd : (N1 × N2) ≃ₗ[A] ((i : Fin r1) → S1 i) × ((j : Fin r2) → S2 j) :=
          eq1.prodCongr eq2
        let eJoin : (((i : Fin r1) → S1 i) × ((j : Fin r2) → S2 j)) ≃ₗ[A]
            ((i : Fin (r1 + r2)) → S i) :=
          { toFun := fun p i =>
              if h : i.val < r1 then
                ⟨(p.1 ⟨i.val, h⟩).1.1, by
                  dsimp [S]; rw [dif_pos h]; exact ⟨_, (p.1 ⟨i.val, h⟩).2, rfl⟩⟩
              else
                ⟨(p.2 ⟨i.val - r1, by omega⟩).1.1, by
                  dsimp [S]; rw [dif_neg h]; exact ⟨_, (p.2 ⟨i.val - r1, by omega⟩).2, rfl⟩⟩
            invFun := fun f =>
              (fun i =>
                let hi : i.val < r1 := i.isLt
                let v := f ⟨i.val, by omega⟩
                have hv : v.1 ∈ (S1 i).map N1.subtype := by
                  have h := v.2; dsimp [S] at h; simpa [hi] using h
                have hvN1 : v.1 ∈ N1 := by rcases hv with ⟨y, _, hy⟩; rw [← hy]; exact y.2
                ⟨⟨v.1, hvN1⟩, by
                  rcases hv with ⟨y, hy, heq⟩
                  have hyeq : (⟨v.1, hvN1⟩ : N1) = y := Subtype.ext heq.symm
                  cases hyeq; exact hy⟩,
               fun j =>
                let hj : ¬(r1 + j.val < r1) := by omega
                let v := f ⟨r1 + j.val, by omega⟩
                have hv : v.1 ∈ (S2 j).map N2.subtype := by
                  have h := v.2; dsimp [S] at h
                  have hjj : (⟨r1 + j.val - r1, by omega⟩ : Fin r2) = j :=
                    Fin.ext (by dsimp; omega)
                  simpa [hj, hjj] using h
                have hvN2 : v.1 ∈ N2 := by rcases hv with ⟨y, _, hy⟩; rw [← hy]; exact y.2
                ⟨⟨v.1, hvN2⟩, by
                  rcases hv with ⟨y, hy, heq⟩
                  have hyeq : (⟨v.1, hvN2⟩ : N2) = y := Subtype.ext heq.symm
                  cases hyeq; exact hy⟩)
            left_inv := fun ⟨f1, f2⟩ => by
              refine Prod.ext (funext fun i => Subtype.ext (Subtype.ext ?_))
                (funext fun j => Subtype.ext (Subtype.ext ?_))
              · dsimp; rw [dif_pos i.isLt]
              · dsimp; rw [dif_neg (by omega)]
                have hjj : (⟨r1 + j.val - r1, by omega⟩ : Fin r2) = j := Fin.ext (by dsimp; omega)
                exact congrArg (fun idx => (f2 idx).1.1) hjj
            right_inv := fun f => by
              funext i
              apply Subtype.ext
              by_cases h : i.val < r1
              · dsimp; rw [dif_pos h]
              · dsimp; rw [dif_neg h]
                have heq : (⟨r1 + (i.val - r1), by omega⟩ : Fin (r1 + r2)) = i :=
                  Fin.ext (by dsimp; omega)
                exact congrArg (fun idx => (f idx).1) heq
            map_add' := fun p q => by
              funext i; apply Subtype.ext
              by_cases h : i.val < r1 <;> simp [h]
            map_smul' := fun a p => by
              funext i; apply Subtype.ext
              by_cases h : i.val < r1 <;> simp [h] }
        exact (e12.trans eProd).trans eJoin
    · have hsub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ⟨?_⟩⟩
      exact { toFun := fun _ i => Fin.elim0 i
              invFun := fun _ => 0
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun f => funext fun i => Fin.elim0 i
              map_add' := fun _ _ => funext fun i => Fin.elim0 i
              map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
include K in
lemma exists_maximal_submodule {M : Type} [ACG M] [Module A M] [MFin A M]
    (hM : Nontrivial M) : ∃ N : Submodule A M, IsCoatom N := by
  classical
  have hne : ({d : ℕ | ∃ N : Submodule A M, N ≠ ⊤ ∧ kDim K A N = d} : Set ℕ).Nonempty :=
    ⟨0, ⊥, bot_ne_top, by
      let _i : Module K (⊥ : Submodule A M) := Module.compHom _ (algebraMap K A)
      exact Module.finrank_zero_of_subsingleton⟩
  have hbdd : ∀ d ∈ {d : ℕ | ∃ N : Submodule A M, N ≠ ⊤ ∧ kDim K A N = d}, d ≤ kDim K A M := by
    rintro d ⟨N, _, rfl⟩
    let _iM : Module K M := Module.compHom M (algebraMap K A)
    have _iSM : IST K A M :=
      ⟨fun c a x => by
        change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
    have _iFM : MFin K M := Module.Finite.trans A M
    exact Submodule.finrank_le (N.restrictScalars K)
  let S : Finset ℕ := (Finset.range (kDim K A M + 1)).filter
    fun d => ∃ N : Submodule A M, N ≠ ⊤ ∧ kDim K A N = d
  have hS : S.Nonempty := by
    rcases hne with ⟨d, hd⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd d hd)), hd⟩⟩
  let dmax := S.max' hS
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with ⟨N, hNtop, hNdim⟩
  refine ⟨N, hNtop, fun L hNL => ?_⟩
  by_contra hLtop
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFM : MFin K M := Module.Finite.trans A M
  have hlt : kDim K A N < kDim K A L :=
    Submodule.finrank_lt_finrank_of_lt (show N.restrictScalars K < L.restrictScalars K from hNL)
  have hLmem : kDim K A L ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd _ ⟨L, hLtop, rfl⟩)),
      ⟨L, hLtop, rfl⟩⟩
  have hle : kDim K A L ≤ dmax := Finset.le_max' S _ hLmem
  omega
include K in
lemma proj_indecomp_unique_maximal {Q : Type} [ACG Q] [Module A Q] [MFin A Q]
    (hQp : MProj A Q) (hQi : IsIndecomp A Q) :
    ∃! N : Submodule A Q, IsCoatom N := by
  obtain ⟨N, hN⟩ := exists_maximal_submodule (K := K) (A := A) hQi.1
  refine ⟨N, hN, fun L hL => ?_⟩
  by_contra hne
  have hsup : N ⊔ L = ⊤ := by
    have hlt : N < N ⊔ L := lt_of_le_of_ne le_sup_left fun h => by
      have hLN : L ≤ N := h ▸ le_sup_right
      exact hN.1 (hL.2 N (lt_of_le_of_ne hLN hne))
    exact hN.2 (N ⊔ L) hlt
  let addMap : (N × L) →ₗ[A] Q := N.subtype.coprod L.subtype
  have hsurj : Surjective addMap := by
    intro q
    have hq : q ∈ N ⊔ L := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hq with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have _ip := hQp
  obtain ⟨s, hs⟩ := projective_lifting_property addMap LinearMap.id hsurj
  let f1 : Module.End A Q := N.subtype.comp ((fst A N L).comp s)
  let f2 : Module.End A Q := L.subtype.comp ((snd A N L).comp s)
  have hsum : f1 + f2 = 1 := by
    ext q
    exact lmCF hs q
  rcases isIndecomp_end_local (K := K) hQi f1 f2 hsum with h1 | h2
  · apply hN.1
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := h1.2 q
    exact ((fst A N L) (s x)).2
  · apply hL.1
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := h2.2 q
    exact ((snd A N L) (s x)).2
include K in
lemma no_proj_factor_to_simple {M S : FG0 A}
    (hMi : IsIndecomp A M.obj) (hMp : ¬ MProj A M.obj)
    (hS : ISim A S.obj) {f : M ⟶ S} (hf : FactorsThroughProj A f) : f = 0 := by
  rcases hf with ⟨P, hP, g, h, rfl⟩
  obtain ⟨r, Q, hQind, ⟨eP⟩⟩ := exists_indecomp_decomp (K := K) (A := A) P.obj
  have hcomp_zero : ∀ i : Fin r,
      let gi : M.obj →ₗ[A] Q i := (proj i).comp (eP.toLinearMap.comp g.hom.hom)
      let hi : Q i →ₗ[A] S.obj :=
        h.hom.hom.comp (eP.symm.toLinearMap.comp (single A (fun j => Q j) i))
      hi.comp gi = 0 := by
    intro i gi hi
    by_contra hne
    have hQi_proj : MProj A (Q i) := by
      have _ip := hP
      refine Module.Projective.of_split (M := P.obj)
        (eP.symm.toLinearMap.comp (single A (fun j => Q j) i))
        ((proj i).comp eP.toLinearMap) ?_
      apply lmExt; intro x
      change (eP (eP.symm (single A (fun j => Q j) i x))) i = x
      rw [eP.apply_symm_apply]
      exact Pi.single_eq_same (M := fun j => Q j) i x
    have _iFQ : MFin A (Q i) :=
      of_surjective ((proj i).comp eP.toLinearMap)
        (fun x => ⟨eP.symm (Pi.single i x), by
          change (eP (eP.symm (Pi.single i x))) i = x
          rw [eP.apply_symm_apply, Pi.single_eq_same]⟩)
    obtain ⟨radQ, hradQ, hradQ_uniq⟩ := proj_indecomp_unique_maximal (K := K) hQi_proj (hQind i)
    have hgi_surj : Surjective gi := by
      by_contra hnsurj
      have hrg_ne_top : range gi ≠ ⊤ := fun h => hnsurj (LinearMap.range_eq_top.mp h)
      have hrg_le : range gi ≤ radQ := by
        let W := Q i ⧸ range gi
        have hWnt : Nontrivial W := Submodule.Quotient.nontrivial_iff.mpr hrg_ne_top
        obtain ⟨U, hU⟩ := exists_maximal_submodule (K := K) (A := A) (M := W) hWnt
        let L := U.comap (range gi).mkQ
        have hLcoat : IsCoatom L := by
          refine ⟨fun htop => hU.1 (by
            rw [eq_top_iff]; intro w _
            obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ w
            have : q ∈ L := by rw [htop]; trivial
            exact this), fun L' hLL' => ?_⟩
          have hU' : U < L'.map (range gi).mkQ := by
            refine lt_of_le_of_ne ?_ ?_
            · intro w hw
              obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ w
              exact ⟨q, hLL'.le hw, rfl⟩
            · intro heq
              apply hLL'.ne
              apply le_antisymm hLL'.le
              intro q hq
              have : (range gi).mkQ q ∈ U := by rw [heq]; exact ⟨q, hq, rfl⟩
              exact this
          have htop' := hU.2 _ hU'
          rw [eq_top_iff]; intro q _
          have : (range gi).mkQ q ∈ L'.map (range gi).mkQ := by
            rw [htop']; trivial
          rcases this with ⟨q', hq', hqq'⟩
          have hdiff : q - q' ∈ range gi :=
            (Submodule.Quotient.eq _).mp hqq'.symm
          have hrg_le_L' : range gi ≤ L' :=
            le_trans (fun x hx => by
              change (range gi).mkQ x ∈ U
              rw [mkQ_apply, (mk_eq_zero _).mpr hx]; exact U.zero_mem) hLL'.le
          have : q = (q - q') + q' := by abel
          rw [this]; exact L'.add_mem (hrg_le_L' hdiff) hq'
        have hL_eq : L = radQ := hradQ_uniq L hLcoat
        rw [← hL_eq]
        intro x hx
        change (range gi).mkQ x ∈ U
        rw [mkQ_apply, (mk_eq_zero _).mpr hx]; exact U.zero_mem
      have hker_hi : ker hi = radQ := by
        have hhi_ne : hi ≠ 0 := fun h0 => hne (by rw [h0, LinearMap.zero_comp])
        have hker_ne_top : ker hi ≠ ⊤ := fun h => hhi_ne (LinearMap.ker_eq_top.mp h)
        have hcoat : IsCoatom (ker hi) := by
          refine ⟨hker_ne_top, fun L hL => ?_⟩
          have hmap_ne_bot : L.map hi ≠ ⊥ := by
            intro hbot
            apply hL.ne
            apply le_antisymm hL.le
            intro q hq
            have : hi q ∈ (⊥ : Submodule A S.obj) := hbot ▸ ⟨q, hq, rfl⟩
            exact (mem_bot A).mp this
          have hmap_top : L.map hi = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hmap_ne_bot
          rw [eq_top_iff]; intro q _
          have : hi q ∈ L.map hi := by rw [hmap_top]; trivial
          rcases this with ⟨q', hq', hqq'⟩
          have hdiff : q - q' ∈ ker hi := by rw [LinearMap.mem_ker, map_sub, hqq', sub_self]
          have : q = (q - q') + q' := by abel
          rw [this]; exact L.add_mem (hL.le hdiff) hq'
        exact hradQ_uniq _ hcoat
      apply hne
      ext x
      have hx : gi x ∈ ker hi := by rw [hker_hi]; exact hrg_le ⟨x, rfl⟩
      exact LinearMap.mem_ker.mp hx
    have _ipQ := hQi_proj
    obtain ⟨s, hs⟩ := projective_lifting_property gi LinearMap.id hgi_surj
    have hcomp_M : IsCompl (ker gi) (range s) := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_def]
        intro x hxk hxr
        rcases hxr with ⟨y, rfl⟩
        have hy : y = 0 := by
          have := lmCF hs y
          change gi (s y) = y at this
          rw [LinearMap.mem_ker.mp hxk] at this
          exact this.symm
        rw [hy, map_zero]
      · rw [codisjoint_iff, eq_top_iff]; intro x _
        rw [mem_sup]
        refine ⟨x - s (gi x), ?_, s (gi x), ⟨gi x, rfl⟩, by abel⟩
        have hgs : gi (s (gi x)) = gi x := lmCF hs (gi x)
        rw [LinearMap.mem_ker, map_sub, hgs, sub_self]
    rcases hMi.2 _ _ hcomp_M with hker0 | hrng0
    · have hgi_bij : Bijective gi := ⟨LinearMap.ker_eq_bot.mp hker0, hgi_surj⟩
      let eM : M.obj ≃ₗ[A] Q i := ofBijective gi hgi_bij
      exact hMp (Module.Projective.of_split eM.toLinearMap eM.symm.toLinearMap
        (by ext x; exact eM.symm_apply_apply x))
    · exfalso
      have hs0 : s = 0 := LinearMap.range_eq_bot.mp hrng0
      have hid0 : (LinearMap.id : Module.End A (Q i)) = 0 := by rw [← hs, hs0, LinearMap.comp_zero]
      rcases (hQind i).1.exists_pair_ne with ⟨x, y, hxy⟩
      have hx : x = 0 := lmCF hid0 x
      have hy : y = 0 := lmCF hid0 y
      exact hxy (hx.trans hy.symm)
  ext x
  change h.hom.hom (g.hom.hom x) = 0
  have hsum : eP (g.hom.hom x) = ∑ i : Fin r, Pi.single i (eP (g.hom.hom x) i) := by
    ext j
    simp [Finset.sum_apply]
  have hgx : g.hom.hom x = ∑ i : Fin r, eP.symm (Pi.single i (eP (g.hom.hom x) i)) := by
    rw [← map_sum, ← hsum, eP.symm_apply_apply]
  rw [hgx, map_sum, Finset.sum_eq_zero]
  intro i _
  exact lmCF (hcomp_zero i) x
include K in
lemma le_unique_max_of_ne_top {M : Type} [ACG M] [Module A M] [MFin A M]
    {N : Submodule A M} (huniq : ∀ L : Submodule A M, IsCoatom L → L = N)
    {U : Submodule A M} (hU : U ≠ ⊤) : U ≤ N := by
  let W := M ⧸ U
  have hWnt : Nontrivial W := Submodule.Quotient.nontrivial_iff.mpr hU
  obtain ⟨V, hV⟩ := exists_maximal_submodule (K := K) (A := A) (M := W) hWnt
  let L := V.comap U.mkQ
  have hLcoat : IsCoatom L := by
    refine ⟨fun htop => hV.1 (by
      rw [eq_top_iff]; intro w _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have : m ∈ L := by rw [htop]; trivial
      exact this), fun L' hLL' => ?_⟩
    have hV' : V < L'.map U.mkQ := by
      refine lt_of_le_of_ne ?_ ?_
      · intro w hw
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        exact ⟨m, hLL'.le hw, rfl⟩
      · intro heq
        apply hLL'.ne
        apply le_antisymm hLL'.le
        intro m hm
        have : U.mkQ m ∈ V := by rw [heq]; exact ⟨m, hm, rfl⟩
        exact this
    have htop' := hV.2 _ hV'
    rw [eq_top_iff]; intro m _
    have : U.mkQ m ∈ L'.map U.mkQ := by rw [htop']; trivial
    rcases this with ⟨m', hm', hmm'⟩
    have hdiff : m - m' ∈ U := (Submodule.Quotient.eq U).mp hmm'.symm
    have hU_le_L' : U ≤ L' := le_trans (fun x hx => by
      change U.mkQ x ∈ V
      rw [mkQ_apply, (mk_eq_zero U).mpr hx]; exact V.zero_mem) hLL'.le
    have : m = (m - m') + m' := by abel
    rw [this]; exact L'.add_mem (hU_le_L' hdiff) hm'
  rw [← huniq L hLcoat]
  intro x hx
  change U.mkQ x ∈ V
  rw [mkQ_apply, (mk_eq_zero U).mpr hx]; exact V.zero_mem
include K in
lemma local_isIndecomp {M : Type} [ACG M] [Module A M] [MFin A M]
    (hloc : ∃! N : Submodule A M, IsCoatom N) : IsIndecomp A M := by
  rcases hloc with ⟨N, hN, hNuniq⟩
  have hnt : Nontrivial M := by
    by_contra h
    have hsub := not_nontrivial_iff_subsingleton.mp h
    exact hN.1 (eq_top_iff.mpr fun x _ => Subsingleton.elim x 0 ▸ N.zero_mem)
  refine ⟨hnt, fun N1 N2 hcomp => ?_⟩
  by_contra hboth
  rw [not_or] at hboth
  let e12 : M ≃ₗ[A] N1 × N2 := (Submodule.prodEquivOfIsCompl N1 N2 hcomp).symm
  have _iF1 : MFin A N1 :=
    of_surjective ((fst A N1 N2).comp e12.toLinearMap)
      (fun x => ⟨e12.symm (x, 0), by simp⟩)
  have _iF2 : MFin A N2 :=
    of_surjective ((snd A N1 N2).comp e12.toLinearMap)
      (fun x => ⟨e12.symm (0, x), by simp⟩)
  have hnt1 : Nontrivial N1 := Submodule.nontrivial_iff_ne_bot.mpr hboth.1
  have hnt2 : Nontrivial N2 := Submodule.nontrivial_iff_ne_bot.mpr hboth.2
  obtain ⟨U1, hU1⟩ := exists_maximal_submodule (K := K) (A := A) hnt1
  obtain ⟨U2, hU2⟩ := exists_maximal_submodule (K := K) (A := A) hnt2
  let M1 : Submodule A M := U1.map N1.subtype ⊔ N2
  let M2 : Submodule A M := N1 ⊔ U2.map N2.subtype
  have hM1_ne : M1 ≠ ⊤ := by
    intro htop
    apply hU1.1
    rw [eq_top_iff]; intro x _
    have hx : x.1 ∈ M1 := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ⟨u, hu, rfl⟩, b, hb, hab⟩
    have hb0 : b = 0 := by
      change u.1 + b = x.1 at hab
      have : x.1 - u.1 = b := by rw [← hab]; abel
      have hmem1 : b ∈ N1 := this ▸ N1.sub_mem x.2 u.2
      exact (Submodule.disjoint_def.mp hcomp.disjoint) b hmem1 hb
    rw [hb0, add_zero] at hab
    have : u = x := Subtype.ext hab
    exact this ▸ hu
  have hM2_ne : M2 ≠ ⊤ := by
    intro htop
    apply hU2.1
    rw [eq_top_iff]; intro y _
    have hy : y.1 ∈ M2 := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, ⟨u, hu, rfl⟩, hab⟩
    have ha0 : a = 0 := by
      change a + u.1 = y.1 at hab
      have : y.1 - u.1 = a := by rw [← hab]; abel
      have hmem2 : a ∈ N2 := this ▸ N2.sub_mem y.2 u.2
      exact (Submodule.disjoint_def.mp hcomp.disjoint) a ha hmem2
    rw [ha0, zero_add] at hab
    have : u = y := Subtype.ext hab
    exact this ▸ hu
  have hle1 : M1 ≤ N := le_unique_max_of_ne_top (K := K) hNuniq hM1_ne
  have hle2 : M2 ≤ N := le_unique_max_of_ne_top (K := K) hNuniq hM2_ne
  apply hN.1
  have htop : N1 ⊔ N2 = ⊤ := hcomp.codisjoint.eq_top
  rw [eq_top_iff, ← htop]
  exact sup_le (le_trans le_sup_left hle2) (le_trans le_sup_right hle1)
omit [MFin K A] in
lemma unique_max_quot {M : Type} [ACG M] [Module A M]
    {N L : Submodule A M} (hN : IsCoatom N) (hNuniq : ∀ U : Submodule A M, IsCoatom U → U = N)
    (hLN : L ≤ N) :
    (IsCoatom (N.map L.mkQ) ∧ ∀ U : Submodule A (M ⧸ L), IsCoatom U → U = N.map L.mkQ) ∧
    Nonempty (((M ⧸ L) ⧸ (N.map L.mkQ)) ≃ₗ[A] (M ⧸ N)) := by
  have hcoat : IsCoatom (N.map L.mkQ) := by
    refine ⟨?_, ?_⟩
    · intro htop
      apply hN.1
      rw [eq_top_iff]; intro m _
      have : L.mkQ m ∈ N.map L.mkQ := by rw [htop]; trivial
      rcases this with ⟨n, hn, hnm⟩
      have hdiff : m - n ∈ L := (Submodule.Quotient.eq L).mp hnm.symm
      have : m = (m - n) + n := by abel
      rw [this]; exact N.add_mem (hLN hdiff) hn
    · intro U hU
      let V := U.comap L.mkQ
      have hNV : N < V := by
        refine lt_of_le_of_ne (fun n hn => hU.le ⟨n, hn, rfl⟩) fun heq => hU.ne ?_
        apply le_antisymm hU.le
        intro w hw
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L w
        have : m ∈ V := hw
        rw [← heq] at this
        exact ⟨m, this, rfl⟩
      have hVtop := hN.2 V hNV
      rw [eq_top_iff]; intro w _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L w
      have : m ∈ V := by rw [hVtop]; trivial
      exact this
  have huniq : ∀ U : Submodule A (M ⧸ L), IsCoatom U → U = N.map L.mkQ := by
    intro U hU
    let V := U.comap L.mkQ
    have hVcoat : IsCoatom V := by
      refine ⟨fun htop => hU.1 (by
        rw [eq_top_iff]; intro w _
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L w
        have : m ∈ V := by rw [htop]; trivial
        exact this), fun V' hVV' => ?_⟩
      have hU' : U < V'.map L.mkQ := by
        refine lt_of_le_of_ne ?_ ?_
        · intro w hw
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L w
          exact ⟨m, hVV'.le hw, rfl⟩
        · intro heq
          apply hVV'.ne
          apply le_antisymm hVV'.le
          intro m hm
          have : L.mkQ m ∈ U := by rw [heq]; exact ⟨m, hm, rfl⟩
          exact this
      have htop' := hU.2 _ hU'
      rw [eq_top_iff]; intro m _
      have : L.mkQ m ∈ V'.map L.mkQ := by rw [htop']; trivial
      rcases this with ⟨m', hm', hmm'⟩
      have hdiff : m - m' ∈ L := (Submodule.Quotient.eq L).mp hmm'.symm
      have hLV' : L ≤ V' := le_trans (fun x hx => by
        change L.mkQ x ∈ U
        rw [mkQ_apply, (mk_eq_zero L).mpr hx]; exact U.zero_mem) hVV'.le
      have : m = (m - m') + m' := by abel
      rw [this]; exact V'.add_mem (hLV' hdiff) hm'
    have hVN : V = N := hNuniq V hVcoat
    ext w
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L w
    constructor
    · intro hm
      have : m ∈ N := hVN ▸ hm
      exact ⟨m, this, rfl⟩
    · rintro ⟨n, hn, hnm⟩
      have hdiff : m - n ∈ L := (Submodule.Quotient.eq L).mp hnm.symm
      have : m = (m - n) + n := by abel
      have hmN : m ∈ N := this ▸ N.add_mem (hLN hdiff) hn
      have hmV : m ∈ V := hVN.symm ▸ hmN
      exact hmV
  refine ⟨⟨hcoat, huniq⟩, ⟨Submodule.quotientQuotientEquivQuotient L N hLN⟩⟩
omit [MFin K A] in
lemma two_max_of_surj_prod_simple {M S1 S2 : Type} [ACG M] [Module A M]
    [ACG S1] [Module A S1] [ACG S2] [Module A S2]
    (hS1 : ISim A S1) (hS2 : ISim A S2)
    (f : M →ₗ[A] S1 × S2) (hf : Surjective f) :
    ¬ ∃! N : Submodule A M, IsCoatom N := by
  rintro ⟨N, _, hNuniq⟩
  let f1 : M →ₗ[A] S1 := (fst A S1 S2).comp f
  let f2 : M →ₗ[A] S2 := (snd A S1 S2).comp f
  have hf1 : Surjective f1 := fun s =>
    let ⟨m, hm⟩ := hf (s, 0); ⟨m, congrArg Prod.fst hm⟩
  have hf2 : Surjective f2 := fun s =>
    let ⟨m, hm⟩ := hf (0, s); ⟨m, congrArg Prod.snd hm⟩
  have hcoat_ker : ∀ {S : Type} [ACG S] [Module A S], ISim A S →
      ∀ (g : M →ₗ[A] S), Surjective g → IsCoatom (ker g) := by
    intro S _ _ hS g hg
    have hnt : Nontrivial S := hS.nontrivial
    refine ⟨fun htop => ?_, fun L hL => ?_⟩
    · rcases hnt.exists_pair_ne with ⟨x, y, hxy⟩
      obtain ⟨mx, rfl⟩ := hg x
      obtain ⟨my, rfl⟩ := hg y
      have hx : g mx = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
      have hy : g my = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
      exact hxy (hx.trans hy.symm)
    · have hne_bot : L.map g ≠ ⊥ := by
        intro hbot; apply hL.ne; apply le_antisymm hL.le
        intro m hm
        have : g m ∈ (⊥ : Submodule A S) := hbot ▸ ⟨m, hm, rfl⟩
        exact (mem_bot A).mp this
      have htop_map : L.map g = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hne_bot
      rw [eq_top_iff]; intro m _
      have : g m ∈ L.map g := by rw [htop_map]; trivial
      rcases this with ⟨m', hm', hmm'⟩
      have hdiff : m - m' ∈ ker g := by rw [LinearMap.mem_ker, map_sub, hmm', sub_self]
      have : m = (m - m') + m' := by abel
      rw [this]; exact L.add_mem (hL.le hdiff) hm'
  have h1 : ker f1 = N := hNuniq _ (hcoat_ker hS1 f1 hf1)
  have h2 : ker f2 = N := hNuniq _ (hcoat_ker hS2 f2 hf2)
  rcases hS1.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨m, hm⟩ := hf (x - y, 0)
  have hm2 : m ∈ ker f2 := by change (f m).2 = 0; rw [hm]
  have hm1 : m ∈ ker f1 := by rw [h1, ← h2]; exact hm2
  have h0 : x - y = 0 := by
    have : (f m).1 = 0 := hm1
    rw [hm] at this; exact this
  exact hz h0
include K in
lemma exists_proj_cover_of_simple (S : FG0 A) (hS : ISim A S.obj) :
    ∃ (Q : FG0 A), MProj A Q.obj ∧ IsIndecomp A Q.obj ∧
      ∃ p : Q.obj →ₗ[A] S.obj, Surjective p := by
  obtain ⟨r, Q, hQind, ⟨eA⟩⟩ := exists_indecomp_decomp (K := K) (A := A) A
  rcases hS.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
  let s0 : S.obj := x - y
  have hs0 : s0 ≠ 0 := sub_ne_zero.mpr hxy
  let toS : A →ₗ[A] S.obj :=
    { toFun := fun a => a • s0
      map_add' := fun a b => add_smul a b s0
      map_smul' := fun a b => by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hex : ∃ i : Fin r,
      toS.comp (eA.symm.toLinearMap.comp (single A (fun j => Q j) i)) ≠ 0 := by
    by_contra hall
    apply hs0
    have hsum : eA (1 : A) = ∑ i : Fin r, Pi.single i (eA (1 : A) i) := by
      ext j; simp [Finset.sum_apply]
    have h1 : (1 : A) = ∑ i : Fin r, eA.symm (Pi.single i (eA (1 : A) i)) := by
      rw [← map_sum, ← hsum, eA.symm_apply_apply]
    have hto1 : toS 1 = s0 := one_smul A s0
    rw [← hto1, h1, map_sum, Finset.sum_eq_zero]
    intro i _
    have hi0 : toS.comp (eA.symm.toLinearMap.comp (single A (fun j => Q j) i)) = 0 := by
      by_contra hne; exact hall ⟨i, hne⟩
    exact lmCF hi0 (eA (1 : A) i)
  rcases hex with ⟨i, hi⟩
  have hQi_proj : MProj A (Q i) := by
    refine Module.Projective.of_split (M := A)
      (eA.symm.toLinearMap.comp (single A (fun j => Q j) i))
      ((proj i).comp eA.toLinearMap) ?_
    apply lmExt; intro v
    change (eA (eA.symm (single A (fun j => Q j) i v))) i = v
    rw [eA.apply_symm_apply]
    exact Pi.single_eq_same (M := fun j => Q j) i v
  have _iFQ : MFin A (Q i) :=
    of_surjective ((proj i).comp eA.toLinearMap)
      (fun v => ⟨eA.symm (Pi.single i v), by
        change (eA (eA.symm (Pi.single i v))) i = v
        rw [eA.apply_symm_apply, Pi.single_eq_same]⟩)
  let p : Q i →ₗ[A] S.obj :=
    toS.comp (eA.symm.toLinearMap.comp (single A (fun j => Q j) i))
  have hpsurj : Surjective p :=
    LinearMap.range_eq_top.mp ((hS.eq_bot_or_eq_top _).resolve_left
      fun h => hi (LinearMap.range_eq_bot.mp h))
  exact ⟨fgOf A (Q i), hQi_proj, hQind i, p, hpsurj⟩
include K in
lemma proj_cover_unique {Q1 Q2 S : Type} [ACG Q1] [Module A Q1] [MFin A Q1]
    [ACG Q2] [Module A Q2] [MFin A Q2] [ACG S] [Module A S]
    (hS : ISim A S)
    (hP1 : MProj A Q1) (hI1 : IsIndecomp A Q1)
    (hP2 : MProj A Q2) (hI2 : IsIndecomp A Q2)
    (p1 : Q1 →ₗ[A] S) (hp1 : Surjective p1)
    (p2 : Q2 →ₗ[A] S) (hp2 : Surjective p2) :
    Nonempty (Q1 ≃ₗ[A] Q2) := by
  have _i1 := hP1; have _i2 := hP2
  obtain ⟨f, hf⟩ := projective_lifting_property p2 p1 hp2
  obtain ⟨g, hg⟩ := projective_lifting_property p1 p2 hp1
  obtain ⟨rad1, _, hrad1_uniq⟩ := proj_indecomp_unique_maximal (K := K) hP1 hI1
  obtain ⟨rad2, _, hrad2_uniq⟩ := proj_indecomp_unique_maximal (K := K) hP2 hI2
  have hgf_surj : Surjective (g.comp f) := by
    by_contra hnsurj
    have hrg : range (g.comp f) ≠ ⊤ := fun h => hnsurj (LinearMap.range_eq_top.mp h)
    have hle : range (g.comp f) ≤ rad1 := le_unique_max_of_ne_top (K := K) hrad1_uniq hrg
    have hker1 : ker p1 = rad1 := by
      refine hrad1_uniq _ ⟨fun htop => ?_, fun L hL => ?_⟩
      · rcases hS.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
        obtain ⟨mx, rfl⟩ := hp1 x; obtain ⟨my, rfl⟩ := hp1 y
        have hx : p1 mx = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
        have hy : p1 my = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
        exact hxy (hx.trans hy.symm)
      · have hne : L.map p1 ≠ ⊥ := fun hbot => hL.ne (le_antisymm hL.le fun q hq =>
          (mem_bot A).mp (hbot ▸ ⟨q, hq, rfl⟩))
        have htop_map : L.map p1 = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hne
        rw [eq_top_iff]; intro q _
        rcases (show p1 q ∈ L.map p1 by rw [htop_map]; trivial) with ⟨q', hq', hqq'⟩
        have hdiff : q - q' ∈ ker p1 := by rw [LinearMap.mem_ker, map_sub, hqq', sub_self]
        have : q = (q - q') + q' := by abel
        rw [this]; exact L.add_mem (hL.le hdiff) hq'
    rcases hS.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
    obtain ⟨q, hq⟩ := hp1 (x - y)
    have hmem : g (f q) ∈ ker p1 := hker1 ▸ hle ⟨q, rfl⟩
    have h0 : p1 q = 0 := by
      have h1 : p1 (g (f q)) = p2 (f q) := lmCF hg (f q)
      have h2 : p2 (f q) = p1 q := lmCF hf q
      rw [← h2, ← h1]; exact LinearMap.mem_ker.mp hmem
    exact sub_ne_zero.mpr hxy (hq.symm.trans h0)
  have hfg_surj : Surjective (f.comp g) := by
    by_contra hnsurj
    have hrg : range (f.comp g) ≠ ⊤ := fun h => hnsurj (LinearMap.range_eq_top.mp h)
    have hle : range (f.comp g) ≤ rad2 := le_unique_max_of_ne_top (K := K) hrad2_uniq hrg
    have hker2 : ker p2 = rad2 := by
      refine hrad2_uniq _ ⟨fun htop => ?_, fun L hL => ?_⟩
      · rcases hS.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
        obtain ⟨mx, rfl⟩ := hp2 x; obtain ⟨my, rfl⟩ := hp2 y
        have hx : p2 mx = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
        have hy : p2 my = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
        exact hxy (hx.trans hy.symm)
      · have hne : L.map p2 ≠ ⊥ := fun hbot => hL.ne (le_antisymm hL.le fun q hq =>
          (mem_bot A).mp (hbot ▸ ⟨q, hq, rfl⟩))
        have htop_map : L.map p2 = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hne
        rw [eq_top_iff]; intro q _
        rcases (show p2 q ∈ L.map p2 by rw [htop_map]; trivial) with ⟨q', hq', hqq'⟩
        have hdiff : q - q' ∈ ker p2 := by rw [LinearMap.mem_ker, map_sub, hqq', sub_self]
        have : q = (q - q') + q' := by abel
        rw [this]; exact L.add_mem (hL.le hdiff) hq'
    rcases hS.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
    obtain ⟨q, hq⟩ := hp2 (x - y)
    have hmem : f (g q) ∈ ker p2 := hker2 ▸ hle ⟨q, rfl⟩
    have h0 : p2 q = 0 := by
      have h1 : p2 (f (g q)) = p1 (g q) := lmCF hf (g q)
      have h2 : p1 (g q) = p2 q := lmCF hg q
      rw [← h2, ← h1]; exact LinearMap.mem_ker.mp hmem
    exact sub_ne_zero.mpr hxy (hq.symm.trans h0)
  have hgf_bij := end_bijective_of_surjective (K := K) (g.comp f) hgf_surj
  have hfg_bij := end_bijective_of_surjective (K := K) (f.comp g) hfg_surj
  exact ⟨ofBijective f ⟨Function.Injective.of_comp hgf_bij.1,
    Function.Surjective.of_comp hfg_bij.2⟩⟩
noncomputable def kDimHom (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (P M : Type) [ACG P] [Module A P] [ACG M] [Module A M] : ℕ :=
  letI : Module K M := Module.compHom M (algebraMap K A)
  letI : SMulCommClass A K M :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  finrank K (P →ₗ[A] M)
omit [MFin K A] in
lemma kDimHom_eq_of_equiv {P M1 M2 : Type} [ACG P] [Module A P]
    [ACG M1] [Module A M1] [ACG M2] [Module A M2]
    (e : M1 ≃ₗ[A] M2) : kDimHom K A P M1 = kDimHom K A P M2 := by
  let _i1 : Module K M1 := Module.compHom M1 (algebraMap K A)
  let _i2 : Module K M2 := Module.compHom M2 (algebraMap K A)
  have _s1 : SMulCommClass A K M1 :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _s2 : SMulCommClass A K M2 :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  let eqH : (P →ₗ[A] M1) ≃ₗ[K] (P →ₗ[A] M2) :=
    { toFun := fun f => e.toLinearMap.comp f
      invFun := fun g => e.symm.toLinearMap.comp g
      left_inv := fun f => by ext x; exact e.symm_apply_apply (f x)
      right_inv := fun g => by ext x; exact e.apply_symm_apply (g x)
      map_add' := fun f1 f2 => by ext x; exact map_add e _ _
      map_smul' := fun c f => by
        ext x
        change e (algebraMap K A c • f x) = algebraMap K A c • e (f x)
        exact e.map_smul (algebraMap K A c) (f x) }
  exact LinearEquiv.finrank_eq eqH
lemma hom_finite_k {P M : Type} [ACG P] [Module A P] [MFin A P]
    [ACG M] [Module A M] [MFin A M] :
    letI : Module K M := Module.compHom M (algebraMap K A)
    letI : SMulCommClass A K M :=
      ⟨fun a c m => by
        change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
        rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
    MFin K (P →ₗ[A] M) := by
  let _iP : Module K P := Module.compHom P (algebraMap K A)
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _sM : SMulCommClass A K M :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _iSP : IST K A P :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFP : MFin K P := Module.Finite.trans A P
  have _iFM : MFin K M := Module.Finite.trans A M
  let toK : (P →ₗ[A] M) →ₗ[K] (P →ₗ[K] M) :=
    { toFun := fun f =>
        { toFun := f, map_add' := f.map_add,
          map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : fInj toK := fun f g h => lmExt fun x => lmCF h x
  exact Module.Finite.equiv (ofInjective toK hinj).symm
lemma kDimHom_add_of_exact_proj {Q U M V : Type}
    [ACG Q] [Module A Q] [MFin A Q] (hQ : MProj A Q)
    [ACG U] [Module A U] [MFin A U]
    [ACG M] [Module A M] [MFin A M]
    [ACG V] [Module A V] [MFin A V]
    (f : U →ₗ[A] M) (g : M →ₗ[A] V) (hf : fInj f) (hg : Surjective g)
    (hex : range f = ker g) :
    kDimHom K A Q M = kDimHom K A Q U + kDimHom K A Q V := by
  let _iU : Module K U := Module.compHom U (algebraMap K A)
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  let _iV : Module K V := Module.compHom V (algebraMap K A)
  have _sU : SMulCommClass A K U :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _sM : SMulCommClass A K M :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _sV : SMulCommClass A K V :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _fU : MFin K (Q →ₗ[A] U) := hom_finite_k (K := K) (A := A)
  have _fM : MFin K (Q →ₗ[A] M) := hom_finite_k (K := K) (A := A)
  have _fV : MFin K (Q →ₗ[A] V) := hom_finite_k (K := K) (A := A)
  let postF : (Q →ₗ[A] U) →ₗ[K] (Q →ₗ[A] M) :=
    { toFun := fun φ => f.comp φ
      map_add' := fun φ1 φ2 => by ext x; exact map_add f _ _
      map_smul' := fun c φ => by
        ext x; change f (algebraMap K A c • φ x) = algebraMap K A c • f (φ x)
        exact f.map_smul (algebraMap K A c) (φ x) }
  let postG : (Q →ₗ[A] M) →ₗ[K] (Q →ₗ[A] V) :=
    { toFun := fun φ => g.comp φ
      map_add' := fun φ1 φ2 => by ext x; exact map_add g _ _
      map_smul' := fun c φ => by
        ext x; change g (algebraMap K A c • φ x) = algebraMap K A c • g (φ x)
        exact g.map_smul (algebraMap K A c) (φ x) }
  have hF_inj : fInj postF := fun φ1 φ2 h =>
    lmExt fun x => hf (lmCF h x)
  have hG_surj : Surjective postG := fun ψ => by
    have _ip := hQ
    obtain ⟨φ, hφ⟩ := projective_lifting_property g ψ hg
    exact ⟨φ, hφ⟩
  have hker_eq : ker postG = range postF := by
    apply le_antisymm
    · intro φ hφ
      have hsub : ∀ q : Q, φ q ∈ range f := fun q => by
        rw [hex, LinearMap.mem_ker]
        exact lmCF hφ q
      let eF : U ≃ₗ[A] range f := ofInjective f hf
      refine ⟨eF.symm.toLinearMap.comp (φ.codRestrict (range f) hsub), ?_⟩
      ext q
      change f (eF.symm ⟨φ q, hsub q⟩) = φ q
      exact congrArg Subtype.val (eF.apply_symm_apply ⟨φ q, hsub q⟩)
    · rintro _ ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]; ext q
      change g (f (ψ q)) = 0
      have : f (ψ q) ∈ ker g := hex ▸ ⟨ψ q, rfl⟩
      exact LinearMap.mem_ker.mp this
  have hrk := LinearMap.finrank_range_add_finrank_ker postG
  have hrg : finrank K (range postG) = finrank K (Q →ₗ[A] V) := by
    rw [LinearMap.range_eq_top.mpr hG_surj, finrank_top]
  have hker : finrank K (ker postG) = finrank K (Q →ₗ[A] U) := by
    rw [hker_eq]
    exact LinearEquiv.finrank_eq (ofInjective postF hF_inj).symm
  dsimp [kDimHom]
  omega
include K in
lemma hom_proj_simple_eq_zero {Q S : Type} [ACG Q] [Module A Q] [MFin A Q]
    [ACG S] [Module A S]
    (hQp : MProj A Q) (hQi : IsIndecomp A Q)
    (radQ : Submodule A Q) (hradQ : IsCoatom radQ)
    (hS : ISim A S) (hne : ¬ Nonempty ((Q ⧸ radQ) ≃ₗ[A] S))
    (f : Q →ₗ[A] S) : f = 0 := by
  by_contra hf
  obtain ⟨_, _, huniq⟩ := proj_indecomp_unique_maximal (K := K) hQp hQi
  have hsurj : Surjective f :=
    LinearMap.range_eq_top.mp ((hS.eq_bot_or_eq_top _).resolve_left fun h =>
      hf (LinearMap.range_eq_bot.mp h))
  have hcoat : IsCoatom (ker f) := by
    refine ⟨fun htop => hf (LinearMap.ker_eq_top.mp htop), fun L hL => ?_⟩
    have hne_bot : L.map f ≠ ⊥ := fun hbot => hL.ne (le_antisymm hL.le fun q hq =>
      (mem_bot A).mp (hbot ▸ ⟨q, hq, rfl⟩))
    have htop_map : L.map f = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hne_bot
    rw [eq_top_iff]; intro q _
    rcases (show f q ∈ L.map f by rw [htop_map]; trivial) with ⟨q', hq', hqq'⟩
    have hdiff : q - q' ∈ ker f := by rw [LinearMap.mem_ker, map_sub, hqq', sub_self]
    have : q = (q - q') + q' := by abel
    rw [this]; exact L.add_mem (hL.le hdiff) hq'
  have hker : ker f = radQ := (huniq _ hcoat).trans (huniq _ hradQ).symm
  exact hne ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f hsurj)⟩
lemma kDimHom_proj_simple_zero {Q S : Type} [ACG Q] [Module A Q] [MFin A Q]
    [ACG S] [Module A S]
    (hQp : MProj A Q) (hQi : IsIndecomp A Q)
    (radQ : Submodule A Q) (hradQ : IsCoatom radQ)
    (hS : ISim A S) (hne : ¬ Nonempty ((Q ⧸ radQ) ≃ₗ[A] S)) :
    kDimHom K A Q S = 0 := by
  let _iS : Module K S := Module.compHom S (algebraMap K A)
  have _sS : SMulCommClass A K S :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have hsub : Subsingleton (Q →ₗ[A] S) :=
    ⟨fun f g => (hom_proj_simple_eq_zero (K := K) hQp hQi radQ hradQ hS hne f).trans
      (hom_proj_simple_eq_zero (K := K) hQp hQi radQ hradQ hS hne g).symm⟩
  exact Module.finrank_zero_of_subsingleton
lemma kDimHom_proj_simple_eq {Q S : Type} [ACG Q] [Module A Q] [MFin A Q]
    [ACG S] [Module A S]
    (hQp : MProj A Q) (hQi : IsIndecomp A Q)
    (radQ : Submodule A Q) (hradQ : IsCoatom radQ)
    (hS : ISim A S) (e : (Q ⧸ radQ) ≃ₗ[A] S) :
    kDimHom K A Q S = kDimHom K A S S := by
  let _iS : Module K S := Module.compHom S (algebraMap K A)
  have _sS : SMulCommClass A K S :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  obtain ⟨_, _, huniq⟩ := proj_indecomp_unique_maximal (K := K) hQp hQi
  have hkill : ∀ f : Q →ₗ[A] S, radQ ≤ ker f := by
    intro f
    by_cases hf : f = 0
    · rw [hf, LinearMap.ker_zero]; exact le_top
    · have hcoat : IsCoatom (ker f) := by
        refine ⟨fun htop => hf (LinearMap.ker_eq_top.mp htop), fun L hL => ?_⟩
        have hne_bot : L.map f ≠ ⊥ := fun hbot => hL.ne (le_antisymm hL.le fun q hq =>
          (mem_bot A).mp (hbot ▸ ⟨q, hq, rfl⟩))
        have htop_map : L.map f = ⊤ := (hS.eq_bot_or_eq_top _).resolve_left hne_bot
        rw [eq_top_iff]; intro q _
        rcases (show f q ∈ L.map f by rw [htop_map]; trivial) with ⟨q', hq', hqq'⟩
        have hdiff : q - q' ∈ ker f := by rw [LinearMap.mem_ker, map_sub, hqq', sub_self]
        have : q = (q - q') + q' := by abel
        rw [this]; exact L.add_mem (hL.le hdiff) hq'
      rw [(huniq _ hcoat).trans (huniq _ hradQ).symm]
  let eqH : (Q →ₗ[A] S) ≃ₗ[K] (S →ₗ[A] S) :=
    { toFun := fun f => (radQ.liftQ f (hkill f)).comp e.symm.toLinearMap
      invFun := fun g => g.comp (e.toLinearMap.comp radQ.mkQ)
      left_inv := fun f => by
        ext q
        change (radQ.liftQ f (hkill f)) (e.symm (e (radQ.mkQ q))) = f q
        rw [e.symm_apply_apply]; rfl
      right_inv := fun g => by
        ext s
        obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective radQ (e.symm s)
        have hsq : e (radQ.mkQ q) = s := by
          rw [mkQ_apply, hq, e.apply_symm_apply]
        change (radQ.liftQ (g.comp (e.toLinearMap.comp radQ.mkQ))
          (hkill (g.comp (e.toLinearMap.comp radQ.mkQ)))) (e.symm s) = g s
        rw [← hq]; change g (e (radQ.mkQ q)) = g s; rw [hsq]
      map_add' := fun f1 f2 => by
        ext s
        obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective radQ (e.symm s)
        change (radQ.liftQ (f1 + f2) (hkill (f1 + f2))) (e.symm s) =
          (radQ.liftQ f1 (hkill f1)) (e.symm s) + (radQ.liftQ f2 (hkill f2)) (e.symm s)
        rw [← hq]; rfl
      map_smul' := fun c f => by
        ext s
        obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective radQ (e.symm s)
        change (radQ.liftQ (c • f) (hkill (c • f))) (e.symm s) =
          algebraMap K A c • (radQ.liftQ f (hkill f)) (e.symm s)
        rw [← hq]; rfl }
  exact LinearEquiv.finrank_eq eqH
def HasUniserialFactors (A : Type) [Ring A] :
    (M : Type) → [ACG M] → [Module A M] → List (FG0 A) → Prop
  | M, _, _, [] => Subsingleton M
  | M, _, _, S :: rest =>
      ∃ U : Submodule A M,
        Nonempty (U ≃ₗ[A] S.obj) ∧
        HasUniserialFactors A (M ⧸ U) rest ∧
        (∀ L : Submodule A M, L = ⊥ ∨ U ≤ L)
omit [MFin K A] in
lemma HasUniserialFactors.of_simple {S : FG0 A} (hS : ISim A S.obj) :
    HasUniserialFactors A S.obj [S] := by
  refine ⟨⊤, ⟨Submodule.topEquiv⟩, ?_, ?_⟩
  · change Subsingleton (S.obj ⧸ (⊤ : Submodule A S.obj))
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq]; trivial
  · intro L
    rcases hS.eq_bot_or_eq_top L with rfl | rfl
    · left; rfl
    · right; exact le_rfl
omit [MFin K A] in
lemma HasUniserialFactors.of_equiv {M N : Type} [ACG M] [Module A M]
    [ACG N] [Module A N] {fs : List (FG0 A)}
    (e : M ≃ₗ[A] N) (hM : HasUniserialFactors A M fs) : HasUniserialFactors A N fs := by
  induction fs generalizing M N with
  | nil =>
    change Subsingleton M at hM
    exact ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩
  | cons S rest ih =>
    rcases hM with ⟨U, ⟨eU⟩, hQ, hsub⟩
    let V : Submodule A N := U.map e.toLinearMap
    let eUV : U ≃ₗ[A] V := Submodule.equivMapOfInjective e.toLinearMap e.injective U
    have hVU : V ≤ U.comap e.symm.toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ U; simpa using hx
    have hUV : U ≤ V.comap e.toLinearMap := fun x hx => ⟨x, hx, rfl⟩
    let eQ : (M ⧸ U) ≃ₗ[A] (N ⧸ V) :=
      ofLinearMap (Submodule.mapQ U V e.toLinearMap hUV)
        (Submodule.mapQ V U e.symm.toLinearMap hVU)
        (lmExt fun w => by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective V w
          change Qmk (e (e.symm y)) = Qmk y
          rw [e.apply_symm_apply])
        (lmExt fun w => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U w
          change Qmk (e.symm (e x)) = Qmk x
          rw [e.symm_apply_apply])
    refine ⟨V, ⟨eUV.symm.trans eU⟩, ih eQ hQ, fun L => ?_⟩
    rcases hsub (L.comap e.toLinearMap) with hbot | hle
    · left
      rw [eq_bot_iff]; intro y hy
      have : e.symm y ∈ L.comap e.toLinearMap := by change e (e.symm y) ∈ L; simpa using hy
      rw [hbot, mem_bot] at this
      rw [mem_bot]; simpa using congrArg e this
    · right
      rintro y ⟨x, hx, rfl⟩
      exact hle hx
lemma HasUniserialFactors.kDim_eq {M : Type} [ACG M] [Module A M] [MFin A M]
    {fs : List (FG0 A)} (hM : HasUniserialFactors A M fs) :
    kDim K A M = (fs.map fun S => kDim K A S.obj).sum := by
  induction fs generalizing M with
  | nil =>
    change Subsingleton M at hM
    let _iM : Module K M := Module.compHom M (algebraMap K A)
    exact Module.finrank_zero_of_subsingleton
  | cons S rest ih =>
    rcases hM with ⟨U, ⟨eU⟩, hQ, _⟩
    have _iFU : MFin A U := Module.Finite.equiv eU.symm
    have hadd := kDim_add_of_exact (K := K) (A := A) U.subtype U.mkQ val_injective
      (Submodule.Quotient.mk_surjective U) (by rw [ker_mkQ, range_subtype])
    rw [hadd, kDim_eq_of_equiv (K := K) eU, ih hQ]
    rfl
lemma HasUniserialFactors.kDimHom_proj_eq {Q M : Type}
    [ACG Q] [Module A Q] [MFin A Q] (hQ : MProj A Q)
    [ACG M] [Module A M] [MFin A M]
    {fs : List (FG0 A)} (hM : HasUniserialFactors A M fs) :
    kDimHom K A Q M = (fs.map fun S => kDimHom K A Q S.obj).sum := by
  induction fs generalizing M with
  | nil =>
    change Subsingleton M at hM
    let _iM : Module K M := Module.compHom M (algebraMap K A)
    have _sM : SMulCommClass A K M :=
      ⟨fun a c m => by
        change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
        rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
    have _hsub : Subsingleton (Q →ₗ[A] M) := ⟨fun f g => lmExt fun x => Subsingleton.elim _ _⟩
    exact Module.finrank_zero_of_subsingleton
  | cons S rest ih =>
    rcases hM with ⟨U, ⟨eU⟩, hQ', _⟩
    have _iFU : MFin A U := Module.Finite.equiv eU.symm
    have hadd := kDimHom_add_of_exact_proj (K := K) (A := A) hQ U.subtype U.mkQ
      val_injective (Submodule.Quotient.mk_surjective U)
      (by rw [ker_mkQ, range_subtype])
    rw [hadd, kDimHom_eq_of_equiv (K := K) eU, ih hQ']
    rfl
include K in
lemma HasUniserialFactors.of_unique_max {M : Type} [ACG M] [Module A M] [MFin A M]
    {N : Submodule A M} (hN : IsCoatom N) (hNuniq : ∀ L : Submodule A M, IsCoatom L → L = N)
    {S : FG0 A} (eTop : (M ⧸ N) ≃ₗ[A] S.obj)
    {fs : List (FG0 A)} (hNf : HasUniserialFactors A N fs) :
    HasUniserialFactors A M (fs ++ [S]) := by
  induction fs generalizing M with
  | nil =>
    change Subsingleton N at hNf
    have hNbot : N = ⊥ := eq_bot_iff.mpr fun x hx =>
      (mem_bot A).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 0))
    have eMS : M ≃ₗ[A] S.obj :=
      (Submodule.quotEquivOfEqBot N hNbot).symm.trans eTop
    have hS_simple : ISim A S.obj := by
      have hcoat_bot : IsCoatom (⊥ : Submodule A M) := hNbot ▸ hN
      have _iNt : Nontrivial (Submodule A S.obj) :=
        ⟨⟨⊥, ⊤, fun h => hcoat_bot.1 (eq_top_iff.mpr fun x _ => (mem_bot A).mpr
          (eMS.injective (by rw [map_zero]; exact (mem_bot A).mp (h.symm ▸ trivial))))⟩⟩
      have _iSO : IsSimpleOrder (Submodule A S.obj) :=
        ⟨fun L => by
          by_cases hL : L = ⊥
          · left; exact hL
          · right
            have hL' : (⊥ : Submodule A M) < L.comap eMS.toLinearMap := by
              refine lt_of_le_of_ne bot_le fun hbot => hL ?_
              rw [eq_bot_iff]; intro s hs
              have : eMS.symm s ∈ L.comap eMS.toLinearMap := by
                change eMS (eMS.symm s) ∈ L; simpa using hs
              rw [← hbot, mem_bot] at this
              rw [mem_bot]; simpa using congrArg eMS this
            have htop' := hcoat_bot.2 _ hL'
            rw [eq_top_iff]; intro s _
            have : eMS.symm s ∈ L.comap eMS.toLinearMap := by rw [htop']; trivial
            change eMS (eMS.symm s) ∈ L at this
            simpa using this⟩
      exact ⟨⟩
    exact HasUniserialFactors.of_equiv eMS.symm (HasUniserialFactors.of_simple hS_simple)
  | cons T rest ih =>
    rcases hNf with ⟨U, ⟨eU⟩, hQ, hsub⟩
    let U' : Submodule A M := U.map N.subtype
    have hU'N : U' ≤ N := by rintro _ ⟨u, _, rfl⟩; exact u.2
    let eUU' : U ≃ₗ[A] U' := Submodule.equivMapOfInjective N.subtype val_injective U
    obtain ⟨⟨hN'coat, hN'uniq⟩, ⟨eTop'⟩⟩ := unique_max_quot hN hNuniq hU'N
    let fNU : N →ₗ[A] N.map U'.mkQ :=
      { toFun := fun n => ⟨U'.mkQ n.1, ⟨n.1, n.2, rfl⟩⟩
        map_add' := fun a b => by apply Subtype.ext; exact map_add U'.mkQ a.1 b.1
        map_smul' := fun r a => by apply Subtype.ext; exact map_smul U'.mkQ r a.1 }
    have hfNU_surj : Surjective fNU := by
      rintro ⟨_, ⟨n, hn, rfl⟩⟩; exact ⟨⟨n, hn⟩, rfl⟩
    have hfNU_ker : ker fNU = U := by
      ext n
      change (⟨U'.mkQ n.1, _⟩ : N.map U'.mkQ) = 0 ↔ n ∈ U
      rw [Subtype.ext_iff]
      change U'.mkQ n.1 = 0 ↔ n ∈ U
      rw [mkQ_apply, mk_eq_zero]
      constructor
      · rintro ⟨u, hu, hu'⟩
        have : u = n := Subtype.ext hu'
        exact this ▸ hu
      · intro hn; exact ⟨n, hn, rfl⟩
    let eNU : (N ⧸ U) ≃ₗ[A] (N.map U'.mkQ) :=
      (Submodule.quotEquivOfEq U (ker fNU) hfNU_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective fNU hfNU_surj)
    have hQ' : HasUniserialFactors A (N.map U'.mkQ) rest :=
      HasUniserialFactors.of_equiv eNU hQ
    refine ⟨U', ⟨eUU'.symm.trans eU⟩, ih hN'coat hN'uniq (eTop'.trans eTop) hQ', fun L => ?_⟩
    by_cases hLtop : L = ⊤
    · right; rw [hLtop]; exact le_top
    · have hLN : L ≤ N := le_unique_max_of_ne_top (K := K) hNuniq hLtop
      rcases hsub (L.comap N.subtype) with hbot | hle
      · left
        rw [eq_bot_iff]; intro x hx
        have : (⟨x, hLN hx⟩ : N) ∈ L.comap N.subtype := hx
        rw [hbot, mem_bot] at this
        exact (mem_bot A).mpr (congrArg Subtype.val this)
      · right
        rintro _ ⟨u, hu, rfl⟩
        exact hle hu
omit [MFin K A] in
lemma HasUniserialFactors.submodules_classified {M : Type} [ACG M] [Module A M]
    {fs : List (FG0 A)} (hM : HasUniserialFactors A M fs)
    (L : Submodule A M) :
    ∃ j : ℕ, j ≤ fs.length ∧
      HasUniserialFactors A L (fs.take j) ∧
      HasUniserialFactors A (M ⧸ L) (fs.drop j) := by
  induction fs generalizing M with
  | nil =>
    change Subsingleton M at hM
    refine ⟨0, le_rfl, ?_, ?_⟩
    · change Subsingleton L; exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    · change Subsingleton (M ⧸ L)
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective L x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective L y
      exact congrArg _ (Subsingleton.elim a b)
  | cons S rest ih =>
    rcases hM with ⟨U, ⟨eU⟩, hQ, hsub⟩
    rcases hsub L with rfl | hUL
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · change Subsingleton (⊥ : Submodule A M)
        exact ⟨fun a b => Subtype.ext (((mem_bot A).mp a.2).trans
          ((mem_bot A).mp b.2).symm)⟩
      · exact HasUniserialFactors.of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
          ⟨U, ⟨eU⟩, hQ, hsub⟩
    · obtain ⟨j, hj, hL', hQ'⟩ := ih hQ (L.map U.mkQ)
      refine ⟨j + 1, Nat.succ_le_succ hj, ?_, ?_⟩
      · let U_L : Submodule A L := U.comap L.subtype
        let eUL : U_L ≃ₗ[A] U :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun u => ⟨⟨u.1, hUL u.2⟩, u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let fLU : L →ₗ[A] L.map U.mkQ :=
          { toFun := fun x => ⟨U.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun a b => by apply Subtype.ext; exact map_add U.mkQ a.1 b.1
            map_smul' := fun r a => by apply Subtype.ext; exact map_smul U.mkQ r a.1 }
        have hfLU_surj : Surjective fLU := by
          rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hfLU_ker : ker fLU = U_L := by
          ext x
          change (⟨U.mkQ x.1, _⟩ : L.map U.mkQ) = 0 ↔ x.1 ∈ U
          rw [Subtype.ext_iff]; change U.mkQ x.1 = 0 ↔ x.1 ∈ U
          rw [mkQ_apply, mk_eq_zero]
        let eLU : (L ⧸ U_L) ≃ₗ[A] (L.map U.mkQ) :=
          (Submodule.quotEquivOfEq U_L (ker fLU) hfLU_ker.symm).trans
            (LinearMap.quotKerEquivOfSurjective fLU hfLU_surj)
        refine ⟨U_L, ⟨eUL.trans eU⟩, HasUniserialFactors.of_equiv eLU.symm hL', fun V => ?_⟩
        rcases hsub (V.map L.subtype) with hbot | hle
        · left
          rw [eq_bot_iff]; intro x hx
          have : x.1 ∈ (⊥ : Submodule A M) := hbot ▸ ⟨x, hx, rfl⟩
          exact (mem_bot A).mpr (Subtype.ext ((mem_bot A).mp this))
        · right
          intro x hx
          rcases hle hx with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
      · exact HasUniserialFactors.of_equiv (Submodule.quotientQuotientEquivQuotient U L hUL) hQ'
omit [MFin K A] in
lemma HasUniserialFactors.unique_max_of_append {M : Type} [ACG M] [Module A M]
    {fs : List (FG0 A)} {S : FG0 A} (hS : ISim A S.obj)
    (hM : HasUniserialFactors A M (fs ++ [S])) :
    ∃ N : Submodule A M, IsCoatom N ∧ (∀ L : Submodule A M, IsCoatom L → L = N) ∧
      HasUniserialFactors A N fs ∧ Nonempty ((M ⧸ N) ≃ₗ[A] S.obj) := by
  induction fs generalizing M with
  | nil =>
    rcases hM with ⟨U, ⟨eU⟩, hQ, hsub⟩
    change Subsingleton (M ⧸ U) at hQ
    have hUtop : U = ⊤ := eq_top_iff.mpr fun m _ =>
      (mk_eq_zero U).mp (Subsingleton.elim (Qmk m) 0)
    have eMS : M ≃ₗ[A] S.obj :=
      (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hUtop.symm)).trans eU
    have hMsimple : ISim A M := by
      have _iNt : Nontrivial (Submodule A M) :=
        ⟨⟨⊥, ⊤, fun h => hS.nontrivial.exists_pair_ne.elim fun x ⟨y, hxy⟩ =>
          hxy (eMS.symm.injective (by
            have hx : eMS.symm x = 0 := (mem_bot A).mp (h.symm ▸ trivial)
            have hy : eMS.symm y = 0 := (mem_bot A).mp (h.symm ▸ trivial)
            exact hx.trans hy.symm))⟩⟩
      have _iSO : IsSimpleOrder (Submodule A M) :=
        ⟨fun L => by
          rcases hsub L with hbot | hle
          · left; exact hbot
          · right; exact eq_top_iff.mpr (hUtop ▸ hle)⟩
      exact ⟨⟩
    refine ⟨⊥, ?_, ?_, ?_, ⟨(Submodule.quotEquivOfEqBot ⊥ rfl).trans eMS⟩⟩
    · refine ⟨bot_ne_top (α := Submodule A M), fun L hL => ?_⟩
      exact (hMsimple.eq_bot_or_eq_top L).resolve_left hL.ne'
    · intro L hL
      exact (hMsimple.eq_bot_or_eq_top L).resolve_right hL.1
    · change Subsingleton (⊥ : Submodule A M)
      exact ⟨fun a b => Subtype.ext (((mem_bot A).mp a.2).trans
        ((mem_bot A).mp b.2).symm)⟩
  | cons T rest ih =>
    rcases hM with ⟨U, ⟨eU⟩, hQ, hsub⟩
    obtain ⟨N', hN'coat, hN'uniq, hN'f, ⟨eTop'⟩⟩ := ih hQ
    let N : Submodule A M := N'.comap U.mkQ
    have hUN : U ≤ N := fun u hu => by
      change U.mkQ u ∈ N'
      rw [mkQ_apply, (mk_eq_zero U).mpr hu]; exact N'.zero_mem
    have hNmap : N.map U.mkQ = N' := by
      ext w
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective U w
      constructor
      · rintro ⟨n, hn, hnm⟩
        rw [← hnm]; exact hn
      · intro hm; exact ⟨m, hm, rfl⟩
    have hNcoat : IsCoatom N := by
      refine ⟨fun htop => hN'coat.1 (by
        rw [← hNmap, htop, eq_top_iff]; intro w _
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective U w
        exact ⟨m, trivial, rfl⟩), fun L hNL => ?_⟩
      have hUL : U ≤ L := le_trans hUN hNL.le
      have hN'L : N' < L.map U.mkQ := by
        refine lt_of_le_of_ne (hNmap ▸ Submodule.map_mono hNL.le) fun heq => hNL.ne ?_
        apply le_antisymm hNL.le
        intro m hm
        have : U.mkQ m ∈ N' := heq ▸ ⟨m, hm, rfl⟩
        exact this
      have htop' := hN'coat.2 _ hN'L
      rw [eq_top_iff]; intro m _
      rcases (show U.mkQ m ∈ L.map U.mkQ by rw [htop']; trivial) with ⟨l, hl, hlm⟩
      have hdiff : m - l ∈ U := (Submodule.Quotient.eq U).mp hlm.symm
      have : m = (m - l) + l := by abel
      rw [this]; exact L.add_mem (hUL hdiff) hl
    have hNuniq : ∀ L : Submodule A M, IsCoatom L → L = N := by
      intro L hL
      rcases hsub L with rfl | hUL
      · by_cases hUbot : U = ⊥
        · have hN'bot : N' = ⊥ := by
            by_contra hne
            have hN_ne_bot : N ≠ ⊥ := fun hNb =>
              hne (by rw [← hNmap, hNb]; exact Submodule.map_bot _)
            exact hNcoat.1 (hL.2 N (lt_of_le_of_ne bot_le (Ne.symm hN_ne_bot)))
          symm
          rw [eq_bot_iff]; intro x hx
          have hx' : U.mkQ x = 0 := (mem_bot A).mp (hN'bot ▸ hx)
          exact hUbot ▸ (mk_eq_zero U).mp hx'
        · exfalso
          have hUtop : U = ⊤ := hL.2 U (lt_of_le_of_ne bot_le (Ne.symm hUbot))
          apply hN'coat.1
          rw [eq_top_iff]; intro w _
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective U w
          have : U.mkQ m = 0 := (mk_eq_zero U).mpr (hUtop ▸ trivial)
          rw [mkQ_apply] at this; rw [this]; exact N'.zero_mem
      · have hL'coat : IsCoatom (L.map U.mkQ) := by
          refine ⟨fun htop => hL.1 (by
            rw [eq_top_iff]; intro m _
            rcases (show U.mkQ m ∈ L.map U.mkQ by rw [htop]; trivial) with ⟨l, hl, hlm⟩
            have hdiff : m - l ∈ U := (Submodule.Quotient.eq U).mp hlm.symm
            have : m = (m - l) + l := by abel
            rw [this]; exact L.add_mem (hUL hdiff) hl), fun V hV => ?_⟩
          have hLV : L < V.comap U.mkQ := by
            refine lt_of_le_of_ne (fun l hl => hV.le ⟨l, hl, rfl⟩) fun heq => hV.ne ?_
            apply le_antisymm hV.le; intro w hw
            obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective U w
            exact ⟨m, heq ▸ hw, rfl⟩
          have htop' := hL.2 _ hLV
          rw [eq_top_iff]; intro w _
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective U w
          have : m ∈ V.comap U.mkQ := by rw [htop']; trivial
          exact this
        have hL'eq : L.map U.mkQ = N' := hN'uniq _ hL'coat
        ext m
        constructor
        · intro hm; change U.mkQ m ∈ N'; rw [← hL'eq]; exact ⟨m, hm, rfl⟩
        · intro hm
          rcases (show U.mkQ m ∈ L.map U.mkQ by rw [hL'eq]; exact hm) with ⟨l, hl, hlm⟩
          have hdiff : m - l ∈ U := (Submodule.Quotient.eq U).mp hlm.symm
          have : m = (m - l) + l := by abel
          rw [this]; exact L.add_mem (hUL hdiff) hl
    let U_N : Submodule A N := U.comap N.subtype
    let eUN : U_N ≃ₗ[A] U :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun u => ⟨⟨u.1, hUN u.2⟩, u.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let fNU : N →ₗ[A] N' :=
      { toFun := fun n => ⟨U.mkQ n.1, n.2⟩
        map_add' := fun a b => by apply Subtype.ext; exact map_add U.mkQ a.1 b.1
        map_smul' := fun r a => by apply Subtype.ext; exact map_smul U.mkQ r a.1 }
    have hfNU_surj : Surjective fNU := fun ⟨w, hw⟩ => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective U w
      exact ⟨⟨m, hw⟩, rfl⟩
    have hfNU_ker : ker fNU = U_N := by
      ext n
      change (⟨U.mkQ n.1, n.2⟩ : N') = 0 ↔ n.1 ∈ U
      rw [Subtype.ext_iff]; change U.mkQ n.1 = 0 ↔ n.1 ∈ U
      rw [mkQ_apply, mk_eq_zero]
    let eNU : (N ⧸ U_N) ≃ₗ[A] N' :=
      (Submodule.quotEquivOfEq U_N (ker fNU) hfNU_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective fNU hfNU_surj)
    have hNf : HasUniserialFactors A N (T :: rest) := by
      refine ⟨U_N, ⟨eUN.trans eU⟩, HasUniserialFactors.of_equiv eNU.symm hN'f, fun V => ?_⟩
      rcases hsub (V.map N.subtype) with hbot | hle
      · left; rw [eq_bot_iff]; intro x hx
        have : x.1 ∈ (⊥ : Submodule A M) := hbot ▸ ⟨x, hx, rfl⟩
        exact (mem_bot A).mpr (Subtype.ext ((mem_bot A).mp this))
      · right; intro x hx
        rcases hle hx with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
    have eTop : (M ⧸ N) ≃ₗ[A] S.obj :=
      ((Submodule.quotientQuotientEquivQuotient U N hUN).symm.trans
        (Submodule.quotEquivOfEq _ _ hNmap)).trans eTop'
    exact ⟨N, hNcoat, hNuniq, hNf, ⟨eTop⟩⟩
omit [MFin K A] in
lemma submodule_of_prod_simple_cases {S1 S2 : Type} [ACG S1] [Module A S1]
    [ACG S2] [Module A S2]
    (hS1 : ISim A S1) (hS2 : ISim A S2)
    (W : Submodule A (S1 × S2)) (hW : W ≠ ⊥) :
    Nonempty (W ≃ₗ[A] S1) ∨ Nonempty (W ≃ₗ[A] S2) ∨ W = ⊤ := by
  let p1 : W →ₗ[A] S1 := (fst A S1 S2).comp W.subtype
  let p2 : W →ₗ[A] S2 := (snd A S1 S2).comp W.subtype
  by_cases hker1 : ker p1 = ⊥
  · left
    have hinj : fInj p1 := LinearMap.ker_eq_bot.mp hker1
    have hrg : range p1 = ⊤ := (hS1.eq_bot_or_eq_top _).resolve_left fun hbot => by
      apply hW; rw [eq_bot_iff]; intro w hw
      have hw1 : p1 ⟨w, hw⟩ = 0 := (mem_bot A).mp (hbot ▸ ⟨⟨w, hw⟩, rfl⟩)
      have hw0 : (⟨w, hw⟩ : W) = 0 := hinj (hw1.trans (map_zero p1).symm)
      exact (mem_bot A).mpr (congrArg Subtype.val hw0)
    exact ⟨ofBijective p1 ⟨hinj, LinearMap.range_eq_top.mp hrg⟩⟩
  · have h0y : ∀ y : S2, ((0 : S1), y) ∈ W := by
      let q2 : ker p1 →ₗ[A] S2 := p2.comp (ker p1).subtype
      have hq2_inj : fInj q2 := fun a b hab => by
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext ((LinearMap.mem_ker.mp a.2).trans (LinearMap.mem_ker.mp b.2).symm) hab
      have hq2_rg : range q2 = ⊤ := (hS2.eq_bot_or_eq_top _).resolve_left fun hbot => by
        apply hker1; rw [eq_bot_iff]; intro w hw
        have : q2 ⟨w, hw⟩ = 0 := (mem_bot A).mp (hbot ▸ ⟨⟨w, hw⟩, rfl⟩)
        have h0 := hq2_inj (this.trans (map_zero q2).symm)
        exact (mem_bot A).mpr (congrArg Subtype.val h0)
      intro y
      rcases (show y ∈ range q2 by rw [hq2_rg]; trivial) with ⟨⟨w, hw1⟩, rfl⟩
      have hw_eq : w.1 = (0, w.1.2) := Prod.ext (LinearMap.mem_ker.mp hw1) rfl
      exact hw_eq ▸ w.2
    rcases hS1.eq_bot_or_eq_top (range p1) with hbot1 | htop1
    · right; left
      have hinj2 : fInj p2 := fun a b hab => by
        apply Subtype.ext
        have ha1 : a.1.1 = 0 := (mem_bot A).mp (hbot1 ▸ ⟨a, rfl⟩)
        have hb1 : b.1.1 = 0 := (mem_bot A).mp (hbot1 ▸ ⟨b, rfl⟩)
        exact Prod.ext (ha1.trans hb1.symm) hab
      exact ⟨ofBijective p2 ⟨hinj2, fun y => ⟨⟨(0, y), h0y y⟩, rfl⟩⟩⟩
    · right; right
      rw [eq_top_iff]; rintro ⟨x, y⟩ _
      rcases (show x ∈ range p1 by rw [htop1]; trivial) with ⟨w, hw⟩
      have h1 : (x, w.1.2) ∈ W := by
        have : w.1 = (x, w.1.2) := Prod.ext hw rfl
        exact this ▸ w.2
      have h2 : ((0 : S1), y - w.1.2) ∈ W := h0y (y - w.1.2)
      have hsum : (x, y) = (x, w.1.2) + (0, y - w.1.2) :=
        Prod.ext (by simp) (by change y = w.1.2 + (y - w.1.2); abel)
      rw [hsum]; exact W.add_mem h1 h2
omit [MFin K A] in
lemma decomposable_ext_by_two_simples {W R S1 S2 : Type}
    [ACG W] [Module A W] [ACG R] [Module A R]
    [ACG S1] [Module A S1] [ACG S2] [Module A S2]
    (hR : ISim A R) (hS1 : ISim A S1) (hS2 : ISim A S2)
    (ι : R →ₗ[A] W) (p : W →ₗ[A] S1 × S2)
    (hι : fInj ι)
    (hex : range ι = ker p)
    (hnd : ¬ IsIndecomp A W) :
    (∃ (σ : R →ₗ[A] W) (π : W →ₗ[A] R), π.comp σ = LinearMap.id) ∨
    (∃ (σ : S1 →ₗ[A] W) (π : W →ₗ[A] S1), π.comp σ = LinearMap.id) ∨
    (∃ (σ : S2 →ₗ[A] W) (π : W →ₗ[A] S2), π.comp σ = LinearMap.id) := by
  have hWnt : Nontrivial W := by
    rcases hR.nontrivial.exists_pair_ne with ⟨x, y, hxy⟩
    exact ⟨⟨ι x, ι y, fun h => hxy (hι h)⟩⟩
  have hsplit : ∃ W1 W2 : Submodule A W, IsCompl W1 W2 ∧ W1 ≠ ⊥ ∧ W2 ≠ ⊥ := by
    by_contra hall
    apply hnd
    refine ⟨hWnt, fun W1 W2 hcomp => ?_⟩
    by_contra hboth
    rw [not_or] at hboth
    exact hall ⟨W1, W2, hcomp, hboth.1, hboth.2⟩
  rcases hsplit with ⟨W1, W2, hcomp, hW1, hW2⟩
  have handle : ∀ {U V : Submodule A W}, IsCompl U V → U ≠ ⊥ → V ≠ ⊥ →
      U ⊓ range ι = ⊥ →
      (∃ (σ : R →ₗ[A] W) (π : W →ₗ[A] R), π.comp σ = LinearMap.id) ∨
      (∃ (σ : S1 →ₗ[A] W) (π : W →ₗ[A] S1), π.comp σ = LinearMap.id) ∨
      (∃ (σ : S2 →ₗ[A] W) (π : W →ₗ[A] S2), π.comp σ = LinearMap.id) := by
    intro U V hUV hU hV hdisj
    let pU : U →ₗ[A] S1 × S2 := p.comp U.subtype
    have hpU_inj : fInj pU := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      have hu_ker : u.1 ∈ ker p := hu
      rw [← hex] at hu_ker
      have : u.1 ∈ U ⊓ range ι := ⟨u.2, hu_ker⟩
      rw [hdisj] at this
      exact (mem_bot A).mpr (Subtype.ext ((mem_bot A).mp this))
    let eU : U ≃ₗ[A] range pU := ofInjective pU hpU_inj
    have hrg_ne : range pU ≠ ⊥ := by
      intro hbot; apply hU; rw [eq_bot_iff]; intro x hx
      have : pU ⟨x, hx⟩ = 0 := (mem_bot A).mp (hbot ▸ ⟨⟨x, hx⟩, rfl⟩)
      have h0 : (⟨x, hx⟩ : U) = 0 := hpU_inj (this.trans (map_zero pU).symm)
      exact (mem_bot A).mpr (congrArg Subtype.val h0)
    let projU : W →ₗ[A] U := Submodule.projectionOnto U V hUV
    let projV : W →ₗ[A] V := Submodule.projectionOnto V U hUV.symm
    rcases submodule_of_prod_simple_cases hS1 hS2 (range pU) hrg_ne with
      h1 | h2 | htop
    · rcases h1 with ⟨e1⟩
      right; left
      let e : U ≃ₗ[A] S1 := eU.trans e1
      refine ⟨U.subtype.comp e.symm.toLinearMap, e.toLinearMap.comp projU, ?_⟩
      ext s
      change e (projU (e.symm s).1) = s
      rw [Submodule.projectionOnto_apply_left hUV (e.symm s), e.apply_symm_apply]
    · rcases h2 with ⟨e2⟩
      right; right
      let e : U ≃ₗ[A] S2 := eU.trans e2
      refine ⟨U.subtype.comp e.symm.toLinearMap, e.toLinearMap.comp projU, ?_⟩
      ext s
      change e (projU (e.symm s).1) = s
      rw [Submodule.projectionOnto_apply_left hUV (e.symm s), e.apply_symm_apply]
    · left
      let eR : R ≃ₗ[A] range ι := ofInjective ι hι
      let π_sub : W →ₗ[A] range ι :=
        { toFun := fun w =>
            let u := eU.symm ⟨p w, htop ▸ trivial⟩
            ⟨w - u.1, by
              rw [hex, LinearMap.mem_ker, map_sub]
              have hu : p u.1 = p w :=
                congrArg Subtype.val (eU.apply_symm_apply ⟨p w, htop ▸ trivial⟩)
              rw [hu, sub_self]⟩
          map_add' := fun w1 w2 => by
            apply Subtype.ext
            change w1 + w2 - (eU.symm ⟨p (w1 + w2), _⟩).1 =
              (w1 - (eU.symm ⟨p w1, _⟩).1) + (w2 - (eU.symm ⟨p w2, _⟩).1)
            have hadd : (⟨p (w1 + w2), htop ▸ trivial⟩ : range pU) =
                ⟨p w1, htop ▸ trivial⟩ + ⟨p w2, htop ▸ trivial⟩ := by
              apply Subtype.ext; exact map_add p w1 w2
            rw [hadd, map_add]; change w1 + w2 - ((eU.symm _).1 + (eU.symm _).1) = _; abel
          map_smul' := fun a w => by
            apply Subtype.ext
            change a • w - (eU.symm ⟨p (a • w), _⟩).1 = a • (w - (eU.symm ⟨p w, _⟩).1)
            have hsm : (⟨p (a • w), htop ▸ trivial⟩ : range pU) =
                a • ⟨p w, htop ▸ trivial⟩ := by
              apply Subtype.ext; exact map_smul p a w
            rw [hsm, map_smul]; change a • w - a • (eU.symm _).1 = _; rw [smul_sub] }
      refine ⟨ι, eR.symm.toLinearMap.comp π_sub, ?_⟩
      ext r
      change eR.symm (π_sub (ι r)) = r
      have hp0 : p (ι r) = 0 := LinearMap.mem_ker.mp (hex ▸ ⟨r, rfl⟩)
      have hπ : π_sub (ι r) = eR r := by
        apply Subtype.ext
        change ι r - (eU.symm ⟨p (ι r), _⟩).1 = ι r
        have h0 : (⟨p (ι r), htop ▸ trivial⟩ : range pU) = 0 := Subtype.ext hp0
        rw [h0, map_zero]; simp
      rw [hπ, eR.symm_apply_apply]
  have hR_simp : ∀ L : Submodule A W, L ≤ range ι → L = ⊥ ∨ L = range ι := by
    intro L hL
    let eR : R ≃ₗ[A] range ι := ofInjective ι hι
    let L' : Submodule A R := L.comap ι
    rcases hR.eq_bot_or_eq_top L' with hbot | htop
    · left; rw [eq_bot_iff]; intro x hx
      rcases hL hx with ⟨r, rfl⟩
      have : r ∈ L' := hx
      rw [hbot] at this
      rw [(mem_bot A).mp this, map_zero]; exact (mem_bot A).mpr rfl
    · right; apply le_antisymm hL
      rintro _ ⟨r, rfl⟩
      have : r ∈ L' := by rw [htop]; trivial
      exact this
  rcases hR_simp (W1 ⊓ range ι) inf_le_right with h1 | h1
  · exact handle hcomp hW1 hW2 h1
  · have hR_le_W1 : range ι ≤ W1 := h1 ▸ inf_le_left
    have h2 : W2 ⊓ range ι = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hx2, hxR⟩
      exact (mem_bot A).mpr ((Submodule.disjoint_def.mp hcomp.disjoint) x (hR_le_W1 hxR) hx2)
    exact handle hcomp.symm hW2 hW1 h2
lemma hom_eq_smul_of_kDimHom_one {P M : Type} [ACG P] [Module A P] [MFin A P]
    [ACG M] [Module A M] [MFin A M]
    (hdim : kDimHom K A P M = 1) (g : P →ₗ[A] M) (hg : g ≠ 0) (f : P →ₗ[A] M) :
    ∃ c : K, ∀ x : P, f x = algebraMap K A c • g x := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _sM : SMulCommClass A K M :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _fH : MFin K (P →ₗ[A] M) := hom_finite_k (K := K) (A := A)
  let S : Submodule K (P →ₗ[A] M) := Submodule.span K ({g} : Set (P →ₗ[A] M))
  have hSdim : finrank K S = 1 := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.toSpanNonzeroSingleton K (P →ₗ[A] M) g hg).symm,
      Module.finrank_self]
  have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (hSdim.trans hdim.symm)
  have hfS : f ∈ S := by rw [hStop]; trivial
  rcases Submodule.mem_span_singleton.mp hfS with ⟨c, hc⟩
  refine ⟨c, fun x => ?_⟩
  rw [← hc]
  rfl
lemma hom_eq_sum_of_kDimHom_two {P M : Type} [ACG P] [Module A P] [MFin A P]
    [ACG M] [Module A M] [MFin A M]
    (hdim : kDimHom K A P M = 2) (g1 g2 : P →ₗ[A] M)
    (hli : ∀ c1 c2 : K, (∀ x : P, algebraMap K A c1 • g1 x + algebraMap K A c2 • g2 x = 0) →
      c1 = 0 ∧ c2 = 0)
    (f : P →ₗ[A] M) :
    ∃ c1 c2 : K, ∀ x : P, f x = algebraMap K A c1 • g1 x + algebraMap K A c2 • g2 x := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _sM : SMulCommClass A K M :=
    ⟨fun a c m => by
      change a • (algebraMap K A c • m) = algebraMap K A c • (a • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have _fH : MFin K (P →ₗ[A] M) := hom_finite_k (K := K) (A := A)
  let φ : (K × K) →ₗ[K] (P →ₗ[A] M) :=
    { toFun := fun p => p.1 • g1 + p.2 • g2
      map_add' := fun p q => by
        ext x
        change algebraMap K A (p.1 + q.1) • g1 x + algebraMap K A (p.2 + q.2) • g2 x =
          (algebraMap K A p.1 • g1 x + algebraMap K A p.2 • g2 x) +
          (algebraMap K A q.1 • g1 x + algebraMap K A q.2 • g2 x)
        rw [map_add, map_add, add_smul, add_smul]; abel
      map_smul' := fun c p => by
        ext x
        change algebraMap K A (c * p.1) • g1 x + algebraMap K A (c * p.2) • g2 x =
          algebraMap K A c • (algebraMap K A p.1 • g1 x + algebraMap K A p.2 • g2 x)
        rw [map_mul, map_mul, mul_smul, mul_smul, smul_add] }
  have hφ_inj : fInj φ := by
    intro p q hpq
    have hdiff : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have h0 := hli (p.1 - q.1) (p.2 - q.2) fun x => lmCF hdiff x
    exact Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)
  have hrg_dim : finrank K (range φ) = 2 := by
    rw [LinearEquiv.finrank_eq (ofInjective φ hφ_inj).symm, Module.finrank_prod,
      Module.finrank_self]
  have hrg_top : range φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrg_dim.trans hdim.symm)
  rcases (show f ∈ range φ by rw [hrg_top]; trivial) with ⟨⟨c1, c2⟩, hc⟩
  exact ⟨c1, c2, fun x => (lmCF hc x).symm⟩
include K in
lemma connected_progenerator_of_block (hconn : IsConnected A)
    (k : ℕ) (hk : 0 < k) (Q : Fin k → FG0 A)
    (hQ : ∀ i : Fin k, MProj A (Q i).obj ∧ IsIndecomp A (Q i).obj)
    (hblock : ∀ (R : Type) [ACG R] [Module A R] [MFin A R],
      MProj A R → IsIndecomp A R →
      (∃ i : Fin k, Nonempty (R ≃ₗ[A] (Q i).obj)) ∨
      (∀ i : Fin k, (∀ f : R →ₗ[A] (Q i).obj, f = 0) ∧ (∀ g : (Q i).obj →ₗ[A] R, g = 0))) :
    MProj A ((i : Fin k) → (Q i).obj) ∧
    ∃ (r : ℕ) (p : Fin r → ((i : Fin k) → (Q i).obj))
      (φ : Fin r → (((i : Fin k) → (Q i).obj) →ₗ[A] A)),
      ∑ j : Fin r, φ j (p j) = 1 := by
  classical
  have hP_proj : MProj A ((i : Fin k) → (Q i).obj) := by
    refine Module.Projective.of_lifting_property' fun {E F} _ _ _ _ f g hf => ?_
    have hlifts : ∀ i : Fin k, ∃ si : (Q i).obj →ₗ[A] E,
        f.comp si = g.comp (single A (fun t => (Q t).obj) i) := fun i => by
      have _ip := (hQ i).1
      exact projective_lifting_property f
        (g.comp (single A (fun t => (Q t).obj) i)) hf
    let s : ((i : Fin k) → (Q i).obj) →ₗ[A] E :=
      { toFun := fun v => ∑ i : Fin k, (hlifts i).choose (v i)
        map_add' := fun u v => by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => map_add _ _ _
        map_smul' := fun r v => by
          simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
          exact sum_congr rfl fun i _ => map_smul _ r _ }
    refine ⟨s, ?_⟩
    apply lmExt; intro v
    have hv : v = ∑ i : Fin k, single A (fun t => (Q t).obj) i (v i) := by
      ext t; simp [Finset.sum_apply]
    change f (∑ i : Fin k, (hlifts i).choose (v i)) = g v
    conv_rhs => rw [hv, map_sum]
    rw [map_sum]
    exact sum_congr rfl fun i _ => lmCF (hlifts i).choose_spec (v i)
  obtain ⟨r, R, hRind, ⟨eA⟩⟩ := exists_indecomp_decomp (K := K) (A := A) A
  have hRproj : ∀ j : Fin r, MProj A (R j) := fun j =>
    Module.Projective.of_split (M := A)
      (eA.symm.toLinearMap.comp (single A (fun t => R t) j))
      ((proj j).comp eA.toLinearMap) (by
        apply lmExt; intro x
        change (eA (eA.symm (single A (fun t => R t) j x))) j = x
        rw [eA.apply_symm_apply]; exact Pi.single_eq_same (M := fun t => R t) j x)
  have hRfin : ∀ j : Fin r, MFin A (R j) := fun j =>
    of_surjective ((proj j).comp eA.toLinearMap)
      (fun x => ⟨eA.symm (Pi.single j x), by
        change (eA (eA.symm (Pi.single j x))) j = x
        rw [eA.apply_symm_apply, Pi.single_eq_same]⟩)
  let inB : Fin r → Prop := fun j => ∃ i : Fin k, Nonempty (R j ≃ₗ[A] (Q i).obj)
  have hex_inB : ∃ j : Fin r, inB j := by
    rcases (hQ ⟨0, hk⟩).2.1.exists_pair_ne with ⟨x, y, hxy⟩
    let q0 : (Q ⟨0, hk⟩).obj := x - y
    have hq0 : q0 ≠ 0 := sub_ne_zero.mpr hxy
    let toQ : A →ₗ[A] (Q ⟨0, hk⟩).obj :=
      { toFun := fun a => a • q0
        map_add' := fun a b => add_smul a b q0
        map_smul' := fun a b => by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    by_contra hall
    apply hq0
    have h1 : (1 : A) = ∑ j : Fin r, eA.symm (Pi.single j (eA (1 : A) j)) := by
      have hsum : eA (1 : A) = ∑ j : Fin r, Pi.single j (eA (1 : A) j) := by
        ext t; simp [Finset.sum_apply]
      rw [← map_sum, ← hsum, eA.symm_apply_apply]
    have hto1 : toQ 1 = q0 := one_smul A q0
    rw [← hto1, h1, map_sum, Finset.sum_eq_zero]
    intro j _
    have hj_not : ¬ inB j := fun hj => hall ⟨j, hj⟩
    have _iFj := hRfin j
    have horth := (hblock (R j) (hRproj j) (hRind j)).resolve_left hj_not
    have hf0 := (horth ⟨0, hk⟩).1
      (toQ.comp (eA.symm.toLinearMap.comp (single A (fun t => R t) j)))
    exact lmCF hf0 (eA (1 : A) j)
  have hcross12 : ∀ j1 j2 : Fin r, inB j1 → ¬ inB j2 → ∀ f : R j1 →ₗ[A] R j2, f = 0 := by
    intro j1 j2 h1 h2 f
    rcases h1 with ⟨i, ⟨eq1⟩⟩
    have _iF2 := hRfin j2
    have horth := (hblock (R j2) (hRproj j2) (hRind j2)).resolve_left h2
    have hg0 := (horth i).2 (f.comp eq1.symm.toLinearMap)
    apply lmExt; intro x
    have := lmCF hg0 (eq1 x)
    change f (eq1.symm (eq1 x)) = 0 at this
    rw [eq1.symm_apply_apply] at this; exact this
  have hcross21 : ∀ j1 j2 : Fin r, ¬ inB j1 → inB j2 → ∀ f : R j1 →ₗ[A] R j2, f = 0 := by
    intro j1 j2 h1 h2 f
    rcases h2 with ⟨i, ⟨eq2⟩⟩
    have _iF1 := hRfin j1
    have horth := (hblock (R j1) (hRproj j1) (hRind j1)).resolve_left h1
    have hf0 := (horth i).1 (eq2.toLinearMap.comp f)
    apply lmExt; intro x
    have := lmCF hf0 x
    change eq2 (f x) = 0 at this
    exact eq2.injective (this.trans (map_zero eq2).symm)
  let e1 : Module.End A A :=
    { toFun := fun a => eA.symm (fun j => if inB j then eA a j else 0)
      map_add' := fun a b => by
        rw [← map_add]; congr 1; funext j
        by_cases h : inB j <;> simp [h]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; funext j
        by_cases h : inB j
        · simp only [h, ite_true, Pi.smul_apply]
          change eA (r • a) j = r • eA a j
          rw [map_smul, Pi.smul_apply]
        · simp [h] }
  let c : A := e1 1
  have he1_eq : ∀ a : A, e1 a = a * c := fun a =>
    calc e1 a = e1 (a • (1 : A)) := by rw [smul_eq_mul, mul_one]
      _ = a • e1 1 := e1.map_smul a 1
      _ = a * c := rfl
  have hidemp : c * c = c := by
    rw [← he1_eq c]
    dsimp [c, e1]
    rw [eA.apply_symm_apply]
    congr 1; funext j; by_cases h : inB j <;> simp [h]
  have hcomm : ∀ a : A, c * a = a * c := by
    intro a
    let Ra : Module.End A A :=
      { toFun := fun x => x * a
        map_add' := fun x y => add_mul x y a
        map_smul' := fun b x => by simp only [RingHom.id_apply, smul_eq_mul, mul_assoc] }
    have hRa_comm : ∀ x : A, e1 (Ra x) = Ra (e1 x) := by
      intro x
      apply eA.injective; funext j2
      dsimp [e1]
      rw [eA.apply_symm_apply]
      have hx : x = ∑ j1 : Fin r, eA.symm (single A (fun t => R t) j1 (eA x j1)) := by
        have hsum : eA x = ∑ j1 : Fin r, single A (fun t => R t) j1 (eA x j1) := by
          ext t; simp [Finset.sum_apply]
        rw [← map_sum, ← hsum, eA.symm_apply_apply]
      have he1x : eA.symm (fun j => if inB j then eA x j else 0) =
          ∑ j1 : Fin r, if inB j1 then
            eA.symm (single A (fun t => R t) j1 (eA x j1)) else 0 := by
        apply eA.injective; funext t
        rw [eA.apply_symm_apply, map_sum, Finset.sum_apply, sum_eq_single t]
        · by_cases h : inB t <;> simp [h, eA.apply_symm_apply]
        · intro j1 _ hj1; by_cases h : inB j1
          · rw [if_pos h, eA.apply_symm_apply]; exact Pi.single_eq_of_ne (Ne.symm hj1) _
          · simp [h]
        · intro ht; exact (ht (mem_univ t)).elim
      by_cases h2 : inB j2
      · rw [if_pos h2, he1x, map_sum, map_sum, Finset.sum_apply]
        conv_lhs => rw [hx, map_sum, map_sum, Finset.sum_apply]
        refine sum_congr rfl fun j1 _ => ?_
        by_cases h1 : inB j1
        · rw [if_pos h1]
        · rw [if_neg h1, map_zero, map_zero, Pi.zero_apply]
          have h0 := hcross21 j1 j2 h1 h2
            (((proj j2).comp eA.toLinearMap).comp
              (Ra.comp (eA.symm.toLinearMap.comp (single A (fun t => R t) j1))))
          exact lmCF h0 (eA x j1)
      · rw [if_neg h2, he1x, map_sum, map_sum, Finset.sum_apply]
        symm; rw [Finset.sum_eq_zero]; intro j1 _
        by_cases h1 : inB j1
        · rw [if_pos h1]
          have h0 := hcross12 j1 j2 h1 h2
            (((proj j2).comp eA.toLinearMap).comp
              (Ra.comp (eA.symm.toLinearMap.comp (single A (fun t => R t) j1))))
          exact lmCF h0 (eA x j1)
        · rw [if_neg h1, map_zero, map_zero, Pi.zero_apply]
    have h1 := hRa_comm 1
    change e1 (1 * a) = c * a at h1
    rw [one_mul, he1_eq a] at h1
    exact h1.symm
  have hc1 : c = 1 := (hconn.2 c hcomm hidemp).resolve_left fun hc0 => by
    rcases hex_inB with ⟨j0, hj0⟩
    rcases (hRind j0).1.exists_pair_ne with ⟨x, y, hxy⟩
    let z : R j0 := x - y
    have hz : z ≠ 0 := sub_ne_zero.mpr hxy
    let a0 : A := eA.symm (Pi.single j0 z)
    have h1 : e1 a0 = 0 := by rw [he1_eq, hc0, mul_zero]
    have h2 : (eA (e1 a0)) j0 = z := by
      dsimp [e1, a0]
      rw [eA.apply_symm_apply, eA.apply_symm_apply, if_pos hj0, Pi.single_eq_same]
    rw [h1, map_zero, Pi.zero_apply] at h2
    exact hz h2.symm
  have hall_inB : ∀ j : Fin r, inB j := by
    intro j; by_contra hj
    rcases (hRind j).1.exists_pair_ne with ⟨x, y, hxy⟩
    let z : R j := x - y
    have hz : z ≠ 0 := sub_ne_zero.mpr hxy
    let a0 : A := eA.symm (Pi.single j z)
    have h1 : e1 a0 = a0 := by rw [he1_eq, hc1, mul_one]
    have h2 : (eA (e1 a0)) j = 0 := by
      dsimp [e1, a0]
      rw [eA.apply_symm_apply, eA.apply_symm_apply, if_neg hj]
    rw [h1, show eA a0 = Pi.single j z from eA.apply_symm_apply _, Pi.single_eq_same] at h2
    exact hz h2
  let ij : Fin r → Fin k := fun j => (hall_inB j).choose
  let eqj : ∀ j : Fin r, R j ≃ₗ[A] (Q (ij j)).obj := fun j => (hall_inB j).choose_spec.some
  let p : Fin r → ((i : Fin k) → (Q i).obj) := fun j =>
    single A (fun i => (Q i).obj) (ij j) (eqj j (eA 1 j))
  let φ : Fin r → (((i : Fin k) → (Q i).obj) →ₗ[A] A) := fun j =>
    (eA.symm.toLinearMap.comp (single A (fun t => R t) j)).comp
      ((eqj j).symm.toLinearMap.comp (proj (ij j)))
  refine ⟨hP_proj, r, p, φ, ?_⟩
  have hterm : ∀ j : Fin r, φ j (p j) = eA.symm (Pi.single j (eA (1 : A) j)) := by
    intro j
    change eA.symm (single A (fun t => R t) j
      ((eqj j).symm ((single A (fun i => (Q i).obj) (ij j) (eqj j (eA 1 j))) (ij j)))) = _
    rw [show (single A (fun i => (Q i).obj) (ij j) (eqj j (eA 1 j))) (ij j) =
      eqj j (eA 1 j) from Pi.single_eq_same (M := fun i => (Q i).obj) (ij j) _,
      (eqj j).symm_apply_apply]
    rfl
  simp_rw [hterm]
  rw [← map_sum]
  have hsum : (∑ j : Fin r, Pi.single j (eA (1 : A) j)) = eA (1 : A) := by
    ext t; simp [Finset.sum_apply]
  rw [hsum, eA.symm_apply_apply]
end FiniteDimModules
end StageB
namespace StageD
open CategoryTheory OMA.S_mo_328768
variable {K : Type} [Field K]
scoped instance endOpAlgebra {A : Type} [Ring A] [Algebra K A] (P : Type)
    [ACG P] [Module A P] : Algebra K (Module.End A P)ᵐᵒᵖ :=
  RingHom.toAlgebra'
    { toFun := fun c => MulOpposite.op
        { toFun := fun p => algebraMap K A c • p
          map_add' := fun x y => smul_add _ x y
          map_smul' := fun a x => by
            simp only [RingHom.id_apply]
            rw [← mul_smul, ← mul_smul, Algebra.commutes] }
      map_one' := by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A 1 • p = p
        rw [map_one, one_smul]
      map_mul' := fun c1 c2 => by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A (c1 * c2) • p = algebraMap K A c2 • (algebraMap K A c1 • p)
        rw [mul_comm, map_mul, mul_smul]
      map_zero' := by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A 0 • p = 0
        rw [map_zero, zero_smul]
      map_add' := fun c1 c2 => by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A (c1 + c2) • p = algebraMap K A c1 • p + algebraMap K A c2 • p
        rw [map_add, add_smul] }
    fun c φ => by
      apply MulOpposite.unop_injective; ext p
      change (unop φ) (algebraMap K A c • p) = algebraMap K A c • (unop φ) p
      exact (unop φ).map_smul (algebraMap K A c) p
structure KVec (K A : Type) [Field K] [Ring A] [Algebra K A] (M : Type) where
  val : M
namespace KVec
variable {A : Type} [Ring A] [Algebra K A] {M : Type} [ACG M] [Module A M]
omit [ACG M] [Module A M] in
lemma ext {x y : KVec K A M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
instance : ACG (KVec K A M) :=
  Equiv.addCommGroup ⟨KVec.val, KVec.mk, fun _ => rfl, fun _ => rfl⟩
instance : Module K (KVec K A M) where
  smul c x := ⟨algebraMap K A c • x.val⟩
  one_smul x := by apply ext; change algebraMap K A 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul c1 c2 x := by
    apply ext
    change algebraMap K A (c1 * c2) • x.val = algebraMap K A c1 • (algebraMap K A c2 • x.val)
    rw [map_mul, mul_smul]
  smul_zero c := by apply ext; change algebraMap K A c • (0 : M) = 0; exact smul_zero _
  smul_add c x y := by
    apply ext
    change algebraMap K A c • (x.val + y.val) =
      algebraMap K A c • x.val + algebraMap K A c • y.val
    exact smul_add _ _ _
  add_smul c1 c2 x := by
    apply ext
    change algebraMap K A (c1 + c2) • x.val =
      algebraMap K A c1 • x.val + algebraMap K A c2 • x.val
    rw [map_add, add_smul]
  zero_smul x := by apply ext; change algebraMap K A 0 • x.val = 0; rw [map_zero, zero_smul]
lemma finite_of_a_finite [MFin K A] [MFin A M] :
    MFin K (KVec K A M) := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    ⟨fun c a x => by
      change (c • a) • x = algebraMap K A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  have _iFM : MFin K M := Module.Finite.trans A M
  let e : M ≃ₗ[K] KVec K A M :=
    { toFun := KVec.mk, invFun := KVec.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e
end KVec
structure HomMod (A : Type) [Ring A] (P M : Type) [ACG P] [Module A P]
    [ACG M] [Module A M] where
  val : P →ₗ[A] M
namespace HomMod
variable {A : Type} [Ring A] {P M : Type} [ACG P] [Module A P]
  [ACG M] [Module A M]
lemma ext {x y : HomMod A P M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
instance : ACG (HomMod A P M) :=
  Equiv.addCommGroup ⟨HomMod.val, HomMod.mk, fun _ => rfl, fun _ => rfl⟩
@[simp] lemma zero_val : (0 : HomMod A P M).val = 0 := rfl
@[simp] lemma add_val (x y : HomMod A P M) : (x + y).val = x.val + y.val := rfl
instance : Module (Module.End A P)ᵐᵒᵖ (HomMod A P M) where
  smul φ f := ⟨f.val.comp (unop φ)⟩
  one_smul f := by apply ext; ext p; rfl
  mul_smul φ ψ f := by apply ext; ext p; rfl
  smul_zero φ := by apply ext; ext p; change (0 : P →ₗ[A] M) _ = 0; rfl
  smul_add φ f g := by apply ext; ext p; rfl
  add_smul φ ψ f := by apply ext; ext p; exact map_add f.val _ _
  zero_smul f := by apply ext; ext p; exact map_zero f.val
@[simp]
lemma smul_val (φ : (Module.End A P)ᵐᵒᵖ) (f : HomMod A P M) :
    (φ • f).val = f.val.comp (unop φ) := rfl
lemma finite_of_k_finite [Algebra K A] [MFin K A] [MFin A P]
    [MFin A M] : MFin (Module.End A P)ᵐᵒᵖ (HomMod A P M) := by
  let _iH : Module K (HomMod A P M) :=
    Module.compHom (HomMod A P M) (algebraMap K (Module.End A P)ᵐᵒᵖ)
  have _iSH : IST K (Module.End A P)ᵐᵒᵖ (HomMod A P M) :=
    ⟨fun c φ f => by
      change (c • φ) • f = algebraMap K (Module.End A P)ᵐᵒᵖ c • (φ • f)
      rw [Algebra.smul_def, mul_smul]⟩
  have _iFP : MFin K (KVec K A P) := KVec.finite_of_a_finite
  have _iFM : MFin K (KVec K A M) := KVec.finite_of_a_finite
  let toK : HomMod A P M →ₗ[K] (KVec K A P →ₗ[K] KVec K A M) :=
    { toFun := fun f =>
        { toFun := fun x => ⟨f.val x.val⟩
          map_add' := fun x y => by congr 1; exact f.val.map_add x.val y.val
          map_smul' := fun c x => by congr 1; exact f.val.map_smul (algebraMap K A c) x.val }
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => by
        ext x; apply KVec.ext
        change f.val (algebraMap K A c • x.val) = algebraMap K A c • f.val x.val
        exact f.val.map_smul (algebraMap K A c) x.val }
  have hinj : fInj toK := by
    intro f g h
    apply ext; ext x
    exact congrArg KVec.val (lmCF h ⟨x⟩)
  have _iFK : MFin K (HomMod A P M) :=
    Module.Finite.equiv (ofInjective toK hinj).symm
  exact Module.Finite.of_restrictScalars_finite K (Module.End A P)ᵐᵒᵖ (HomMod A P M)
end HomMod
lemma isMoritaEquiv_end_op_of_progenerator {A : Type} [Ring A] [Algebra K A] [MFin K A]
    (P : FG0 A) (hPp : MProj A P.obj)
    (r : ℕ) (p : Fin r → P.obj) (φ : Fin r → (P.obj →ₗ[A] A))
    (hgen : ∑ i : Fin r, φ i (p i) = 1) :
    IsMoritaEquiv K A (Module.End A P.obj)ᵐᵒᵖ := by
  let E := (Module.End A P.obj)ᵐᵒᵖ
  have _iFE : MFin K E := by
    have _iFP : MFin K (KVec K A P.obj) := KVec.finite_of_a_finite
    let toK : E →ₗ[K] (KVec K A P.obj →ₗ[K] KVec K A P.obj) :=
      { toFun := fun f =>
          { toFun := fun x => ⟨(unop f : Module.End A P.obj) x.val⟩
            map_add' := fun x y => by
              congr 1; exact (unop f : Module.End A P.obj).map_add x.val y.val
            map_smul' := fun c x => by
              congr 1
              exact (unop f : Module.End A P.obj).map_smul (algebraMap K A c) x.val }
        map_add' := fun _ _ => rfl
        map_smul' := fun c f => by
          ext x; apply KVec.ext
          change (unop f : Module.End A P.obj) (algebraMap K A c • x.val) =
            algebraMap K A c • ((unop f : Module.End A P.obj) x.val)
          exact (unop f : Module.End A P.obj).map_smul (algebraMap K A c) x.val }
    have hinj : fInj toK := by
      intro f g h
      apply MulOpposite.unop_injective; ext x
      exact congrArg KVec.val (lmCF h ⟨x⟩)
    exact Module.Finite.equiv (ofInjective toK hinj).symm
  have _iFinHom : ∀ (M : FG0 A), MFin E (HomMod A P.obj M.obj) :=
    fun _ => HomMod.finite_of_k_finite (K := K)
  let H : FG0 A ⥤ FG0 E :=
    { obj := fun M => fgOf E (HomMod A P.obj M.obj)
      map := fun {M N} g =>
        ofHom (V := fgOf E (HomMod A P.obj M.obj))
          (W := fgOf E (HomMod A P.obj N.obj))
          { toFun := fun f => ⟨g.hom.hom.comp f.val⟩
            map_add' := fun _ _ => by apply HomMod.ext; ext x; exact map_add g.hom.hom _ _
            map_smul' := fun _ _ => by apply HomMod.ext; ext x; rfl }
      map_id := fun M => by
        apply ccExt; apply lmExt; intro f
        apply HomMod.ext; ext x; rfl
      map_comp := fun f g => by
        apply ccExt; apply lmExt; intro h
        apply HomMod.ext; ext x; rfl }
  have hH_lin : H.Linear K :=
    { map_smul := fun {M N} g c => by
        apply ccExt; apply lmExt; intro f
        apply HomMod.ext; ext x
        change algebraMap K A c • g.hom.hom (f.val x) =
          g.hom.hom (f.val (algebraMap K A c • x))
        rw [map_smul, map_smul] }
  have hH_faith : H.Faithful := ⟨by
    intro M N g1 g2 hg
    ext m
    have h1 : ∀ f : P.obj →ₗ[A] M.obj, g1.hom.hom.comp f = g2.hom.hom.comp f := fun f =>
      congrArg HomMod.val (congrArg (fun ψ : H.obj M ⟶ H.obj N => ψ.hom.hom ⟨f⟩) hg)
    have hsm : ∀ i : Fin r, g1.hom.hom (φ i (p i) • m) = g2.hom.hom (φ i (p i) • m) := by
      intro i
      let fi : P.obj →ₗ[A] M.obj :=
        { toFun := fun x => φ i x • m
          map_add' := fun x y => by rw [map_add, add_smul]
          map_smul' := fun a x => by
            simp only [RingHom.id_apply]; rw [map_smul, smul_eq_mul, mul_smul] }
      exact lmCF (h1 fi) (p i)
    calc g1.hom.hom m = g1.hom.hom ((1 : A) • m) := by rw [one_smul]
      _ = g1.hom.hom ((∑ i : Fin r, φ i (p i)) • m) := by rw [hgen]
      _ = ∑ i : Fin r, g1.hom.hom (φ i (p i) • m) := by rw [Finset.sum_smul, map_sum]
      _ = ∑ i : Fin r, g2.hom.hom (φ i (p i) • m) := sum_congr rfl fun i _ => hsm i
      _ = g2.hom.hom ((∑ i : Fin r, φ i (p i)) • m) := by rw [Finset.sum_smul, map_sum]
      _ = g2.hom.hom m := by rw [hgen, one_smul]⟩
  have hH_full : H.Full := ⟨by
    intro M N F
    let mkF : Fin r → M.obj → HomMod A P.obj M.obj := fun i m =>
      ⟨{ toFun := fun x => φ i x • m
         map_add' := fun x y => by rw [map_add, add_smul]
         map_smul' := fun a x => by
           simp only [RingHom.id_apply]; rw [map_smul, smul_eq_mul, mul_smul] }⟩
    let gFun : M.obj → N.obj := fun m => ∑ i : Fin r, (F.hom.hom (mkF i m)).val (p i)
    have hg_add : ∀ m1 m2 : M.obj, gFun (m1 + m2) = gFun m1 + gFun m2 := by
      intro m1 m2
      dsimp [gFun]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hmk : mkF i (m1 + m2) = mkF i m1 + mkF i m2 := by
        apply HomMod.ext; ext x; exact smul_add (φ i x) m1 m2
      rw [hmk, map_add]; rfl
    have hg_comp : ∀ (f : HomMod A P.obj M.obj) (x : P.obj),
        gFun (f.val x) = (F.hom.hom f).val x := by
      intro f x
      dsimp [gFun]
      have hterm : ∀ i : Fin r,
          (F.hom.hom (mkF i (f.val x))).val (p i) = φ i (p i) • (F.hom.hom f).val x := by
        intro i
        let ψ : Module.End A P.obj :=
          { toFun := fun y => φ i y • x
            map_add' := fun y z => by rw [map_add, add_smul]
            map_smul' := fun a y => by
              simp only [RingHom.id_apply]; rw [map_smul, smul_eq_mul, mul_smul] }
        have hmk : mkF i (f.val x) = MulOpposite.op ψ • f := by
          apply HomMod.ext; ext y
          change φ i y • f.val x = f.val (φ i y • x)
          exact (f.val.map_smul (φ i y) x).symm
        rw [hmk, F.hom.hom.map_smul]
        change (F.hom.hom f).val (φ i (p i) • x) = φ i (p i) • (F.hom.hom f).val x
        exact (F.hom.hom f).val.map_smul (φ i (p i)) x
      simp_rw [hterm]
      rw [← Finset.sum_smul, hgen, one_smul]
    have hg_smul : ∀ (a : A) (m : M.obj), gFun (a • m) = a • gFun m := by
      intro a m
      have hm : a • m = ∑ i : Fin r, (mkF i m).val (a • p i) := by
        change a • m = ∑ i : Fin r, φ i (a • p i) • m
        simp_rw [map_smul, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← Finset.sum_smul, hgen, one_smul]
      rw [hm]
      have hg_sum : ∀ (s : Finset (Fin r)) (h : Fin r → M.obj),
          gFun (∑ i ∈ s, h i) = ∑ i ∈ s, gFun (h i) := by
        intro s h
        classical
        induction s using Finset.induction with
        | empty =>
          have h0 : gFun 0 = 0 := by
            have h := hg_add 0 0; rw [add_zero] at h
            calc gFun 0 = gFun 0 + gFun 0 - gFun 0 := by abel
              _ = gFun 0 - gFun 0 := by rw [← h]
              _ = 0 := sub_self _
          simpa using h0
        | insert i s his ih =>
          rw [Finset.sum_insert his, Finset.sum_insert his, hg_add, ih]
      rw [hg_sum]
      change ∑ i : Fin r, gFun ((mkF i m).val (a • p i)) =
        a • ∑ i : Fin r, ((F.hom.hom (mkF i m)).val (p i))
      rw [Finset.smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hg_comp (mkF i m) (a • p i), map_smul]
    let g : M ⟶ N := ofHom
      { toFun := gFun, map_add' := hg_add, map_smul' := hg_smul }
    refine ⟨g, ?_⟩
    apply ccExt; apply lmExt; intro f
    apply HomMod.ext; ext x
    exact hg_comp f x⟩
  have hH_ess : H.EssSurj := ⟨by
    intro X
    rcases Module.Finite.fg_top (R := E) (M := X.obj) with ⟨S, hS⟩
    let a := S.card
    let eS : Fin a ≃ S := S.equivFin.symm
    let π : (Fin a → E) →ₗ[E] X.obj :=
      { toFun := fun c => ∑ i : Fin a, c i • (eS i).1
        map_add' := fun c1 c2 => by simp [add_smul, sum_add_distrib]
        map_smul' := fun r c => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
    have hπ_surj : Surjective π := by
      classical
      intro x
      have hx : x ∈ Submodule.span E (S : Set X.obj) := by rw [hS]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro s hs
        refine ⟨fun i => if eS i = ⟨s, hs⟩ then 1 else 0, ?_⟩
        dsimp [π]
        rw [sum_eq_single (eS.symm ⟨s, hs⟩)]
        · simp
        · intro i _ hi
          have : eS i ≠ ⟨s, hs⟩ := fun h => hi (eS.injective (h.trans (eS.apply_symm_apply _).symm))
          simp [this]
        · intro h; exact (h (mem_univ _)).elim
      · exact ⟨0, by simp [π]⟩
      · rintro u v _ _ ⟨c1, hc1⟩ ⟨c2, hc2⟩; exact ⟨c1 + c2, by rw [map_add, hc1, hc2]⟩
      · rintro r u _ ⟨c, hc⟩; exact ⟨r • c, by rw [map_smul, hc]⟩
    let _iEa : Module K (Fin a → E) := Pi.module _ _ K
    have _iFEa : MFin K (Fin a → E) := inferInstance
    let kerK : Submodule K (Fin a → E) := (ker π).restrictScalars K
    have _iFKerK : MFin K (ker π) := inferInstanceAs (MFin K kerK)
    have _iFKerE : MFin E (ker π) :=
      Module.Finite.of_restrictScalars_finite K E (ker π)
    rcases Module.Finite.fg_top (R := E) (M := ker π) with ⟨T, hT⟩
    let b := T.card
    let eT : Fin b ≃ T := T.equivFin.symm
    let u : (Fin b → E) →ₗ[E] (Fin a → E) :=
      { toFun := fun c => ∑ j : Fin b, c j • (eT j).1.1
        map_add' := fun c1 c2 => by simp [add_smul, sum_add_distrib]
        map_smul' := fun r c => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
    have hu_range : range u = ker π := by
      classical
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        rw [LinearMap.mem_ker]; dsimp [u]; rw [map_sum, Finset.sum_eq_zero]
        intro j _
        rw [map_smul, LinearMap.mem_ker.mp (eT j).1.2, smul_zero]
      · intro v hv
        have hv' : (⟨v, hv⟩ : ker π) ∈ Submodule.span E (T : Set (ker π)) := by
          rw [hT]; trivial
        have hgenT : ∀ w : ker π, w ∈ Submodule.span E (T : Set (ker π)) →
            ∃ c : Fin b → E, u c = w.1 := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · intro t ht
            refine ⟨fun j => if eT j = ⟨t, ht⟩ then 1 else 0, ?_⟩
            dsimp [u]
            rw [sum_eq_single (eT.symm ⟨t, ht⟩)]
            · simp
            · intro j _ hj
              have : eT j ≠ ⟨t, ht⟩ :=
                fun h => hj (eT.injective (h.trans (eT.apply_symm_apply _).symm))
              simp [this]
            · intro h; exact (h (mem_univ _)).elim
          · exact ⟨0, by simp [u]⟩
          · rintro w1 w2 _ _ ⟨c1, hc1⟩ ⟨c2, hc2⟩
            exact ⟨c1 + c2, by rw [map_add, hc1, hc2]; rfl⟩
          · rintro r w1 _ ⟨c, hc⟩
            exact ⟨r • c, by rw [map_smul, hc]; rfl⟩
        exact hgenT ⟨v, hv⟩ hv'
    let isoPow : ∀ k : ℕ,
        (H.obj (fgOf A (Fin k → P.obj))).obj ≃ₗ[E] (Fin k → E) := fun k =>
      { toFun := fun f i => MulOpposite.op ((proj i).comp f.val)
        invFun := fun c => ⟨LinearMap.pi fun i => unop (c i)⟩
        left_inv := fun f => by apply HomMod.ext; ext x i; rfl
        right_inv := fun c => by funext i; apply MulOpposite.unop_injective; ext x; rfl
        map_add' := fun f g => by funext i; apply MulOpposite.unop_injective; ext x; rfl
        map_smul' := fun r f => by funext i; apply MulOpposite.unop_injective; ext x; rfl }
    let Pa : FG0 A := fgOf A (Fin a → P.obj)
    let Pb : FG0 A := fgOf A (Fin b → P.obj)
    let uH : H.obj Pb ⟶ H.obj Pa :=
      ofHom (((isoPow a).symm.toLinearMap.comp u).comp (isoPow b).toLinearMap)
    obtain ⟨v, hv⟩ := hH_full.map_surjective uH
    let M : FG0 A := fgOf A (Pa.obj ⧸ range v.hom.hom)
    let q : Pa ⟶ M := ofHom (range v.hom.hom).mkQ
    have hHq_surj : Surjective (H.map q).hom.hom := by
      intro f
      have _ip := hPp
      obtain ⟨f', hf'⟩ := projective_lifting_property
        (range v.hom.hom).mkQ f.val (Submodule.Quotient.mk_surjective _)
      exact ⟨⟨f'⟩, HomMod.ext hf'⟩
    have hHq_ker : ker (H.map q).hom.hom = range (H.map v).hom.hom := by
      apply le_antisymm
      · intro f hf
        rw [LinearMap.mem_ker] at hf
        have hsub : ∀ x : P.obj, f.val x ∈ range v.hom.hom := fun x =>
          (mk_eq_zero _).mp (lmCF (congrArg HomMod.val hf) x)
        let f_rg : P.obj →ₗ[A] range v.hom.hom := f.val.codRestrict _ hsub
        have _ip := hPp
        obtain ⟨g, hg⟩ := projective_lifting_property
          v.hom.hom.rangeRestrict f_rg (LinearMap.surjective_rangeRestrict v.hom.hom)
        refine ⟨⟨g⟩, ?_⟩
        apply HomMod.ext; apply lmExt; intro x
        exact congrArg Subtype.val (lmCF hg x)
      · rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker]; apply HomMod.ext; apply lmExt; intro x
        change (range v.hom.hom).mkQ (v.hom.hom (g.val x)) = 0
        rw [mkQ_apply,
          (mk_eq_zero (range v.hom.hom)).mpr ⟨g.val x, rfl⟩]
    let ψ : (H.obj Pa).obj →ₗ[E] X.obj := π.comp (isoPow a).toLinearMap
    have hψ_surj : Surjective ψ := hπ_surj.comp (isoPow a).surjective
    have hψ_ker : ker ψ = ker (H.map q).hom.hom := by
      rw [hHq_ker, hv]
      ext f
      change (isoPow a) f ∈ ker π ↔ f ∈ range uH.hom.hom
      rw [← hu_range]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨(isoPow b).symm c, ?_⟩
        change (isoPow a).symm (u ((isoPow b) ((isoPow b).symm c))) = f
        rw [(isoPow b).apply_symm_apply, hc, (isoPow a).symm_apply_apply]
      · rintro ⟨g, rfl⟩
        refine ⟨(isoPow b) g, ?_⟩
        change u ((isoPow b) g) = (isoPow a) ((isoPow a).symm (u ((isoPow b) g)))
        rw [(isoPow a).apply_symm_apply]
    let e1 : ((H.obj Pa).obj ⧸ ker (H.map q).hom.hom) ≃ₗ[E] (H.obj M).obj :=
      LinearMap.quotKerEquivOfSurjective (H.map q).hom.hom hHq_surj
    let e2 : ((H.obj Pa).obj ⧸ ker ψ) ≃ₗ[E] X.obj :=
      LinearMap.quotKerEquivOfSurjective ψ hψ_surj
    let eMX : (H.obj M).obj ≃ₗ[E] X.obj :=
      (e1.symm.trans (Submodule.quotEquivOfEq _ _ hψ_ker.symm)).trans e2
    refine ⟨M, ⟨{ hom := ofHom eMX.toLinearMap
                  inv := ofHom eMX.symm.toLinearMap
                  hom_inv_id := by
                    apply ccExt; apply lmExt; intro x
                    exact eMX.symm_apply_apply x
                  inv_hom_id := by
                    apply ccExt; apply lmExt; intro x
                    exact eMX.apply_symm_apply x }⟩⟩⟩
  have _iEq : H.IsEquivalence :=
    { full := hH_full, faithful := hH_faith, essSurj := hH_ess }
  exact ⟨H.asEquivalence, hH_lin⟩
structure TransportMod {B C : Type} [Ring B] [Ring C] [Algebra K B] [Algebra K C]
    (e : B ≃ₐ[K] C) (M : Type) where
  val : M
namespace TransportMod
lemma ext {B C : Type} [Ring B] [Ring C] [Algebra K B] [Algebra K C]
    {e : B ≃ₐ[K] C} {M : Type} {x y : TransportMod e M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
instance {B C : Type} [Ring B] [Ring C] [Algebra K B] [Algebra K C]
    (e : B ≃ₐ[K] C) (M : Type) [ACG M] : ACG (TransportMod e M) :=
  Equiv.addCommGroup ⟨TransportMod.val, TransportMod.mk, fun _ => rfl, fun _ => rfl⟩
instance {B C : Type} [Ring B] [Ring C] [Algebra K B] [Algebra K C]
    (e : B ≃ₐ[K] C) (M : Type) [ACG M] [Module C M] :
    Module B (TransportMod e M) where
  smul b x := ⟨e b • x.val⟩
  one_smul x := by apply ext; change e 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul b1 b2 x := by
    apply ext; change e (b1 * b2) • x.val = e b1 • (e b2 • x.val); rw [map_mul, mul_smul]
  smul_zero b := by apply ext; change e b • (0 : M) = 0; rw [smul_zero]
  smul_add b x y := by
    apply ext; change e b • (x.val + y.val) = e b • x.val + e b • y.val; rw [smul_add]
  add_smul b1 b2 x := by
    apply ext; change e (b1 + b2) • x.val = e b1 • x.val + e b2 • x.val; rw [map_add, add_smul]
  zero_smul x := by apply ext; change e 0 • x.val = 0; rw [map_zero, zero_smul]
instance {B C : Type} [Ring B] [Ring C] [Algebra K B] [Algebra K C]
    (e : B ≃ₐ[K] C) (M : Type) [ACG M] [Module C M] [MFin C M] :
    MFin B (TransportMod e M) := by
  classical
  rcases Module.Finite.fg_top (R := C) (M := M) with ⟨S, hS⟩
  let fmk : M → TransportMod e M := TransportMod.mk
  refine ⟨⟨S.image fmk, ?_⟩⟩
  rw [eq_top_iff]; intro x _
  have hx : x.val ∈ Submodule.span C (S : Set M) := by rw [hS]; trivial
  have hmem : ∀ m : M, m ∈ Submodule.span C (S : Set M) →
      (⟨m⟩ : TransportMod e M) ∈ Submodule.span B ((S.image fmk : Finset _) : Set _) := by
    intro m hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro s hs
      exact Submodule.subset_span (by simpa [fmk] using Finset.mem_image_of_mem fmk hs)
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have hce : c • a = (e (e.symm c)) • a := by rw [e.apply_symm_apply]
      have : (⟨c • a⟩ : TransportMod e M) = e.symm c • (⟨a⟩ : TransportMod e M) := by
        apply ext; exact hce
      rw [this]
      exact Submodule.smul_mem _ (e.symm c) ha
  exact hmem x.val hx
end TransportMod
lemma isMoritaEquiv_of_algEquiv {A B C : Type} [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] [Ring C] [Algebra K C]
    (hAC : IsMoritaEquiv K A C) (e : B ≃ₐ[K] C) : IsMoritaEquiv K A B := by
  rcases hAC with ⟨eqAC, hlinAC⟩
  let F : FG0 C ⥤ FG0 B :=
    { obj := fun X => fgOf B (TransportMod e X.obj)
      map := fun {X Y} f =>
        ofHom (V := fgOf B (TransportMod e X.obj))
          (W := fgOf B (TransportMod e Y.obj))
          { toFun := fun x => ⟨f.hom.hom x.val⟩
            map_add' := fun x y => by apply TransportMod.ext; exact f.hom.hom.map_add x.val y.val
            map_smul' := fun b x => by
              apply TransportMod.ext; exact f.hom.hom.map_smul (e b) x.val }
      map_id := fun _ => by apply ccExt; apply lmExt; intro x; rfl
      map_comp := fun _ _ => by apply ccExt; apply lmExt; intro x; rfl }
  let G : FG0 B ⥤ FG0 C :=
    { obj := fun X => fgOf C (TransportMod e.symm X.obj)
      map := fun {X Y} f =>
        ofHom (V := fgOf C (TransportMod e.symm X.obj))
          (W := fgOf C (TransportMod e.symm Y.obj))
          { toFun := fun x => ⟨f.hom.hom x.val⟩
            map_add' := fun x y => by apply TransportMod.ext; exact f.hom.hom.map_add x.val y.val
            map_smul' := fun c x => by
              apply TransportMod.ext; exact f.hom.hom.map_smul (e.symm c) x.val }
      map_id := fun _ => by apply ccExt; apply lmExt; intro x; rfl
      map_comp := fun _ _ => by apply ccExt; apply lmExt; intro x; rfl }
  let eqCB : FG0 C ≌ FG0 B :=
    { functor := F
      inverse := G
      unitIso := NatIso.ofComponents (fun X =>
        { hom := ofHom (V := X) (W := G.obj (F.obj X))
            { toFun := fun x => ⟨⟨x⟩⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun c x => by
                apply TransportMod.ext; apply TransportMod.ext
                change c • x = e (e.symm c) • x
                rw [e.apply_symm_apply] }
          inv := ofHom (V := G.obj (F.obj X)) (W := X)
            { toFun := fun x => x.val.val
              map_add' := fun _ _ => rfl
              map_smul' := fun c x => by
                change e (e.symm c) • x.val.val = c • x.val.val
                rw [e.apply_symm_apply] }
          hom_inv_id := by apply ccExt; apply lmExt; intro x; rfl
          inv_hom_id := by apply ccExt; apply lmExt; intro x; rfl })
        (fun f => by apply ccExt; apply lmExt; intro x; rfl)
      counitIso := NatIso.ofComponents (fun X =>
        { hom := ofHom (V := F.obj (G.obj X)) (W := X)
            { toFun := fun x => x.val.val
              map_add' := fun _ _ => rfl
              map_smul' := fun b x => by
                change e.symm (e b) • x.val.val = b • x.val.val
                rw [e.symm_apply_apply] }
          inv := ofHom (V := X) (W := F.obj (G.obj X))
            { toFun := fun x => ⟨⟨x⟩⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun b x => by
                apply TransportMod.ext; apply TransportMod.ext
                change b • x = e.symm (e b) • x
                rw [e.symm_apply_apply] }
          hom_inv_id := by apply ccExt; apply lmExt; intro x; rfl
          inv_hom_id := by apply ccExt; apply lmExt; intro x; rfl })
        (fun f => by apply ccExt; apply lmExt; intro x; rfl) }
  have hlinCB : eqCB.functor.Linear K :=
    { map_smul := fun {X Y} f c => by
        apply ccExt; apply lmExt; intro x; apply TransportMod.ext
        change algebraMap K C c • f.hom.hom x.val = e (algebraMap K B c) • f.hom.hom x.val
        rw [e.commutes] }
  refine ⟨eqAC.trans eqCB, ?_⟩
  exact { map_smul := fun {X Y} f c => by
            change eqCB.functor.map (eqAC.functor.map (c • f)) =
              c • eqCB.functor.map (eqAC.functor.map f)
            rw [hlinAC.map_smul, hlinCB.map_smul] }
end StageD
namespace StageD2
open CategoryTheory OMA.S_mo_328768
variable {K : Type} [Field K]
scoped instance endOpAlgebra {A : Type} [Ring A] [Algebra K A] (P : Type)
    [ACG P] [Module A P] : Algebra K (Module.End A P)ᵐᵒᵖ :=
  RingHom.toAlgebra'
    { toFun := fun c => MulOpposite.op
        { toFun := fun p => algebraMap K A c • p
          map_add' := fun x y => smul_add _ x y
          map_smul' := fun a x => by
            simp only [RingHom.id_apply]
            rw [← mul_smul, ← mul_smul, Algebra.commutes] }
      map_one' := by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A 1 • p = p; rw [map_one, one_smul]
      map_mul' := fun c1 c2 => by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A (c1 * c2) • p = algebraMap K A c2 • (algebraMap K A c1 • p)
        rw [mul_comm, map_mul, mul_smul]
      map_zero' := by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A 0 • p = 0; rw [map_zero, zero_smul]
      map_add' := fun c1 c2 => by
        apply MulOpposite.unop_injective; ext p
        change algebraMap K A (c1 + c2) • p = algebraMap K A c1 • p + algebraMap K A c2 • p
        rw [map_add, add_smul] }
    fun c φ => by
      apply MulOpposite.unop_injective; ext p
      change (unop φ) (algebraMap K A c • p) = algebraMap K A c • (unop φ) p
      exact (unop φ).map_smul (algebraMap K A c) p
lemma mem_cyclicUpperTriangular_iff {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) K) :
    M ∈ CUT K n hn ↔
      M.BlockTriangular id ∧
      M ⟨0, by omega⟩ ⟨0, by omega⟩ = M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  simp only [CUT, Subalgebra.mem_map, AlgHom.mem_equalizer]
  constructor
  · rintro ⟨⟨N, hN⟩, hdiag, rfl⟩; exact ⟨hN, hdiag⟩
  · rintro ⟨hbt, hdiag⟩; exact ⟨⟨M, hbt⟩, hdiag, rfl⟩
lemma scalar_zero_of_smul_eq_zero {A M : Type} [Ring A] [Algebra K A] [ACG M]
    [Module A M] {c : K} {x : M} (hx : x ≠ 0) (h : algebraMap K A c • x = 0) : c = 0 := by
  by_contra hc
  apply hx
  calc x = (1 : A) • x := (one_smul A x).symm
    _ = algebraMap K A (c⁻¹ * c) • x := by rw [inv_mul_cancel₀ hc, map_one]
    _ = algebraMap K A c⁻¹ • (algebraMap K A c • x) := by rw [map_mul, mul_smul]
    _ = 0 := by rw [h, smul_zero]
noncomputable def algEquiv_upperTriangular_of_chain {A : Type} [Ring A] [Algebra K A]
    (n : ℕ) (Q : Fin n → FG0 A)
    (ι : ∀ (i j : Fin n), i ≤ j → (Q i).obj →ₗ[A] (Q j).obj)
    (hι_id : ∀ i : Fin n, ι i i le_rfl = LinearMap.id)
    (hι_comp : ∀ (i j l : Fin n) (hij : i ≤ j) (hjl : j ≤ l),
      (ι j l hjl).comp (ι i j hij) = ι i l (hij.trans hjl))
    (hι_ne : ∀ (i j : Fin n) (hij : i ≤ j), ι i j hij ≠ 0)
    (hhom_gt : ∀ (i j : Fin n), j < i → ∀ f : (Q i).obj →ₗ[A] (Q j).obj, f = 0)
    (hhom_le : ∀ (i j : Fin n) (hij : i ≤ j) (f : (Q i).obj →ₗ[A] (Q j).obj),
      ∃ c : K, ∀ x, f x = algebraMap K A c • ι i j hij x) :
    UT K n ≃ₐ[K] (Module.End A ((i : Fin n) → (Q i).obj))ᵐᵒᵖ := by
  classical
  let P := (i : Fin n) → (Q i).obj
  let T : UT K n → Module.End A P := fun M =>
    { toFun := fun v j => ∑ i : Fin n, if h : i ≤ j then
        algebraMap K A (M.1 i j) • ι i j h (v i) else 0
      map_add' := fun u v => by
        funext j
        change (∑ i : Fin n, if h : i ≤ j then
            algebraMap K A (M.1 i j) • ι i j h ((u + v) i) else 0) =
          (∑ i : Fin n, if h : i ≤ j then algebraMap K A (M.1 i j) • ι i j h (u i) else 0) +
          (∑ i : Fin n, if h : i ≤ j then algebraMap K A (M.1 i j) • ι i j h (v i) else 0)
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [Pi.add_apply, map_add, smul_add]
        · simp
      map_smul' := fun a v => by
        funext j
        change (∑ i : Fin n, if h : i ≤ j then
            algebraMap K A (M.1 i j) • ι i j h ((a • v) i) else 0) =
          a • ∑ i : Fin n, if h : i ≤ j then algebraMap K A (M.1 i j) • ι i j h (v i) else 0
        rw [Finset.smul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [Pi.smul_apply, map_smul, ← mul_smul, ← mul_smul, Algebra.commutes]
        · simp }
  let Φ : UT K n →ₐ[K] (Module.End A P)ᵐᵒᵖ :=
    { toFun := fun M => MulOpposite.op (T M)
      map_one' := by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext j
        change ∑ i : Fin n, (if h : i ≤ j then
          algebraMap K A ((1 : Matrix (Fin n) (Fin n) K) i j) • ι i j h (v i) else 0) = v j
        rw [sum_eq_single j]
        · simp [hι_id]
        · intro i _ hij; split_ifs with h
          · rw [Matrix.one_apply_ne hij, map_zero, zero_smul]
          · rfl
        · intro hj; exact (hj (mem_univ j)).elim
      map_mul' := fun M N => by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext l
        change (T (M * N) v) l = (T N (T M v)) l
        dsimp [T]
        have hR : (∑ j : Fin n, if hjl : j ≤ l then
            algebraMap K A (N.1 j l) • ι j l hjl
              (∑ i : Fin n, if hij : i ≤ j then algebraMap K A (M.1 i j) • ι i j hij (v i) else 0)
            else 0) =
            ∑ j : Fin n, ∑ i : Fin n,
              if h : i ≤ j ∧ j ≤ l then
                algebraMap K A (M.1 i j * N.1 j l) • ι i l (h.1.trans h.2) (v i) else 0 := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hjl : j ≤ l
          · simp only [hjl, dite_true, map_sum, Finset.smul_sum]
            refine sum_congr rfl fun i _ => ?_
            by_cases hij : i ≤ j
            · simp only [hij, and_self, dite_true, map_smul, ← mul_smul, ← map_mul,
                mul_comm (N.1 j l)]
              rw [show ι j l hjl (ι i j hij (v i)) = ι i l (hij.trans hjl) (v i) from
                lmCF (hι_comp i j l hij hjl) (v i)]
            · simp [hij]
          · simp [hjl]
        rw [hR, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        by_cases hil : i ≤ l
        · rw [dif_pos hil]
          change algebraMap K A ((M.1 * N.1) i l) • ι i l hil (v i) = _
          rw [mMul, map_sum, Finset.sum_smul]
          refine sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · by_cases hjl : j ≤ l
            · simp [hij, hjl]
            · have hlj : l < j := lt_of_not_ge hjl
              simp [hjl, N.2 hlj]
          · have hji : j < i := lt_of_not_ge hij
            simp [hij, M.2 hji]
        · rw [dif_neg hil]
          symm; rw [Finset.sum_eq_zero]; intro j _
          have hfalse : ¬(i ≤ j ∧ j ≤ l) := fun h => hil (h.1.trans h.2)
          simp [hfalse]
      map_zero' := by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext j
        change ∑ i : Fin n, (if h : i ≤ j then algebraMap K A (0 : K) • ι i j h (v i) else 0) = 0
        rw [Finset.sum_eq_zero]; intro i _; split_ifs <;> simp
      map_add' := fun M N => by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext j
        change ∑ i : Fin n, (if h : i ≤ j then
            algebraMap K A (M.1 i j + N.1 i j) • ι i j h (v i) else 0) =
          (∑ i : Fin n, if h : i ≤ j then algebraMap K A (M.1 i j) • ι i j h (v i) else 0) +
          (∑ i : Fin n, if h : i ≤ j then algebraMap K A (N.1 i j) • ι i j h (v i) else 0)
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [map_add, add_smul]
        · simp
      commutes' := fun c => by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext j
        change ∑ i : Fin n, (if h : i ≤ j then
            algebraMap K A ((algebraMap K (Matrix (Fin n) (Fin n) K) c) i j) • ι i j h (v i)
            else 0) = algebraMap K A c • v j
        rw [sum_eq_single j]
        · simp [Matrix.algebraMap_eq_diagonal, hι_id]
        · intro i _ hij; split_ifs with h
          · simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne _ hij]
          · rfl
        · intro hj; exact (hj (mem_univ j)).elim }
  have hΦ_inj : fInj Φ := by
    intro M1 M2 hM
    have hdiff : Φ (M1 - M2) = 0 := by rw [map_sub, hM, sub_self]
    have h0 : M1 - M2 = 0 := by
      apply Subtype.ext; ext i j
      change (M1 - M2).1 i j = 0
      by_cases hij : i ≤ j
      · have hex : ∃ x : (Q i).obj, ι i j hij x ≠ 0 := by
          by_contra hall; apply hι_ne i j hij; ext x
          by_contra hx; exact hall ⟨x, hx⟩
        rcases hex with ⟨x, hx⟩
        have hT := congrArg (fun φ => (unop φ (Pi.single (M := fun k => (Q k).obj) i x)) j) hdiff
        change (∑ i' : Fin n, if h : i' ≤ j then
          algebraMap K A ((M1 - M2).1 i' j) • ι i' j h (Pi.single (M := fun k => (Q k).obj) i x i')
          else 0) = 0 at hT
        rw [sum_eq_single i] at hT
        · simp only [hij, dite_true, Pi.single_eq_same] at hT
          exact scalar_zero_of_smul_eq_zero hx hT
        · intro i' _ hi'
          split_ifs with h
          · rw [Pi.single_eq_of_ne hi', map_zero, smul_zero]
          · rfl
        · intro hi; exact (hi (mem_univ i)).elim
      · exact (M1 - M2).2 (lt_of_not_ge hij)
    exact sub_eq_zero.mp h0
  have hΦ_surj : Surjective Φ := by
    intro ψop
    let ψ : Module.End A P := unop ψop
    let ψij : ∀ i j : Fin n, (Q i).obj →ₗ[A] (Q j).obj := fun i j =>
      (proj j).comp (ψ.comp (single A (fun k => (Q k).obj) i))
    let Mmat : Matrix (Fin n) (Fin n) K := fun i j =>
      if h : i ≤ j then (hhom_le i j h (ψij i j)).choose else 0
    have hMbt : Mmat.BlockTriangular id := by
      intro i j hji; change j < i at hji; dsimp [Mmat]; rw [dif_neg (not_le_of_gt hji)]
    refine ⟨⟨Mmat, hMbt⟩, ?_⟩
    apply MulOpposite.unop_injective; apply lmExt; intro v; funext j
    change (T ⟨Mmat, hMbt⟩ v) j = (ψ v) j
    have hv : v = ∑ i : Fin n, single A (fun k => (Q k).obj) i (v i) := by
      ext k; simp [Finset.sum_apply]
    conv_rhs => rw [hv, map_sum, Finset.sum_apply]
    dsimp [T]
    refine sum_congr rfl fun i _ => ?_
    by_cases hij : i ≤ j
    · simp only [hij, dite_true, Mmat]
      exact ((hhom_le i j hij (ψij i j)).choose_spec (v i)).symm
    · rw [dif_neg hij]
      have hji : j < i := lt_of_not_ge hij
      exact (lmCF (hhom_gt i j hji (ψij i j)) (v i)).symm
  exact AlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
noncomputable def algEquiv_cyclicUpperTriangular_of_chain {A : Type} [Ring A] [Algebra K A]
    (n : ℕ) (hn : 2 ≤ n) (P : Fin (n - 1) → FG0 A)
    (ι : ∀ (a b : Fin (n - 1)), a ≤ b → (P a).obj →ₗ[A] (P b).obj)
    (hι_id : ∀ a : Fin (n - 1), ι a a le_rfl = LinearMap.id)
    (hι_comp : ∀ (a b c : Fin (n - 1)) (hab : a ≤ b) (hbc : b ≤ c),
      (ι b c hbc).comp (ι a b hab) = ι a c (hab.trans hbc))
    (hι_inj : ∀ (a b : Fin (n - 1)) (hab : a ≤ b), fInj (ι a b hab))
    (hι_ne : ∀ (a b : Fin (n - 1)) (hab : a ≤ b), ι a b hab ≠ 0)
    (α : (P ⟨n - 2, by omega⟩).obj →ₗ[A] (P ⟨0, by omega⟩).obj)
    (hα_ne : α ≠ 0)
    (hα_kill_ι : ∀ (a : Fin (n - 1)) (ha : a.val < n - 2),
      α.comp (ι a ⟨n - 2, by omega⟩ (by change a.val ≤ n - 2; omega)) = 0)
    (hα_kill_α : α.comp ((ι ⟨0, by omega⟩ ⟨n - 2, by omega⟩ (Nat.zero_le _)).comp α) = 0)
    (hhom_le : ∀ (a b : Fin (n - 1)) (hab : a ≤ b), ¬(a.val = n - 2 ∧ b.val = n - 2) →
      ∀ f : (P a).obj →ₗ[A] (P b).obj, ∃ c : K, ∀ x, f x = algebraMap K A c • ι a b hab x)
    (hhom_gt : ∀ (a b : Fin (n - 1)), b < a → a.val < n - 2 →
      ∀ f : (P a).obj →ₗ[A] (P b).obj, f = 0)
    (hhom_top_lt : ∀ (b : Fin (n - 1)), b.val < n - 2 →
      ∀ f : (P ⟨n - 2, by omega⟩).obj →ₗ[A] (P b).obj,
      ∃ c : K, ∀ x, f x = algebraMap K A c • ι ⟨0, by omega⟩ b (Nat.zero_le b.val) (α x))
    (hhom_top_top : ∀ f : Module.End A (P ⟨n - 2, by omega⟩).obj,
      ∃ c1 c2 : K, ∀ x, f x = algebraMap K A c1 • x +
        algebraMap K A c2 • ι ⟨0, by omega⟩ ⟨n - 2, _⟩ (Nat.zero_le _) (α x)) :
    CUT K n hn ≃ₐ[K] (Module.End A ((b : Fin (n - 1)) → (P b).obj))ᵐᵒᵖ := by
  classical
  let m := n - 1
  let b0 : Fin m := ⟨0, by omega⟩
  let bTop : Fin m := ⟨n - 2, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let iTop : Fin n := ⟨n - 1, by omega⟩
  let s : Fin m → Fin n := fun b => ⟨b.val + 1, by omega⟩
  let Q := (b : Fin m) → (P b).obj
  let T : CUT K n hn → Module.End A Q := fun M =>
    { toFun := fun v b =>
        (∑ a : Fin m, if h : a ≤ b then
          algebraMap K A (M.1 (s a) (s b)) • ι a b h (v a) else 0) +
        algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop))
      map_add' := fun u v => by
        funext b
        change ((∑ a : Fin m, if h : a ≤ b then
            algebraMap K A (M.1 (s a) (s b)) • ι a b h ((u + v) a) else 0) +
          algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α ((u + v) bTop))) =
          ((∑ a : Fin m,
              if h : a ≤ b then algebraMap K A (M.1 (s a) (s b)) • ι a b h (u a) else 0) +
            algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (u bTop))) +
          ((∑ a : Fin m,
              if h : a ≤ b then algebraMap K A (M.1 (s a) (s b)) • ι a b h (v a) else 0) +
            algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)))
        have hsum : (∑ a : Fin m, if h : a ≤ b then
            algebraMap K A (M.1 (s a) (s b)) • ι a b h ((u + v) a) else 0) =
            (∑ a : Fin m,
              if h : a ≤ b then algebraMap K A (M.1 (s a) (s b)) • ι a b h (u a) else 0) +
            (∑ a : Fin m,
              if h : a ≤ b then algebraMap K A (M.1 (s a) (s b)) • ι a b h (v a) else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rw [Pi.add_apply, map_add, smul_add]
          · simp
        rw [hsum, Pi.add_apply, map_add, map_add, smul_add]; abel
      map_smul' := fun r v => by
        funext b
        change ((∑ a : Fin m, if h : a ≤ b then
            algebraMap K A (M.1 (s a) (s b)) • ι a b h ((r • v) a) else 0) +
          algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α ((r • v) bTop))) =
          r • ((∑ a : Fin m, if h : a ≤ b then
              algebraMap K A (M.1 (s a) (s b)) • ι a b h (v a) else 0) +
            algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)))
        rw [smul_add, Finset.smul_sum]
        congr 1
        · refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rw [Pi.smul_apply, map_smul, ← mul_smul, ← mul_smul, Algebra.commutes]
          · simp
        · rw [Pi.smul_apply, map_smul, map_smul, ← mul_smul, ← mul_smul, Algebra.commutes] }
  let Φ : CUT K n hn →ₐ[K] (Module.End A Q)ᵐᵒᵖ :=
    { toFun := fun M => MulOpposite.op (T M)
      map_one' := by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext b
        change (∑ a : Fin m, if h : a ≤ b then
            algebraMap K A ((1 : Matrix (Fin n) (Fin n) K) (s a) (s b)) • ι a b h (v a) else 0) +
          algebraMap K A ((1 : Matrix (Fin n) (Fin n) K) i0 (s b)) •
            ι b0 b (Nat.zero_le b.val) (α (v bTop)) = v b
        have h0sb : i0 ≠ s b := by
          intro h; have := congrArg Fin.val h; dsimp [i0, s] at this; omega
        rw [Matrix.one_apply_ne h0sb, map_zero, zero_smul, add_zero, sum_eq_single b]
        · simp [hι_id]
        · intro a _ hab
          split_ifs with h
          · have hne : s a ≠ s b := fun heq => hab (Fin.ext (by
              have := congrArg Fin.val heq; dsimp [s] at this; omega))
            rw [Matrix.one_apply_ne hne, map_zero, zero_smul]
          · rfl
        · intro hb; exact (hb (mem_univ b)).elim
      map_mul' := fun M N => by
        have hM := (mem_cyclicUpperTriangular_iff hn M.1).mp M.2
        have hN := (mem_cyclicUpperTriangular_iff hn N.1).mp N.2
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext c
        change (T (M * N) v) c = (T N (T M v)) c
        have hα_TM : α ((T M v) bTop) = algebraMap K A (M.1 i0 i0) • α (v bTop) := by
          dsimp [T]
          rw [map_add, map_sum, map_smul]
          have hkill2 : α (ι b0 bTop (Nat.zero_le _) (α (v bTop))) = 0 :=
            lmCF hα_kill_α (v bTop)
          rw [hkill2, smul_zero, add_zero, sum_eq_single bTop]
          · have hsTop : s bTop = iTop := Fin.ext (by dsimp [s, bTop, iTop]; omega)
            simp only [le_rfl, dite_true, hι_id, LinearMap.id_apply, map_smul, hsTop]
            rw [← hM.2]
          · intro a _ haTop
            have halt : a.val < n - 2 := by
              have hne : a.val ≠ n - 2 := fun h => haTop (Fin.ext h)
              have hlt : a.val < n - 1 := a.isLt; omega
            have hale : a ≤ bTop := by change a.val ≤ n - 2; omega
            rw [dif_pos hale, map_smul]
            have hkill1 : α (ι a bTop hale (v a)) = 0 :=
              lmCF (hα_kill_ι a halt) (v a)
            rw [hkill1, smul_zero]
          · intro h; exact (h (mem_univ _)).elim
        have hTN : ∀ w : Q, (T N w) c =
            (∑ b : Fin m, if hbc : b ≤ c then
              algebraMap K A (N.1 (s b) (s c)) • ι b c hbc (w b) else 0) +
            algebraMap K A (N.1 i0 (s c)) • ι b0 c (Nat.zero_le c.val) (α (w bTop)) :=
          fun _ => rfl
        rw [hTN (T M v), hα_TM]
        change (∑ a : Fin m, if hac : a ≤ c then
            algebraMap K A ((M * N).1 (s a) (s c)) • ι a c hac (v a) else 0) +
          algebraMap K A ((M * N).1 i0 (s c)) • ι b0 c (Nat.zero_le c.val) (α (v bTop)) = _
        have hpart1 : (∑ b : Fin m, if hbc : b ≤ c then
            algebraMap K A (N.1 (s b) (s c)) • ι b c hbc
              ((∑ a : Fin m, if hab : a ≤ b then
                  algebraMap K A (M.1 (s a) (s b)) • ι a b hab (v a) else 0) +
                algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)))
            else 0) =
            (∑ a : Fin m, if hac : a ≤ c then
              algebraMap K A (∑ b : Fin m, M.1 (s a) (s b) * N.1 (s b) (s c)) • ι a c hac (v a)
              else 0) +
            algebraMap K A (∑ b : Fin m, M.1 i0 (s b) * N.1 (s b) (s c)) •
              ι b0 c (Nat.zero_le c.val) (α (v bTop)) := by
          have hsplit : (∑ b : Fin m, if hbc : b ≤ c then
              algebraMap K A (N.1 (s b) (s c)) • ι b c hbc
                ((∑ a : Fin m, if hab : a ≤ b then
                    algebraMap K A (M.1 (s a) (s b)) • ι a b hab (v a) else 0) +
                  algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)))
              else 0) =
              (∑ b : Fin m, if hbc : b ≤ c then
                algebraMap K A (N.1 (s b) (s c)) • ι b c hbc
                  (∑ a : Fin m, if hab : a ≤ b then
                    algebraMap K A (M.1 (s a) (s b)) • ι a b hab (v a) else 0) else 0) +
              (∑ b : Fin m, if hbc : b ≤ c then
                algebraMap K A (M.1 i0 (s b) * N.1 (s b) (s c)) •
                  ι b0 c (Nat.zero_le c.val) (α (v bTop)) else 0) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun b _ => ?_
            by_cases hbc : b ≤ c
            · simp only [hbc, dite_true, map_add, smul_add, map_smul, ← mul_smul, ← map_mul,
                mul_comm (N.1 (s b) (s c))]
              rw [show ι b c hbc (ι b0 b (Nat.zero_le b.val) (α (v bTop))) =
                ι b0 c (Nat.zero_le c.val) (α (v bTop)) from
                lmCF (hι_comp b0 b c (Nat.zero_le b.val) hbc) (α (v bTop))]
            · simp [hbc]
          rw [hsplit]
          congr 1
          · have h1 : (∑ b : Fin m, if hbc : b ≤ c then
                algebraMap K A (N.1 (s b) (s c)) • ι b c hbc
                  (∑ a : Fin m, if hab : a ≤ b then
                    algebraMap K A (M.1 (s a) (s b)) • ι a b hab (v a) else 0) else 0) =
                ∑ b : Fin m, ∑ a : Fin m, if h : a ≤ b ∧ b ≤ c then
                  algebraMap K A (M.1 (s a) (s b) * N.1 (s b) (s c)) •
                    ι a c (h.1.trans h.2) (v a) else 0 := by
              refine sum_congr rfl fun b _ => ?_
              by_cases hbc : b ≤ c
              · simp only [hbc, dite_true, map_sum, Finset.smul_sum]
                refine sum_congr rfl fun a _ => ?_
                by_cases hab : a ≤ b
                · simp only [hab, and_self, dite_true, map_smul, ← mul_smul, ← map_mul,
                    mul_comm (N.1 (s b) (s c))]
                  rw [show ι b c hbc (ι a b hab (v a)) = ι a c (hab.trans hbc) (v a) from
                    lmCF (hι_comp a b c hab hbc) (v a)]
                · simp [hab]
              · simp [hbc]
            rw [h1, sum_comm]
            refine sum_congr rfl fun a _ => ?_
            by_cases hac : a ≤ c
            · rw [dif_pos hac, map_sum, Finset.sum_smul]
              refine sum_congr rfl fun b _ => ?_
              by_cases hab : a ≤ b
              · by_cases hbc : b ≤ c
                · simp [hab, hbc]
                · have hcb : s c < s b := by
                    change c.val + 1 < b.val + 1; have : c < b := lt_of_not_ge hbc; omega
                  rw [dif_neg (fun h => hbc h.2), hN.1 hcb, mul_zero, map_zero, zero_smul]
              · have hba : s b < s a := by
                  change b.val + 1 < a.val + 1; have : b < a := lt_of_not_ge hab; omega
                rw [dif_neg (fun h => hab h.1), hM.1 hba, zero_mul, map_zero, zero_smul]
            · rw [dif_neg hac]; rw [Finset.sum_eq_zero]; intro b _
              have hfalse : ¬(a ≤ b ∧ b ≤ c) := fun h => hac (h.1.trans h.2)
              simp [hfalse]
          · rw [map_sum, Finset.sum_smul]
            refine sum_congr rfl fun b _ => ?_
            by_cases hbc : b ≤ c
            · simp [hbc]
            · have hcb : s c < s b := by
                change c.val + 1 < b.val + 1; have : c < b := lt_of_not_ge hbc; omega
              rw [dif_neg hbc, hN.1 hcb, mul_zero, map_zero, zero_smul]
        have hTM : ∀ b : Fin m, (T M v) b =
            (∑ a : Fin m, if hab : a ≤ b then
                algebraMap K A (M.1 (s a) (s b)) • ι a b hab (v a) else 0) +
              algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)) :=
          fun _ => rfl
        simp_rw [hTM]
        rw [hpart1, add_assoc]
        have hsum_fin : ∀ g : Fin n → K, (∑ k : Fin n, g k) = g i0 + ∑ b : Fin m, g (s b) := by
          intro g
          have h0_in : i0 ∈ (Finset.univ : Finset (Fin n)) := mem_univ i0
          rw [← Finset.add_sum_erase _ _ h0_in]
          congr 1
          let e : Fin m ↪ Fin n :=
            ⟨s, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [s] at this; omega)⟩
          have hset : Finset.univ.erase i0 = Finset.univ.map e := by
            ext k
            simp only [Finset.mem_erase, mem_univ, and_true, Finset.mem_map, true_and]
            constructor
            · intro hk
              have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
              refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
              apply Fin.ext; change k.val - 1 + 1 = k.val; omega
            · rintro ⟨b, rfl⟩
              intro h; have hv := congrArg Fin.val h; change b.val + 1 = 0 at hv; omega
          rw [hset, Finset.sum_map]
          rfl
        congr 1
        · refine sum_congr rfl fun a _ => ?_
          split_ifs with hac
          · congr 2
            change (M.1 * N.1) (s a) (s c) = _
            rw [mMul, hsum_fin]
            have h0a : i0 < s a := by change 0 < a.val + 1; omega
            rw [hM.1 h0a, zero_mul, zero_add]
          · rfl
        · rw [map_smul, ← mul_smul, ← map_mul, mul_comm (N.1 i0 (s c)), ← add_smul, ← map_add,
            add_comm]
          congr 2
          change (M.1 * N.1) i0 (s c) = _
          rw [mMul, hsum_fin]
      map_zero' := by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext b
        change (∑ a : Fin m, if h : a ≤ b then algebraMap K A (0 : K) • ι a b h (v a) else 0) +
          algebraMap K A (0 : K) • ι b0 b (Nat.zero_le b.val) (α (v bTop)) = 0
        simp
      map_add' := fun M N => by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext b
        change (∑ a : Fin m, if h : a ≤ b then
            algebraMap K A (M.1 (s a) (s b) + N.1 (s a) (s b)) • ι a b h (v a) else 0) +
          algebraMap K A (M.1 i0 (s b) + N.1 i0 (s b)) •
            ι b0 b (Nat.zero_le b.val) (α (v bTop)) =
          ((∑ a : Fin m, if h : a ≤ b then
              algebraMap K A (M.1 (s a) (s b)) • ι a b h (v a) else 0) +
            algebraMap K A (M.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop))) +
          ((∑ a : Fin m, if h : a ≤ b then
              algebraMap K A (N.1 (s a) (s b)) • ι a b h (v a) else 0) +
            algebraMap K A (N.1 i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)))
        have hsum : (∑ a : Fin m, if h : a ≤ b then
            algebraMap K A (M.1 (s a) (s b) + N.1 (s a) (s b)) • ι a b h (v a) else 0) =
            (∑ a : Fin m, if h : a ≤ b then
              algebraMap K A (M.1 (s a) (s b)) • ι a b h (v a) else 0) +
            (∑ a : Fin m, if h : a ≤ b then
              algebraMap K A (N.1 (s a) (s b)) • ι a b h (v a) else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rw [map_add, add_smul]
          · simp
        rw [hsum, map_add, add_smul]; abel
      commutes' := fun c => by
        apply MulOpposite.unop_injective; apply lmExt; intro v; funext b
        change (∑ a : Fin m, if h : a ≤ b then
            algebraMap K A ((algebraMap K (Matrix (Fin n) (Fin n) K) c) (s a) (s b)) •
              ι a b h (v a) else 0) +
          algebraMap K A ((algebraMap K (Matrix (Fin n) (Fin n) K) c) i0 (s b)) •
            ι b0 b (Nat.zero_le b.val) (α (v bTop)) = algebraMap K A c • v b
        have h0sb : i0 ≠ s b := by
          intro h; have := congrArg Fin.val h; dsimp [i0, s] at this; omega
        rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne _ h0sb, map_zero, zero_smul,
          add_zero, sum_eq_single b]
        · simp [hι_id]
        · intro a _ hab
          split_ifs with h
          · have hne : s a ≠ s b := fun heq => hab (Fin.ext (by
              have := congrArg Fin.val heq; dsimp [s] at this; omega))
            simp [Matrix.diagonal_apply_ne _ hne]
          · rfl
        · intro hb; exact (hb (mem_univ b)).elim }
  have hΦ_inj : fInj Φ := by
    intro M1 M2 hM
    have hdiff : Φ (M1 - M2) = 0 := by rw [map_sub, hM, sub_self]
    let D := M1 - M2
    have hD := (mem_cyclicUpperTriangular_iff hn D.1).mp D.2
    have hα_x : ∃ x : (P bTop).obj, α x ≠ 0 := by
      by_contra hall; apply hα_ne; ext x
      by_contra hx; exact hall ⟨x, hx⟩
    rcases hα_x with ⟨xα, hxα⟩
    have hTop_zero : D.1 iTop iTop = 0 ∧ D.1 i0 iTop = 0 := by
      have hT := congrArg (fun φ => (unop φ (Pi.single bTop xα)) bTop) hdiff
      change (T D (Pi.single bTop xα)) bTop = 0 at hT
      dsimp [T] at hT
      rw [sum_eq_single bTop] at hT
      · have hsTop : s bTop = iTop := Fin.ext (by dsimp [s, bTop, iTop]; omega)
        simp only [le_rfl, dite_true, Pi.single_eq_same, hι_id, LinearMap.id_apply, hsTop] at hT
        have hαT := congrArg α hT
        rw [map_add, map_smul, map_smul, map_zero,
          show α (ι b0 bTop (Nat.zero_le _) (α xα)) = 0 from
            lmCF hα_kill_α xα, smul_zero, add_zero] at hαT
        have h1 : D.1 iTop iTop = 0 := scalar_zero_of_smul_eq_zero hxα hαT
        rw [h1, map_zero, zero_smul, zero_add] at hT
        have hι_ne0 : ι b0 bTop (Nat.zero_le _) (α xα) ≠ 0 := fun h0 =>
          hxα (hι_inj b0 bTop _ (h0.trans (map_zero _).symm))
        exact ⟨h1, scalar_zero_of_smul_eq_zero hι_ne0 hT⟩
      · intro a _ ha; split_ifs with h
        · rw [Pi.single_eq_of_ne ha, map_zero, smul_zero]
        · rfl
      · intro h; exact (h (mem_univ _)).elim
    have hD0 : D = 0 := by
      apply Subtype.ext; ext i j
      change D.1 i j = 0
      by_cases hij : i ≤ j
      · by_cases hi0 : i.val = 0
        · have hi : i = i0 := Fin.ext hi0
          rw [hi]
          by_cases hj0 : j.val = 0
          · have hj : j = i0 := Fin.ext hj0
            rw [hj, hD.2, hTop_zero.1]
          · by_cases hjn : j.val = n - 1
            · have hj : j = iTop := Fin.ext hjn
              rw [hj, hTop_zero.2]
            · let b : Fin m := ⟨j.val - 1, by omega⟩
              have hsb : s b = j := Fin.ext (by dsimp [s, b]; omega)
              have hb_lt : b < bTop := by change j.val - 1 < n - 2; omega
              have hT := congrArg (fun φ => (unop φ (Pi.single bTop xα)) b) hdiff
              change (T D (Pi.single bTop xα)) b = 0 at hT
              dsimp [T] at hT
              rw [Finset.sum_eq_zero] at hT
              · simp only [zero_add, Pi.single_eq_same, hsb] at hT
                have hι_ne0 : ι b0 b (Nat.zero_le _) (α xα) ≠ 0 := fun h0 =>
                  hxα (hι_inj b0 b _ (h0.trans (map_zero _).symm))
                exact scalar_zero_of_smul_eq_zero hι_ne0 hT
              · intro a _
                by_cases ha : a = bTop
                · rw [ha, dif_neg (not_le_of_gt hb_lt)]
                · split_ifs with h
                  · rw [Pi.single_eq_of_ne ha, map_zero, smul_zero]
                  · rfl
        · let a : Fin m := ⟨i.val - 1, by omega⟩
          let b : Fin m := ⟨j.val - 1, by omega⟩
          have hsa : s a = i := Fin.ext (by dsimp [s, a]; omega)
          have hsb : s b = j := Fin.ext (by dsimp [s, b]; omega)
          have hab : a ≤ b := by change i.val - 1 ≤ j.val - 1; have : i.val ≤ j.val := hij; omega
          by_cases haTop : a = bTop
          · have hbTop_eq : b = bTop := le_antisymm
              (by change b.val ≤ n - 2; have := b.isLt; omega) (haTop ▸ hab)
            have hi_eq : i = iTop := by
              rw [← hsa, haTop]; exact Fin.ext (by dsimp [s, bTop, iTop]; omega)
            have hj_eq : j = iTop := by
              rw [← hsb, hbTop_eq]; exact Fin.ext (by dsimp [s, bTop, iTop]; omega)
            rw [hi_eq, hj_eq, hTop_zero.1]
          · have hex : ∃ x : (P a).obj, ι a b hab x ≠ 0 := by
              by_contra hall; apply hι_ne a b hab; ext x
              by_contra hx; exact hall ⟨x, hx⟩
            rcases hex with ⟨x, hx⟩
            have hT := congrArg (fun φ => (unop φ (Pi.single a x)) b) hdiff
            change (T D (Pi.single a x)) b = 0 at hT
            dsimp [T] at hT
            rw [Pi.single_eq_of_ne (Ne.symm haTop), map_zero, map_zero, smul_zero, add_zero,
              sum_eq_single a] at hT
            · simp only [hab, dite_true, Pi.single_eq_same, hsa, hsb] at hT
              exact scalar_zero_of_smul_eq_zero hx hT
            · intro a' _ ha'
              split_ifs with h
              · rw [Pi.single_eq_of_ne ha', map_zero, smul_zero]
              · rfl
            · intro h; exact (h (mem_univ _)).elim
      · exact hD.1 (lt_of_not_ge hij)
    exact sub_eq_zero.mp hD0
  have hΦ_surj : Surjective Φ := by
    intro ψop
    let ψ : Module.End A Q := unop ψop
    let ψab : ∀ a b : Fin m, (P a).obj →ₗ[A] (P b).obj := fun a b =>
      (proj b).comp (ψ.comp (single A (fun k => (P k).obj) a))
    let cTop := hhom_top_top (ψab bTop bTop)
    let c1 : K := cTop.choose
    let c2 : K := cTop.choose_spec.choose
    have hcTop : ∀ x, ψab bTop bTop x =
        algebraMap K A c1 • x + algebraMap K A c2 • ι b0 bTop (Nat.zero_le _) (α x) :=
      cTop.choose_spec.choose_spec
    let Mmat : Matrix (Fin n) (Fin n) K := fun i j =>
      if hi : i.val = 0 then
        if hj : j.val = 0 then c1
        else if hjn : j.val < n - 1 then
          (hhom_top_lt ⟨j.val - 1, by omega⟩ (by dsimp; omega)
            (ψab bTop ⟨j.val - 1, by omega⟩)).choose
        else c2
      else if hle : i ≤ j then
        if htop : i.val = n - 1 ∧ j.val = n - 1 then c1
        else
          (hhom_le ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
            (by change i.val - 1 ≤ j.val - 1; have : i.val ≤ j.val := hle; omega)
            (by dsimp; omega) (ψab ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩)).choose
      else 0
    have hMmem : Mmat ∈ CUT K n hn := by
      rw [mem_cyclicUpperTriangular_iff]
      refine ⟨?_, ?_⟩
      · intro i j hji
        change j < i at hji
        have hi0 : i.val ≠ 0 := by
          intro h; have : j.val < i.val := hji; omega
        dsimp [Mmat]
        rw [dif_neg hi0, dif_neg (not_le_of_gt hji)]
      · dsimp [Mmat]
        have hne : (n - 1 : ℕ) ≠ 0 := by omega
        simp [hne]
    refine ⟨⟨Mmat, hMmem⟩, ?_⟩
    apply MulOpposite.unop_injective; apply lmExt; intro v; funext b
    change (T ⟨Mmat, hMmem⟩ v) b = (ψ v) b
    have hv : v = ∑ a : Fin m, single A (fun k => (P k).obj) a (v a) := by
      ext k; simp [Finset.sum_apply]
    conv_rhs => rw [hv, map_sum, Finset.sum_apply]
    have htop_in : bTop ∈ (Finset.univ : Finset (Fin m)) := mem_univ bTop
    rw [← Finset.add_sum_erase _ _ htop_in]
    dsimp [T]
    rw [← Finset.add_sum_erase _ _ htop_in, add_assoc]
    have hrest : (∑ a ∈ Finset.univ.erase bTop,
        if h : a ≤ b then algebraMap K A (Mmat (s a) (s b)) • ι a b h (v a) else 0) =
        ∑ a ∈ Finset.univ.erase bTop, ψab a b (v a) := by
      refine sum_congr rfl fun a ha => ?_
      have ha_ne : a ≠ bTop := (Finset.mem_erase.mp ha).1
      have ha_lt : a.val < n - 2 := by
        have hne : a.val ≠ n - 2 := fun h => ha_ne (Fin.ext h)
        have hlt : a.val < n - 1 := a.isLt; omega
      by_cases hab : a ≤ b
      · rw [dif_pos hab]
        have hs0 : (s a).val ≠ 0 := by dsimp [s]; omega
        have hsle : s a ≤ s b := by change a.val + 1 ≤ b.val + 1; have : a.val ≤ b.val := hab; omega
        have hstop : ¬((s a).val = n - 1 ∧ (s b).val = n - 1) := by dsimp [s]; omega
        have hMval : Mmat (s a) (s b) =
            (hhom_le a b hab (by omega) (ψab a b)).choose := by
          dsimp only [Mmat]
          rw [dif_neg hs0, dif_pos hsle, dif_neg hstop]
        rw [hMval]
        exact ((hhom_le a b hab (by omega) (ψab a b)).choose_spec (v a)).symm
      · rw [dif_neg hab]
        exact (lmCF (hhom_gt a b (lt_of_not_ge hab) ha_lt (ψab a b)) (v a)).symm
    have htop_term : (if h : bTop ≤ b then
        algebraMap K A (Mmat (s bTop) (s b)) • ι bTop b h (v bTop) else 0) +
        algebraMap K A (Mmat i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)) =
        ψab bTop b (v bTop) := by
      by_cases hb : b = bTop
      · subst hb
        have hs0 : (s bTop).val ≠ 0 := by dsimp [s]; omega
        have hsbTop : (s bTop).val = n - 1 := by dsimp [s, bTop]; omega
        have hM1 : Mmat (s bTop) (s bTop) = c1 := by
          dsimp only [Mmat]; rw [dif_neg hs0, dif_pos le_rfl, dif_pos ⟨hsbTop, hsbTop⟩]
        have hM2 : Mmat i0 (s bTop) = c2 := by
          dsimp only [Mmat]; rw [dif_pos rfl, dif_neg hs0, dif_neg (by omega)]
        simp only [le_rfl, dite_true, hι_id, LinearMap.id_apply, hM1, hM2]
        exact (hcTop (v bTop)).symm
      · have hblt : b < bTop := by
          change b.val < n - 2
          have hne : b.val ≠ n - 2 := fun h => hb (Fin.ext h)
          have hlt : b.val < n - 1 := b.isLt; omega
        rw [dif_neg (not_le_of_gt hblt), zero_add]
        have hs0 : (s b).val ≠ 0 := by dsimp [s]; omega
        have hslt : (s b).val < n - 1 := by dsimp [s]; change b.val < n - 2 at hblt; omega
        have hMval : Mmat i0 (s b) = (hhom_top_lt b hblt (ψab bTop b)).choose := by
          dsimp only [Mmat]; rw [dif_pos rfl, dif_neg hs0, dif_pos hslt]
        rw [hMval]
        exact ((hhom_top_lt b hblt (ψab bTop b)).choose_spec (v bTop)).symm
    calc (if h : bTop ≤ b then algebraMap K A (Mmat (s bTop) (s b)) • ι bTop b h (v bTop) else 0) +
            ((∑ a ∈ Finset.univ.erase bTop,
                if h : a ≤ b then algebraMap K A (Mmat (s a) (s b)) • ι a b h (v a) else 0) +
              algebraMap K A (Mmat i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop)))
        = ((if h : bTop ≤ b then
              algebraMap K A (Mmat (s bTop) (s b)) • ι bTop b h (v bTop) else 0) +
              algebraMap K A (Mmat i0 (s b)) • ι b0 b (Nat.zero_le b.val) (α (v bTop))) +
            (∑ a ∈ Finset.univ.erase bTop,
              if h : a ≤ b then algebraMap K A (Mmat (s a) (s b)) • ι a b h (v a) else 0) := by abel
      _ = ψab bTop b (v bTop) + ∑ a ∈ Finset.univ.erase bTop, ψab a b (v a) := by
          rw [htop_term, hrest]
      _ = _ := rfl
  exact AlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
end StageD2
namespace StageC
open CategoryTheory OMA.S_mo_328768 StageB StageD StageD2
open MO328768Proof (IntervalMod)
open scoped StageD
section Section6
variable {K : Type} [Field K]
instance instFiniteIntervalMod {n : ℕ} {a b : Fin n} :
    MFin (UT K n) (IntervalMod K n a b) := by
  by_cases hab : a ≤ b
  · refine ⟨⟨{IntervalMod.basisVec ⟨b, hab, le_rfl⟩}, ?_⟩⟩
    rw [eq_top_iff]; intro v _
    rw [IntervalMod.eq_sum_utUnit_basisVec_top hab v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_singleton_self _))
  · refine ⟨⟨∅, ?_⟩⟩
    rw [eq_top_iff]; intro v _
    have hv : v = 0 := by apply IntervalMod.ext; intro i; exact (hab (i.2.1.trans i.2.2)).elim
    rw [hv]; exact Submodule.zero_mem _
instance instFiniteUpperTriangular (m : ℕ) :
    MFin K (UT K m) :=
  inferInstanceAs (MFin K (UT K m).toSubmodule)
lemma submodule_finite_a {A M : Type} [Ring A] [Algebra K A] [MFin K A]
    [ACG M] [Module A M] [MFin A M] (N : Submodule A M) :
    MFin A N := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    { smul_assoc := fun c a x => by
        change (c • a) • x = algebraMap K A c • (a • x)
        rw [Algebra.smul_def, mul_smul] }
  have _iFinKM : MFin K M := Module.Finite.trans A M
  let NK : Submodule K M := N.restrictScalars K
  have _iFinKN : MFin K NK := inferInstance
  let _iKN : Module K N := Module.compHom N (algebraMap K A)
  have _iSN : IST K A N :=
    { smul_assoc := fun c a x => by
        apply Subtype.ext
        change (c • a) • x.1 = algebraMap K A c • (a • x.1)
        rw [Algebra.smul_def, mul_smul] }
  have _iFinKN' : MFin K N := _iFinKN
  exact Module.Finite.of_restrictScalars_finite K A N
lemma nontrivial_of_isSimpleModule {A S : Type} [Ring A] [ACG S] [Module A S]
    (hS : ISim A S) : Nontrivial S := by
  by_contra h
  have _iSub : Subsingleton S := not_nontrivial_iff_subsingleton.mp h
  have hbt : (⊥ : Submodule A S) = ⊤ :=
    eq_top_iff.mpr fun x _ => (mem_bot _).mpr (Subsingleton.elim x 0)
  exact bot_ne_top hbt
lemma isSimpleModule_quot_of_isCoatom {A M : Type} [Ring A] [ACG M] [Module A M]
    {N : Submodule A M} (hN : IsCoatom N) : ISim A (M ⧸ N) := by
  have hnt : Nontrivial (Submodule A (M ⧸ N)) := by
    refine ⟨⟨⊥, ⊤, fun h => hN.1 ?_⟩⟩
    rw [eq_top_iff]; intro x _
    have hx : (Qmk x : M ⧸ N) ∈ (⊥ : Submodule A (M ⧸ N)) := by
      rw [h]; trivial
    exact (mk_eq_zero N).mp ((mem_bot _).mp hx)
  have hso : IsSimpleOrder (Submodule A (M ⧸ N)) := by
    refine ⟨fun L => ?_⟩
    let U : Submodule A M := L.comap N.mkQ
    have hNU : N ≤ U := fun x hx => by
      change (Qmk x : M ⧸ N) ∈ L
      rw [(mk_eq_zero N).mpr hx]
      exact L.zero_mem
    by_cases hUeq : U = N
    · left; rw [eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hx : x ∈ N := hUeq ▸ hq
      exact (mem_bot _).mpr ((mk_eq_zero N).mpr hx)
    · right
      have hUtop : U = ⊤ := hN.2 U (lt_of_le_of_ne hNU (Ne.symm hUeq))
      rw [eq_top_iff]; intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hx : x ∈ U := by rw [hUtop]; trivial
      exact hx
  exact ⟨⟩
lemma isCoatom_ker_of_surj_simple {A M S : Type} [Ring A] [ACG M] [Module A M]
    [ACG S] [Module A S] (hS : ISim A S)
    (f : M →ₗ[A] S) (hf : Surjective f) : IsCoatom (ker f) := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h0 : f = 0 := LinearMap.ker_eq_top.mp htop
    rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule hS)) with ⟨s1, s2, hs⟩
    obtain ⟨x1, rfl⟩ := hf s1
    obtain ⟨x2, rfl⟩ := hf s2
    rw [h0] at hs; exact hs rfl
  · intro U hU
    by_contra hUt
    let V : Submodule A S := U.map f
    rcases (IsSimpleOrder.eq_bot_or_eq_top (a := V)) with hVb | hVt
    · apply ne_of_lt hU
      apply le_antisymm (le_of_lt hU)
      intro x hx
      have hfx : f x ∈ (⊥ : Submodule A S) := hVb ▸ ⟨x, hx, rfl⟩
      exact (mem_bot _).mp hfx
    · apply hUt
      rw [eq_top_iff]; intro x _
      have hfx : f x ∈ V := by rw [hVt]; trivial
      rcases hfx with ⟨u, hu, hfu⟩
      have hdiff : x - u ∈ ker f := by
        change f (x - u) = 0; rw [map_sub, hfu, sub_self]
      have hx : x = u + (x - u) := by abel
      rw [hx]; exact U.add_mem hu ((le_of_lt hU) hdiff)
lemma isSimpleModule_of_equiv {A M N : Type} [Ring A] [ACG M] [Module A M]
    [ACG N] [Module A N] (e : M ≃ₗ[A] N) (hM : ISim A M) :
    ISim A N := by
  have _iNt : Nontrivial (Submodule A N) := by
    rcases (nontrivial_iff.mp (show Nontrivial (Submodule A M) from inferInstance)) with ⟨U, V, h⟩
    exact ⟨⟨U.map e.toLinearMap, V.map e.toLinearMap, fun heq => h (by
      have h1 := congrArg (Submodule.map e.symm.toLinearMap) heq
      rw [← Submodule.map_comp, ← Submodule.map_comp] at h1
      have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext x; exact e.symm_apply_apply x
      rw [hid, Submodule.map_id, Submodule.map_id] at h1
      exact h1)⟩⟩
  have _iSO : IsSimpleOrder (Submodule A N) := by
    refine ⟨fun L => ?_⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top (a := L.map e.symm.toLinearMap) with hb | ht
    · left; rw [eq_bot_iff]; intro y hy
      have h0 : e.symm y ∈ (⊥ : Submodule A M) := hb ▸ ⟨y, hy, rfl⟩
      have hy0 : y = 0 := e.symm.injective (((mem_bot _).mp h0).trans (map_zero e.symm).symm)
      exact (mem_bot _).mpr hy0
    · right; rw [eq_top_iff]; intro y _
      have hmem : e.symm y ∈ L.map e.symm.toLinearMap := by rw [ht]; trivial
      rcases hmem with ⟨z, hz, hzy⟩
      rw [← e.symm.injective hzy]; exact hz
  exact ⟨⟩
lemma simple_hom_bijective_of_ne_zero {A S1 S2 : Type} [Ring A]
    [ACG S1] [Module A S1] [ACG S2] [Module A S2]
    (hS1 : ISim A S1) (hS2 : ISim A S2)
    (f : S1 →ₗ[A] S2) (hf : f ≠ 0) : Bijective f := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    rcases IsSimpleOrder.eq_bot_or_eq_top (a := ker f) with hb | ht
    · exact hb
    · exact (hf (LinearMap.ker_eq_top.mp ht)).elim
  · rw [← LinearMap.range_eq_top]
    rcases IsSimpleOrder.eq_bot_or_eq_top (a := range f) with hb | ht
    · exact (hf (LinearMap.range_eq_bot.mp hb)).elim
    · exact ht
lemma simple_hom_zero_of_not_equiv {A S1 S2 : Type} [Ring A]
    [ACG S1] [Module A S1] [ACG S2] [Module A S2]
    (hS1 : ISim A S1) (hS2 : ISim A S2)
    (hne : ¬ Nonempty (S1 ≃ₗ[A] S2)) (f : S1 →ₗ[A] S2) : f = 0 := by
  by_contra hf
  exact hne ⟨ofBijective f (simple_hom_bijective_of_ne_zero hS1 hS2 f hf)⟩
lemma simple_isIndecomp {A S : Type} [Ring A] [ACG S] [Module A S]
    (hS : ISim A S) : IsIndecomp A S := by
  refine ⟨nontrivial_of_isSimpleModule hS, fun N1 N2 hcomp => ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top (a := N1) with h1 | h1
  · exact Or.inl h1
  · right
    rw [eq_bot_iff]; intro x hx
    have hx1 : x ∈ N1 := by rw [h1]; trivial
    exact (mem_bot _).mpr ((Submodule.disjoint_def.mp hcomp.disjoint) x hx1 hx)
lemma hom_eq_zero_of_kDimHom_zero {A P M : Type} [Ring A] [Algebra K A] [MFin K A]
    [ACG P] [Module A P] [MFin A P]
    [ACG M] [Module A M] [MFin A M]
    (h0 : kDimHom K A P M = 0) (f : P →ₗ[A] M) : f = 0 := by
  let _iM : Module K M := Module.compHom M (algebraMap K A)
  have _iSM : IST K A M :=
    { smul_assoc := fun c a x => by
        change (c • a) • x = algebraMap K A c • (a • x)
        rw [Algebra.smul_def, mul_smul] }
  have _iFin : MFin K (P →ₗ[A] M) := hom_finite_k (K := K) (A := A)
  have hsub : Subsingleton (P →ₗ[A] M) :=
    (Module.finrank_zero_iff (R := K) (M := P →ₗ[A] M)).mp h0
  exact Subsingleton.elim f 0
lemma kDim_eq_zero_iff_subsingleton {A M : Type} [Ring A] [Algebra K A] [MFin K A]
    [ACG M] [Module A M] [MFin A M] :
    kDim K A M = 0 ↔ Subsingleton M := by
  constructor
  · intro h0
    by_contra h
    have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp h
    have hpos := (kDim_pos_iff (K := K) (A := A) (M := M)).mpr hnt
    omega
  · intro hsub
    by_contra hne
    have hpos : 0 < kDim K A M := Nat.pos_of_ne_zero hne
    have hnt := (kDim_pos_iff (K := K) (A := A) (M := M)).mp hpos
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
lemma kDimHom_eq_one_of_scalar_end {A S : Type} [Ring A] [Algebra K A] [MFin K A]
    [ACG S] [Module A S] [MFin A S] (hnt : Nontrivial S)
    (hscalar : ∀ f : S →ₗ[A] S, ∃ c : K, ∀ x : S, f x = algebraMap K A c • x) :
    kDimHom K A S S = 1 := by
  let _iS : Module K S := Module.compHom S (algebraMap K A)
  have _iSS : IST K A S :=
    { smul_assoc := fun c a x => by
        change (c • a) • x = algebraMap K A c • (a • x)
        rw [Algebra.smul_def, mul_smul] }
  let φ : K →ₗ[K] (S →ₗ[A] S) :=
    { toFun := fun c => c • LinearMap.id
      map_add' := fun c1 c2 => add_smul c1 c2 LinearMap.id
      map_smul' := fun c1 c2 => by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hbij : Bijective φ := by
    constructor
    · intro c1 c2 h
      have h0 : (c1 - c2) • (LinearMap.id : S →ₗ[A] S) = 0 := by
        rw [sub_smul, sub_eq_zero]; exact h
      rcases (nontrivial_iff.mp hnt) with ⟨x, y, hxy⟩
      have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hact : algebraMap K A (c1 - c2) • (x - y) = 0 :=
        lmCF h0 (x - y)
      by_contra hne
      have hsub : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
      have := congrArg (fun v : S => algebraMap K A (c1 - c2)⁻¹ • v) hact
      simp only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hsub, map_one, one_smul] at this
      exact hz this
    · intro f
      obtain ⟨c, hc⟩ := hscalar f
      refine ⟨c, lmExt fun x => ?_⟩
      exact (hc x).symm
  have e : K ≃ₗ[K] (S →ₗ[A] S) := ofBijective φ hbij
  change finrank K (S →ₗ[A] S) = 1
  rw [← e.finrank_eq, Module.finrank_self]
lemma not_split_of_indecomp_ker_ne_bot {A M V : Type} [Ring A]
    [ACG M] [Module A M] [ACG V] [Module A V]
    (hMi : IsIndecomp A M) (hVnt : Nontrivial V)
    (q : M →ₗ[A] V) (hker : ker q ≠ ⊥)
    (s : V →ₗ[A] M) (hqs : q.comp s = LinearMap.id) : False := by
  have hcomp : IsCompl (ker q) (range s) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_def]
      rintro x hx ⟨v, rfl⟩
      have hv : v = 0 := by
        have h1 : q (s v) = v := lmCF hqs v
        rw [hx] at h1; exact h1.symm
      rw [hv, map_zero]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      rw [mem_sup]
      refine ⟨x - s (q x), ?_, s (q x), ⟨q x, rfl⟩, by abel⟩
      change q (x - s (q x)) = 0
      have h1 : q (s (q x)) = q x := lmCF hqs (q x)
      rw [map_sub, h1, sub_self]
  rcases hMi.2 _ _ hcomp with hk | hr
  · exact hker hk
  · rcases (nontrivial_iff.mp hVnt) with ⟨v1, v2, hv⟩
    have h1 : s v1 ∈ (⊥ : Submodule A M) := hr ▸ ⟨v1, rfl⟩
    have h2 : s v2 ∈ (⊥ : Submodule A M) := hr ▸ ⟨v2, rfl⟩
    have hs1 : s v1 = 0 := (mem_bot _).mp h1
    have hs2 : s v2 = 0 := (mem_bot _).mp h2
    have hq1 : v1 = 0 := by
      have h : q (s v1) = v1 := lmCF hqs v1
      rw [← h, hs1, map_zero]
    have hq2 : v2 = 0 := by
      have h : q (s v2) = v2 := lmCF hqs v2
      rw [← h, hs2, map_zero]
    exact hv (hq1.trans hq2.symm)
lemma isIndecomp_end_sum_bijective {A M : Type} [Ring A] [Algebra K A] [MFin K A]
    [ACG M] [Module A M] [MFin A M] (hM : IsIndecomp A M)
    {ι : Type*} (s : Finset ι) (f : ι → Module.End A M) (hsum : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, Bijective (f i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exfalso
    rw [Finset.sum_empty] at hsum
    rcases (nontrivial_iff.mp hM.1) with ⟨x, y, hxy⟩
    have h01 : (0 : Module.End A M) = 1 := hsum
    have hx : x = 0 := (lmCF h01 x).symm
    have hy : y = 0 := (lmCF h01 y).symm
    exact hxy (hx.trans hy.symm)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    rcases isIndecomp_end_local (K := K) (A := A) hM (f a) (∑ i ∈ s, f i) hsum with hfa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · let eRest : M ≃ₗ[A] M := ofBijective (∑ i ∈ s, f i) hrest
      let invRest : Module.End A M := eRest.symm.toLinearMap
      have hsum' : ∑ i ∈ s, (invRest * f i) = 1 := by
        rw [← mul_sum]
        ext x; exact eRest.symm_apply_apply x
      obtain ⟨i, his, hbi⟩ := ih (fun j => invRest * f j) hsum'
      refine ⟨i, Finset.mem_insert_of_mem his, ?_⟩
      have hfi : f i = eRest.toLinearMap * (invRest * f i) := by
        ext x; change f i x = eRest (eRest.symm (f i x)); rw [eRest.apply_symm_apply]
      rw [hfi]
      exact eRest.bijective.comp hbi
lemma stableId_eq_zero_iff_c {A : Type} [Ring A] [Algebra K A] (M : FG0 A) :
    (𝟙 (⟨M⟩ : SM K A)) = 0 ↔ MProj A M.obj := by
  change Qmk (𝟙 M) = 0 ↔ MProj A M.obj
  rw [mk_eq_zero, mem_projSubmodule_iff_local]
  constructor
  · rintro ⟨P, instP, g, h, hgh⟩
    have hcomp : h.hom.hom.comp g.hom.hom = LinearMap.id := by
      ext x; exact congrArg (fun φ : M ⟶ M => φ.hom.hom x) hgh
    exact Module.Projective.of_split g.hom.hom h.hom.hom hcomp
  · intro hM
    exact ⟨M, hM, 𝟙 M, 𝟙 M, id_comp _⟩
def intervalList {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A) :
    (a k : ℕ) → a + k ≤ m → List (FG0 A)
  | _, 0, _ => []
  | a, k + 1, h => S ⟨a, by omega⟩ :: intervalList S (a + 1) k (by omega)
lemma intervalList_length {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    (a k : ℕ) (h : a + k ≤ m) : (intervalList S a k h).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [intervalList, ih]
lemma intervalList_congr {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    {a1 a2 k1 k2 : ℕ} (ha : a1 = a2) (hk : k1 = k2) (h1 : a1 + k1 ≤ m) (h2 : a2 + k2 ≤ m) :
    intervalList S a1 k1 h1 = intervalList S a2 k2 h2 := by
  subst ha; subst hk; rfl
lemma intervalList_succ_end {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    (a k : ℕ) (h : a + (k + 1) ≤ m) :
    intervalList S a (k + 1) h =
      intervalList S a k (by omega) ++ [S ⟨a + k, by omega⟩] := by
  induction k generalizing a with
  | zero => simp [intervalList]
  | succ k ih =>
    change S ⟨a, by omega⟩ :: intervalList S (a + 1) (k + 1) (by omega) =
      S ⟨a, by omega⟩ :: (intervalList S (a + 1) k (by omega) ++ [S ⟨a + (k + 1), by omega⟩])
    rw [ih (a + 1) (by omega)]
    congr 2; congr 1; congr 1; apply Fin.ext; dsimp; omega
lemma intervalList_take {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    (a k j : ℕ) (h : a + k ≤ m) (hj : j ≤ k) :
    (intervalList S a k h).take j = intervalList S a j (by omega) := by
  induction j generalizing a k with
  | zero => simp [intervalList]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [intervalList, List.take_succ_cons]
      rw [ih (a + 1) k' (by omega) (by omega)]
lemma intervalList_drop {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    (a k j : ℕ) (h : a + k ≤ m) (hj : j ≤ k) :
    (intervalList S a k h).drop j = intervalList S (a + j) (k - j) (by omega) := by
  induction j generalizing a k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [intervalList, List.drop_succ_cons]
      rw [ih (a + 1) k' (by omega) (by omega)]
      exact intervalList_congr S (by omega) (by omega) _ _
lemma intervalList_append {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    (a k1 k2 : ℕ) (h : a + (k1 + k2) ≤ m) :
    intervalList S a (k1 + k2) h =
      intervalList S a k1 (by omega) ++ intervalList S (a + k1) k2 (by omega) := by
  induction k1 generalizing a with
  | zero => simp [intervalList]
  | succ k1 ih =>
    rw [intervalList_congr S rfl (show k1 + 1 + k2 = (k1 + k2) + 1 by omega) h (by omega)]
    change S ⟨a, by omega⟩ :: intervalList S (a + 1) (k1 + k2) (by omega) =
      S ⟨a, by omega⟩ :: (intervalList S (a + 1) k1 (by omega) ++
        intervalList S (a + (k1 + 1)) k2 (by omega))
    rw [ih (a + 1) (by omega)]
    congr 2; exact intervalList_congr S (by omega) rfl _ _
lemma stableModCat_equiv_additive {A : Type} [Ring A] [Algebra K A]
    {D : Type*} [Category D] [Preadditive D] [Linear K D]
    (G : SM K A ≌ D) [G.functor.Linear K] : G.functor.Additive := by
  have hzero : ∀ {X Y : SM K A}, G.functor.map (0 : X ⟶ Y) = 0 := fun {X Y} => by
    have h0 : (0 : X ⟶ Y) = (0 : K) • (0 : X ⟶ Y) := (zero_smul K _).symm
    rw [h0, G.functor.map_smul, zero_smul]
  refine ⟨fun {X Y} f g => ?_⟩
  let B : FG0 A := fgOf A (Y.as.obj × Y.as.obj)
  let i1 : Y ⟶ ⟨B⟩ := Qmk (ofHom (LinearMap.inl A Y.as.obj Y.as.obj))
  let i2 : Y ⟶ ⟨B⟩ := Qmk (ofHom (LinearMap.inr A Y.as.obj Y.as.obj))
  let p1 : (⟨B⟩ : SM K A) ⟶ Y :=
    Qmk (ofHom (fst A Y.as.obj Y.as.obj))
  let p2 : (⟨B⟩ : SM K A) ⟶ Y :=
    Qmk (ofHom (snd A Y.as.obj Y.as.obj))
  have hi1p1 : i1 ≫ p1 = 𝟙 Y := by
    change Qmk _ = Qmk (𝟙 Y.as); congr 1
  have hi2p2 : i2 ≫ p2 = 𝟙 Y := by
    change Qmk _ = Qmk (𝟙 Y.as); congr 1
  have hi1p2 : i1 ≫ p2 = 0 := by
    change Qmk _ = Qmk (0 : Y.as ⟶ Y.as); congr 1
  have hi2p1 : i2 ≫ p1 = 0 := by
    change Qmk _ = Qmk (0 : Y.as ⟶ Y.as); congr 1
  have hpi : p1 ≫ i1 + p2 ≫ i2 = 𝟙 (⟨B⟩ : SM K A) := by
    change Qmk _ = Qmk (𝟙 B)
    congr 1; apply ccExt; apply lmExt; rintro ⟨y1, y2⟩
    exact Prod.ext (add_zero _) (zero_add _)
  have hGpi : G.functor.map p1 ≫ G.functor.map i1 + G.functor.map p2 ≫ G.functor.map i2 =
      𝟙 (G.functor.obj ⟨B⟩) := by
    let u := G.functor.preimage
      (G.functor.map p1 ≫ G.functor.map i1 + G.functor.map p2 ≫ G.functor.map i2)
    have hu1 : i1 ≫ u = i1 := G.functor.map_injective (by
      rw [G.functor.map_comp, G.functor.map_preimage, Preadditive.comp_add,
        ← assoc, ← G.functor.map_comp, hi1p1, G.functor.map_id, id_comp,
        ← assoc, ← G.functor.map_comp, hi1p2, hzero, zero_comp, add_zero])
    have hu2 : i2 ≫ u = i2 := G.functor.map_injective (by
      rw [G.functor.map_comp, G.functor.map_preimage, Preadditive.comp_add,
        ← assoc, ← G.functor.map_comp, hi2p1, hzero, zero_comp, zero_add,
        ← assoc, ← G.functor.map_comp, hi2p2, G.functor.map_id, id_comp])
    have huid : u = 𝟙 (⟨B⟩ : SM K A) := by
      calc u = 𝟙 (⟨B⟩ : SM K A) ≫ u := (id_comp u).symm
        _ = (p1 ≫ i1 + p2 ≫ i2) ≫ u := by rw [hpi]
        _ = p1 ≫ (i1 ≫ u) + p2 ≫ (i2 ≫ u) := by
              rw [Preadditive.add_comp, assoc, assoc]
        _ = p1 ≫ i1 + p2 ≫ i2 := by rw [hu1, hu2]
        _ = 𝟙 (⟨B⟩ : SM K A) := hpi
    rw [← G.functor.map_preimage
      (G.functor.map p1 ≫ G.functor.map i1 + G.functor.map p2 ≫ G.functor.map i2)]
    change G.functor.map u = _
    rw [huid, G.functor.map_id]
  let h : X ⟶ ⟨B⟩ := f ≫ i1 + g ≫ i2
  let d : (⟨B⟩ : SM K A) ⟶ Y := p1 + p2
  have hhp1 : h ≫ p1 = f := by
    dsimp [h]
    rw [Preadditive.add_comp, assoc, hi1p1, comp_id,
      assoc, hi2p1, comp_zero, add_zero]
  have hhp2 : h ≫ p2 = g := by
    dsimp [h]
    rw [Preadditive.add_comp, assoc, hi1p2, comp_zero, zero_add,
      assoc, hi2p2, comp_id]
  have hi1d : i1 ≫ d = 𝟙 Y := by
    dsimp [d]
    rw [Preadditive.comp_add, hi1p1, hi1p2, add_zero]
  have hi2d : i2 ≫ d = 𝟙 Y := by
    dsimp [d]
    rw [Preadditive.comp_add, hi2p1, hi2p2, zero_add]
  have hhd : h ≫ d = f + g := by
    dsimp [d]
    rw [Preadditive.comp_add, hhp1, hhp2]
  calc G.functor.map (f + g)
      = G.functor.map (h ≫ d) := by rw [hhd]
    _ = G.functor.map h ≫ G.functor.map d := G.functor.map_comp h d
    _ = G.functor.map h ≫ 𝟙 (G.functor.obj ⟨B⟩) ≫ G.functor.map d := by rw [id_comp]
    _ = G.functor.map h ≫ (G.functor.map p1 ≫ G.functor.map i1 +
          G.functor.map p2 ≫ G.functor.map i2) ≫ G.functor.map d := by rw [hGpi]
    _ = (G.functor.map h ≫ G.functor.map p1) ≫ (G.functor.map i1 ≫ G.functor.map d) +
        (G.functor.map h ≫ G.functor.map p2) ≫ (G.functor.map i2 ≫ G.functor.map d) := by
          rw [Preadditive.add_comp, Preadditive.comp_add,
            assoc, assoc, assoc, assoc,
            ← assoc (G.functor.map h) (G.functor.map p1),
            ← assoc (G.functor.map h) (G.functor.map p2)]
    _ = G.functor.map f + G.functor.map g := by
          rw [← G.functor.map_comp, hhp1, ← G.functor.map_comp, hi1d, G.functor.map_id,
            comp_id, ← G.functor.map_comp, hhp2, ← G.functor.map_comp, hi2d,
            G.functor.map_id, comp_id]
lemma intervalList_map_sum_single {A : Type} [Ring A] {m : ℕ} (S : Fin m → FG0 A)
    (g : FG0 A → ℕ) (b : Fin m) (hzero : ∀ r : Fin m, r ≠ b → g (S r) = 0)
    (a k : ℕ) (h : a + k ≤ m) :
    ((intervalList S a k h).map g).sum =
      if a ≤ b.val ∧ b.val < a + k then g (S b) else 0 := by
  induction k generalizing a with
  | zero =>
    simp only [intervalList, List.map_nil, List.sum_nil]
    rw [if_neg (by omega)]
  | succ k ih =>
    simp only [intervalList, List.map_cons, List.sum_cons]
    rw [ih (a + 1) (by omega)]
    by_cases hab : b.val = a
    · have hEq : (⟨a, by omega⟩ : Fin m) = b := Fin.ext hab.symm
      rw [hEq, if_neg (by omega), if_pos (by omega), add_zero]
    · have hNe : (⟨a, by omega⟩ : Fin m) ≠ b := fun he => hab (congrArg Fin.val he).symm
      rw [hzero _ hNe, zero_add]
      by_cases h1 : a + 1 ≤ b.val ∧ b.val < a + 1 + k
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
lemma extract_indecomp_preimage {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Linear K]
    (Y : FG0 (UT K m))
    (hYi : IsIndecomp (UT K m) Y.obj) :
    ∃ (M : FG0 A),
      IsIndecomp A M.obj ∧ ¬ MProj A M.obj ∧
      Nonempty (G.functor.obj ⟨M⟩ ≅ Y) := by
  have _iAdd : G.functor.Additive := stableModCat_equiv_additive (K := K) G
  let X : FG0 A := (G.inverse.obj Y).as
  obtain ⟨r, S, hSi, ⟨eX⟩⟩ := exists_indecomp_decomp (K := K) (A := A) X.obj
  have _iFinS : ∀ i : Fin r, MFin A (S i) := fun i => submodule_finite_a (K := K) (S i)
  let Si : Fin r → FG0 A := fun i => fgOf A (S i)
  let p : ∀ i : Fin r, X ⟶ Si i := fun i =>
    ofHom ((proj i).comp eX.toLinearMap)
  let ι : ∀ i : Fin r, Si i ⟶ X := fun i =>
    ofHom (eX.symm.toLinearMap.comp (single A (fun j => S j) i))
  have hιp : ∀ i : Fin r, ι i ≫ p i = 𝟙 (Si i) := fun i => by
    apply ccExt; apply lmExt; intro s
    change (eX (eX.symm (Pi.single i s))) i = s
    rw [eX.apply_symm_apply, Pi.single_eq_same]
  have hsumX : ∑ i : Fin r, (p i ≫ ι i) = 𝟙 X := by
    apply ccExt; apply lmExt; intro x
    have hval : ∀ (t : Finset (Fin r)),
        (∑ i ∈ t, (p i ≫ ι i)).hom.hom x =
          eX.symm (∑ i ∈ t, Pi.single i ((eX x) i)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add]
        change (p i ≫ ι i).hom.hom x + (∑ j ∈ t, (p j ≫ ι j)).hom.hom x = _
        rw [ih]; rfl
    change (∑ i : Fin r, (p i ≫ ι i)).hom.hom x = x
    rw [hval Finset.univ]
    have hpi : (∑ i : Fin r, Pi.single i ((eX x) i)) = eX x := by
      funext j
      rw [Finset.sum_apply, sum_eq_single j]
      · exact @Pi.single_eq_same (Fin r) (fun i => S i) _ _ j ((eX x) j)
      · intro i _ hij; exact @Pi.single_eq_of_ne (Fin r) (fun i => S i) _ _ _ _ (Ne.symm hij) _
      · intro hj; exact (hj (mem_univ j)).elim
    rw [hpi, eX.symm_apply_apply]
  let mp : ∀ i : Fin r, (⟨X⟩ : SM K A) ⟶ ⟨Si i⟩ :=
    fun i => Qmk (p i)
  let mι : ∀ i : Fin r, (⟨Si i⟩ : SM K A) ⟶ ⟨X⟩ :=
    fun i => Qmk (ι i)
  have hsumSt : ∑ i : Fin r, (mp i ≫ mι i) = 𝟙 (⟨X⟩ : SM K A) := by
    have hq : ∀ (t : Finset (Fin r)),
        ∑ i ∈ t, (mp i ≫ mι i) =
          (Qmk (∑ i ∈ t, (p i ≫ ι i)) : (⟨X⟩ : SM K A) ⟶ ⟨X⟩) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
        rfl
    rw [hq Finset.univ, hsumX]; rfl
  let cIso : G.functor.obj ⟨X⟩ ≅ Y := G.counitIso.app Y
  let fEnd : Fin r → Module.End (UT K m) Y.obj := fun i =>
    (cIso.inv ≫ G.functor.map (mp i ≫ mι i) ≫ cIso.hom).hom.hom
  have hsumY : ∑ i : Fin r, fEnd i = 1 := by
    have hmap : G.functor.map (∑ i : Fin r, (mp i ≫ mι i)) =
        ∑ i : Fin r, G.functor.map (mp i ≫ mι i) := by
      have haux : ∀ (t : Finset (Fin r)),
          G.functor.map (∑ i ∈ t, (mp i ≫ mι i)) =
            ∑ i ∈ t, G.functor.map (mp i ≫ mι i) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp [G.functor.map_zero]
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, G.functor.map_add, ih]
      exact haux Finset.univ
    have hcat : ∑ i : Fin r, (cIso.inv ≫ G.functor.map (mp i ≫ mι i) ≫ cIso.hom) = 𝟙 Y := by
      have h1 : cIso.inv ≫ (∑ i : Fin r, G.functor.map (mp i ≫ mι i)) ≫ cIso.hom = 𝟙 Y := by
        rw [← hmap, hsumSt, G.functor.map_id, id_comp, cIso.inv_hom_id]
      rw [← h1]
      have haux : ∀ (t : Finset (Fin r)),
          ∑ i ∈ t, (cIso.inv ≫ G.functor.map (mp i ≫ mι i) ≫ cIso.hom) =
            cIso.inv ≫ (∑ i ∈ t, G.functor.map (mp i ≫ mι i)) ≫ cIso.hom := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, Preadditive.add_comp,
            Preadditive.comp_add]
      exact haux Finset.univ
    apply lmExt; intro y
    have haux : ∀ (t : Finset (Fin r)),
        (∑ i ∈ t, fEnd i) y =
          (∑ i ∈ t, (cIso.inv ≫ G.functor.map (mp i ≫ mι i) ≫ cIso.hom)).hom.hom y := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change fEnd i y + (∑ j ∈ t, fEnd j) y =
          (cIso.inv ≫ G.functor.map (mp i ≫ mι i) ≫ cIso.hom).hom.hom y +
            (∑ j ∈ t, (cIso.inv ≫ G.functor.map (mp j ≫ mι j) ≫ cIso.hom)).hom.hom y
        rw [ih]
    rw [haux Finset.univ, hcat]; rfl
  obtain ⟨i0, _, hbi0⟩ :=
    isIndecomp_end_sum_bijective (K := K) (A := UT K m) hYi Finset.univ fEnd hsumY
  have hidem_cat : (mp i0 ≫ mι i0) ≫ (mp i0 ≫ mι i0) = mp i0 ≫ mι i0 := by
    rw [assoc, ← assoc (mι i0) (mp i0)]
    have hm : mι i0 ≫ mp i0 = 𝟙 (⟨Si i0⟩ : SM K A) := by
      change Qmk (ι i0 ≫ p i0) = Qmk (𝟙 (Si i0))
      rw [hιp i0]
    rw [hm, id_comp]
  have hf_idem : ∀ y : Y.obj, fEnd i0 (fEnd i0 y) = fEnd i0 y := fun y => by
    have hcat_idem :
        (cIso.inv ≫ G.functor.map (mp i0 ≫ mι i0) ≫ cIso.hom) ≫
          (cIso.inv ≫ G.functor.map (mp i0 ≫ mι i0) ≫ cIso.hom) =
        cIso.inv ≫ G.functor.map (mp i0 ≫ mι i0) ≫ cIso.hom := by
      rw [assoc, assoc, ← assoc cIso.hom cIso.inv, cIso.hom_inv_id,
        id_comp, ← assoc (G.functor.map _), ← G.functor.map_comp, hidem_cat]
    exact congrArg (fun φ : Y ⟶ Y => φ.hom.hom y) hcat_idem
  have hf_eq_id : cIso.inv ≫ G.functor.map (mp i0 ≫ mι i0) ≫ cIso.hom = 𝟙 Y := by
    apply ccExt; apply lmExt; intro y
    exact hbi0.1 (hf_idem y)
  let u : Y ⟶ G.functor.obj ⟨Si i0⟩ := cIso.inv ≫ G.functor.map (mp i0)
  let v : G.functor.obj ⟨Si i0⟩ ⟶ Y := G.functor.map (mι i0) ≫ cIso.hom
  have huv : u ≫ v = 𝟙 Y := by
    dsimp [u, v]
    rw [assoc, ← assoc (G.functor.map (mp i0)), ← G.functor.map_comp]
    exact hf_eq_id
  have hvu : v ≫ u = 𝟙 (G.functor.obj ⟨Si i0⟩) := by
    dsimp [u, v]
    rw [assoc, ← assoc cIso.hom cIso.inv, cIso.hom_inv_id, id_comp,
      ← G.functor.map_comp]
    have hm : mι i0 ≫ mp i0 = 𝟙 (⟨Si i0⟩ : SM K A) := by
      change Qmk (ι i0 ≫ p i0) = Qmk (𝟙 (Si i0))
      rw [hιp i0]
    rw [hm, G.functor.map_id]
  let isoY : G.functor.obj ⟨Si i0⟩ ≅ Y :=
    { hom := v, inv := u, hom_inv_id := hvu, inv_hom_id := huv }
  have hnp : ¬ MProj A (Si i0).obj := by
    intro hproj
    have hid0 : 𝟙 (⟨Si i0⟩ : SM K A) = 0 := (stableId_eq_zero_iff_c (K := K) (Si i0)).mpr hproj
    have hY0 : 𝟙 Y = 0 := by
      rw [← huv, ← id_comp v, ← G.functor.map_id, hid0, G.functor.map_zero,
        zero_comp, comp_zero]
    rcases (nontrivial_iff.mp hYi.1) with ⟨y1, y2, hy⟩
    have h1 : y1 = 0 := congrArg (fun φ : Y ⟶ Y => φ.hom.hom y1) hY0
    have h2 : y2 = 0 := congrArg (fun φ : Y ⟶ Y => φ.hom.hom y2) hY0
    exact hy (h1.trans h2.symm)
  exact ⟨Si i0, hSi i0, hnp, ⟨isoY⟩⟩
lemma G_preserves_indecomp {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Linear K]
    (X : FG0 A) (hXi : IsIndecomp A X.obj) (hXp : ¬ MProj A X.obj) :
    IsIndecomp (UT K m) (G.functor.obj ⟨X⟩).obj := by
  have _iAdd : G.functor.Additive := stableModCat_equiv_additive (K := K) G
  let Y := G.functor.obj ⟨X⟩
  refine ⟨?_, ?_⟩
  · by_contra hsub
    have _iSub : Subsingleton Y.obj := not_nontrivial_iff_subsingleton.mp hsub
    have hY0 : 𝟙 Y = 0 := by apply ccExt; apply lmExt; intro y; exact Subsingleton.elim _ _
    have hX0 : 𝟙 (⟨X⟩ : SM K A) = 0 :=
      G.functor.map_injective (by rw [G.functor.map_id, G.functor.map_zero, hY0])
    exact hXp ((stableId_eq_zero_iff_c (K := K) X).mp hX0)
  · intro N1 N2 hcomp
    let e12 : Y.obj ≃ₗ[UT K m] N1 × N2 :=
      (Submodule.prodEquivOfIsCompl N1 N2 hcomp).symm
    let e1 : Y ⟶ Y := ofHom (N1.subtype.comp ((fst _ N1 N2).comp e12.toLinearMap))
    let e2 : Y ⟶ Y := ofHom (N2.subtype.comp ((snd _ N1 N2).comp e12.toLinearMap))
    have he12 : e1 + e2 = 𝟙 Y := by
      apply ccExt; apply lmExt; intro y
      exact e12.symm_apply_apply y
    let s1 : (⟨X⟩ : SM K A) ⟶ ⟨X⟩ := G.functor.preimage e1
    let s2 : (⟨X⟩ : SM K A) ⟶ ⟨X⟩ := G.functor.preimage e2
    have hs12 : s1 + s2 = 𝟙 (⟨X⟩ : SM K A) := by
      apply G.functor.map_injective
      rw [G.functor.map_add, G.functor.map_preimage, G.functor.map_preimage, G.functor.map_id, he12]
    obtain ⟨f1, hf1⟩ := Submodule.Quotient.mk_surjective (projSubmodule K A X X) s1
    obtain ⟨f2, hf2⟩ := Submodule.Quotient.mk_surjective (projSubmodule K A X X) s2
    have hdiff_mem : f1 + f2 - 𝟙 X ∈ projSubmodule K A X X := by
      rw [← mk_eq_zero]
      change Qmk f1 + Qmk f2 - 𝟙 (⟨X⟩ : SM K A) = 0
      rw [hf1, hf2, hs12, sub_self]
    let h := f1 + f2 - 𝟙 X
    have hsum : f1.hom.hom + (f2 - h).hom.hom = 1 := by
      have hcat : f1 + (f2 - h) = 𝟙 X := by dsimp [h]; abel
      exact congrArg (fun φ : X ⟶ X => φ.hom.hom) hcat
    rcases isIndecomp_end_local (K := K) (A := A) hXi f1.hom.hom (f2 - h).hom.hom hsum
      with hb1 | hb2
    · let eq1 : X.obj ≃ₗ[A] X.obj := ofBijective f1.hom.hom hb1
      let f1Inv : X ⟶ X := ofHom eq1.symm.toLinearMap
      have hinv1 : s1 ≫ Qmk f1Inv = 𝟙 (⟨X⟩ : SM K A) := by
        rw [← hf1]
        change Qmk (f1 ≫ f1Inv) = Qmk (𝟙 X)
        congr 1; apply ccExt; apply lmExt; intro x
        exact eq1.symm_apply_apply x
      have he1_iso : e1 ≫ G.functor.map (Qmk f1Inv) = 𝟙 Y := by
        rw [← G.functor.map_preimage e1, ← G.functor.map_comp, hinv1, G.functor.map_id]
      right; rw [eq_bot_iff]; intro y hy
      have hy_eq : e1.hom.hom ((G.functor.map (Qmk f1Inv)).hom.hom y) = y := by
        have hcomp_id : G.functor.map (Qmk f1Inv) ≫ e1 = 𝟙 Y := by
          have hinv2 : Qmk f1Inv ≫ s1 = 𝟙 (⟨X⟩ : SM K A) := by
            rw [← hf1]
            change Qmk (f1Inv ≫ f1) = Qmk (𝟙 X)
            congr 1; apply ccExt; apply lmExt; intro x
            exact eq1.apply_symm_apply x
          rw [← G.functor.map_preimage e1, ← G.functor.map_comp, hinv2, G.functor.map_id]
        exact congrArg (fun φ : Y ⟶ Y => φ.hom.hom y) hcomp_id
      have hyN1 : y ∈ N1 := by
        rw [← hy_eq]
        exact (e12 ((G.functor.map (Qmk f1Inv)).hom.hom y)).1.2
      exact (mem_bot _).mpr ((Submodule.disjoint_def.mp hcomp.disjoint) y hyN1 hy)
    · let g2 := f2 - h
      let eq2 : X.obj ≃ₗ[A] X.obj := ofBijective g2.hom.hom hb2
      let g2Inv : X ⟶ X := ofHom eq2.symm.toLinearMap
      have hg2_mk : (Qmk g2 : (⟨X⟩ : SM K A) ⟶ ⟨X⟩) = s2 := by
        rw [← hf2]; change Qmk (f2 - h) = Qmk f2
        rw [Submodule.Quotient.eq]
        have : f2 - h - f2 = -h := by abel
        rw [this]; exact (projSubmodule K A X X).neg_mem hdiff_mem
      have hinv2 : Qmk g2Inv ≫ s2 = 𝟙 (⟨X⟩ : SM K A) := by
        rw [← hg2_mk]
        change Qmk (g2Inv ≫ g2) = Qmk (𝟙 X)
        congr 1; apply ccExt; apply lmExt; intro x
        exact eq2.apply_symm_apply x
      have he2_iso : G.functor.map (Qmk g2Inv) ≫ e2 = 𝟙 Y := by
        rw [← G.functor.map_preimage e2, ← G.functor.map_comp, hinv2, G.functor.map_id]
      left; rw [eq_bot_iff]; intro y hy
      have hy_eq : e2.hom.hom ((G.functor.map (Qmk g2Inv)).hom.hom y) = y :=
        congrArg (fun φ : Y ⟶ Y => φ.hom.hom y) he2_iso
      have hyN2 : y ∈ N2 := by
        rw [← hy_eq]
        exact (e12 ((G.functor.map (Qmk g2Inv)).hom.hom y)).2.2
      exact (mem_bot _).mpr ((Submodule.disjoint_def.mp hcomp.disjoint) y hy hyN2)
structure StableIntervalData (K A : Type) [Field K] [Ring A] [Algebra K A] (m : ℕ) where
  M : ∀ (a b : Fin m), a ≤ b → FG0 A
  hM_ind : ∀ (a b : Fin m) (hab : a ≤ b), IsIndecomp A (M a b hab).obj
  hM_nproj : ∀ (a b : Fin m) (hab : a ≤ b), ¬ MProj A (M a b hab).obj
  hM_class : ∀ (X : FG0 A), IsIndecomp A X.obj → ¬ MProj A X.obj →
    ∃ (a b : Fin m) (hab : a ≤ b), Nonempty (X.obj ≃ₗ[A] (M a b hab).obj)
  hM_uniq : ∀ {a b c d : Fin m} {hab : a ≤ b} {hcd : c ≤ d},
    Nonempty ((M a b hab).obj ≃ₗ[A] (M c d hcd).obj) → a = c ∧ b = d
  canonStable : ∀ (a b c d : Fin m) (hab : a ≤ b) (hcd : c ≤ d),
    a ≤ c → c ≤ b → b ≤ d → ((⟨M a b hab⟩ : SM K A) ⟶ ⟨M c d hcd⟩)
  hM_hom_zero : ∀ {a b c d : Fin m} {hab : a ≤ b} {hcd : c ≤ d},
    ¬(a ≤ c ∧ c ≤ b ∧ b ≤ d) →
    ∀ f : (⟨M a b hab⟩ : SM K A) ⟶ ⟨M c d hcd⟩, f = 0
  hM_hom_one : ∀ {a b c d : Fin m} {hab : a ≤ b} {hcd : c ≤ d}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d)
    (f : (⟨M a b hab⟩ : SM K A) ⟶ ⟨M c d hcd⟩),
    ∃ lam : K, f = lam • canonStable a b c d hab hcd hac hcb hbd
  hM_canon_id : ∀ (a : Fin m),
    canonStable a a a a le_rfl le_rfl le_rfl le_rfl le_rfl = 𝟙 (⟨M a a le_rfl⟩ : SM K A)
  hM_canon_ne : ∀ (a b c d : Fin m) (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d),
    canonStable a b c d hab hcd hac hcb hbd ≠ 0
  hM_canon_comp : ∀ (a b c d e f : Fin m) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hce : c ≤ e) (heb : e ≤ b) (hdf : d ≤ f),
    canonStable a b c d hab hcd hac hcb hbd ≫
      canonStable c d e f hcd hef hce (heb.trans hbd) hdf =
    canonStable a b e f hab hef (hac.trans hce) heb (hbd.trans hdf)
lemma buildSID_class {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Linear K]
    (hGab : ∀ (Y : FG0 (UT K m)),
      IsIndecomp (UT K m) Y.obj →
      ∃ (a b : Fin m), a ≤ b ∧ Nonempty (Y.obj ≃ₗ[UT K m] IntervalMod K m a b))
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (hM_ind : ∀ (a b : Fin m) (hab : a ≤ b), IsIndecomp A (M a b hab).obj)
    (hM_nproj : ∀ (a b : Fin m) (hab : a ≤ b), ¬ MProj A (M a b hab).obj)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    (X : FG0 A) (hXi : IsIndecomp A X.obj) (hXp : ¬ MProj A X.obj) :
    ∃ (a b : Fin m) (hab : a ≤ b), Nonempty (X.obj ≃ₗ[A] (M a b hab).obj) := by
  have hYi := G_preserves_indecomp (K := K) G X hXi hXp
  obtain ⟨a, b, hab, ⟨eI⟩⟩ := hGab (G.functor.obj ⟨X⟩) hYi
  let isoI : G.functor.obj ⟨X⟩ ≅ fgOf (UT K m) (IntervalMod K m a b) :=
    { hom := ofHom eI.toLinearMap
      inv := ofHom eI.symm.toLinearMap
      hom_inv_id := by
        apply ccExt; apply lmExt; intro x; exact eI.symm_apply_apply x
      inv_hom_id := by
        apply ccExt; apply lmExt; intro x; exact eI.apply_symm_apply x }
  let isoG : G.functor.obj ⟨X⟩ ≅ G.functor.obj ⟨M a b hab⟩ := isoI.trans (eG a b hab).symm
  let isoSt : (⟨X⟩ : SM K A) ≅ ⟨M a b hab⟩ :=
    { hom := G.functor.preimage isoG.hom
      inv := G.functor.preimage isoG.inv
      hom_inv_id := G.functor.map_injective (by
        rw [G.functor.map_comp, G.functor.map_preimage, G.functor.map_preimage,
          isoG.hom_inv_id, G.functor.map_id])
      inv_hom_id := G.functor.map_injective (by
        rw [G.functor.map_comp, G.functor.map_preimage, G.functor.map_preimage,
          isoG.inv_hom_id, G.functor.map_id]) }
  exact ⟨a, b, hab,
    iso_of_stableIso_indecomp (K := K) (A := A) hXi (hM_ind a b hab) hXp (hM_nproj a b hab) isoSt⟩
lemma buildSID_uniq {A : Type} [Ring A] [Algebra K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    {a b c d : Fin m} {hab : a ≤ b} {hcd : c ≤ d}
    (he : Nonempty ((M a b hab).obj ≃ₗ[A] (M c d hcd).obj)) : a = c ∧ b = d := by
  obtain ⟨e⟩ := he
  let isoSt : (⟨M a b hab⟩ : SM K A) ≅ ⟨M c d hcd⟩ :=
    { hom := Qmk (ofHom e.toLinearMap)
      inv := Qmk (ofHom e.symm.toLinearMap)
      hom_inv_id := by
        change Qmk _ = Qmk (𝟙 _)
        congr 1; apply ccExt; apply lmExt; intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        change Qmk _ = Qmk (𝟙 _)
        congr 1; apply ccExt; apply lmExt; intro x
        exact e.apply_symm_apply x }
  let isoI := (eG a b hab).symm.trans ((G.functor.mapIso isoSt).trans (eG c d hcd))
  let eI : IntervalMod K m a b ≃ₗ[UT K m] IntervalMod K m c d :=
    { toFun := isoI.hom.hom.hom
      invFun := isoI.inv.hom.hom
      left_inv := fun x => congrArg (fun φ => φ.hom.hom x) isoI.hom_inv_id
      right_inv := fun x => congrArg (fun φ => φ.hom.hom x) isoI.inv_hom_id
      map_add' := isoI.hom.hom.hom.map_add
      map_smul' := isoI.hom.hom.hom.map_smul }
  exact IntervalMod.eq_of_equiv hab hcd eI
lemma buildSID_hom_zero {A : Type} [Ring A] [Algebra K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Additive]
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    {a b c d : Fin m} {hab : a ≤ b} {hcd : c ≤ d}
    (hnot : ¬(a ≤ c ∧ c ≤ b ∧ b ≤ d))
    (f : (⟨M a b hab⟩ : SM K A) ⟶ ⟨M c d hcd⟩) : f = 0 := by
  apply G.functor.map_injective
  rw [G.functor.map_zero]
  let g := (eG a b hab).inv ≫ G.functor.map f ≫ (eG c d hcd).hom
  have hg0 : g.hom.hom = 0 := IntervalMod.hom_eq_zero_of_not_le hab hcd hnot g.hom.hom
  have hgcat : g = 0 := by apply ccExt; exact hg0
  calc G.functor.map f
      = (eG a b hab).hom ≫ g ≫ (eG c d hcd).inv := by
          dsimp [g]
          rw [assoc, assoc, (eG c d hcd).hom_inv_id, comp_id,
            ← assoc, (eG a b hab).hom_inv_id, id_comp]
    _ = 0 := by rw [hgcat, zero_comp, comp_zero]
noncomputable def intervalCanonCat {m : ℕ} (a b c d : Fin m)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    fgOf (UT K m) (IntervalMod K m a b) ⟶
      fgOf (UT K m) (IntervalMod K m c d) :=
  ofHom (V := fgOf (UT K m) (IntervalMod K m a b))
    (W := fgOf (UT K m) (IntervalMod K m c d))
    (IntervalMod.intervalCanonHom (K := K) a b c d hac hcb hbd)
lemma buildSID_hom_one {A : Type} [Ring A] [Algebra K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Linear K]
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    {a b c d : Fin m} {hab : a ≤ b} {hcd : c ≤ d}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d)
    (f : (⟨M a b hab⟩ : SM K A) ⟶ ⟨M c d hcd⟩) :
    ∃ lam : K, f = lam • G.functor.preimage ((eG a b hab).hom ≫
      intervalCanonCat (K := K) a b c d hac hcb hbd ≫ (eG c d hcd).inv) := by
  let g := (eG a b hab).inv ≫ G.functor.map f ≫ (eG c d hcd).hom
  obtain ⟨lam, hlam⟩ := IntervalMod.hom_eq_smul_canon hac hcb hbd g.hom.hom
  refine ⟨lam, G.functor.map_injective ?_⟩
  rw [G.functor.map_smul, G.functor.map_preimage]
  have hgcat : g = lam • intervalCanonCat (K := K) a b c d hac hcb hbd := by
    have h1 : g.hom = (lam • intervalCanonCat (K := K) a b c d hac hcb hbd).hom := by
      apply ModuleCat.hom_ext; apply lmExt; intro v
      have hv := lmCF hlam v
      change g.hom.hom v =
        algebraMap K (UT K m) lam • IntervalMod.intervalCanonHom a b c d hac hcb hbd v
      rw [algebraMap_smul]; exact hv
    exact InducedCategory.hom_ext h1
  have h1 : (eG a b hab).inv ≫ G.functor.map f ≫ (eG c d hcd).hom =
      (eG a b hab).inv ≫ (lam • ((eG a b hab).hom ≫
        intervalCanonCat (K := K) a b c d hac hcb hbd ≫ (eG c d hcd).inv)) ≫
        (eG c d hcd).hom := by
    rw [smul_comp, comp_smul, assoc (eG a b hab).hom,
      assoc (intervalCanonCat (K := K) a b c d hac hcb hbd),
      (eG c d hcd).inv_hom_id, comp_id, Iso.inv_hom_id_assoc]
    exact hgcat
  exact (Iso.cancel_iso_hom_right _ _ (eG c d hcd)).mp
    ((Iso.cancel_iso_inv_left (eG a b hab) _ _).mp h1)
lemma buildSID_canon_id {A : Type} [Ring A] [Algebra K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    (a : Fin m) :
    G.functor.preimage ((eG a a le_rfl).hom ≫
      intervalCanonCat (K := K) a a a a le_rfl le_rfl le_rfl ≫
      (eG a a le_rfl).inv) = 𝟙 (⟨M a a le_rfl⟩ : SM K A) := by
  apply G.functor.map_injective
  rw [G.functor.map_preimage, G.functor.map_id]
  have hid : intervalCanonCat (K := K) a a a a le_rfl le_rfl le_rfl =
      𝟙 (fgOf (UT K m) (IntervalMod K m a a)) := by
    apply ccExt; apply lmExt; intro v; apply IntervalMod.ext; intro i
    change (if h : i.1 ≤ a then v.val ⟨i.1, le_rfl.trans i.2.1, h⟩ else 0) = v.val i
    rw [dif_pos i.2.2]
  rw [hid, id_comp, (eG a a le_rfl).hom_inv_id]
lemma buildSID_canon_ne {A : Type} [Ring A] [Algebra K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Additive]
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    (a b c d : Fin m) (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    G.functor.preimage ((eG a b hab).hom ≫
      intervalCanonCat (K := K) a b c d hac hcb hbd ≫
      (eG c d hcd).inv) ≠ 0 := by
  intro h0
  have hm := congrArg G.functor.map h0
  rw [G.functor.map_preimage, G.functor.map_zero] at hm
  have h1 : intervalCanonCat (K := K) a b c d hac hcb hbd ≫ (eG c d hcd).inv = 0 := by
    apply (Iso.cancel_iso_hom_left (eG a b hab) _ _).mp
    rw [comp_zero]; exact hm
  have hcat : intervalCanonCat (K := K) a b c d hac hcb hbd = 0 := by
    apply (Iso.cancel_iso_inv_right _ _ (eG c d hcd)).mp
    rw [zero_comp]; exact h1
  exact IntervalMod.intervalCanonHom_ne_zero a b c d hac hcb hbd
    (congrArg (fun φ : fgOf (UT K m) (IntervalMod K m a b) ⟶
      fgOf (UT K m) (IntervalMod K m c d) => φ.hom.hom) hcat)
lemma buildSID_canon_comp {A : Type} [Ring A] [Algebra K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b))
    (a b c d e f : Fin m) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hce : c ≤ e) (heb : e ≤ b) (hdf : d ≤ f) :
    G.functor.preimage ((eG a b hab).hom ≫
      intervalCanonCat (K := K) a b c d hac hcb hbd ≫
      (eG c d hcd).inv) ≫
    G.functor.preimage ((eG c d hcd).hom ≫
      intervalCanonCat (K := K) c d e f hce (heb.trans hbd) hdf ≫
      (eG e f hef).inv) =
    G.functor.preimage ((eG a b hab).hom ≫
      intervalCanonCat (K := K) a b e f (hac.trans hce) heb (hbd.trans hdf) ≫
      (eG e f hef).inv) := by
  apply G.functor.map_injective
  rw [G.functor.map_comp, G.functor.map_preimage, G.functor.map_preimage, G.functor.map_preimage]
  rw [assoc, assoc, ← assoc (eG c d hcd).inv (eG c d hcd).hom,
    (eG c d hcd).inv_hom_id, id_comp,
    ← assoc (intervalCanonCat (K := K) a b c d hac hcb hbd)]
  have hcomp_cat :
      intervalCanonCat (K := K) a b c d hac hcb hbd ≫
        intervalCanonCat (K := K) c d e f hce (heb.trans hbd) hdf =
      intervalCanonCat (K := K) a b e f (hac.trans hce) heb (hbd.trans hdf) := by
    apply ccExt
    exact IntervalMod.intervalCanonHom_comp a b c d e f hac hcb hbd hce heb hdf
  rw [hcomp_cat]
noncomputable def buildStableIntervalDataAux {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Linear K] [G.functor.Additive]
    (hGab : ∀ (Y : FG0 (UT K m)),
      IsIndecomp (UT K m) Y.obj →
      ∃ (a b : Fin m), a ≤ b ∧ Nonempty (Y.obj ≃ₗ[UT K m] IntervalMod K m a b))
    (M : ∀ (a b : Fin m), a ≤ b → FG0 A)
    (hM_ind : ∀ (a b : Fin m) (hab : a ≤ b), IsIndecomp A (M a b hab).obj)
    (hM_nproj : ∀ (a b : Fin m) (hab : a ≤ b), ¬ MProj A (M a b hab).obj)
    (eG : ∀ (a b : Fin m) (hab : a ≤ b),
      G.functor.obj ⟨M a b hab⟩ ≅ fgOf (UT K m) (IntervalMod K m a b)) :
    StableIntervalData K A m :=
  { M := M
    hM_ind := hM_ind
    hM_nproj := hM_nproj
    hM_class := buildSID_class (K := K) G hGab M hM_ind hM_nproj eG
    hM_uniq := buildSID_uniq (K := K) G M eG
    canonStable := fun a b c d hab hcd hac hcb hbd =>
      G.functor.preimage ((eG a b hab).hom ≫
        intervalCanonCat (K := K) a b c d hac hcb hbd ≫ (eG c d hcd).inv)
    hM_hom_zero := buildSID_hom_zero (K := K) G M eG
    hM_hom_one := buildSID_hom_one (K := K) G M eG
    hM_canon_id := buildSID_canon_id (K := K) G M eG
    hM_canon_ne := buildSID_canon_ne (K := K) G M eG
    hM_canon_comp := buildSID_canon_comp (K := K) G M eG }
noncomputable def buildStableIntervalData {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (G : SM K A ≌ FG0 (UT K m))
    [G.functor.Linear K]
    (hGab : ∀ (Y : FG0 (UT K m)),
      IsIndecomp (UT K m) Y.obj →
      ∃ (a b : Fin m), a ≤ b ∧ Nonempty (Y.obj ≃ₗ[UT K m] IntervalMod K m a b)) :
    StableIntervalData K A m :=
  have _iAdd : G.functor.Additive := stableModCat_equiv_additive (K := K) G
  have hex : ∀ (a b : Fin m), a ≤ b →
      ∃ (M : FG0 A),
        IsIndecomp A M.obj ∧ ¬ MProj A M.obj ∧
        Nonempty (G.functor.obj ⟨M⟩ ≅ fgOf (UT K m) (IntervalMod K m a b)) :=
    fun a b hab => extract_indecomp_preimage (K := K) G
      (fgOf (UT K m) (IntervalMod K m a b)) (IntervalMod.isIndecomp hab)
  buildStableIntervalDataAux (K := K) G hGab
    (fun a b hab => (hex a b hab).choose)
    (fun a b hab => (hex a b hab).choose_spec.1)
    (fun a b hab => (hex a b hab).choose_spec.2.1)
    (fun a b hab => (hex a b hab).choose_spec.2.2.some)
def M_congr {A : Type} [Ring A] [Algebra K A] {m : ℕ} (D : StableIntervalData K A m)
    {a1 a2 b1 b2 : Fin m} (ha : a1 = a2) (hb : b1 = b2) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    (D.M a1 b1 h1).obj ≃ₗ[A] (D.M a2 b2 h2).obj := by
  subst ha; subst hb; exact LinearEquiv.refl A _
structure Step1Data (K A : Type) [Field K] [Ring A] [Algebra K A] (m : ℕ)
    (D : StableIntervalData K A m) where
  hS_simple : ∀ r : Fin m, ISim A (D.M r r le_rfl).obj
  hS_end : ∀ (r : Fin m) (f : (D.M r r le_rfl).obj →ₗ[A] (D.M r r le_rfl).obj),
    ∃ c : K, ∀ x : (D.M r r le_rfl).obj, f x = algebraMap K A c • x
  hS_kDimEnd : ∀ r : Fin m, kDimHom K A (D.M r r le_rfl).obj (D.M r r le_rfl).obj = 1
  hSimple_class : ∀ (V : FG0 A), ISim A V.obj →
    ¬ MProj A V.obj → ∃ r : Fin m, Nonempty (V.obj ≃ₗ[A] (D.M r r le_rfl).obj)
  hM_top : ∀ (a b : Fin m) (hab : a ≤ b) (N : Submodule A (D.M a b hab).obj),
    IsCoatom N → Nonempty (((D.M a b hab).obj ⧸ N) ≃ₗ[A] (D.M b b le_rfl).obj)
  hM_local : ∀ (a b : Fin m) (hab : a ≤ b),
    ∃! N : Submodule A (D.M a b hab).obj, IsCoatom N
  hIndecomp_local : ∀ (X : FG0 A), IsIndecomp A X.obj →
    ∃! N : Submodule A X.obj, IsCoatom N
abbrev Step1Data.S {A : Type} [Ring A] [Algebra K A] {m : ℕ}
    {D : StableIntervalData K A m} (_ : Step1Data K A m D) (r : Fin m) : FG0 A :=
  D.M r r le_rfl
lemma buildStep1Data {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (D : StableIntervalData K A m) : Step1Data K A m D := by
  let S : Fin m → FG0 A := fun r => D.M r r le_rfl
  have hS_simple : ∀ r : Fin m, ISim A (S r).obj := by
    suffices h : ∀ (d : ℕ) (r : Fin m), m - 1 - r.val = d → ISim A (S r).obj by
      intro r; exact h (m - 1 - r.val) r rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hd
      obtain ⟨N, hNcoat⟩ := exists_maximal_submodule (K := K) (A := A) (D.hM_ind r r le_rfl).1
      have _iFinV : MFin A ((S r).obj ⧸ N) :=
        of_surjective N.mkQ (mkQ_surjective N)
      let V : FG0 A := fgOf A ((S r).obj ⧸ N)
      have hVsimple : ISim A V.obj := isSimpleModule_quot_of_isCoatom hNcoat
      have hVi : IsIndecomp A V.obj := simple_isIndecomp hVsimple
      let q : S r ⟶ V := ofHom N.mkQ
      have hq_ne : q ≠ 0 := by
        intro hq0
        rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule hVsimple)) with ⟨v1, v2, hv⟩
        obtain ⟨x1, rfl⟩ := mkQ_surjective N v1
        obtain ⟨x2, rfl⟩ := mkQ_surjective N v2
        have h1 : N.mkQ x1 = 0 := congrArg (fun φ : S r ⟶ V => φ.hom.hom x1) hq0
        have h2 : N.mkQ x2 = 0 := congrArg (fun φ : S r ⟶ V => φ.hom.hom x2) hq0
        exact hv (h1.trans h2.symm)
      have hVnp : ¬ MProj A V.obj := by
        intro hVp
        exact hq_ne (no_proj_factor_to_simple (K := K) (A := A)
          (D.hM_ind r r le_rfl) (D.hM_nproj r r le_rfl) hVsimple
          ⟨V, hVp, q, 𝟙 V, comp_id q⟩)
      obtain ⟨c, e, hce, ⟨eV⟩⟩ := D.hM_class V hVi hVnp
      have hMce_simple : ISim A (D.M c e hce).obj := isSimpleModule_of_equiv eV hVsimple
      let f : S r ⟶ D.M c e hce := ofHom (eV.toLinearMap.comp N.mkQ)
      have hf_ne : f ≠ 0 := by
        intro hf0; apply hq_ne; apply ccExt; apply lmExt; intro x
        exact eV.injective ((congrArg (fun φ : S r ⟶ D.M c e hce => φ.hom.hom x) hf0).trans
          (map_zero eV).symm)
      have hf_st : (Qmk f : (⟨D.M r r le_rfl⟩ : SM K A) ⟶ ⟨D.M c e hce⟩) ≠ 0 := by
        intro hz
        rw [mk_eq_zero, mem_projSubmodule_iff_local] at hz
        exact hf_ne (no_proj_factor_to_simple (K := K) (A := A)
          (D.hM_ind r r le_rfl) (D.hM_nproj r r le_rfl) hMce_simple hz)
      have hineq : r ≤ c ∧ c ≤ r ∧ r ≤ e := by
        by_contra hnot
        exact hf_st (D.hM_hom_zero hnot (Qmk f))
      have hcr : c = r := le_antisymm hineq.2.1 hineq.1
      have her : e = r := by
        by_contra hne
        have hlt : r < e := lt_of_le_of_ne hineq.2.2 (Ne.symm hne)
        have hSe_simple : ISim A (S e).obj :=
          ih (m - 1 - e.val) (by have : r.val < e.val := hlt; omega) e rfl
        let st := D.canonStable c e e e hce le_rfl hce le_rfl le_rfl
        obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective (projSubmodule K A _ _) st
        have hg_ne : g.hom.hom ≠ 0 := by
          intro hg0
          apply D.hM_canon_ne c e e e hce le_rfl hce le_rfl le_rfl
          change st = 0; rw [← hg]
          have : g = 0 := by apply ccExt; exact hg0
          rw [this]; rfl
        have hbij : Bijective g.hom.hom :=
          simple_hom_bijective_of_ne_zero hMce_simple hSe_simple g.hom.hom hg_ne
        have heq := D.hM_uniq ⟨ofBijective g.hom.hom hbij⟩
        exact hne (heq.1.symm.trans hcr)
      subst c; subst e
      have hdimV : kDim K A ((D.M r r le_rfl).obj ⧸ N) = kDim K A (D.M r r le_rfl).obj :=
        kDim_eq_of_equiv (K := K) (A := A) eV
      have _iFinN : MFin A N := submodule_finite_a (K := K) N
      have hadd := kDim_add_of_exact (K := K) (A := A) N.subtype N.mkQ val_injective
        (mkQ_surjective N) (by rw [range_subtype, ker_mkQ])
      have hdimN : kDim K A N = 0 := by omega
      have hsubN : Subsingleton N := (kDim_eq_zero_iff_subsingleton (K := K) (A := A)).mp hdimN
      have hNbot : N = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        have h0 : (⟨x, hx⟩ : N) = 0 := Subsingleton.elim _ _
        exact (mem_bot _).mpr (congrArg Subtype.val h0)
      have eBot : ((S r).obj ⧸ N) ≃ₗ[A] (S r).obj := Submodule.quotEquivOfEqBot N hNbot
      exact isSimpleModule_of_equiv eBot hVsimple
  have hS_end : ∀ (r : Fin m) (f : (S r).obj →ₗ[A] (S r).obj),
      ∃ c : K, ∀ x : (S r).obj, f x = algebraMap K A c • x := fun r f => by
    let fCat : S r ⟶ S r := ofHom f
    obtain ⟨c, hc⟩ := D.hM_hom_one le_rfl le_rfl le_rfl
      (Qmk fCat : (⟨D.M r r le_rfl⟩ : SM K A) ⟶ ⟨D.M r r le_rfl⟩)
    rw [D.hM_canon_id r] at hc
    have hfp : FactorsThroughProj A (fCat - c • 𝟙 (S r)) := by
      rw [← mem_projSubmodule_iff_local (K := K), ← mk_eq_zero]
      change Qmk fCat - c • 𝟙 (⟨S r⟩ : SM K A) = 0
      rw [hc, sub_self]
    have h0 : fCat - c • 𝟙 (S r) = 0 :=
      no_proj_factor_to_simple (K := K) (A := A) (D.hM_ind r r le_rfl) (D.hM_nproj r r le_rfl)
        (hS_simple r) hfp
    refine ⟨c, fun x => ?_⟩
    have hx := congrArg (fun φ : S r ⟶ S r => φ.hom.hom x) h0
    change f x - algebraMap K A c • x = 0 at hx
    exact sub_eq_zero.mp hx
  have hS_kDimEnd : ∀ r : Fin m, kDimHom K A (S r).obj (S r).obj = 1 := fun r =>
    kDimHom_eq_one_of_scalar_end (K := K) (A := A) (D.hM_ind r r le_rfl).1 (hS_end r)
  have hSimple_class : ∀ (V : FG0 A), ISim A V.obj →
      ¬ MProj A V.obj → ∃ r : Fin m, Nonempty (V.obj ≃ₗ[A] (S r).obj) := by
    intro V hVs hVnp
    obtain ⟨c, e, hce, ⟨eV⟩⟩ := D.hM_class V (simple_isIndecomp hVs) hVnp
    have hMce_s : ISim A (D.M c e hce).obj := isSimpleModule_of_equiv eV hVs
    let st := D.canonStable c e e e hce le_rfl hce le_rfl le_rfl
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective (projSubmodule K A _ _) st
    have hg_ne : g.hom.hom ≠ 0 := by
      intro hg0; apply D.hM_canon_ne c e e e hce le_rfl hce le_rfl le_rfl
      change st = 0; rw [← hg]; have : g = 0 := by apply ccExt; exact hg0
      rw [this]; rfl
    have hbij := simple_hom_bijective_of_ne_zero hMce_s (hS_simple e) g.hom.hom hg_ne
    exact ⟨e, ⟨eV.trans (ofBijective g.hom.hom hbij)⟩⟩
  have hM_top : ∀ (a b : Fin m) (hab : a ≤ b) (N : Submodule A (D.M a b hab).obj),
      IsCoatom N → Nonempty (((D.M a b hab).obj ⧸ N) ≃ₗ[A] (S b).obj) := by
    intro a b hab N hNcoat
    have _iFinV : MFin A ((D.M a b hab).obj ⧸ N) :=
      of_surjective N.mkQ (mkQ_surjective N)
    let V : FG0 A := fgOf A ((D.M a b hab).obj ⧸ N)
    have hVs : ISim A V.obj := isSimpleModule_quot_of_isCoatom hNcoat
    let q : D.M a b hab ⟶ V := ofHom N.mkQ
    have hq_ne : q ≠ 0 := by
      intro hq0
      rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule hVs)) with ⟨v1, v2, hv⟩
      obtain ⟨x1, rfl⟩ := mkQ_surjective N v1
      obtain ⟨x2, rfl⟩ := mkQ_surjective N v2
      exact hv ((congrArg (fun φ : D.M a b hab ⟶ V => φ.hom.hom x1) hq0).trans
        (congrArg (fun φ : D.M a b hab ⟶ V => φ.hom.hom x2) hq0).symm)
    have hVnp : ¬ MProj A V.obj := fun hVp =>
      hq_ne (no_proj_factor_to_simple (K := K) (A := A) (D.hM_ind a b hab) (D.hM_nproj a b hab)
        hVs ⟨V, hVp, q, 𝟙 V, comp_id q⟩)
    obtain ⟨r, ⟨eV⟩⟩ := hSimple_class V hVs hVnp
    let f : D.M a b hab ⟶ S r := ofHom (eV.toLinearMap.comp N.mkQ)
    have hf_ne : f ≠ 0 := by
      intro hf0; apply hq_ne; apply ccExt; apply lmExt; intro x
      exact eV.injective ((congrArg (fun φ : D.M a b hab ⟶ S r => φ.hom.hom x) hf0).trans
        (map_zero eV).symm)
    have hf_st : (Qmk f : (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M r r le_rfl⟩) ≠ 0 := by
      intro hz
      rw [mk_eq_zero, mem_projSubmodule_iff_local] at hz
      exact hf_ne (no_proj_factor_to_simple (K := K) (A := A)
        (D.hM_ind a b hab) (D.hM_nproj a b hab) (hS_simple r) hz)
    have hineq : a ≤ r ∧ r ≤ b ∧ b ≤ r := by
      by_contra hnot; exact hf_st (D.hM_hom_zero hnot (Qmk f))
    have hrb : r = b := le_antisymm hineq.2.1 hineq.2.2
    subst hrb
    exact ⟨eV⟩
  have hM_local : ∀ (a b : Fin m) (hab : a ≤ b),
      ∃! N : Submodule A (D.M a b hab).obj, IsCoatom N := by
    intro a b hab
    obtain ⟨N1, hN1⟩ := exists_maximal_submodule (K := K) (A := A) (D.hM_ind a b hab).1
    refine ⟨N1, hN1, fun N2 hN2 => ?_⟩
    obtain ⟨e1⟩ := hM_top a b hab N1 hN1
    obtain ⟨e2⟩ := hM_top a b hab N2 hN2
    let p1 : D.M a b hab ⟶ S b := ofHom (e1.toLinearMap.comp N1.mkQ)
    let p2 : D.M a b hab ⟶ S b := ofHom (e2.toLinearMap.comp N2.mkQ)
    obtain ⟨c1, hc1⟩ := D.hM_hom_one hab le_rfl le_rfl
      (Qmk p1 : (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M b b le_rfl⟩)
    obtain ⟨c2, hc2⟩ := D.hM_hom_one hab le_rfl le_rfl
      (Qmk p2 : (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M b b le_rfl⟩)
    have hp1_ne : p1 ≠ 0 := by
      intro h0
      rcases (nontrivial_iff.mp (D.hM_ind b b le_rfl).1) with ⟨v1, v2, hv⟩
      obtain ⟨x1, hx1⟩ := (e1.surjective.comp (mkQ_surjective N1)) v1
      obtain ⟨x2, hx2⟩ := (e1.surjective.comp (mkQ_surjective N1)) v2
      have h1 : v1 = 0 := hx1.symm.trans (congrArg (fun φ : D.M a b hab ⟶ S b => φ.hom.hom x1) h0)
      have h2 : v2 = 0 := hx2.symm.trans (congrArg (fun φ : D.M a b hab ⟶ S b => φ.hom.hom x2) h0)
      exact hv (h1.trans h2.symm)
    have hc1_ne : c1 ≠ 0 := by
      intro hc; rw [hc, zero_smul] at hc1
      rw [mk_eq_zero, mem_projSubmodule_iff_local] at hc1
      exact hp1_ne (no_proj_factor_to_simple (K := K) (A := A)
        (D.hM_ind a b hab) (D.hM_nproj a b hab) (hS_simple b) hc1)
    have hp2_ne : p2 ≠ 0 := by
      intro h0
      rcases (nontrivial_iff.mp (D.hM_ind b b le_rfl).1) with ⟨v1, v2, hv⟩
      obtain ⟨x1, hx1⟩ := (e2.surjective.comp (mkQ_surjective N2)) v1
      obtain ⟨x2, hx2⟩ := (e2.surjective.comp (mkQ_surjective N2)) v2
      have h1 : v1 = 0 := hx1.symm.trans (congrArg (fun φ : D.M a b hab ⟶ S b => φ.hom.hom x1) h0)
      have h2 : v2 = 0 := hx2.symm.trans (congrArg (fun φ : D.M a b hab ⟶ S b => φ.hom.hom x2) h0)
      exact hv (h1.trans h2.symm)
    have hc2_ne : c2 ≠ 0 := by
      intro hc; rw [hc, zero_smul] at hc2
      rw [mk_eq_zero, mem_projSubmodule_iff_local] at hc2
      exact hp2_ne (no_proj_factor_to_simple (K := K) (A := A)
        (D.hM_ind a b hab) (D.hM_nproj a b hab) (hS_simple b) hc2)
    have hlin : p2 - (c2 * c1⁻¹) • p1 = 0 := by
      apply no_proj_factor_to_simple (K := K) (A := A)
        (D.hM_ind a b hab) (D.hM_nproj a b hab) (hS_simple b)
      rw [← mem_projSubmodule_iff_local (K := K), ← mk_eq_zero]
      change (projSubmodule K A (D.M a b hab) (S b)).mkQ (p2 - (c2 * c1⁻¹) • p1) = 0
      rw [map_sub, map_smul]
      change (Qmk p2 : (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M b b le_rfl⟩) -
        (c2 * c1⁻¹) • Qmk p1 = 0
      rw [hc1, hc2, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one, sub_self]
    have hker1 : ker p1.hom.hom = N1 := by
      ext x; change e1 (Qmk x) = 0 ↔ x ∈ N1
      rw [map_eq_zero_iff e1 e1.injective, mk_eq_zero]
    have hker2 : ker p2.hom.hom = N2 := by
      ext x; change e2 (Qmk x) = 0 ↔ x ∈ N2
      rw [map_eq_zero_iff e2 e2.injective, mk_eq_zero]
    rw [← hker1, ← hker2]; ext x
    have hx := congrArg (fun φ : D.M a b hab ⟶ S b => φ.hom.hom x) hlin
    change p2.hom.hom x - algebraMap K A (c2 * c1⁻¹) • p1.hom.hom x = 0 at hx
    have hpeq : p2.hom.hom x = algebraMap K A (c2 * c1⁻¹) • p1.hom.hom x := sub_eq_zero.mp hx
    change p2.hom.hom x = 0 ↔ p1.hom.hom x = 0
    rw [hpeq]
    constructor
    · intro h0
      have hne : c2 * c1⁻¹ ≠ 0 := mul_ne_zero hc2_ne (inv_ne_zero hc1_ne)
      have := congrArg (fun v : (S b).obj => algebraMap K A (c2 * c1⁻¹)⁻¹ • v) h0
      simp only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at this
      exact this
    · intro h0; rw [h0, smul_zero]
  have hIndecomp_local : ∀ (X : FG0 A), IsIndecomp A X.obj →
      ∃! N : Submodule A X.obj, IsCoatom N := by
    intro X hXi
    by_cases hXp : MProj A X.obj
    · exact proj_indecomp_unique_maximal (K := K) (A := A) hXp hXi
    · obtain ⟨a, b, hab, ⟨e⟩⟩ := D.hM_class X hXi hXp
      obtain ⟨N0, hN0, hN0u⟩ := hM_local a b hab
      refine ⟨N0.map e.symm.toLinearMap, ?_, ?_⟩
      · refine ⟨fun htop => hN0.1 ?_, fun U hU => ?_⟩
        · rw [eq_top_iff]; intro y _
          have hmem : e.symm y ∈ N0.map e.symm.toLinearMap := by rw [htop]; trivial
          rcases hmem with ⟨z, hz, hzy⟩
          rw [← e.symm.injective hzy]; exact hz
        · have hUmap : N0 < U.map e.toLinearMap := by
            refine lt_of_le_of_ne ?_ ?_
            · intro y hy
              have hmem : e.symm y ∈ U := (le_of_lt hU) ⟨y, hy, rfl⟩
              exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
            · intro heq; apply ne_of_lt hU
              apply le_antisymm (le_of_lt hU)
              intro x hx
              have hmem : e x ∈ N0 := heq.symm ▸ ⟨x, hx, rfl⟩
              exact ⟨e x, hmem, e.symm_apply_apply x⟩
          have htop : U.map e.toLinearMap = ⊤ := hN0.2 _ hUmap
          rw [eq_top_iff]; intro x _
          have hmem : e x ∈ U.map e.toLinearMap := by rw [htop]; trivial
          rcases hmem with ⟨z, hz, hzx⟩
          rw [← e.injective hzx]; exact hz
      · intro L hL
        have hLmap : IsCoatom (L.map e.toLinearMap) := by
          refine ⟨fun htop => hL.1 ?_, fun U hU => ?_⟩
          · rw [eq_top_iff]; intro x _
            have hmem : e x ∈ L.map e.toLinearMap := by rw [htop]; trivial
            rcases hmem with ⟨z, hz, hzx⟩
            rw [← e.injective hzx]; exact hz
          · have hUmap : L < U.map e.symm.toLinearMap := by
              refine lt_of_le_of_ne ?_ ?_
              · intro x hx
                have hmem : e x ∈ U := (le_of_lt hU) ⟨x, hx, rfl⟩
                exact ⟨e x, hmem, e.symm_apply_apply x⟩
              · intro heq; apply ne_of_lt hU
                apply le_antisymm (le_of_lt hU)
                intro y hy
                have hmem : e.symm y ∈ L := heq.symm ▸ ⟨y, hy, rfl⟩
                exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
            have htop : U.map e.symm.toLinearMap = ⊤ := hL.2 _ hUmap
            rw [eq_top_iff]; intro y _
            have hmem : e.symm y ∈ U.map e.symm.toLinearMap := by rw [htop]; trivial
            rcases hmem with ⟨z, hz, hzy⟩
            rw [← e.symm.injective hzy]; exact hz
        have hEq : L.map e.toLinearMap = N0 := hN0u _ hLmap
        have := congrArg (Submodule.map e.symm.toLinearMap) hEq
        rw [← Submodule.map_comp] at this
        have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
          ext x; exact e.symm_apply_apply x
        rw [hid, Submodule.map_id] at this
        exact this
  exact
    { hS_simple := hS_simple
      hS_end := hS_end
      hS_kDimEnd := hS_kDimEnd
      hSimple_class := hSimple_class
      hM_top := hM_top
      hM_local := hM_local
      hIndecomp_local := hIndecomp_local }
structure Step2Data (K A : Type) [Field K] [Ring A] [Algebra K A] (m : ℕ)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D) where
  hM_uniserial : ∀ (a b : Fin m) (hab : a ≤ b),
    HasUniserialFactors A (D.M a b hab).obj
      (intervalList S1.S a (b.val - a.val + 1) (by omega))
  hM_rad_iso : ∀ (a b : Fin m) (hab : a < b) (N : Submodule A (D.M a b (le_of_lt hab)).obj),
    IsCoatom N →
    Nonempty ((D.M a ⟨b.val - 1, by omega⟩
      (by change a.val ≤ b.val - 1; have : a.val < b.val := hab; omega)).obj ≃ₗ[A] N)
lemma buildStep2Data {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (D : StableIntervalData K A m) (S1 : Step1Data K A m D) :
    Step2Data K A m D S1 := by
  have hmain : ∀ (d : ℕ) (a b : Fin m) (hab : a ≤ b) (hd : b.val - a.val = d),
      HasUniserialFactors A (D.M a b hab).obj
        (intervalList S1.S a (d + 1) (by have : a.val ≤ b.val := hab; omega)) ∧
      (∀ (hlt : a < b) (N : Submodule A (D.M a b hab).obj), IsCoatom N →
        Nonempty ((D.M a ⟨b.val - 1, by omega⟩
          (by change a.val ≤ b.val - 1; have : a.val < b.val := hlt; omega)).obj ≃ₗ[A] N)) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have hEq : a = b := Fin.ext (by have : a.val ≤ b.val := hab; omega)
      subst hEq
      refine ⟨?_, fun hlt => (lt_irrefl a hlt).elim⟩
      have hlist : intervalList S1.S a 1 (by omega) = [S1.S a] := rfl
      rw [hlist]
      exact HasUniserialFactors.of_simple (S1.hS_simple a)
    | succ d' ih =>
      intro a b hab hd
      let b' : Fin m := ⟨b.val - 1, by omega⟩
      have hab' : a ≤ b' := by change a.val ≤ b.val - 1; have : a.val ≤ b.val := hab; omega
      have hbb' : b' ≤ b := by change b.val - 1 ≤ b.val; omega
      have hb'lt : b' < b := by change b.val - 1 < b.val; omega
      have hih : HasUniserialFactors A (D.M a b' hab').obj
          (intervalList S1.S a (d' + 1) (by omega)) :=
        (ih a b' hab' (by change b.val - 1 - a.val = d'; omega)).1
      obtain ⟨N0, hN0, hN0u⟩ := S1.hM_local a b hab
      obtain ⟨eTop⟩ := S1.hM_top a b hab N0 hN0
      let stι := D.canonStable a b' a b hab' hab le_rfl hab' hbb'
      obtain ⟨ιCat, hιCat⟩ := Submodule.Quotient.mk_surjective (projSubmodule K A _ _) stι
      let ι : (D.M a b' hab').obj →ₗ[A] (D.M a b hab).obj := ιCat.hom.hom
      have hrange_le : range ι ≤ N0 := by
        let compF : D.M a b' hab' ⟶ S1.S b :=
          ofHom (eTop.toLinearMap.comp (N0.mkQ.comp ι))
        have hcomp_st : (Qmk compF :
            (⟨D.M a b' hab'⟩ : SM K A) ⟶ ⟨D.M b b le_rfl⟩) = 0 :=
          D.hM_hom_zero (fun h => not_le_of_gt hb'lt h.2.1) (Qmk compF)
        rw [mk_eq_zero, mem_projSubmodule_iff_local] at hcomp_st
        have hcomp0 : compF = 0 :=
          no_proj_factor_to_simple (K := K) (A := A) (D.hM_ind a b' hab') (D.hM_nproj a b' hab')
            (S1.hS_simple b) hcomp_st
        rintro _ ⟨x, rfl⟩
        have hx : eTop (N0.mkQ (ι x)) = 0 :=
          congrArg (fun φ : D.M a b' hab' ⟶ S1.S b => φ.hom.hom x) hcomp0
        exact (mk_eq_zero N0).mp (eTop.injective (hx.trans (map_zero eTop).symm))
      have hι_inj : fInj ι := by
        rw [← LinearMap.ker_eq_bot]
        let L := ker ι
        obtain ⟨j, hjle, hLf, hQf⟩ := HasUniserialFactors.submodules_classified hih L
        rw [intervalList_length] at hjle
        rw [intervalList_take S1.S a (d' + 1) j (by omega) hjle] at hLf
        rw [intervalList_drop S1.S a (d' + 1) j (by omega) hjle] at hQf
        by_cases hj0 : j = 0
        · subst hj0
          have _iFinL : MFin A L := submodule_finite_a (K := K) L
          have hdimL : kDim K A L = 0 := by
            rw [HasUniserialFactors.kDim_eq hLf]; simp [intervalList]
          have hsubL := (kDim_eq_zero_iff_subsingleton (K := K) (A := A)).mp hdimL
          rw [eq_bot_iff]; intro x hx
          exact (mem_bot _).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : L) 0))
        · exfalso
          by_cases hjtop : j = d' + 1
          · subst hjtop
            have _iFinQ : MFin A ((D.M a b' hab').obj ⧸ L) :=
              of_surjective L.mkQ (mkQ_surjective L)
            have hdimQ : kDim K A ((D.M a b' hab').obj ⧸ L) = 0 := by
              rw [HasUniserialFactors.kDim_eq hQf]; simp [intervalList]
            have hsubQ := (kDim_eq_zero_iff_subsingleton (K := K) (A := A)).mp hdimQ
            have hι0 : ιCat = 0 := by
              apply ccExt; apply lmExt; intro x
              have hx : L.mkQ x = 0 := Subsingleton.elim _ _
              exact (mk_eq_zero L).mp hx
            apply D.hM_canon_ne a b' a b hab' hab le_rfl hab' hbb'
            change stι = 0; rw [← hιCat, hι0]; rfl
          · have hpos : 1 ≤ d' + 1 - j := by omega
            let I := range ι
            have _iFinI : MFin A I := submodule_finite_a (K := K) I
            let eI : ((D.M a b' hab').obj ⧸ L) ≃ₗ[A] I := ι.quotKerEquivRange
            have hIf : HasUniserialFactors A I
                (intervalList S1.S (a.val + j) (d' + 1 - j) (by omega)) :=
              HasUniserialFactors.of_equiv eI hQf
            have hIappend : intervalList S1.S (a.val + j) (d' + 1 - j) (by omega) =
                intervalList S1.S (a.val + j) (d' - j) (by omega) ++ [S1.S b'] := by
              rw [intervalList_congr S1.S rfl
                (show d' + 1 - j = (d' - j) + 1 by omega) _ (by omega)]
              rw [intervalList_succ_end]
              congr 2; congr 1; apply Fin.ext; change a.val + j + (d' - j) = b.val - 1; omega
            rw [hIappend] at hIf
            obtain ⟨NI, hNIc, hNIu, _, ⟨eITop⟩⟩ :=
              HasUniserialFactors.unique_max_of_append (S1.hS_simple b') hIf
            have hIind : IsIndecomp A I :=
              local_isIndecomp (K := K) (A := A) ⟨NI, hNIc, hNIu⟩
            let IObj : FG0 A := fgOf A I
            let g1 : D.M a b' hab' ⟶ IObj := ofHom ι.rangeRestrict
            let g2 : IObj ⟶ D.M a b hab := ofHom I.subtype
            have hg12 : g1 ≫ g2 = ιCat := by
              apply ccExt; apply lmExt; intro x; rfl
            have hInp : ¬ MProj A I := fun hIp => by
              apply D.hM_canon_ne a b' a b hab' hab le_rfl hab' hbb'
              change stι = 0; rw [← hιCat, mk_eq_zero, mem_projSubmodule_iff_local]
              exact ⟨IObj, hIp, g1, g2, hg12⟩
            obtain ⟨c, e, hce, ⟨eIM⟩⟩ := D.hM_class IObj hIind hInp
            have hNI_map : IsCoatom (NI.map eIM.toLinearMap) := by
              refine ⟨fun htop => hNIc.1 ?_, fun U hU => ?_⟩
              · rw [eq_top_iff]; intro x _
                have hm : eIM x ∈ NI.map eIM.toLinearMap := by rw [htop]; trivial
                rcases hm with ⟨z, hz, hzx⟩; rw [← eIM.injective hzx]; exact hz
              · have hU' : NI < U.map eIM.symm.toLinearMap := by
                  refine lt_of_le_of_ne ?_ ?_
                  · intro x hx; exact ⟨eIM x, (le_of_lt hU) ⟨x, hx, rfl⟩, eIM.symm_apply_apply x⟩
                  · intro heq; apply ne_of_lt hU
                    apply le_antisymm (le_of_lt hU)
                    intro y hy
                    exact ⟨eIM.symm y, heq.symm ▸ ⟨y, hy, rfl⟩, eIM.apply_symm_apply y⟩
                have htop := hNIc.2 _ hU'
                rw [eq_top_iff]; intro y _
                have hm : eIM.symm y ∈ U.map eIM.symm.toLinearMap := by rw [htop]; trivial
                rcases hm with ⟨z, hz, hzy⟩; rw [← eIM.symm.injective hzy]; exact hz
            obtain ⟨eMTop⟩ := S1.hM_top c e hce _ hNI_map
            have hSe_eq : e = b' := by
              let φ : (I ⧸ NI) →ₗ[A] ((D.M c e hce).obj ⧸ NI.map eIM.toLinearMap) :=
                liftQ NI ((NI.map eIM.toLinearMap).mkQ.comp eIM.toLinearMap)
                  (fun x hx => (mk_eq_zero _).mpr ⟨x, hx, rfl⟩)
              let ψ : ((D.M c e hce).obj ⧸ NI.map eIM.toLinearMap) →ₗ[A] (I ⧸ NI) :=
                liftQ (NI.map eIM.toLinearMap) (NI.mkQ.comp eIM.symm.toLinearMap)
                  (by rintro _ ⟨z, hz, rfl⟩; change NI.mkQ (eIM.symm (eIM z)) = 0
                      rw [eIM.symm_apply_apply]; exact (mk_eq_zero NI).mpr hz)
              let eQI : (I ⧸ NI) ≃ₗ[A] ((D.M c e hce).obj ⧸ NI.map eIM.toLinearMap) :=
                ofLinearMap φ ψ
                  (by apply linearMap_qext; apply lmExt; intro y
                      change (NI.map eIM.toLinearMap).mkQ (eIM (eIM.symm y)) =
                        (NI.map eIM.toLinearMap).mkQ y
                      rw [eIM.apply_symm_apply])
                  (by apply linearMap_qext; apply lmExt; intro x
                      change NI.mkQ (eIM.symm (eIM x)) = NI.mkQ x
                      rw [eIM.symm_apply_apply])
              have eSS : (S1.S b').obj ≃ₗ[A] (S1.S e).obj :=
                eITop.symm.trans (eQI.trans eMTop)
              exact (D.hM_uniq ⟨eSS⟩).1.symm
            let h1 : D.M a b' hab' ⟶ D.M c e hce :=
              ofHom (eIM.toLinearMap.comp ι.rangeRestrict)
            let h2 : D.M c e hce ⟶ D.M a b hab :=
              ofHom (I.subtype.comp eIM.symm.toLinearMap)
            have hh12 : h1 ≫ h2 = ιCat := by
              apply ccExt; apply lmExt; intro x
              change (eIM.symm (eIM (ι.rangeRestrict x))).1 = ι x
              rw [eIM.symm_apply_apply]; rfl
            let mh1 : (⟨D.M a b' hab'⟩ : SM K A) ⟶ ⟨D.M c e hce⟩ :=
              Qmk h1
            let mh2 : (⟨D.M c e hce⟩ : SM K A) ⟶ ⟨D.M a b hab⟩ :=
              Qmk h2
            have h1_st : mh1 ≠ 0 := by
              intro hz; apply D.hM_canon_ne a b' a b hab' hab le_rfl hab' hbb'
              change stι = 0; rw [← hιCat, ← hh12]
              change mh1 ≫ mh2 = 0
              rw [hz, zero_comp]
            have h2_st : mh2 ≠ 0 := by
              intro hz; apply D.hM_canon_ne a b' a b hab' hab le_rfl hab' hbb'
              change stι = 0; rw [← hιCat, ← hh12]
              change mh1 ≫ mh2 = 0
              rw [hz, comp_zero]
            have ha_le_c : a ≤ c := by
              by_contra hnot
              exact h1_st (D.hM_hom_zero (fun h => hnot h.1) mh1)
            have hc_le_a : c ≤ a := by
              by_contra hnot
              exact h2_st (D.hM_hom_zero (fun h => hnot h.1) mh2)
            have hca : c = a := le_antisymm hc_le_a ha_le_c
            subst c; subst e
            have hdimI : kDim K A (range ι) = kDim K A (D.M a b' hab').obj :=
              kDim_eq_of_equiv (K := K) (A := A) eIM
            have _iFinL : MFin A L := submodule_finite_a (K := K) L
            have hdimL : kDim K A L = 0 := by
              have hadd := kDim_add_of_exact (K := K) (A := A) L.subtype ι.rangeRestrict
                val_injective (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩)
                (by rw [range_subtype]; ext x
                    change ι x = 0 ↔ ι.rangeRestrict x = 0
                    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
              omega
            have hposL : 0 < kDim K A L := by
              rw [HasUniserialFactors.kDim_eq hLf]
              have hcons : intervalList S1.S a.val j (by omega) =
                  S1.S a :: intervalList S1.S (a.val + 1) (j - 1) (by omega) := by
                cases j with
                | zero => exact (hj0 rfl).elim
                | succ j' => rfl
              rw [hcons, List.map_cons, List.sum_cons]
              have hSa_pos : 0 < kDim K A (S1.S a).obj :=
                (kDim_pos_iff (K := K) (A := A)).mpr (D.hM_ind a a le_rfl).1
              omega
            omega
      have hrange_eq : range ι = N0 := by
        let R := range ι
        have _iFinW : MFin A ((D.M a b hab).obj ⧸ R) :=
          of_surjective R.mkQ (mkQ_surjective R)
        let W : FG0 A := fgOf A ((D.M a b hab).obj ⧸ R)
        obtain ⟨⟨hNWcoat, hNWuniq⟩, ⟨eWTop⟩⟩ :=
          unique_max_quot (A := A) hN0 hN0u hrange_le
        have hWind : IsIndecomp A W.obj :=
          local_isIndecomp (K := K) (A := A) ⟨N0.map R.mkQ, hNWcoat, hNWuniq⟩
        have hWnt : Nontrivial W.obj := hWind.1
        have hRne : R ≠ ⊥ := by
          intro hRbot
          apply D.hM_canon_ne a b' a b hab' hab le_rfl hab' hbb'
          change stι = 0; rw [← hιCat]
          have h0 : ιCat = 0 := by
            apply ccExt; exact LinearMap.range_eq_bot.mp hRbot
          rw [h0]; rfl
        have hWnp : ¬ MProj A W.obj := by
          intro hWp
          obtain ⟨s, hs⟩ := projective_lifting_property R.mkQ LinearMap.id
            (mkQ_surjective R)
          exact not_split_of_indecomp_ker_ne_bot (D.hM_ind a b hab) hWnt R.mkQ
            (by rw [ker_mkQ]; exact hRne) s hs
        obtain ⟨c, e, hce, ⟨eW⟩⟩ := D.hM_class W hWind hWnp
        have hNW_map : IsCoatom ((N0.map R.mkQ).map eW.toLinearMap) := by
          refine ⟨fun htop => hNWcoat.1 ?_, fun U hU => ?_⟩
          · rw [eq_top_iff]; intro x _
            have hm : eW x ∈ (N0.map R.mkQ).map eW.toLinearMap := by rw [htop]; trivial
            rcases hm with ⟨z, hz, hzx⟩; rw [← eW.injective hzx]; exact hz
          · have hU' : N0.map R.mkQ < U.map eW.symm.toLinearMap := by
              refine lt_of_le_of_ne ?_ ?_
              · intro x hx; exact ⟨eW x, (le_of_lt hU) ⟨x, hx, rfl⟩, eW.symm_apply_apply x⟩
              · intro heq; apply ne_of_lt hU
                apply le_antisymm (le_of_lt hU)
                intro y hy
                exact ⟨eW.symm y, heq.symm ▸ ⟨y, hy, rfl⟩, eW.apply_symm_apply y⟩
            have htop := hNWcoat.2 _ hU'
            rw [eq_top_iff]; intro y _
            have hm : eW.symm y ∈ U.map eW.symm.toLinearMap := by rw [htop]; trivial
            rcases hm with ⟨z, hz, hzy⟩; rw [← eW.symm.injective hzy]; exact hz
        obtain ⟨eMTop⟩ := S1.hM_top c e hce _ hNW_map
        have heb : e = b := by
          let φ : (W.obj ⧸ N0.map R.mkQ) →ₗ[A]
              ((D.M c e hce).obj ⧸ (N0.map R.mkQ).map eW.toLinearMap) :=
            liftQ (N0.map R.mkQ) (((N0.map R.mkQ).map eW.toLinearMap).mkQ.comp eW.toLinearMap)
              (fun x hx => (mk_eq_zero _).mpr ⟨x, hx, rfl⟩)
          let ψ : ((D.M c e hce).obj ⧸ (N0.map R.mkQ).map eW.toLinearMap) →ₗ[A]
              (W.obj ⧸ N0.map R.mkQ) :=
            liftQ ((N0.map R.mkQ).map eW.toLinearMap) ((N0.map R.mkQ).mkQ.comp eW.symm.toLinearMap)
              (by rintro _ ⟨z, hz, rfl⟩; change (N0.map R.mkQ).mkQ (eW.symm (eW z)) = 0
                  rw [eW.symm_apply_apply]; exact (mk_eq_zero _).mpr hz)
          let eQW : (W.obj ⧸ N0.map R.mkQ) ≃ₗ[A]
              ((D.M c e hce).obj ⧸ (N0.map R.mkQ).map eW.toLinearMap) :=
            ofLinearMap φ ψ
              (by apply linearMap_qext; apply lmExt; intro y
                  change ((N0.map R.mkQ).map eW.toLinearMap).mkQ (eW (eW.symm y)) =
                    ((N0.map R.mkQ).map eW.toLinearMap).mkQ y
                  rw [eW.apply_symm_apply])
              (by apply linearMap_qext; apply lmExt; intro x
                  change (N0.map R.mkQ).mkQ (eW.symm (eW x)) = (N0.map R.mkQ).mkQ x
                  rw [eW.symm_apply_apply])
          have eSS : (S1.S b).obj ≃ₗ[A] (S1.S e).obj :=
            eTop.symm.trans (eWTop.symm.trans (eQW.trans eMTop))
          exact (D.hM_uniq ⟨eSS⟩).1.symm
        subst e
        let pCat : D.M a b hab ⟶ D.M c b hce := ofHom (eW.toLinearMap.comp R.mkQ)
        have hp_st : (Qmk pCat :
            (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M c b hce⟩) ≠ 0 := by
          intro hz
          rw [mk_eq_zero, mem_projSubmodule_iff_local] at hz
          let qM : D.M c b hce ⟶ S1.S b :=
            ofHom (eMTop.toLinearMap.comp ((N0.map R.mkQ).map eW.toLinearMap).mkQ)
          have hfp : FactorsThroughProj A (pCat ≫ qM) := by
            rcases hz with ⟨P, hP, g1, g2, h12⟩
            exact ⟨P, hP, g1, g2 ≫ qM, by rw [← assoc, h12]⟩
          have h0 : pCat ≫ qM = 0 :=
            no_proj_factor_to_simple (K := K) (A := A) (D.hM_ind a b hab) (D.hM_nproj a b hab)
              (S1.hS_simple b) hfp
          rcases (nontrivial_iff.mp (D.hM_ind b b le_rfl).1) with ⟨v1, v2, hv⟩
          have hsurj : Surjective (pCat ≫ qM).hom.hom :=
            eMTop.surjective.comp ((mkQ_surjective _).comp
              (eW.surjective.comp (mkQ_surjective R)))
          obtain ⟨x1, hx1⟩ := hsurj v1
          obtain ⟨x2, hx2⟩ := hsurj v2
          have h1 : v1 = 0 :=
            hx1.symm.trans (congrArg (fun φ : D.M a b hab ⟶ S1.S b => φ.hom.hom x1) h0)
          have h2 : v2 = 0 :=
            hx2.symm.trans (congrArg (fun φ : D.M a b hab ⟶ S1.S b => φ.hom.hom x2) h0)
          exact hv (h1.trans h2.symm)
        have hac : a ≤ c := by
          by_contra hnot
          exact hp_st (D.hM_hom_zero (fun h => hnot h.1) (Qmk pCat))
        obtain ⟨lam, hlam⟩ := D.hM_hom_one hac hce le_rfl
          (Qmk pCat : (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M c b hce⟩)
        have hlam_ne : lam ≠ 0 := fun h0 => hp_st (by rw [hlam, h0, zero_smul])
        have hcb : c = b := by
          by_contra hne
          have hcb' : c ≤ b' := by
            change c.val ≤ b.val - 1
            have : c.val ≤ b.val := hce
            have : c.val ≠ b.val := fun hv => hne (Fin.ext hv)
            omega
          have hcomp0 : ιCat ≫ pCat = 0 := by
            apply ccExt; apply lmExt; intro x
            change eW (Qmk (ι x)) = 0
            rw [(mk_eq_zero R).mpr ⟨x, rfl⟩, map_zero]
          let mι : (⟨D.M a b' hab'⟩ : SM K A) ⟶ ⟨D.M a b hab⟩ :=
            Qmk ιCat
          let mp : (⟨D.M a b hab⟩ : SM K A) ⟶ ⟨D.M c b hce⟩ :=
            Qmk pCat
          have hst0 : mι ≫ mp = 0 := by
            change Qmk (ιCat ≫ pCat) = 0
            rw [hcomp0]; rfl
          have hmι : mι = stι := hιCat
          have hmp : mp = lam • D.canonStable a b c b hab hce hac hce le_rfl := hlam
          rw [hmι, hmp, comp_smul] at hst0
          rw [D.hM_canon_comp a b' a b c b hab' hab hce le_rfl hab' hbb' hac hcb' le_rfl] at hst0
          have hc0 : D.canonStable a b' c b hab' hce hac hcb' hbb' = 0 := by
            have := congrArg (lam⁻¹ • ·) hst0
            rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul, smul_zero] at this
            exact this
          exact D.hM_canon_ne a b' c b hab' hce hac hcb' hbb' hc0
        subst c
        have _iFinR : MFin A R := submodule_finite_a (K := K) R
        have _iFinN0 : MFin A N0 := submodule_finite_a (K := K) N0
        have _iFinQN0 : MFin A ((D.M a b hab).obj ⧸ N0) :=
          of_surjective N0.mkQ (mkQ_surjective N0)
        have haddR := kDim_add_of_exact (K := K) (A := A) R.subtype R.mkQ val_injective
          (mkQ_surjective R) (by rw [range_subtype, ker_mkQ])
        have haddN := kDim_add_of_exact (K := K) (A := A) N0.subtype N0.mkQ val_injective
          (mkQ_surjective N0) (by rw [range_subtype, ker_mkQ])
        have hdimW : kDim K A ((D.M a b hab).obj ⧸ R) = kDim K A ((D.M a b hab).obj ⧸ N0) :=
          (kDim_eq_of_equiv (K := K) (A := A) eW).trans
            (kDim_eq_of_equiv (K := K) (A := A) eTop.symm)
        have hdimRN : kDim K A R = kDim K A N0 := by omega
        apply le_antisymm hrange_le
        let Rsub : Submodule A N0 := R.comap N0.subtype
        have _iFinQ : MFin A (N0 ⧸ Rsub) :=
          of_surjective Rsub.mkQ (mkQ_surjective Rsub)
        let eR : R ≃ₗ[A] Rsub :=
          { toFun := fun x => ⟨⟨x.1, hrange_le x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have _iFinRs : MFin A Rsub := submodule_finite_a (K := K) Rsub
        have haddQ := kDim_add_of_exact (K := K) (A := A) Rsub.subtype Rsub.mkQ val_injective
          (mkQ_surjective Rsub) (by rw [range_subtype, ker_mkQ])
        have hdimRs : kDim K A Rsub = kDim K A R := (kDim_eq_of_equiv (K := K) (A := A) eR).symm
        have hdimQ : kDim K A (N0 ⧸ Rsub) = 0 := by omega
        have hsubQ := (kDim_eq_zero_iff_subsingleton (K := K) (A := A)).mp hdimQ
        intro x hx
        have h0 : Rsub.mkQ ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
        exact (mk_eq_zero Rsub).mp h0
      let eN0 : (D.M a b' hab').obj ≃ₗ[A] N0 :=
        (ofInjective ι hι_inj).trans (LinearEquiv.ofEq _ _ hrange_eq)
      have hN0f : HasUniserialFactors A N0 (intervalList S1.S a (d' + 1) (by omega)) :=
        HasUniserialFactors.of_equiv eN0 hih
      have hMf : HasUniserialFactors A (D.M a b hab).obj
          (intervalList S1.S a (d' + 1) (by omega) ++ [S1.S b]) :=
        HasUniserialFactors.of_unique_max (K := K) (A := A) hN0 hN0u eTop hN0f
      have hlist : intervalList S1.S a (d' + 1) (by omega) ++ [S1.S b] =
          intervalList S1.S a (d' + 2) (by omega) := by
        rw [intervalList_succ_end S1.S a (d' + 1) (by omega)]
        congr 2; congr 1; apply Fin.ext; dsimp; omega
      rw [hlist] at hMf
      refine ⟨hMf, fun _ N hN => ?_⟩
      have hEq : N = N0 := hN0u N hN
      subst hEq
      exact ⟨eN0⟩
  exact
    { hM_uniserial := fun a b hab => (hmain (b.val - a.val) a b hab rfl).1
      hM_rad_iso := fun a b hab N hN => (hmain (b.val - a.val) a b (le_of_lt hab) rfl).2 hab N hN }
lemma submod_eq_of_le_of_kDim_eq {A M : Type} [Ring A] [Algebra K A] [MFin K A]
    [ACG M] [Module A M] [MFin A M]
    {L1 L2 : Submodule A M} (hle : L1 ≤ L2)
    (hdim : kDim K A L1 = kDim K A L2) : L1 = L2 := by
  have _iFin1 : MFin A L1 := submodule_finite_a (K := K) L1
  have _iFin2 : MFin A L2 := submodule_finite_a (K := K) L2
  apply le_antisymm hle
  let Lsub : Submodule A L2 := L1.comap L2.subtype
  have _iFinS : MFin A Lsub := submodule_finite_a (K := K) Lsub
  have _iFinQ : MFin A (L2 ⧸ Lsub) :=
    of_surjective Lsub.mkQ (mkQ_surjective Lsub)
  let eL : L1 ≃ₗ[A] Lsub :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hadd := kDim_add_of_exact (K := K) (A := A) Lsub.subtype Lsub.mkQ val_injective
    (mkQ_surjective Lsub) (by rw [range_subtype, ker_mkQ])
  have hdimS : kDim K A Lsub = kDim K A L1 := (kDim_eq_of_equiv (K := K) (A := A) eL).symm
  have hdimQ : kDim K A (L2 ⧸ Lsub) = 0 := by omega
  have hsubQ := (kDim_eq_zero_iff_subsingleton (K := K) (A := A)).mp hdimQ
  intro x hx
  have h0 : Lsub.mkQ ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  exact (mk_eq_zero Lsub).mp h0
lemma isCoatom_map_equiv {A M N : Type} [Ring A] [ACG M] [Module A M]
    [ACG N] [Module A N] (e : M ≃ₗ[A] N) {L : Submodule A M} (hL : IsCoatom L) :
    IsCoatom (L.map e.toLinearMap) := by
  refine ⟨fun htop => hL.1 ?_, fun U hU => ?_⟩
  · rw [eq_top_iff]; intro x _
    have hm : e x ∈ L.map e.toLinearMap := by rw [htop]; trivial
    rcases hm with ⟨z, hz, hzx⟩; rw [← e.injective hzx]; exact hz
  · have hU' : L < U.map e.symm.toLinearMap := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx; exact ⟨e x, (le_of_lt hU) ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      · intro heq; apply ne_of_lt hU
        apply le_antisymm (le_of_lt hU)
        intro y hy
        exact ⟨e.symm y, heq.symm ▸ ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have htop := hL.2 _ hU'
    rw [eq_top_iff]; intro y _
    have hm : e.symm y ∈ U.map e.symm.toLinearMap := by rw [htop]; trivial
    rcases hm with ⟨z, hz, hzy⟩; rw [← e.symm.injective hzy]; exact hz
def quotMapEquiv {A M N : Type} [Ring A] [ACG M] [Module A M]
    [ACG N] [Module A N] (e : M ≃ₗ[A] N) (L : Submodule A M) :
    (M ⧸ L) ≃ₗ[A] (N ⧸ L.map e.toLinearMap) :=
  ofLinearMap
    (liftQ L ((L.map e.toLinearMap).mkQ.comp e.toLinearMap)
      (fun x hx => (mk_eq_zero _).mpr ⟨x, hx, rfl⟩))
    (liftQ (L.map e.toLinearMap) (L.mkQ.comp e.symm.toLinearMap)
      (by rintro _ ⟨z, hz, rfl⟩; change Qmk (e.symm (e z)) = 0
          rw [e.symm_apply_apply]; exact (mk_eq_zero L).mpr hz))
    (by apply linearMap_qext; apply lmExt; intro y
        change (L.map e.toLinearMap).mkQ (e (e.symm y)) = (L.map e.toLinearMap).mkQ y
        rw [e.apply_symm_apply])
    (by apply linearMap_qext; apply lmExt; intro x
        change L.mkQ (e.symm (e x)) = L.mkQ x
        rw [e.symm_apply_apply])
def chainStepAux {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj) :
    ∀ (a : Fin m) (bv : ℕ) (hb : bv < m), a.val ≤ bv → (P a).obj →ₗ[A] (P ⟨bv, hb⟩).obj
  | a, 0, hb, hab =>
    have ha0 : a = ⟨0, hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hab)
    ha0 ▸ LinearMap.id
  | a, k + 1, hb, hab =>
    if h : a.val = k + 1 then
      have ha : a = ⟨k + 1, hb⟩ := Fin.ext h
      ha ▸ LinearMap.id
    else
      (step k hb).comp (chainStepAux P step a k (by omega) (by omega))
def chainStep {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (a b : Fin m) (hab : a ≤ b) : (P a).obj →ₗ[A] (P b).obj :=
  chainStepAux P step a b.val b.isLt hab
lemma chainStep_id {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (a : Fin m) : chainStep P step a a le_rfl = LinearMap.id := by
  rcases a with ⟨av, ha⟩
  cases av with
  | zero => rfl
  | succ k =>
    change (if h : k + 1 = k + 1 then _ else _) = LinearMap.id
    rw [dif_pos rfl]
lemma chainStepAux_comp {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (a b : Fin m) (cv : ℕ) (hc : cv < m) (hab : a ≤ b) (hbc : b.val ≤ cv) :
    (chainStepAux P step b cv hc hbc).comp (chainStep P step a b hab) =
      chainStepAux P step a cv hc (le_trans hab hbc) := by
  induction cv with
  | zero =>
    have hb0 : b = ⟨0, hc⟩ := Fin.ext (Nat.eq_zero_of_le_zero hbc)
    have ha0 : a = ⟨0, hc⟩ := Fin.ext (Nat.eq_zero_of_le_zero (le_trans hab hbc))
    subst hb0; subst ha0
    exact LinearMap.id_comp _
  | succ k ih =>
    by_cases hbk : b.val = k + 1
    · have hbeq : b = ⟨k + 1, hc⟩ := Fin.ext hbk
      subst hbeq
      unfold chainStepAux
      rw [dif_pos rfl, LinearMap.id_comp]
      rfl
    · have hak : a.val ≠ k + 1 := by have : a.val ≤ b.val := hab; omega
      unfold chainStepAux
      rw [dif_neg hbk, dif_neg hak, LinearMap.comp_assoc, ih (by omega) (by omega)]
lemma chainStep_comp {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (a b c : Fin m) (hab : a ≤ b) (hbc : b ≤ c) :
    (chainStep P step b c hbc).comp (chainStep P step a b hab) =
      chainStep P step a c (hab.trans hbc) :=
  chainStepAux_comp P step a b c.val c.isLt hab hbc
lemma chainStepAux_injective {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (hinj : ∀ (k : ℕ) (hk : k + 1 < m), fInj (step k hk))
    (a : Fin m) (bv : ℕ) (hb : bv < m) (hab : a.val ≤ bv) :
    fInj (chainStepAux P step a bv hb hab) := by
  induction bv with
  | zero =>
    have ha0 : a = ⟨0, hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hab)
    subst ha0; exact Function.injective_id
  | succ k ih =>
    by_cases hak : a.val = k + 1
    · have ha : a = ⟨k + 1, hb⟩ := Fin.ext hak
      subst ha
      unfold chainStepAux
      rw [dif_pos rfl]; exact Function.injective_id
    · unfold chainStepAux
      rw [dif_neg hak]
      exact (hinj k hb).comp (ih (by omega) (by omega))
lemma chainStep_injective {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (hinj : ∀ (k : ℕ) (hk : k + 1 < m), fInj (step k hk))
    (a b : Fin m) (hab : a ≤ b) : fInj (chainStep P step a b hab) :=
  chainStepAux_injective P step hinj a b.val b.isLt hab
lemma chainStep_range_le {A : Type} [Ring A] {m : ℕ} (P : Fin m → FG0 A)
    (step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj)
    (rad : ∀ b : Fin m, Submodule A (P b).obj)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < m), range (step k hk) ≤ rad ⟨k + 1, hk⟩)
    (a b : Fin m) (hlt : a < b) :
    range (chainStep P step a b (le_of_lt hlt)) ≤ rad b := by
  rcases b with ⟨bv, hb⟩
  cases bv with
  | zero => exfalso; exact Nat.not_lt_zero a.val hlt
  | succ k =>
    have hlt' : a.val < k + 1 := hlt
    have hne : a.val ≠ k + 1 := ne_of_lt hlt'
    dsimp [chainStep]; unfold chainStepAux
    rw [dif_neg hne]
    rintro _ ⟨x, rfl⟩
    exact hstep k hb ⟨chainStepAux P step a k (by omega) (by omega) x, rfl⟩
structure Step3Data (K A : Type) [Field K] [Ring A] [Algebra K A] (m : ℕ) (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D) (S2 : Step2Data K A m D S1) where
  P : Fin m → FG0 A
  hPp : ∀ b : Fin m, MProj A (P b).obj
  hPi : ∀ b : Fin m, IsIndecomp A (P b).obj
  pS : ∀ b : Fin m, (P b).obj →ₗ[A] (S1.S b).obj
  hpS_surj : ∀ b : Fin m, Surjective (pS b)
  hradP_coat : ∀ b : Fin m, IsCoatom (ker (pS b))
  hradP_uniq : ∀ (b : Fin m) (L : Submodule A (P b).obj), IsCoatom L → L = ker (pS b)
  T : FG0 A
  hT_simple : ISim A T.obj
  ι_T : T.obj →ₗ[A] (P ⟨0, hm⟩).obj
  hι_T_inj : fInj ι_T
  hι_T_range : range ι_T = ker (pS ⟨0, hm⟩)
  hP_uniserial : ∀ b : Fin m,
    HasUniserialFactors A (P b).obj (T :: intervalList S1.S 0 (b.val + 1) (by omega))
  ι_P : ∀ (a b : Fin m), a ≤ b → (P a).obj →ₗ[A] (P b).obj
  hι_P_id : ∀ a : Fin m, ι_P a a le_rfl = LinearMap.id
  hι_P_comp : ∀ (a b c : Fin m) (hab : a ≤ b) (hbc : b ≤ c),
    (ι_P b c hbc).comp (ι_P a b hab) = ι_P a c (hab.trans hbc)
  hι_P_inj : ∀ (a b : Fin m) (hab : a ≤ b), fInj (ι_P a b hab)
  hι_P_ne : ∀ (a b : Fin m) (hab : a ≤ b), ι_P a b hab ≠ 0
  hι_P_range_le : ∀ (a b : Fin m) (hlt : a < b),
    range (ι_P a b (le_of_lt hlt)) ≤ ker (pS b)
lemma step3_kronecker_impossible {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D) (S2 : Step2Data K A m D S1)
    (b : Fin m) (hb1 : b.val = 1)
    (Pb : FG0 A) (hPp : MProj A Pb.obj) (hPi : IsIndecomp A Pb.obj)
    (pS : Pb.obj →ₗ[A] (S1.S b).obj) (hpS_surj : Surjective pS)
    (hradP_coat : IsCoatom (ker pS))
    (hradP_uniq : ∀ L : Submodule A Pb.obj, IsCoatom L → L = ker pS)
    (Kb Rψ : Submodule A Pb.obj) (hKb_simple : ISim A Kb)
    (hKb_le_rad : Kb ≤ ker pS) (hψ_le_rad : Rψ ≤ ker pS)
    (hdisj : Disjoint Kb Rψ) (hsup_eq : Kb ⊔ Rψ = ker pS)
    (eR : Rψ ≃ₗ[A] (S1.S ⟨0, hm⟩).obj) : False := by
  let b0 : Fin m := ⟨0, hm⟩
  let radB := ker pS
  have hb0_lt : b0 < b := by change 0 < b.val; omega
  have _iFinX : MFin A (Pb.obj ⧸ Rψ) :=
    of_surjective Rψ.mkQ (mkQ_surjective Rψ)
  let X : FG0 A := fgOf A (Pb.obj ⧸ Rψ)
  obtain ⟨⟨hNXc, hNXu⟩, ⟨eXTop⟩⟩ := unique_max_quot (A := A) hradP_coat hradP_uniq hψ_le_rad
  have hXind : IsIndecomp A X.obj :=
    local_isIndecomp (K := K) (A := A) ⟨radB.map Rψ.mkQ, hNXc, hNXu⟩
  have hRψ_ne : Rψ ≠ ⊥ := by
    intro hbot
    rcases (nontrivial_iff.mp (D.hM_ind b0 b0 le_rfl).1) with ⟨v1, v2, hv⟩
    have hm1 : (eR.symm v1).1 ∈ (⊥ : Submodule A Pb.obj) := by rw [← hbot]; exact (eR.symm v1).2
    have hm2 : (eR.symm v2).1 ∈ (⊥ : Submodule A Pb.obj) := by rw [← hbot]; exact (eR.symm v2).2
    have h1 : (eR.symm v1).1 = 0 := (mem_bot _).mp hm1
    have h2 : (eR.symm v2).1 = 0 := (mem_bot _).mp hm2
    exact hv (eR.symm.injective (Subtype.ext (h1.trans h2.symm)))
  have hXnp : ¬ MProj A X.obj := by
    intro hXp
    obtain ⟨s, hs⟩ := projective_lifting_property Rψ.mkQ LinearMap.id
      (mkQ_surjective Rψ)
    exact not_split_of_indecomp_ker_ne_bot hPi hXind.1 Rψ.mkQ
      (by rw [ker_mkQ]; exact hRψ_ne) s hs
  obtain ⟨c, e, hce, ⟨eX⟩⟩ := D.hM_class X hXind hXnp
  have hNX_map : IsCoatom ((radB.map Rψ.mkQ).map eX.toLinearMap) := isCoatom_map_equiv eX hNXc
  obtain ⟨eMTop⟩ := S1.hM_top c e hce _ hNX_map
  have ePbTop := pS.quotKerEquivOfSurjective hpS_surj
  have heb : e = b :=
    (D.hM_uniq ⟨ePbTop.symm.trans (eXTop.symm.trans ((quotMapEquiv eX _).trans eMTop))⟩).1.symm
  subst e
  let fKb : Kb →ₗ[A] (radB.map Rψ.mkQ) :=
    { toFun := fun x => ⟨Rψ.mkQ x.1, ⟨x.1, hKb_le_rad x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add Rψ.mkQ x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul Rψ.mkQ a x.1) }
  have hfKb_bij : Bijective fKb := by
    constructor
    · intro x y h
      have h0 : Rψ.mkQ (x.1 - y.1) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      have hmem : x.1 - y.1 ∈ Rψ := (mk_eq_zero Rψ).mp h0
      have hsub0 : x.1 - y.1 = 0 := (Submodule.disjoint_def.mp hdisj) _ (Kb.sub_mem x.2 y.2) hmem
      exact Subtype.ext (sub_eq_zero.mp hsub0)
    · rintro ⟨_, ⟨z, hz, rfl⟩⟩
      have hz' : z ∈ Kb ⊔ Rψ := hsup_eq.symm ▸ hz
      rcases Submodule.mem_sup.mp hz' with ⟨u, hu, v, hv, rfl⟩
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change Rψ.mkQ u = Rψ.mkQ (u + v)
      rw [map_add]
      change Rψ.mkQ u = Rψ.mkQ u + Qmk v
      rw [(mk_eq_zero Rψ).mpr hv, add_zero]
  let eKbNX : Kb ≃ₗ[A] (radB.map Rψ.mkQ) := ofBijective fKb hfKb_bij
  have hclt : c < b := by
    by_contra hnot
    have hcb : c = b := le_antisymm hce (le_of_not_gt hnot)
    subst c
    have _iSb : ISim A (D.M b b le_rfl).obj := S1.hS_simple b
    have hbot : (radB.map Rψ.mkQ).map eX.toLinearMap = ⊥ :=
      (IsSimpleOrder.eq_bot_or_eq_top (a := (radB.map Rψ.mkQ).map eX.toLinearMap)).resolve_right
        hNX_map.1
    rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule hKb_simple)) with ⟨x1, x2, hx⟩
    have hm1 : eX (eKbNX x1).1 ∈ (radB.map Rψ.mkQ).map eX.toLinearMap :=
      ⟨(eKbNX x1).1, (eKbNX x1).2, rfl⟩
    have hm2 : eX (eKbNX x2).1 ∈ (radB.map Rψ.mkQ).map eX.toLinearMap :=
      ⟨(eKbNX x2).1, (eKbNX x2).2, rfl⟩
    rw [hbot] at hm1 hm2
    exact hx (eKbNX.injective (Subtype.ext (eX.injective
      (((mem_bot _).mp hm1).trans ((mem_bot _).mp hm2).symm))))
  have hc0 : c = b0 := Fin.ext (by have : c.val < b.val := hclt; change c.val = 0; omega)
  subst c
  obtain ⟨eRadX⟩ := S2.hM_rad_iso b0 b hb0_lt _ hNX_map
  let eNX_map : (radB.map Rψ.mkQ) ≃ₗ[A] ((radB.map Rψ.mkQ).map eX.toLinearMap) :=
    { toFun := fun x => ⟨eX x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eX.symm y.1, by
        rcases y.2 with ⟨z, hz, hzy⟩
        have hz' : eX.symm y.1 = z := by rw [← hzy]; exact eX.symm_apply_apply z
        rw [hz']; exact hz⟩
      left_inv := fun x => Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eX.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add eX x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul eX a x.1) }
  have hbv1 : (⟨b.val - 1, by omega⟩ : Fin m) = b0 := Fin.ext (by dsimp [b0]; omega)
  let eK : Kb ≃ₗ[A] (S1.S b0).obj :=
    (eKbNX.trans (eNX_map.trans eRadX.symm)).trans
      (M_congr D rfl hbv1 (by change 0 ≤ b.val - 1; omega) le_rfl)
  let Ksub : Submodule A radB := Kb.comap radB.subtype
  let Rsub : Submodule A radB := Rψ.comap radB.subtype
  have hcompRad : IsCompl Ksub Rsub := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_def]; intro x hx1 hx2
      exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) x.1 hx1 hx2)
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hx : x.1 ∈ Kb ⊔ Rψ := hsup_eq.symm ▸ x.2
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      rw [mem_sup]
      exact ⟨⟨u, hKb_le_rad hu⟩, hu, ⟨v, hψ_le_rad hv⟩, hv, Subtype.ext huv⟩
  let eKsub : Ksub ≃ₗ[A] Kb :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hKb_le_rad x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eRsub : Rsub ≃ₗ[A] Rψ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hψ_le_rad x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eRadS : radB ≃ₗ[A] (S1.S b0).obj × (S1.S b0).obj :=
    (Submodule.prodEquivOfIsCompl Ksub Rsub hcompRad).symm.trans
      ((eKsub.trans eK).prodCongr (eRsub.trans eR))
  let U : Submodule A (Pb.obj × Pb.obj) :=
    { carrier := {p | ∃ (hx : p.1 ∈ radB) (hy : p.2 ∈ radB),
        (eRadS ⟨p.1, hx⟩).1 + (eRadS ⟨p.2, hy⟩).2 = 0}
      zero_mem' := ⟨radB.zero_mem, radB.zero_mem, by
        have h0 : eRadS 0 = 0 := map_zero eRadS
        change (eRadS 0).1 + (eRadS 0).2 = 0; rw [h0]; simp⟩
      add_mem' := by
        rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨hx1, hy1, h1⟩ ⟨hx2, hy2, h2⟩
        refine ⟨radB.add_mem hx1 hx2, radB.add_mem hy1 hy2, ?_⟩
        change (eRadS (⟨x1, hx1⟩ + ⟨x2, hx2⟩)).1 + (eRadS (⟨y1, hy1⟩ + ⟨y2, hy2⟩)).2 = 0
        rw [map_add, map_add]
        change ((eRadS ⟨x1, hx1⟩).1 + (eRadS ⟨x2, hx2⟩).1) +
          ((eRadS ⟨y1, hy1⟩).2 + (eRadS ⟨y2, hy2⟩).2) = 0
        have : ((eRadS ⟨x1, hx1⟩).1 + (eRadS ⟨x2, hx2⟩).1) +
            ((eRadS ⟨y1, hy1⟩).2 + (eRadS ⟨y2, hy2⟩).2) =
            ((eRadS ⟨x1, hx1⟩).1 + (eRadS ⟨y1, hy1⟩).2) +
            ((eRadS ⟨x2, hx2⟩).1 + (eRadS ⟨y2, hy2⟩).2) := by abel
        rw [this, h1, h2, add_zero]
      smul_mem' := by
        rintro a ⟨x, y⟩ ⟨hx, hy, h⟩
        refine ⟨radB.smul_mem a hx, radB.smul_mem a hy, ?_⟩
        change (eRadS (a • ⟨x, hx⟩)).1 + (eRadS (a • ⟨y, hy⟩)).2 = 0
        rw [map_smul, map_smul]
        change a • (eRadS ⟨x, hx⟩).1 + a • (eRadS ⟨y, hy⟩).2 = 0
        rw [← smul_add, h, smul_zero] }
  have _iFinW : MFin A ((Pb.obj × Pb.obj) ⧸ U) :=
    of_surjective U.mkQ (mkQ_surjective U)
  let W : FG0 A := fgOf A ((Pb.obj × Pb.obj) ⧸ U)
  let pW : W.obj →ₗ[A] (S1.S b).obj × (S1.S b).obj :=
    liftQ U (pS.prodMap pS) (by rintro ⟨x, y⟩ ⟨hx, hy, _⟩; exact Prod.ext hx hy)
  have hpW_surj : Surjective pW := fun ⟨s1, s2⟩ => by
    obtain ⟨x1, rfl⟩ := hpS_surj s1
    obtain ⟨x2, rfl⟩ := hpS_surj s2
    exact ⟨U.mkQ (x1, x2), rfl⟩
  let ιW : (S1.S b0).obj →ₗ[A] W.obj :=
    U.mkQ.comp ((LinearMap.inl A Pb.obj Pb.obj).comp
      (radB.subtype.comp
        (eRadS.symm.toLinearMap.comp (LinearMap.inl A (S1.S b0).obj (S1.S b0).obj))))
  have hιW_inj : fInj ιW := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro s hs
    have hmem : ((eRadS.symm (s, 0)).1, (0 : Pb.obj)) ∈ U := (mk_eq_zero U).mp hs
    rcases hmem with ⟨hx, hy, hsum⟩
    have h1 : eRadS ⟨(eRadS.symm (s, 0)).1, hx⟩ = (s, 0) := eRadS.apply_symm_apply (s, 0)
    have h2 : eRadS ⟨0, hy⟩ = 0 := map_zero eRadS
    rw [h1, h2] at hsum
    change s + 0 = 0 at hsum
    exact (mem_bot _).mpr (by simpa using hsum)
  have hexW : range ιW = ker pW := by
    ext q
    obtain ⟨⟨x, y⟩, rfl⟩ := mkQ_surjective U q
    constructor
    · rintro ⟨s, hs⟩
      rw [← hs]; change (pS (eRadS.symm (s, 0)).1, pS 0) = 0
      exact Prod.ext (eRadS.symm (s, 0)).2 (map_zero _)
    · intro hker
      have hx : x ∈ radB := congrArg Prod.fst hker
      have hy : y ∈ radB := congrArg Prod.snd hker
      let s := (eRadS ⟨x, hx⟩).1 + (eRadS ⟨y, hy⟩).2
      refine ⟨s, ?_⟩
      change Qmk ((eRadS.symm (s, 0)).1, 0) = Qmk (x, y)
      rw [Submodule.Quotient.eq]
      refine ⟨radB.sub_mem (eRadS.symm (s, 0)).2 hx, radB.sub_mem radB.zero_mem hy, ?_⟩
      change (eRadS (eRadS.symm (s, 0) - ⟨x, hx⟩)).1 + (eRadS (0 - ⟨y, hy⟩)).2 = 0
      rw [map_sub, map_sub, eRadS.apply_symm_apply, map_zero]
      change (s - (eRadS ⟨x, hx⟩).1) + (0 - (eRadS ⟨y, hy⟩).2) = 0
      dsimp [s]; abel
  have hWnd : ¬ IsIndecomp A W.obj := fun hWi =>
    two_max_of_surj_prod_simple (S1.hS_simple b) (S1.hS_simple b) pW hpW_surj
      (S1.hIndecomp_local W hWi)
  have hSb_ne_S0 : ¬ Nonempty ((S1.S b).obj ≃ₗ[A] (S1.S b0).obj) := fun h =>
    (ne_of_gt hb0_lt) (D.hM_uniq h).1
  have hPb_top_ne_S0 : ¬ Nonempty ((Pb.obj ⧸ radB) ≃ₗ[A] (S1.S b0).obj) := fun ⟨e⟩ =>
    hSb_ne_S0 ⟨(pS.quotKerEquivOfSurjective hpS_surj).symm.trans e⟩
  have hhom_Pb_S0 : ∀ f : Pb.obj →ₗ[A] (S1.S b0).obj, f = 0 :=
    hom_proj_simple_eq_zero (K := K) (A := A) hPp hPi radB hradP_coat
      (S1.hS_simple b0) hPb_top_ne_S0
  rcases decomposable_ext_by_two_simples (S1.hS_simple b0) (S1.hS_simple b) (S1.hS_simple b)
      ιW pW hιW_inj hexW hWnd with ⟨σ, π0, hsec⟩ | ⟨σ, π1, hsec⟩ | ⟨σ, π1, hsec⟩
  · have h1 : (π0.comp U.mkQ).comp (LinearMap.inl A Pb.obj Pb.obj) = 0 := hhom_Pb_S0 _
    have h2 : (π0.comp U.mkQ).comp (LinearMap.inr A Pb.obj Pb.obj) = 0 := hhom_Pb_S0 _
    have hπ0 : π0 = 0 := by
      apply linearMap_qext; apply lmExt; rintro ⟨x, y⟩
      have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero _).symm (zero_add _).symm
      have hx0 : π0 (U.mkQ (x, 0)) = 0 := lmCF h1 x
      have hy0 : π0 (U.mkQ (0, y)) = 0 := lmCF h2 y
      change π0 (U.mkQ (x, y)) = 0
      rw [hxy, map_add, map_add, hx0, hy0, add_zero]
    rcases (nontrivial_iff.mp (D.hM_ind b0 b0 le_rfl).1) with ⟨v1, v2, hv⟩
    have hv1 : v1 = 0 := by
      have h : π0 (σ v1) = v1 := lmCF hsec v1
      rw [← h, hπ0]; rfl
    have hv2 : v2 = 0 := by
      have h : π0 (σ v2) = v2 := lmCF hsec v2
      rw [← h, hπ0]; rfl
    exact hv (hv1.trans hv2.symm)
  all_goals
    have hpσ_ne : pW.comp σ ≠ 0 := by
      intro h0
      have hσ_le : range σ ≤ range ιW := by
        rw [hexW]; rintro _ ⟨z, rfl⟩; exact lmCF h0 z
      let g : (S1.S b).obj →ₗ[A] (S1.S b0).obj :=
        (ofInjective ιW hιW_inj).symm.toLinearMap.comp
          (σ.codRestrict (range ιW) (fun z => hσ_le ⟨z, rfl⟩))
      have hg0 : g = 0 :=
        simple_hom_zero_of_not_equiv (S1.hS_simple b) (S1.hS_simple b0) hSb_ne_S0 g
      rcases (nontrivial_iff.mp (D.hM_ind b b le_rfl).1) with ⟨v1, v2, hv⟩
      have hσ0 : ∀ z, σ z = 0 := fun z => by
        have hgz : g z = 0 := lmCF hg0 z
        have h1 := congrArg ιW hgz
        have h2 : ιW (g z) = σ z :=
          congrArg Subtype.val ((ofInjective ιW hιW_inj).apply_symm_apply
            ⟨σ z, hσ_le ⟨z, rfl⟩⟩)
        rw [h2, map_zero] at h1; exact h1
      have hv1 : v1 = 0 := by
        have h : π1 (σ v1) = v1 := lmCF hsec v1
        rw [← h, hσ0, map_zero]
      have hv2 : v2 = 0 := by
        have h : π1 (σ v2) = v2 := lmCF hsec v2
        rw [← h, hσ0, map_zero]
      exact hv (hv1.trans hv2.symm)
    obtain ⟨c1, hc1⟩ := S1.hS_end b ((fst A _ _).comp (pW.comp σ))
    obtain ⟨c2, hc2⟩ := S1.hS_end b ((snd A _ _).comp (pW.comp σ))
    have hc12 : c1 ≠ 0 ∨ c2 ≠ 0 := by
      by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
      apply hpσ_ne; apply lmExt; intro z
      apply Prod.ext
      · change ((fst A _ _).comp (pW.comp σ)) z = 0
        rw [hc1 z, hboth.1, map_zero, zero_smul]
      · change ((snd A _ _).comp (pW.comp σ)) z = 0
        rw [hc2 z, hboth.2, map_zero, zero_smul]
    obtain ⟨h, hh⟩ := projective_lifting_property U.mkQ (σ.comp pS)
      (mkQ_surjective U)
    let h1 : Pb.obj →ₗ[A] Pb.obj := (fst A _ _).comp h
    let h2 : Pb.obj →ₗ[A] Pb.obj := (snd A _ _).comp h
    have hh1_eq : ∀ x : Pb.obj, h1 x = algebraMap K A c1 • x := by
      let d1 : Pb.obj →ₗ[A] Pb.obj :=
        { toFun := fun x => h1 x - algebraMap K A c1 • x
          map_add' := fun x y => by rw [map_add, smul_add]; abel
          map_smul' := fun a x => by
            simp only [RingHom.id_apply, map_smul, smul_sub, ← mul_smul, Algebra.commutes] }
      have hd1_mem : ∀ x, d1 x ∈ radB := fun x => by
        change pS (h1 x - algebraMap K A c1 • x) = 0
        rw [map_sub, map_smul]
        have hpx : pW (U.mkQ (h x)) = pW (σ (pS x)) := congrArg pW (lmCF hh x)
        have hfst : pS (h1 x) = (pW (σ (pS x))).1 := congrArg Prod.fst hpx
        have h1x : (pW (σ (pS x))).1 = algebraMap K A c1 • pS x := hc1 (pS x)
        rw [hfst, h1x, sub_self]
      let d1R : Pb.obj →ₗ[A] radB := d1.codRestrict radB hd1_mem
      have hf1 : (fst A _ _).comp (eRadS.toLinearMap.comp d1R) = 0 := hhom_Pb_S0 _
      have hf2 : (snd A _ _).comp (eRadS.toLinearMap.comp d1R) = 0 := hhom_Pb_S0 _
      intro x
      have he0 : eRadS (d1R x) = 0 := Prod.ext (lmCF hf1 x) (lmCF hf2 x)
      have hd0 : d1 x = 0 :=
        congrArg Subtype.val (eRadS.injective (he0.trans (map_zero eRadS).symm))
      exact sub_eq_zero.mp hd0
    have hh2_eq : ∀ x : Pb.obj, h2 x = algebraMap K A c2 • x := by
      let d2 : Pb.obj →ₗ[A] Pb.obj :=
        { toFun := fun x => h2 x - algebraMap K A c2 • x
          map_add' := fun x y => by rw [map_add, smul_add]; abel
          map_smul' := fun a x => by
            simp only [RingHom.id_apply, map_smul, smul_sub, ← mul_smul, Algebra.commutes] }
      have hd2_mem : ∀ x, d2 x ∈ radB := fun x => by
        change pS (h2 x - algebraMap K A c2 • x) = 0
        rw [map_sub, map_smul]
        have hpx : pW (U.mkQ (h x)) = pW (σ (pS x)) := congrArg pW (lmCF hh x)
        have hsnd : pS (h2 x) = (pW (σ (pS x))).2 := congrArg Prod.snd hpx
        have h2x : (pW (σ (pS x))).2 = algebraMap K A c2 • pS x := hc2 (pS x)
        rw [hsnd, h2x, sub_self]
      let d2R : Pb.obj →ₗ[A] radB := d2.codRestrict radB hd2_mem
      have hf1 : (fst A _ _).comp (eRadS.toLinearMap.comp d2R) = 0 := hhom_Pb_S0 _
      have hf2 : (snd A _ _).comp (eRadS.toLinearMap.comp d2R) = 0 := hhom_Pb_S0 _
      intro x
      have he0 : eRadS (d2R x) = 0 := Prod.ext (lmCF hf1 x) (lmCF hf2 x)
      have hd0 : d2 x = 0 :=
        congrArg Subtype.val (eRadS.injective (he0.trans (map_zero eRadS).symm))
      exact sub_eq_zero.mp hd0
    rcases (nontrivial_iff.mp (D.hM_ind b0 b0 le_rfl).1) with ⟨v1, v2, hv⟩
    let s0 : (S1.S b0).obj := v1 - v2
    have hs0 : s0 ≠ 0 := sub_ne_zero.mpr hv
    have h_in_U : ∀ x : Pb.obj, x ∈ radB → (algebraMap K A c1 • x, algebraMap K A c2 • x) ∈ U := by
      intro x hx
      have hU0 : U.mkQ (h x) = 0 := by
        have h1 : U.mkQ (h x) = σ (pS x) := lmCF hh x
        rw [h1, hx, map_zero]
      have hmem : h x ∈ U := (mk_eq_zero U).mp hU0
      have heq : h x = (algebraMap K A c1 • x, algebraMap K A c2 • x) :=
        Prod.ext (hh1_eq x) (hh2_eq x)
      exact heq ▸ hmem
    have hc1_zero : c1 = 0 := by
      let x1 : radB := eRadS.symm (s0, 0)
      rcases h_in_U x1.1 x1.2 with ⟨hx1, hy1, hsum⟩
      have hs1 : (⟨algebraMap K A c1 • x1.1, hx1⟩ : radB) = algebraMap K A c1 • x1 := rfl
      have hs2 : (⟨algebraMap K A c2 • x1.1, hy1⟩ : radB) = algebraMap K A c2 • x1 := rfl
      rw [hs1, hs2, map_smul, map_smul, eRadS.apply_symm_apply] at hsum
      change algebraMap K A c1 • s0 + algebraMap K A c2 • (0 : (S1.S b0).obj) = 0 at hsum
      rw [smul_zero, add_zero] at hsum
      by_contra hc
      have := congrArg (fun v : (S1.S b0).obj => algebraMap K A c1⁻¹ • v) hsum
      simp only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at this
      exact hs0 this
    have hc2_zero : c2 = 0 := by
      let x2 : radB := eRadS.symm (0, s0)
      rcases h_in_U x2.1 x2.2 with ⟨hx2, hy2, hsum⟩
      have hs1 : (⟨algebraMap K A c1 • x2.1, hx2⟩ : radB) = algebraMap K A c1 • x2 := rfl
      have hs2 : (⟨algebraMap K A c2 • x2.1, hy2⟩ : radB) = algebraMap K A c2 • x2 := rfl
      rw [hs1, hs2, map_smul, map_smul, eRadS.apply_symm_apply] at hsum
      change algebraMap K A c1 • (0 : (S1.S b0).obj) + algebraMap K A c2 • s0 = 0 at hsum
      rw [smul_zero, zero_add] at hsum
      by_contra hc
      have := congrArg (fun v : (S1.S b0).obj => algebraMap K A c2⁻¹ • v) hsum
      simp only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at this
      exact hs0 this
    exact hc12.elim (fun h => h hc1_zero) (fun h => h hc2_zero)
lemma step3_rad_decomp_ge2_impossible {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D) (S2 : Step2Data K A m D S1)
    (b b' : Fin m) (hb'pos : 0 < b'.val) (hb'val : b'.val + 1 = b.val)
    (Pb : FG0 A) (hPi : IsIndecomp A Pb.obj)
    (pS : Pb.obj →ₗ[A] (S1.S b).obj) (hpS_surj : Surjective pS)
    (hradP_coat : IsCoatom (ker pS))
    (hradP_uniq : ∀ L : Submodule A Pb.obj, IsCoatom L → L = ker pS)
    (Kb Rψ : Submodule A Pb.obj) (hKb_simple : ISim A Kb)
    (hKb_le_rad : Kb ≤ ker pS) (hψ_le_rad : Rψ ≤ ker pS)
    (hdisj : Disjoint Kb Rψ) (hsup_eq : Kb ⊔ Rψ = ker pS)
    (eRψ : Rψ ≃ₗ[A] (D.M ⟨0, hm⟩ b' (Nat.zero_le b'.val)).obj) : False := by
  let b0 : Fin m := ⟨0, hm⟩
  let radB := ker pS
  have hb0_lt_b' : b0 < b' := hb'pos
  obtain ⟨NR, hNR, _⟩ := S1.hM_local b0 b' (Nat.zero_le b'.val)
  obtain ⟨eTopR⟩ := S1.hM_top b0 b' (Nat.zero_le b'.val) NR hNR
  obtain ⟨eRadR⟩ := S2.hM_rad_iso b0 b' hb0_lt_b' NR hNR
  let Nψ : Submodule A Pb.obj := (NR.map eRψ.symm.toLinearMap).map Rψ.subtype
  have hNψ_le_Rψ : Nψ ≤ Rψ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hNψ_le_rad : Nψ ≤ radB := hNψ_le_Rψ.trans hψ_le_rad
  have hNψ_ne : Nψ ≠ ⊥ := by
    intro hbot
    rcases (nontrivial_iff.mp
      (D.hM_ind b0 ⟨b'.val - 1, by omega⟩ (Nat.zero_le _)).1) with ⟨v1, v2, hv⟩
    have hm1 : (eRψ.symm (eRadR v1).1).1 ∈ Nψ :=
      ⟨eRψ.symm (eRadR v1).1, ⟨(eRadR v1).1, (eRadR v1).2, rfl⟩, rfl⟩
    have hm2 : (eRψ.symm (eRadR v2).1).1 ∈ Nψ :=
      ⟨eRψ.symm (eRadR v2).1, ⟨(eRadR v2).1, (eRadR v2).2, rfl⟩, rfl⟩
    rw [hbot] at hm1 hm2
    exact hv (eRadR.injective (Subtype.ext (eRψ.symm.injective (Subtype.ext
      (((mem_bot _).mp hm1).trans ((mem_bot _).mp hm2).symm)))))
  have _iFinW : MFin A (Pb.obj ⧸ Nψ) :=
    of_surjective Nψ.mkQ (mkQ_surjective Nψ)
  let W : FG0 A := fgOf A (Pb.obj ⧸ Nψ)
  obtain ⟨⟨hNWc, hNWu⟩, ⟨eWTop⟩⟩ := unique_max_quot (A := A) hradP_coat hradP_uniq hNψ_le_rad
  have hWind : IsIndecomp A W.obj :=
    local_isIndecomp (K := K) (A := A) ⟨radB.map Nψ.mkQ, hNWc, hNWu⟩
  have hWnp : ¬ MProj A W.obj := by
    intro hWp
    obtain ⟨s, hs⟩ := projective_lifting_property Nψ.mkQ LinearMap.id
      (mkQ_surjective Nψ)
    exact not_split_of_indecomp_ker_ne_bot hPi hWind.1 Nψ.mkQ
      (by rw [ker_mkQ]; exact hNψ_ne) s hs
  obtain ⟨c, e, hce, ⟨eW⟩⟩ := D.hM_class W hWind hWnp
  have hNW_map : IsCoatom ((radB.map Nψ.mkQ).map eW.toLinearMap) := isCoatom_map_equiv eW hNWc
  obtain ⟨eMTop⟩ := S1.hM_top c e hce _ hNW_map
  have ePbTop := pS.quotKerEquivOfSurjective hpS_surj
  have heb : e = b :=
    (D.hM_uniq ⟨ePbTop.symm.trans (eWTop.symm.trans ((quotMapEquiv eW _).trans eMTop))⟩).1.symm
  subst e
  let Ksub : Submodule A radB := Kb.comap radB.subtype
  let Rsub : Submodule A radB := Rψ.comap radB.subtype
  have hcompRad : IsCompl Ksub Rsub := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_def]; intro x hx1 hx2
      exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) x.1 hx1 hx2)
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hx : x.1 ∈ Kb ⊔ Rψ := hsup_eq.symm ▸ x.2
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      rw [mem_sup]
      exact ⟨⟨u, hKb_le_rad hu⟩, hu, ⟨v, hψ_le_rad hv⟩, hv, Subtype.ext huv⟩
  let eKsub : Ksub ≃ₗ[A] Kb :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hKb_le_rad x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eRsub : Rsub ≃ₗ[A] Rψ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hψ_le_rad x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eRad : radB ≃ₗ[A] Kb × Rψ :=
    (Submodule.prodEquivOfIsCompl Ksub Rsub hcompRad).symm.trans (eKsub.prodCongr eRsub)
  let qR : Rψ →ₗ[A] (S1.S b').obj := eTopR.toLinearMap.comp (NR.mkQ.comp eRψ.toLinearMap)
  have hqR_surj : Surjective qR :=
    eTopR.surjective.comp ((mkQ_surjective NR).comp eRψ.surjective)
  let fRad : radB →ₗ[A] Kb × (S1.S b').obj :=
    ((LinearMap.id : Kb →ₗ[A] Kb).prodMap qR).comp eRad.toLinearMap
  have hfRad_surj : Surjective fRad := by
    have h1 : Surjective ((LinearMap.id : Kb →ₗ[A] Kb).prodMap qR) := fun ⟨u, s⟩ => by
      obtain ⟨v, rfl⟩ := hqR_surj s; exact ⟨(u, v), rfl⟩
    exact h1.comp eRad.surjective
  have hfRad_kill : ∀ x : radB, x.1 ∈ Nψ → fRad x = 0 := by
    intro x hx
    rcases hx with ⟨v, ⟨y, hyNR, hvy⟩, hvx⟩
    have hx_eq : x = eRad.symm (0, v) := by
      apply Subtype.ext; change x.1 = 0 + v.1; rw [zero_add, ← hvx]; rfl
    change ((LinearMap.id : Kb →ₗ[A] Kb).prodMap qR) (eRad x) = 0
    rw [hx_eq, eRad.apply_symm_apply]
    apply Prod.ext
    · rfl
    · change eTopR (NR.mkQ (eRψ v)) = 0
      rw [← hvy]
      change eTopR (NR.mkQ (eRψ (eRψ.symm y))) = 0
      rw [eRψ.apply_symm_apply, mkQ_apply,
        (mk_eq_zero NR).mpr hyNR, map_zero]
  let Nsub : Submodule A radB := Nψ.comap radB.subtype
  let fQ : (radB ⧸ Nsub) →ₗ[A] (radB.map Nψ.mkQ) :=
    liftQ Nsub
      { toFun := fun x => ⟨Nψ.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add Nψ.mkQ x.1 y.1)
        map_smul' := fun a x => Subtype.ext (map_smul Nψ.mkQ a x.1) }
      (fun x hx => Subtype.ext ((mk_eq_zero Nψ).mpr hx))
  have hfQ_bij : Bijective fQ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := mkQ_surjective Nsub q
      have hx0 : Nψ.mkQ x.1 = 0 := congrArg Subtype.val hq
      have hxN : x.1 ∈ Nψ := (mk_eq_zero Nψ).mp hx0
      exact (mem_bot _).mpr ((mk_eq_zero Nsub).mpr hxN)
    · rintro ⟨_, ⟨z, hz, rfl⟩⟩; exact ⟨Nsub.mkQ ⟨z, hz⟩, rfl⟩
  let eRadQ : (radB ⧸ Nsub) ≃ₗ[A] (radB.map Nψ.mkQ) := ofBijective fQ hfQ_bij
  let surjRad : (radB.map Nψ.mkQ) →ₗ[A] Kb × (S1.S b').obj :=
    (liftQ Nsub fRad hfRad_kill).comp eRadQ.symm.toLinearMap
  have hsurjRad : Surjective surjRad := by
    have h1 : Surjective (liftQ Nsub fRad hfRad_kill) := fun y => by
      obtain ⟨x, rfl⟩ := hfRad_surj y; exact ⟨Nsub.mkQ x, rfl⟩
    exact h1.comp eRadQ.symm.surjective
  have hnot_loc : ¬ ∃! L : Submodule A (radB.map Nψ.mkQ), IsCoatom L :=
    two_max_of_surj_prod_simple hKb_simple (S1.hS_simple b') surjRad hsurjRad
  have hclt : c < b := by
    by_contra hnot
    have hcb : c = b := le_antisymm hce (le_of_not_gt hnot)
    subst c
    have _iSb : ISim A (D.M b b le_rfl).obj := S1.hS_simple b
    have hbot : (radB.map Nψ.mkQ).map eW.toLinearMap = ⊥ :=
      (IsSimpleOrder.eq_bot_or_eq_top (a := (radB.map Nψ.mkQ).map eW.toLinearMap)).resolve_right
        hNW_map.1
    rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule hKb_simple)) with ⟨u1, u2, hu⟩
    obtain ⟨q1, hq1⟩ := hsurjRad (u1, 0)
    obtain ⟨q2, hq2⟩ := hsurjRad (u2, 0)
    have hm1 : eW q1.1 ∈ (radB.map Nψ.mkQ).map eW.toLinearMap := ⟨q1.1, q1.2, rfl⟩
    have hm2 : eW q2.1 ∈ (radB.map Nψ.mkQ).map eW.toLinearMap := ⟨q2.1, q2.2, rfl⟩
    rw [hbot] at hm1 hm2
    have hqeq : q1 = q2 := Subtype.ext (eW.injective
      (((mem_bot _).mp hm1).trans ((mem_bot _).mp hm2).symm))
    rw [hqeq, hq2] at hq1
    exact hu (congrArg Prod.fst hq1.symm)
  obtain ⟨eRadW⟩ := S2.hM_rad_iso c b hclt _ hNW_map
  let eNW_map : (radB.map Nψ.mkQ) ≃ₗ[A] ((radB.map Nψ.mkQ).map eW.toLinearMap) :=
    { toFun := fun x => ⟨eW x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eW.symm y.1, by
        rcases y.2 with ⟨z, hz, hzy⟩
        have hz' : eW.symm y.1 = z := by rw [← hzy]; exact eW.symm_apply_apply z
        rw [hz']; exact hz⟩
      left_inv := fun x => Subtype.ext (eW.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eW.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add eW x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul eW a x.1) }
  let eToM : (radB.map Nψ.mkQ) ≃ₗ[A]
      (D.M c ⟨b.val - 1, by omega⟩
        (by change c.val ≤ b.val - 1; have : c.val < b.val := hclt; omega)).obj :=
    eNW_map.trans eRadW.symm
  obtain ⟨LM, hLM, hLMu⟩ := S1.hM_local c ⟨b.val - 1, by omega⟩
    (by change c.val ≤ b.val - 1; have : c.val < b.val := hclt; omega)
  apply hnot_loc
  refine ⟨LM.map eToM.symm.toLinearMap, isCoatom_map_equiv eToM.symm hLM, fun L hL => ?_⟩
  have hEq : L.map eToM.toLinearMap = LM := hLMu _ (isCoatom_map_equiv eToM hL)
  have h2 := congrArg (Submodule.map eToM.symm.toLinearMap) hEq
  rw [← Submodule.map_comp] at h2
  have hid : eToM.symm.toLinearMap.comp eToM.toLinearMap = LinearMap.id := by
    apply lmExt; intro x; exact eToM.symm_apply_apply x
  rw [hid, Submodule.map_id] at h2
  exact h2
noncomputable def buildStep3DataAux {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D) (S2 : Step2Data K A m D S1)
    (P : Fin m → FG0 A)
    (hPp : ∀ b : Fin m, MProj A (P b).obj)
    (hPi : ∀ b : Fin m, IsIndecomp A (P b).obj)
    (pS : ∀ b : Fin m, (P b).obj →ₗ[A] (S1.S b).obj)
    (hpS_surj : ∀ b : Fin m, Surjective (pS b))
    (hradP_coat : ∀ b : Fin m, IsCoatom (ker (pS b)))
    (hradP_uniq : ∀ (b : Fin m) (L : Submodule A (P b).obj), IsCoatom L → L = ker (pS b))
    (π : ∀ b : Fin m, (P b).obj →ₗ[A] (D.M ⟨0, hm⟩ b (Nat.zero_le b.val)).obj)
    (hπ_surj : ∀ b : Fin m, Surjective (π b))
    (hkerπ_le : ∀ b : Fin m, ker (π b) ≤ ker (pS b))
    (hkerπ_simple : ∀ b : Fin m, ISim A (ker (π b))) :
    Step3Data K A m hm D S1 S2 := by
  let b0 : Fin m := ⟨0, hm⟩
  have _iFinT : MFin A (ker (π b0)) := submodule_finite_a (K := K) _
  let T : FG0 A := fgOf A (ker (π b0))
  have hT_simple : ISim A T.obj := hkerπ_simple b0
  have hkerπ0_eq : ker (π b0) = ker (pS b0) := by
    have hcoat : IsCoatom (ker (π b0)) :=
      isCoatom_ker_of_surj_simple (S1.hS_simple b0) (π b0) (hπ_surj b0)
    exact hradP_uniq b0 _ hcoat
  have hP0_uniserial : HasUniserialFactors A (P b0).obj
      (T :: intervalList S1.S 0 1 (by omega)) := by
    have eTop0 : ((P b0).obj ⧸ ker (π b0)) ≃ₗ[A] (S1.S b0).obj :=
      (π b0).quotKerEquivOfSurjective (hπ_surj b0)
    have hTf : HasUniserialFactors A (ker (π b0)) [T] :=
      HasUniserialFactors.of_simple hT_simple
    have hcoat0 : IsCoatom (ker (π b0)) := hkerπ0_eq ▸ hradP_coat b0
    have huniq0 : ∀ L : Submodule A (P b0).obj, IsCoatom L → L = ker (π b0) :=
      fun L hL => (hradP_uniq b0 L hL).trans hkerπ0_eq.symm
    exact HasUniserialFactors.of_unique_max (K := K) (A := A) hcoat0 huniq0 eTop0 hTf
  have hstep_ind : ∀ (k : ℕ) (hk : k < m),
      HasUniserialFactors A (P ⟨k, hk⟩).obj (T :: intervalList S1.S 0 (k + 1) (by omega)) ∧
      (∀ (hk' : 1 ≤ k), ∃ step : (P ⟨k - 1, by omega⟩).obj →ₗ[A] (P ⟨k, hk⟩).obj,
        fInj step ∧ range step = ker (pS ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨hP0_uniserial, fun h1 => by omega⟩
    | succ k' ih =>
      intro hk
      let b : Fin m := ⟨k' + 1, hk⟩
      let b' : Fin m := ⟨k', by omega⟩
      have hb0_lt : b0 < b := by change 0 < k' + 1; omega
      have hih : HasUniserialFactors A (P b').obj (T :: intervalList S1.S 0 (k' + 1) (by omega)) :=
        (ih (by omega)).1
      obtain ⟨NM, hNM, hNMu⟩ := S1.hM_local b0 b (Nat.zero_le b.val)
      obtain ⟨eRadM⟩ := S2.hM_rad_iso b0 b hb0_lt NM hNM
      let ι_M : (D.M b0 b' (Nat.zero_le b'.val)).obj →ₗ[A] (D.M b0 b (Nat.zero_le b.val)).obj :=
        NM.subtype.comp eRadM.toLinearMap
      have hι_M_inj : fInj ι_M := Subtype.val_injective.comp eRadM.injective
      have hι_M_range : range ι_M = NM := by
        ext y; change (∃ x, (eRadM x).1 = y) ↔ y ∈ NM
        constructor
        · rintro ⟨x, rfl⟩; exact (eRadM x).2
        · intro hy
          exact ⟨eRadM.symm ⟨y, hy⟩, congrArg Subtype.val (eRadM.apply_symm_apply ⟨y, hy⟩)⟩
      have _iPb' : MProj A (P b').obj := hPp b'
      obtain ⟨ψ, hψ⟩ := projective_lifting_property (π b) (ι_M.comp (π b')) (hπ_surj b)
      have hψ_le_rad : range ψ ≤ ker (pS b) := by
        have hne_top : range ψ ≠ ⊤ := by
          intro htop
          have hNM_top : NM = ⊤ := by
            rw [← hι_M_range, eq_top_iff]; intro y _
            obtain ⟨z, rfl⟩ := hπ_surj b y
            have hz : z ∈ range ψ := by rw [htop]; trivial
            rcases hz with ⟨x, rfl⟩
            exact ⟨π b' x, (lmCF hψ x).symm⟩
          exact hNM.1 hNM_top
        exact le_unique_max_of_ne_top (K := K) (A := A) (hradP_uniq b) hne_top
      have hkerψ_le : ker ψ ≤ ker (π b') := by
        intro x hx
        have h0 : ι_M (π b' x) = 0 := by
          have h1 : π b (ψ x) = ι_M (π b' x) := lmCF hψ x
          rw [← h1, LinearMap.mem_ker.mp hx, map_zero]
        exact hι_M_inj (h0.trans (map_zero ι_M).symm)
      have hψ_inj : fInj ψ := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hker_ne
        let Kb' := ker (π b')
        have _iSimpKb' : ISim A Kb' := hkerπ_simple b'
        let Ksub : Submodule A Kb' := (ker ψ).comap Kb'.subtype
        have hKsub_ne : Ksub ≠ ⊥ := by
          intro hbot; apply hker_ne; rw [eq_bot_iff]; intro x hx
          have hmem : (⟨x, hkerψ_le hx⟩ : Kb') ∈ (⊥ : Submodule A Kb') := hbot ▸ hx
          exact (mem_bot _).mpr (congrArg Subtype.val ((mem_bot _).mp hmem))
        have hKsub_top : Ksub = ⊤ :=
          (IsSimpleOrder.eq_bot_or_eq_top (a := Ksub)).resolve_left hKsub_ne
        have hkerψ_eq : ker ψ = Kb' := by
          apply le_antisymm hkerψ_le
          intro x hx; have : (⟨x, hx⟩ : Kb') ∈ Ksub := by rw [hKsub_top]; trivial
          exact this
        let Kb := ker (π b)
        let Rψ := range ψ
        let radB := ker (pS b)
        have hKb_le_rad : Kb ≤ radB := hkerπ_le b
        have hdisj : Disjoint Kb Rψ := by
          rw [disjoint_def]
          rintro _ h1 ⟨x, rfl⟩
          have h0 : ι_M (π b' x) = 0 := by
            have h2 : π b (ψ x) = ι_M (π b' x) := lmCF hψ x
            rw [← h2]; exact h1
          have hx : x ∈ Kb' := hι_M_inj (h0.trans (map_zero ι_M).symm)
          rw [← hkerψ_eq] at hx; exact hx
        have hsup_eq : Kb ⊔ Rψ = radB := by
          apply le_antisymm (sup_le hKb_le_rad hψ_le_rad)
          intro z hz
          have hπz_mem : π b z ∈ NM := by
            by_cases hrad_eq : radB.map (π b) = ⊤
            · exfalso
              have _iFinRad : MFin A radB := submodule_finite_a (K := K) radB
              have _iFinKb : MFin A Kb := submodule_finite_a (K := K) Kb
              have _iFinQ : MFin A ((P b).obj ⧸ radB) :=
                of_surjective radB.mkQ (mkQ_surjective radB)
              have hadd1 := kDim_add_of_exact (K := K) (A := A) radB.subtype radB.mkQ
                val_injective (mkQ_surjective radB)
                (by rw [range_subtype, ker_mkQ])
              have hadd2 := kDim_add_of_exact (K := K) (A := A) Kb.subtype (π b)
                val_injective (hπ_surj b) (by rw [range_subtype])
              let fRad : radB →ₗ[A] (D.M b0 b (Nat.zero_le b.val)).obj := (π b).comp radB.subtype
              have hfRad_surj : Surjective fRad := by
                intro y
                have hy : y ∈ radB.map (π b) := by rw [hrad_eq]; trivial
                rcases hy with ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
              have _iFinKF : MFin A (ker fRad) := submodule_finite_a (K := K) _
              have hadd3 := kDim_add_of_exact (K := K) (A := A) (ker fRad).subtype fRad
                val_injective hfRad_surj (by rw [range_subtype])
              let eK : Kb ≃ₗ[A] ker fRad :=
                { toFun := fun x => ⟨⟨x.1, hKb_le_rad x.2⟩, x.2⟩
                  invFun := fun x => ⟨x.1.1, x.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              have hdimK : kDim K A Kb = kDim K A (ker fRad) :=
                kDim_eq_of_equiv (K := K) (A := A) eK
              have hposQ : 0 < kDim K A ((P b).obj ⧸ radB) := by
                have eQ := (pS b).quotKerEquivOfSurjective (hpS_surj b)
                rw [kDim_eq_of_equiv (K := K) (A := A) eQ]
                exact (kDim_pos_iff (K := K) (A := A)).mpr (D.hM_ind b b le_rfl).1
              change kDim K A (P b).obj = kDim K A radB + kDim K A ((P b).obj ⧸ radB) at hadd1
              change kDim K A (P b).obj =
                kDim K A Kb + kDim K A (D.M b0 b (Nat.zero_le b.val)).obj at hadd2
              change kDim K A radB =
                kDim K A (ker fRad) + kDim K A (D.M b0 b (Nat.zero_le b.val)).obj at hadd3
              omega
            · exact (le_unique_max_of_ne_top (K := K) (A := A) hNMu hrad_eq) ⟨z, hz, rfl⟩
          rw [← hι_M_range] at hπz_mem
          rcases hπz_mem with ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := hπ_surj b' y
          rw [mem_sup]
          refine ⟨z - ψ x, ?_, ψ x, ⟨x, rfl⟩, by abel⟩
          change π b (z - ψ x) = 0
          have h1 : π b (ψ x) = ι_M (π b' x) := lmCF hψ x
          rw [map_sub, h1, hy, sub_self]
        let eRψ : Rψ ≃ₗ[A] (D.M b0 b' (Nat.zero_le b'.val)).obj :=
          (ψ.quotKerEquivRange.symm).trans
            ((Submodule.quotEquivOfEq _ _ hkerψ_eq).trans
              ((π b').quotKerEquivOfSurjective (hπ_surj b')))
        by_cases hk'0 : k' = 0
        · have hb'0 : b' = b0 := Fin.ext hk'0
          exact step3_kronecker_impossible (K := K) hm D S1 S2 b (by dsimp [b]; omega)
            (P b) (hPp b) (hPi b) (pS b) (hpS_surj b) (hradP_coat b) (hradP_uniq b)
            Kb Rψ (hkerπ_simple b) hKb_le_rad hψ_le_rad hdisj hsup_eq
            (eRψ.trans (M_congr D rfl hb'0 (Nat.zero_le b'.val) le_rfl))
        · exact step3_rad_decomp_ge2_impossible (K := K) hm D S1 S2 b b'
            (by dsimp [b']; omega) (by dsimp [b, b']) (P b) (hPi b) (pS b) (hpS_surj b)
            (hradP_coat b) (hradP_uniq b) Kb Rψ (hkerπ_simple b) hKb_le_rad hψ_le_rad
            hdisj hsup_eq eRψ
      let Kb := ker (π b)
      let Kb' := ker (π b')
      have hψ_Kb' : Kb'.map ψ = Kb := by
        have hle : Kb'.map ψ ≤ Kb := by
          rintro _ ⟨x, hx, rfl⟩
          change π b (ψ x) = 0
          have h1 : π b (ψ x) = ι_M (π b' x) := lmCF hψ x
          rw [h1, LinearMap.mem_ker.mp hx, map_zero]
        let U : Submodule A Kb := (Kb'.map ψ).comap Kb.subtype
        have _iSimpleKb : ISim A Kb := hkerπ_simple b
        have _iSimpleKb' : ISim A Kb' := hkerπ_simple b'
        have hUne : U ≠ ⊥ := by
          intro hbot
          rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule _iSimpleKb')) with ⟨x1, x2, hx⟩
          have hm1 : ψ x1.1 ∈ Kb'.map ψ := ⟨x1.1, x1.2, rfl⟩
          have hm2 : ψ x2.1 ∈ Kb'.map ψ := ⟨x2.1, x2.2, rfl⟩
          have hu1 : (⟨ψ x1.1, hle hm1⟩ : Kb) ∈ U := hm1
          have hu2 : (⟨ψ x2.1, hle hm2⟩ : Kb) ∈ U := hm2
          rw [hbot] at hu1 hu2
          have h1 : ψ x1.1 = 0 := congrArg Subtype.val ((mem_bot _).mp hu1)
          have h2 : ψ x2.1 = 0 := congrArg Subtype.val ((mem_bot _).mp hu2)
          exact hx (Subtype.ext (hψ_inj (h1.trans h2.symm)))
        have hUtop : U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top (a := U)).resolve_left hUne
        apply le_antisymm hle
        intro y hy; have : (⟨y, hy⟩ : Kb) ∈ U := by rw [hUtop]; trivial
        exact this
      have _iFinKb : MFin A Kb := submodule_finite_a (K := K) Kb
      have _iFinKb' : MFin A Kb' := submodule_finite_a (K := K) Kb'
      have _iFinRad : MFin A (ker (pS b)) := submodule_finite_a (K := K) _
      have _iFinRψ : MFin A (range ψ) := submodule_finite_a (K := K) _
      have _iFinQ : MFin A ((P b).obj ⧸ ker (pS b)) :=
        of_surjective (ker (pS b)).mkQ (mkQ_surjective _)
      have _iFinNM : MFin A NM := submodule_finite_a (K := K) NM
      have _iFinQNM : MFin A ((D.M b0 b (Nat.zero_le b.val)).obj ⧸ NM) :=
        of_surjective NM.mkQ (mkQ_surjective NM)
      have hdim_Kb : kDim K A Kb = kDim K A Kb' := by
        let fK : Kb' →ₗ[A] Kb :=
          { toFun := fun x => ⟨ψ x.1, hψ_Kb' ▸ ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun x y => Subtype.ext (map_add ψ x.1 y.1)
            map_smul' := fun a x => Subtype.ext (map_smul ψ a x.1) }
        have hbij : Bijective fK := by
          constructor
          · intro x y h; exact Subtype.ext (hψ_inj (congrArg Subtype.val h))
          · rintro ⟨y, hy⟩
            have hy' : y ∈ Kb'.map ψ := hψ_Kb'.symm ▸ hy
            rcases hy' with ⟨x, hx, rfl⟩
            exact ⟨⟨x, hx⟩, rfl⟩
        exact (kDim_eq_of_equiv (K := K) (A := A) (ofBijective fK hbij)).symm
      have hadd_Pb := kDim_add_of_exact (K := K) (A := A) Kb.subtype (π b) val_injective
        (hπ_surj b) (by rw [range_subtype])
      have hadd_Pb' := kDim_add_of_exact (K := K) (A := A) Kb'.subtype (π b') val_injective
        (hπ_surj b') (by rw [range_subtype])
      have hadd_rad := kDim_add_of_exact (K := K) (A := A) (ker (pS b)).subtype (pS b)
        val_injective (hpS_surj b) (by rw [range_subtype])
      obtain ⟨eTopM⟩ := S1.hM_top b0 b (Nat.zero_le b.val) NM hNM
      have hadd_NM := kDim_add_of_exact (K := K) (A := A) NM.subtype
        (eTopM.toLinearMap.comp NM.mkQ) val_injective
        (eTopM.surjective.comp (mkQ_surjective NM))
        (by rw [range_subtype]; ext x
            change x ∈ NM ↔ eTopM (Qmk x) = 0
            rw [map_eq_zero_iff eTopM eTopM.injective, mk_eq_zero])
      have hdim_NM : kDim K A NM = kDim K A (D.M b0 b' (Nat.zero_le b'.val)).obj :=
        (kDim_eq_of_equiv (K := K) (A := A) eRadM).symm
      have hdim_Rψ : kDim K A (range ψ) = kDim K A (P b').obj :=
        (kDim_eq_of_equiv (K := K) (A := A) (ofInjective ψ hψ_inj)).symm
      change kDim K A (P b).obj =
        kDim K A Kb + kDim K A (D.M b0 b (Nat.zero_le b.val)).obj at hadd_Pb
      change kDim K A (P b').obj =
        kDim K A Kb' + kDim K A (D.M b0 b' (Nat.zero_le b'.val)).obj at hadd_Pb'
      change kDim K A (P b).obj = kDim K A (ker (pS b)) + kDim K A (D.M b b le_rfl).obj at hadd_rad
      change kDim K A (D.M b0 b (Nat.zero_le b.val)).obj =
        kDim K A NM + kDim K A (D.M b b le_rfl).obj at hadd_NM
      have hrange_eq : range ψ = ker (pS b) :=
        submod_eq_of_le_of_kDim_eq (K := K) hψ_le_rad (by omega)
      let eRad : (P b').obj ≃ₗ[A] ker (pS b) :=
        (ofInjective ψ hψ_inj).trans (LinearEquiv.ofEq _ _ hrange_eq)
      have hRadF : HasUniserialFactors A (ker (pS b))
          (T :: intervalList S1.S 0 (k' + 1) (by omega)) :=
        HasUniserialFactors.of_equiv eRad hih
      have hPbF : HasUniserialFactors A (P b).obj
          ((T :: intervalList S1.S 0 (k' + 1) (by omega)) ++ [S1.S b]) :=
        HasUniserialFactors.of_unique_max (K := K) (A := A) (hradP_coat b) (hradP_uniq b)
          ((pS b).quotKerEquivOfSurjective (hpS_surj b)) hRadF
      have hlist : (T :: intervalList S1.S 0 (k' + 1) (by omega)) ++ [S1.S b] =
          T :: intervalList S1.S 0 (k' + 2) (by omega) := by
        rw [List.cons_append, intervalList_succ_end S1.S 0 (k' + 1) (by omega)]
        congr 2; congr 1; congr 1; apply Fin.ext; dsimp [b]; omega
      rw [hlist] at hPbF
      exact ⟨hPbF, fun _ => ⟨ψ, hψ_inj, hrange_eq⟩⟩
  let step : ∀ (k : ℕ) (hk : k + 1 < m), (P ⟨k, by omega⟩).obj →ₗ[A] (P ⟨k + 1, hk⟩).obj :=
    fun k hk => ((hstep_ind (k + 1) hk).2 (by omega)).choose
  have hstep_inj : ∀ (k : ℕ) (hk : k + 1 < m), fInj (step k hk) :=
    fun k hk => ((hstep_ind (k + 1) hk).2 (by omega)).choose_spec.1
  have hstep_range : ∀ (k : ℕ) (hk : k + 1 < m),
      range (step k hk) = ker (pS ⟨k + 1, hk⟩) :=
    fun k hk => ((hstep_ind (k + 1) hk).2 (by omega)).choose_spec.2
  let ι_P : ∀ (a b : Fin m), a ≤ b → (P a).obj →ₗ[A] (P b).obj := chainStep P step
  exact
    { P := P
      hPp := hPp
      hPi := hPi
      pS := pS
      hpS_surj := hpS_surj
      hradP_coat := hradP_coat
      hradP_uniq := hradP_uniq
      T := T
      hT_simple := hT_simple
      ι_T := (ker (π b0)).subtype
      hι_T_inj := val_injective
      hι_T_range := by rw [range_subtype, hkerπ0_eq]
      hP_uniserial := fun b => (hstep_ind b.val b.isLt).1
      ι_P := ι_P
      hι_P_id := chainStep_id P step
      hι_P_comp := chainStep_comp P step
      hι_P_inj := chainStep_injective P step hstep_inj
      hι_P_ne := fun a b hab h0 => by
        rcases (nontrivial_iff.mp (hPi a).1) with ⟨x1, x2, hx⟩
        have h1 : ι_P a b hab x1 = 0 := lmCF h0 x1
        have h2 : ι_P a b hab x2 = 0 := lmCF h0 x2
        exact hx (chainStep_injective P step hstep_inj a b hab (h1.trans h2.symm))
      hι_P_range_le := fun a b hlt =>
        chainStep_range_le P step (fun c => ker (pS c))
          (fun k hk => le_of_eq (hstep_range k hk)) a b hlt }
noncomputable def buildStep3Data {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D) (S2 : Step2Data K A m D S1) :
    Step3Data K A m hm D S1 S2 := by
  let b0 : Fin m := ⟨0, hm⟩
  have hexP : ∀ b : Fin m, ∃ (Q : FG0 A),
      MProj A Q.obj ∧ IsIndecomp A Q.obj ∧
      ∃ p : Q.obj →ₗ[A] (S1.S b).obj, Surjective p :=
    fun b => exists_proj_cover_of_simple (K := K) (A := A) (S1.S b) (S1.hS_simple b)
  let P : Fin m → FG0 A := fun b => (hexP b).choose
  have hPp : ∀ b : Fin m, MProj A (P b).obj := fun b => (hexP b).choose_spec.1
  have hPi : ∀ b : Fin m, IsIndecomp A (P b).obj := fun b => (hexP b).choose_spec.2.1
  let pS : ∀ b : Fin m, (P b).obj →ₗ[A] (S1.S b).obj := fun b => (hexP b).choose_spec.2.2.choose
  have hpS_surj : ∀ b : Fin m, Surjective (pS b) :=
    fun b => (hexP b).choose_spec.2.2.choose_spec
  have hradP_coat : ∀ b : Fin m, IsCoatom (ker (pS b)) :=
    fun b => isCoatom_ker_of_surj_simple (S1.hS_simple b) (pS b) (hpS_surj b)
  have hradP_uniq : ∀ (b : Fin m) (L : Submodule A (P b).obj), IsCoatom L → L = ker (pS b) := by
    intro b L hL
    obtain ⟨N, _, hNu⟩ := proj_indecomp_unique_maximal (K := K) (A := A) (hPp b) (hPi b)
    exact (hNu L hL).trans (hNu _ (hradP_coat b)).symm
  have hexπ : ∀ b : Fin m, ∃ π : (P b).obj →ₗ[A] (D.M b0 b (Nat.zero_le b.val)).obj,
      Surjective π ∧ ker π ≤ ker (pS b) := by
    intro b
    obtain ⟨NM, hNM, hNMu⟩ := S1.hM_local b0 b (Nat.zero_le b.val)
    obtain ⟨eTop⟩ := S1.hM_top b0 b (Nat.zero_le b.val) NM hNM
    let qM : (D.M b0 b (Nat.zero_le b.val)).obj →ₗ[A] (S1.S b).obj := eTop.toLinearMap.comp NM.mkQ
    have hqM_surj : Surjective qM := eTop.surjective.comp (mkQ_surjective NM)
    have _iPb : MProj A (P b).obj := hPp b
    obtain ⟨π, hπ⟩ := projective_lifting_property qM (pS b) hqM_surj
    have hπ_surj : Surjective π := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      have hle : range π ≤ NM := le_unique_max_of_ne_top (K := K) (A := A) hNMu hne
      rcases (nontrivial_iff.mp (D.hM_ind b b le_rfl).1) with ⟨v1, v2, hv⟩
      obtain ⟨x1, hx1⟩ := hpS_surj b v1
      obtain ⟨x2, hx2⟩ := hpS_surj b v2
      have h1 : v1 = 0 := by
        rw [← hx1, ← lmCF hπ x1]
        change eTop (Qmk (π x1)) = 0
        rw [(mk_eq_zero NM).mpr (hle ⟨x1, rfl⟩), map_zero]
      have h2 : v2 = 0 := by
        rw [← hx2, ← lmCF hπ x2]
        change eTop (Qmk (π x2)) = 0
        rw [(mk_eq_zero NM).mpr (hle ⟨x2, rfl⟩), map_zero]
      exact hv (h1.trans h2.symm)
    refine ⟨π, hπ_surj, fun x hx => ?_⟩
    change pS b x = 0
    rw [← lmCF hπ x]
    change qM (π x) = 0
    rw [(LinearMap.mem_ker.mp hx), map_zero]
  let π : ∀ b : Fin m, (P b).obj →ₗ[A] (D.M b0 b (Nat.zero_le b.val)).obj :=
    fun b => (hexπ b).choose
  have hπ_surj : ∀ b : Fin m, Surjective (π b) := fun b => (hexπ b).choose_spec.1
  have hkerπ_le : ∀ b : Fin m, ker (π b) ≤ ker (pS b) :=
    fun b => (hexπ b).choose_spec.2
  have hkerπ_simple : ∀ b : Fin m, ISim A (ker (π b)) := by
    intro b
    let Kb := ker (π b)
    have hKb_ne : Kb ≠ ⊥ := by
      intro hbot
      have hinj : fInj (π b) := LinearMap.ker_eq_bot.mp hbot
      let e : (P b).obj ≃ₗ[A] (D.M b0 b (Nat.zero_le b.val)).obj :=
        ofBijective (π b) ⟨hinj, hπ_surj b⟩
      have _iPb : MProj A (P b).obj := hPp b
      exact D.hM_nproj b0 b (Nat.zero_le b.val) (Module.Projective.of_equiv e)
    have _iNt : Nontrivial (Submodule A Kb) := by
      refine ⟨⟨⊥, ⊤, fun h => hKb_ne ?_⟩⟩
      rw [eq_bot_iff]; intro x hx
      have hmem : (⟨x, hx⟩ : Kb) ∈ (⊥ : Submodule A Kb) := by rw [h]; trivial
      exact (mem_bot _).mpr (congrArg Subtype.val ((mem_bot _).mp hmem))
    have _iSO : IsSimpleOrder (Submodule A Kb) := by
      refine ⟨fun U => ?_⟩
      by_cases hUtop : U = ⊤
      · exact Or.inr hUtop
      · left
        let L : Submodule A (P b).obj := U.map Kb.subtype
        have hLle : L ≤ Kb := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hLne : L ≠ Kb := by
          intro hEq; apply hUtop; rw [eq_top_iff]; intro x _
          have hxL : x.1 ∈ L := by rw [hEq]; exact x.2
          rcases hxL with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          rw [← this]; exact hy
        have hLleRad : L ≤ ker (pS b) := hLle.trans (hkerπ_le b)
        have _iFinW : MFin A ((P b).obj ⧸ L) :=
          of_surjective L.mkQ (mkQ_surjective L)
        let W : FG0 A := fgOf A ((P b).obj ⧸ L)
        obtain ⟨⟨hNWc, hNWu⟩, ⟨eWTop⟩⟩ :=
          unique_max_quot (A := A) (hradP_coat b) (hradP_uniq b) hLleRad
        have hWind : IsIndecomp A W.obj :=
          local_isIndecomp (K := K) (A := A) ⟨(ker (pS b)).map L.mkQ, hNWc, hNWu⟩
        have hLbot : L = ⊥ := by
          by_cases hWp : MProj A W.obj
          · by_contra hLnebot
            obtain ⟨s, hs⟩ := projective_lifting_property L.mkQ LinearMap.id
              (mkQ_surjective L)
            exact not_split_of_indecomp_ker_ne_bot (hPi b) hWind.1 L.mkQ
              (by rw [ker_mkQ]; exact hLnebot) s hs
          · exfalso
            obtain ⟨c, e, hce, ⟨eW⟩⟩ := D.hM_class W hWind hWp
            have hNW_map : IsCoatom (((ker (pS b)).map L.mkQ).map eW.toLinearMap) :=
              isCoatom_map_equiv eW hNWc
            obtain ⟨eMTop⟩ := S1.hM_top c e hce _ hNW_map
            have ePbTop : ((P b).obj ⧸ ker (pS b)) ≃ₗ[A] (S1.S b).obj :=
              (pS b).quotKerEquivOfSurjective (hpS_surj b)
            have heb : e = b :=
              (D.hM_uniq
                ⟨ePbTop.symm.trans (eWTop.symm.trans ((quotMapEquiv eW _).trans eMTop))⟩).1.symm
            subst e
            let pW : W.obj →ₗ[A] (D.M b0 b (Nat.zero_le b.val)).obj :=
              liftQ L (π b) (fun x hx => hLle hx)
            have hpW_surj : Surjective pW := fun y => by
              obtain ⟨x, rfl⟩ := hπ_surj b y; exact ⟨L.mkQ x, rfl⟩
            have hker_pW_ne : ker pW ≠ ⊥ := by
              intro hbot; apply hLne; apply le_antisymm hLle
              intro x hx
              have h0 : L.mkQ x ∈ (⊥ : Submodule A W.obj) := hbot ▸ (show π b x = 0 from hx)
              exact (mk_eq_zero L).mp ((mem_bot _).mp h0)
            have _iFinKer : MFin A (ker pW) := submodule_finite_a (K := K) _
            have hadd := kDim_add_of_exact (K := K) (A := A) (ker pW).subtype pW
              val_injective hpW_surj (by rw [range_subtype])
            have hker_pos : 0 < kDim K A (ker pW) :=
              (kDim_pos_iff (K := K) (A := A)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_pW_ne)
            have hdimW : kDim K A W.obj = kDim K A (D.M c b hce).obj :=
              kDim_eq_of_equiv (K := K) (A := A) eW
            have hdim_le : kDim K A (D.M c b hce).obj ≤
                kDim K A (D.M b0 b (Nat.zero_le b.val)).obj := by
              rw [HasUniserialFactors.kDim_eq (S2.hM_uniserial c b hce),
                HasUniserialFactors.kDim_eq (S2.hM_uniserial b0 b (Nat.zero_le b.val))]
              have happ : intervalList S1.S 0 (b.val + 1) (by omega) =
                  intervalList S1.S 0 c.val (by omega) ++
                    intervalList S1.S c.val (b.val - c.val + 1) (by omega) := by
                have hlen : b.val + 1 = c.val + (b.val - c.val + 1) := by
                  have : c.val ≤ b.val := hce; omega
                rw [intervalList_congr S1.S rfl hlen (by omega) (by omega), intervalList_append]
                congr 1
                exact intervalList_congr S1.S (by omega) rfl _ _
              rw [intervalList_congr S1.S (show b0.val = 0 from rfl)
                (show b.val - b0.val + 1 = b.val + 1 from rfl) _ (by omega),
                happ, List.map_append, List.sum_append]
              omega
            omega
        rw [eq_bot_iff]; intro x hx
        have hxL : x.1 ∈ (⊥ : Submodule A (P b).obj) := hLbot ▸ ⟨x, hx, rfl⟩
        exact (mem_bot _).mpr (Subtype.ext ((mem_bot _).mp hxL))
    exact ⟨⟩
  exact buildStep3DataAux (K := K) hm D S1 S2 P hPp hPi pS hpS_surj hradP_coat hradP_uniq
    π hπ_surj hkerπ_le hkerπ_simple
lemma case3_impossible {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D)
    (S2 : Step2Data K A m D S1) (S3 : Step3Data K A m hm D S1 S2)
    (r : Fin m) (hr : r.val + 1 < m)
    (eT : (S1.S r).obj ≃ₗ[A] S3.T.obj) : False := by
  let b0 : Fin m := ⟨0, hm⟩
  let r' : Fin m := ⟨r.val + 1, hr⟩
  have hrr' : r < r' := by change r.val < r.val + 1; omega
  have hr'_ne_b0 : r' ≠ b0 := fun h => by
    have : r.val + 1 = 0 := congrArg Fin.val h; omega
  have hSr'_ne_Sb0 : ¬ Nonempty ((S1.S r').obj ≃ₗ[A] (S1.S b0).obj) := fun h =>
    hr'_ne_b0 (D.hM_uniq h).1
  have hSb0_ne_Sr' : ¬ Nonempty ((S1.S b0).obj ≃ₗ[A] (S1.S r').obj) := fun ⟨e⟩ =>
    hSr'_ne_Sb0 ⟨e.symm⟩
  have hSr'_ne_Sr : ¬ Nonempty ((S1.S r').obj ≃ₗ[A] (S1.S r).obj) := fun h =>
    (ne_of_gt hrr') (D.hM_uniq h).1
  obtain ⟨NM, hNM, _⟩ := S1.hM_local r r' (le_of_lt hrr')
  obtain ⟨eTopM⟩ := S1.hM_top r r' (le_of_lt hrr') NM hNM
  obtain ⟨eRadM⟩ := S2.hM_rad_iso r r' hrr' NM hNM
  have hr_eq : (⟨r'.val - 1, by omega⟩ : Fin m) = r := Fin.ext (Nat.add_sub_cancel r.val 1)
  let eRr : (S1.S r).obj ≃ₗ[A] (D.M r ⟨r'.val - 1, by omega⟩
      (by change r.val ≤ r'.val - 1; have : r.val < r'.val := hrr'; omega)).obj :=
    M_congr D rfl hr_eq.symm le_rfl
      (by change r.val ≤ r'.val - 1; have : r.val < r'.val := hrr'; omega)
  let i1 : (S1.S r).obj →ₗ[A] (D.M r r' (le_of_lt hrr')).obj :=
    NM.subtype.comp (eRadM.toLinearMap.comp eRr.toLinearMap)
  have hi1_inj : fInj i1 :=
    Subtype.val_injective.comp (eRadM.injective.comp eRr.injective)
  have hi1_range : range i1 = NM := by
    ext z; constructor
    · rintro ⟨s, rfl⟩; exact (eRadM (eRr s)).2
    · intro hz
      refine ⟨eRr.symm (eRadM.symm ⟨z, hz⟩), ?_⟩
      change (eRadM (eRr (eRr.symm (eRadM.symm ⟨z, hz⟩)))).1 = z
      rw [eRr.apply_symm_apply, eRadM.apply_symm_apply]
  let q1 : (D.M r r' (le_of_lt hrr')).obj →ₗ[A] (S1.S r').obj := eTopM.toLinearMap.comp NM.mkQ
  have hq1_surj : Surjective q1 := eTopM.surjective.comp (mkQ_surjective NM)
  have hq1_ker : ker q1 = range i1 := by
    rw [hi1_range]; ext z; change eTopM (Qmk z) = 0 ↔ z ∈ NM
    rw [map_eq_zero_iff eTopM eTopM.injective, mk_eq_zero]
  let i2 : (S1.S r).obj →ₗ[A] (S3.P b0).obj := S3.ι_T.comp eT.toLinearMap
  have hi2_inj : fInj i2 := S3.hι_T_inj.comp eT.injective
  have hi2_range : range i2 = ker (S3.pS b0) := by
    rw [← S3.hι_T_range]; ext z; constructor
    · rintro ⟨s, rfl⟩; exact ⟨eT s, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨eT.symm t, by change S3.ι_T (eT (eT.symm t)) = S3.ι_T t; rw [eT.apply_symm_apply]⟩
  let q2 : (S3.P b0).obj →ₗ[A] (S1.S b0).obj := S3.pS b0
  have hq1_i1 : ∀ s, q1 (i1 s) = 0 := fun s => by
    have hm : i1 s ∈ ker q1 := by rw [hq1_ker]; exact ⟨s, rfl⟩
    exact hm
  have hq2_i2 : ∀ s, q2 (i2 s) = 0 := fun s => by
    have hm : i2 s ∈ ker q2 := by rw [← hi2_range]; exact ⟨s, rfl⟩
    exact hm
  let dMap : (S1.S r).obj →ₗ[A] (D.M r r' (le_of_lt hrr')).obj × (S3.P b0).obj := i1.prod (-i2)
  let Dsub : Submodule A ((D.M r r' (le_of_lt hrr')).obj × (S3.P b0).obj) := range dMap
  have _iFinW : MFin A (((D.M r r' (le_of_lt hrr')).obj × (S3.P b0).obj) ⧸ Dsub) :=
    of_surjective Dsub.mkQ (mkQ_surjective Dsub)
  let W : FG0 A :=
    fgOf A (((D.M r r' (le_of_lt hrr')).obj × (S3.P b0).obj) ⧸ Dsub)
  let j1 : (D.M r r' (le_of_lt hrr')).obj →ₗ[A] W.obj :=
    Dsub.mkQ.comp (LinearMap.inl A _ _)
  let j2 : (S3.P b0).obj →ₗ[A] W.obj :=
    Dsub.mkQ.comp (LinearMap.inr A _ _)
  have hj1_inj : fInj j1 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    have hmem : (x, (0 : (S3.P b0).obj)) ∈ Dsub := (mk_eq_zero Dsub).mp hx
    rcases hmem with ⟨s, hs⟩
    have hs1 : i1 s = x := congrArg Prod.fst hs
    have hs2 : -i2 s = 0 := congrArg Prod.snd hs
    have hs0 : s = 0 := hi2_inj ((neg_eq_zero.mp hs2).trans (map_zero i2).symm)
    have hx0 : x = 0 := by rw [← hs1, hs0, map_zero]
    exact (mem_bot _).mpr hx0
  have hj2_inj : fInj j2 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy
    have hmem : ((0 : (D.M r r' (le_of_lt hrr')).obj), y) ∈ Dsub :=
      (mk_eq_zero Dsub).mp hy
    rcases hmem with ⟨s, hs⟩
    have hs1 : i1 s = 0 := congrArg Prod.fst hs
    have hs2 : -i2 s = y := congrArg Prod.snd hs
    have hs0 : s = 0 := hi1_inj (hs1.trans (map_zero i1).symm)
    have hy0 : y = 0 := by rw [← hs2, hs0, map_zero, neg_zero]
    exact (mem_bot _).mpr hy0
  let ιW : (S1.S r).obj →ₗ[A] W.obj := j1.comp i1
  have hιW_inj : fInj ιW := hj1_inj.comp hi1_inj
  have hιW_eq2 : ∀ s, ιW s = j2 (i2 s) := fun s => by
    change Qmk (i1 s, 0) = Qmk (0, i2 s)
    rw [Submodule.Quotient.eq]
    refine ⟨s, Prod.ext ?_ ?_⟩
    · change i1 s = i1 s - 0; rw [sub_zero]
    · change -i2 s = 0 - i2 s; rw [zero_sub]
  let pW : W.obj →ₗ[A] (S1.S r').obj × (S1.S b0).obj :=
    liftQ Dsub (q1.prodMap q2) (by
      rintro _ ⟨s, rfl⟩
      apply Prod.ext
      · exact hq1_i1 s
      · change q2 (-i2 s) = 0; rw [map_neg, hq2_i2 s, neg_zero])
  have hpW_surj : Surjective pW := fun ⟨s1, s2⟩ => by
    obtain ⟨x, rfl⟩ := hq1_surj s1
    obtain ⟨y, rfl⟩ := S3.hpS_surj b0 s2
    exact ⟨Dsub.mkQ (x, y), rfl⟩
  have hexW : range ιW = ker pW := by
    ext q
    obtain ⟨⟨x, y⟩, rfl⟩ := mkQ_surjective Dsub q
    constructor
    · rintro ⟨s, hs⟩
      rw [← hs]
      apply Prod.ext
      · exact hq1_i1 s
      · change q2 0 = 0; exact map_zero q2
    · intro hker
      have hx : x ∈ range i1 := by rw [← hq1_ker]; exact congrArg Prod.fst hker
      have hy : y ∈ range i2 := by rw [hi2_range]; exact congrArg Prod.snd hker
      rcases hx with ⟨s, rfl⟩
      rcases hy with ⟨t, rfl⟩
      refine ⟨s + t, ?_⟩
      change Qmk (i1 (s + t), 0) = Qmk (i1 s, i2 t)
      rw [Submodule.Quotient.eq]
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change i1 t = i1 (s + t) - i1 s; rw [map_add]; abel
      · change -i2 t = 0 - i2 t; rw [zero_sub]
  have hWnd : ¬ IsIndecomp A W.obj := fun hWi =>
    two_max_of_surj_prod_simple (S1.hS_simple r') (S1.hS_simple b0) pW hpW_surj
      (S1.hIndecomp_local W hWi)
  have hhom_M_Sr : ∀ f : (D.M r r' (le_of_lt hrr')).obj →ₗ[A] (S1.S r).obj, f = 0 := by
    intro f
    let fCat : D.M r r' (le_of_lt hrr') ⟶ S1.S r := ofHom f
    have hst : (Qmk fCat :
        (⟨D.M r r' (le_of_lt hrr')⟩ : SM K A) ⟶ ⟨D.M r r le_rfl⟩) = 0 :=
      D.hM_hom_zero (fun h => not_le_of_gt hrr' h.2.2) (Qmk fCat)
    rw [mk_eq_zero, mem_projSubmodule_iff_local] at hst
    have h0 := no_proj_factor_to_simple (K := K) (A := A) (D.hM_ind r r' (le_of_lt hrr'))
      (D.hM_nproj r r' (le_of_lt hrr')) (S1.hS_simple r) hst
    exact congrArg (fun φ : D.M r r' (le_of_lt hrr') ⟶ S1.S r => φ.hom.hom) h0
  have hno_Sb0 : ∀ (σ : (S1.S b0).obj →ₗ[A] W.obj) (π0 : W.obj →ₗ[A] (S1.S b0).obj),
      π0.comp σ = LinearMap.id → False := by
    intro σ π0 hsec
    have hfst0 : (fst A _ _).comp (pW.comp σ) = 0 :=
      simple_hom_zero_of_not_equiv (S1.hS_simple b0) (S1.hS_simple r') hSb0_ne_Sr' _
    have hσ_in_j2 : ∀ z, σ z ∈ range j2 := fun z => by
      obtain ⟨⟨x, y⟩, hxy⟩ := mkQ_surjective Dsub (σ z)
      have hqx : q1 x = 0 := by
        have := lmCF hfst0 z
        change (pW (σ z)).1 = 0 at this
        rw [← hxy] at this; exact this
      have hx : x ∈ range i1 := hq1_ker ▸ hqx
      rcases hx with ⟨t, rfl⟩
      refine ⟨y + i2 t, ?_⟩
      rw [← hxy]; change Qmk (0, y + i2 t) = Qmk (i1 t, y)
      rw [Submodule.Quotient.eq]
      refine ⟨-t, Prod.ext ?_ ?_⟩
      · change i1 (-t) = 0 - i1 t; rw [map_neg, zero_sub]
      · change -i2 (-t) = (y + i2 t) - y; rw [map_neg, neg_neg]; abel
    have hsnd_ne : (snd A _ _).comp (pW.comp σ) ≠ 0 := by
      intro h0
      have hpσ0 : pW.comp σ = 0 := lmExt fun z =>
        Prod.ext (lmCF hfst0 z) (lmCF h0 z)
      have hσ_le : range σ ≤ range ιW := by
        rw [hexW]; rintro _ ⟨z, rfl⟩; exact lmCF hpσ0 z
      by_cases hrb0 : r = b0
      · subst hrb0
        have hπj1 : π0.comp j1 = 0 := hhom_M_Sr _
        rcases (nontrivial_iff.mp (D.hM_ind b0 b0 le_rfl).1) with ⟨v1, v2, hv⟩
        have hv0 : ∀ v : (S1.S b0).obj, v = 0 := fun v => by
          rcases hσ_le ⟨v, rfl⟩ with ⟨s, hs⟩
          have h : π0 (σ v) = v := lmCF hsec v
          rw [← h, ← hs]
          exact lmCF hπj1 (i1 s)
        exact hv ((hv0 v1).trans (hv0 v2).symm)
      · have hne : ¬ Nonempty ((S1.S b0).obj ≃ₗ[A] (S1.S r).obj) := fun h =>
          hrb0 (D.hM_uniq h).1.symm
        let g : (S1.S b0).obj →ₗ[A] (S1.S r).obj :=
          (ofInjective ιW hιW_inj).symm.toLinearMap.comp
            (σ.codRestrict (range ιW) (fun z => hσ_le ⟨z, rfl⟩))
        have hg0 : g = 0 := simple_hom_zero_of_not_equiv (S1.hS_simple b0) (S1.hS_simple r) hne g
        rcases (nontrivial_iff.mp (D.hM_ind b0 b0 le_rfl).1) with ⟨v1, v2, hv⟩
        have hσ0 : ∀ z, σ z = 0 := fun z => by
          have hgz : g z = 0 := lmCF hg0 z
          have h1 := congrArg ιW hgz
          have h2 : ιW (g z) = σ z :=
            congrArg Subtype.val ((ofInjective ιW hιW_inj).apply_symm_apply
              ⟨σ z, hσ_le ⟨z, rfl⟩⟩)
          rw [h2, map_zero] at h1; exact h1
        have hv1 : v1 = 0 := by
          have h : π0 (σ v1) = v1 := lmCF hsec v1
          rw [← h, hσ0, map_zero]
        have hv2 : v2 = 0 := by
          have h : π0 (σ v2) = v2 := lmCF hsec v2
          rw [← h, hσ0, map_zero]
        exact hv (hv1.trans hv2.symm)
    let u : (S1.S b0).obj ≃ₗ[A] (S1.S b0).obj :=
      ofBijective ((snd A _ _).comp (pW.comp σ))
        (simple_hom_bijective_of_ne_zero (S1.hS_simple b0) (S1.hS_simple b0) _ hsnd_ne)
    let s2 : (S1.S b0).obj →ₗ[A] (S3.P b0).obj :=
      ((ofInjective j2 hj2_inj).symm.toLinearMap.comp
        (σ.codRestrict (range j2) hσ_in_j2)).comp u.symm.toLinearMap
    have hq2s2 : q2.comp s2 = LinearMap.id := by
      apply lmExt; intro z
      have hj2s : j2 (s2 z) = σ (u.symm z) :=
        congrArg Subtype.val ((ofInjective j2 hj2_inj).apply_symm_apply
          ⟨σ (u.symm z), hσ_in_j2 (u.symm z)⟩)
      have h1 : (pW (j2 (s2 z))).2 = (pW (σ (u.symm z))).2 := congrArg (fun w => (pW w).2) hj2s
      change q2 (s2 z) = u (u.symm z) at h1
      rw [u.apply_symm_apply] at h1
      exact h1
    have hker2_ne : ker q2 ≠ ⊥ := by
      intro hbot
      rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule S3.hT_simple)) with ⟨t1, t2, ht⟩
      have hm1 : S3.ι_T t1 ∈ ker q2 := by rw [← S3.hι_T_range]; exact ⟨t1, rfl⟩
      have hm2 : S3.ι_T t2 ∈ ker q2 := by rw [← S3.hι_T_range]; exact ⟨t2, rfl⟩
      rw [hbot] at hm1 hm2
      exact ht (S3.hι_T_inj (((mem_bot _).mp hm1).trans ((mem_bot _).mp hm2).symm))
    exact not_split_of_indecomp_ker_ne_bot (S3.hPi b0) (D.hM_ind b0 b0 le_rfl).1
      q2 hker2_ne s2 hq2s2
  rcases decomposable_ext_by_two_simples (S1.hS_simple r) (S1.hS_simple r') (S1.hS_simple b0)
      ιW pW hιW_inj hexW hWnd with ⟨σ, πr, hsec⟩ | ⟨σ, πr', hsec⟩ | ⟨σ, π0, hsec⟩
  ·
    by_cases hrb0 : r = b0
    · subst hrb0; exact hno_Sb0 σ πr hsec
    · have hf1 : πr.comp j1 = 0 := hhom_M_Sr _
      have hne : ¬ Nonempty (((S3.P b0).obj ⧸ ker (S3.pS b0)) ≃ₗ[A] (S1.S r).obj) := by
        rintro ⟨e⟩
        exact hrb0 (D.hM_uniq
          ⟨((S3.pS b0).quotKerEquivOfSurjective (S3.hpS_surj b0)).symm.trans e⟩).1.symm
      have hf2 : πr.comp j2 = 0 :=
        hom_proj_simple_eq_zero (K := K) (A := A) (S3.hPp b0) (S3.hPi b0)
          (ker (S3.pS b0)) (S3.hradP_coat b0) (S1.hS_simple r) hne _
      have hπ0 : πr = 0 := by
        apply linearMap_qext; apply lmExt; rintro ⟨x, y⟩
        have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero _).symm (zero_add _).symm
        have hx0 : πr (Dsub.mkQ (x, 0)) = 0 := lmCF hf1 x
        have hy0 : πr (Dsub.mkQ (0, y)) = 0 := lmCF hf2 y
        change πr (Dsub.mkQ (x, y)) = 0
        rw [hxy, map_add, map_add, hx0, hy0, add_zero]
      rcases (nontrivial_iff.mp (D.hM_ind r r le_rfl).1) with ⟨v1, v2, hv⟩
      have hv1 : v1 = 0 := by
        have h : πr (σ v1) = v1 := lmCF hsec v1
        rw [← h, hπ0]; rfl
      have hv2 : v2 = 0 := by
        have h : πr (σ v2) = v2 := lmCF hsec v2
        rw [← h, hπ0]; rfl
      exact hv (hv1.trans hv2.symm)
  ·
    have hsnd0 : (snd A _ _).comp (pW.comp σ) = 0 :=
      simple_hom_zero_of_not_equiv (S1.hS_simple r') (S1.hS_simple b0) hSr'_ne_Sb0 _
    have hσ_in_j1 : ∀ z, σ z ∈ range j1 := fun z => by
      obtain ⟨⟨x, y⟩, hxy⟩ := mkQ_surjective Dsub (σ z)
      have hqy : q2 y = 0 := by
        have := lmCF hsnd0 z
        change (pW (σ z)).2 = 0 at this
        rw [← hxy] at this; exact this
      have hy : y ∈ range i2 := hi2_range ▸ hqy
      rcases hy with ⟨t, rfl⟩
      refine ⟨x + i1 t, ?_⟩
      rw [← hxy]; change Qmk (x + i1 t, 0) = Qmk (x, i2 t)
      rw [Submodule.Quotient.eq]
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change i1 t = (x + i1 t) - x; abel
      · change -i2 t = 0 - i2 t; rw [zero_sub]
    have hfst_ne : (fst A _ _).comp (pW.comp σ) ≠ 0 := by
      intro h0
      have hpσ0 : pW.comp σ = 0 := lmExt fun z =>
        Prod.ext (lmCF h0 z) (lmCF hsnd0 z)
      have hσ_le : range σ ≤ range ιW := by
        rw [hexW]; rintro _ ⟨z, rfl⟩; exact lmCF hpσ0 z
      let g : (S1.S r').obj →ₗ[A] (S1.S r).obj :=
        (ofInjective ιW hιW_inj).symm.toLinearMap.comp
          (σ.codRestrict (range ιW) (fun z => hσ_le ⟨z, rfl⟩))
      have hg0 : g = 0 :=
        simple_hom_zero_of_not_equiv (S1.hS_simple r') (S1.hS_simple r) hSr'_ne_Sr g
      rcases (nontrivial_iff.mp (D.hM_ind r' r' le_rfl).1) with ⟨v1, v2, hv⟩
      have hσ0 : ∀ z, σ z = 0 := fun z => by
        have hgz : g z = 0 := lmCF hg0 z
        have h1 := congrArg ιW hgz
        have h2 : ιW (g z) = σ z :=
          congrArg Subtype.val ((ofInjective ιW hιW_inj).apply_symm_apply
            ⟨σ z, hσ_le ⟨z, rfl⟩⟩)
        rw [h2, map_zero] at h1; exact h1
      have hv1 : v1 = 0 := by
        have h : πr' (σ v1) = v1 := lmCF hsec v1
        rw [← h, hσ0, map_zero]
      have hv2 : v2 = 0 := by
        have h : πr' (σ v2) = v2 := lmCF hsec v2
        rw [← h, hσ0, map_zero]
      exact hv (hv1.trans hv2.symm)
    let u : (S1.S r').obj ≃ₗ[A] (S1.S r').obj :=
      ofBijective ((fst A _ _).comp (pW.comp σ))
        (simple_hom_bijective_of_ne_zero (S1.hS_simple r') (S1.hS_simple r') _ hfst_ne)
    let s1 : (S1.S r').obj →ₗ[A] (D.M r r' (le_of_lt hrr')).obj :=
      ((ofInjective j1 hj1_inj).symm.toLinearMap.comp
        (σ.codRestrict (range j1) hσ_in_j1)).comp u.symm.toLinearMap
    have hq1s1 : q1.comp s1 = LinearMap.id := by
      apply lmExt; intro z
      have hj1s : j1 (s1 z) = σ (u.symm z) :=
        congrArg Subtype.val ((ofInjective j1 hj1_inj).apply_symm_apply
          ⟨σ (u.symm z), hσ_in_j1 (u.symm z)⟩)
      have h1 : (pW (j1 (s1 z))).1 = (pW (σ (u.symm z))).1 := congrArg (fun w => (pW w).1) hj1s
      change q1 (s1 z) = u (u.symm z) at h1
      rw [u.apply_symm_apply] at h1
      exact h1
    have hker1_ne : ker q1 ≠ ⊥ := by
      intro hbot
      rcases (nontrivial_iff.mp (D.hM_ind r r le_rfl).1) with ⟨v1, v2, hv⟩
      have hm1 : i1 v1 ∈ ker q1 := by rw [hq1_ker]; exact ⟨v1, rfl⟩
      have hm2 : i1 v2 ∈ ker q1 := by rw [hq1_ker]; exact ⟨v2, rfl⟩
      rw [hbot] at hm1 hm2
      exact hv (hi1_inj (((mem_bot _).mp hm1).trans ((mem_bot _).mp hm2).symm))
    exact not_split_of_indecomp_ker_ne_bot (D.hM_ind r r' (le_of_lt hrr'))
      (D.hM_ind r' r' le_rfl).1 q1 hker1_ne s1 hq1s1
  ·
    exact hno_Sb0 σ π0 hsec
lemma case1_kDimEnd_T_eq_one {A : Type} [Ring A] [Algebra K A] [MFin K A]
    {m : ℕ} (hm : 0 < m)
    (D : StableIntervalData K A m) (S1 : Step1Data K A m D)
    (S2 : Step2Data K A m D S1) (S3 : Step3Data K A m hm D S1 S2)
    (hTp : MProj A S3.T.obj) :
    kDimHom K A S3.T.obj S3.T.obj = 1 := by
  let b0 : Fin m := ⟨0, hm⟩
  apply kDimHom_eq_one_of_scalar_end (K := K) (A := A) (nontrivial_of_isSimpleModule S3.hT_simple)
  intro f
  by_cases hf : f = 0
  · exact ⟨0, fun x => by rw [hf, map_zero, zero_smul]; rfl⟩
  · have hf_bij : Bijective f :=
      simple_hom_bijective_of_ne_zero S3.hT_simple S3.hT_simple f hf
    let ef : S3.T.obj ≃ₗ[A] S3.T.obj := ofBijective f hf_bij
    let uMap : S3.T.obj →ₗ[A] (S3.P b0).obj × (S3.P b0).obj :=
      S3.ι_T.prod (-(S3.ι_T.comp f))
    let U : Submodule A ((S3.P b0).obj × (S3.P b0).obj) := range uMap
    have _iFinW : MFin A (((S3.P b0).obj × (S3.P b0).obj) ⧸ U) :=
      of_surjective U.mkQ (mkQ_surjective U)
    let W : FG0 A := fgOf A (((S3.P b0).obj × (S3.P b0).obj) ⧸ U)
    have hιT_ker : ∀ t : S3.T.obj, S3.pS b0 (S3.ι_T t) = 0 := fun t => by
      have hm : S3.ι_T t ∈ ker (S3.pS b0) := by
        rw [← S3.hι_T_range]; exact ⟨t, rfl⟩
      exact hm
    let pW : W.obj →ₗ[A] (S1.S b0).obj × (S1.S b0).obj :=
      liftQ U ((S3.pS b0).prodMap (S3.pS b0)) (by
        rintro _ ⟨t, rfl⟩
        apply Prod.ext
        · exact hιT_ker t
        · change S3.pS b0 (-S3.ι_T (f t)) = 0
          rw [map_neg, hιT_ker (f t), neg_zero])
    have hpW_surj : Surjective pW := fun ⟨s1, s2⟩ => by
      obtain ⟨x1, rfl⟩ := S3.hpS_surj b0 s1
      obtain ⟨x2, rfl⟩ := S3.hpS_surj b0 s2
      exact ⟨U.mkQ (x1, x2), rfl⟩
    let ιW : S3.T.obj →ₗ[A] W.obj := U.mkQ.comp ((LinearMap.inl A _ _).comp S3.ι_T)
    have hιW_inj : fInj ιW := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro t ht
      have hmem : (S3.ι_T t, (0 : (S3.P b0).obj)) ∈ U := (mk_eq_zero U).mp ht
      rcases hmem with ⟨s, hs⟩
      have h2 : -S3.ι_T (f s) = 0 := congrArg Prod.snd hs
      have hfs0 : f s = 0 := S3.hι_T_inj ((neg_eq_zero.mp h2).trans (map_zero S3.ι_T).symm)
      have hs0 : s = 0 := hf_bij.1 (hfs0.trans (map_zero f).symm)
      have h1 : S3.ι_T s = S3.ι_T t := congrArg Prod.fst hs
      rw [hs0, map_zero] at h1
      exact (mem_bot _).mpr (S3.hι_T_inj (h1.symm.trans (map_zero S3.ι_T).symm))
    have hexW : range ιW = ker pW := by
      ext q
      obtain ⟨⟨x, y⟩, rfl⟩ := mkQ_surjective U q
      constructor
      · rintro ⟨t, ht⟩
        rw [← ht]
        apply Prod.ext
        · exact hιT_ker t
        · change S3.pS b0 0 = 0; exact map_zero _
      · intro hker
        have hx : x ∈ range S3.ι_T := by rw [S3.hι_T_range]; exact congrArg Prod.fst hker
        have hy : y ∈ range S3.ι_T := by rw [S3.hι_T_range]; exact congrArg Prod.snd hker
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, rfl⟩
        let s := ef.symm b
        refine ⟨a + s, ?_⟩
        change Qmk (S3.ι_T (a + s), 0) = Qmk (S3.ι_T a, S3.ι_T b)
        rw [Submodule.Quotient.eq]
        refine ⟨s, Prod.ext ?_ ?_⟩
        · change S3.ι_T s = S3.ι_T (a + s) - S3.ι_T a; rw [map_add]; abel
        · change -S3.ι_T (f s) = 0 - S3.ι_T b
          have hfs : f s = b := ef.apply_symm_apply b
          rw [hfs, zero_sub]
    have hWnd : ¬ IsIndecomp A W.obj := fun hWi =>
      two_max_of_surj_prod_simple (S1.hS_simple b0) (S1.hS_simple b0) pW hpW_surj
        (S1.hIndecomp_local W hWi)
    have hS0_ne_T : ¬ Nonempty ((S1.S b0).obj ≃ₗ[A] S3.T.obj) := fun ⟨e⟩ =>
      D.hM_nproj b0 b0 le_rfl (Module.Projective.of_equiv e.symm)
    have hP0_top_ne_T : ¬ Nonempty (((S3.P b0).obj ⧸ ker (S3.pS b0)) ≃ₗ[A] S3.T.obj) :=
      fun ⟨e⟩ => hS0_ne_T ⟨((S3.pS b0).quotKerEquivOfSurjective (S3.hpS_surj b0)).symm.trans e⟩
    have hhom_P0_T : ∀ g : (S3.P b0).obj →ₗ[A] S3.T.obj, g = 0 :=
      hom_proj_simple_eq_zero (K := K) (A := A) (S3.hPp b0) (S3.hPi b0)
        (ker (S3.pS b0)) (S3.hradP_coat b0) S3.hT_simple hP0_top_ne_T
    rcases decomposable_ext_by_two_simples S3.hT_simple (S1.hS_simple b0) (S1.hS_simple b0)
        ιW pW hιW_inj hexW hWnd with ⟨σ, πT, hsec⟩ | ⟨σ, π0, hsec⟩ | ⟨σ, π0, hsec⟩
    · exfalso
      have h1 : (πT.comp U.mkQ).comp (LinearMap.inl A _ _) = 0 := hhom_P0_T _
      have h2 : (πT.comp U.mkQ).comp (LinearMap.inr A _ _) = 0 := hhom_P0_T _
      have hπ0 : πT = 0 := by
        apply linearMap_qext; apply lmExt; rintro ⟨x, y⟩
        have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero _).symm (zero_add _).symm
        have hx0 : πT (U.mkQ (x, 0)) = 0 := lmCF h1 x
        have hy0 : πT (U.mkQ (0, y)) = 0 := lmCF h2 y
        change πT (U.mkQ (x, y)) = 0
        rw [hxy, map_add, map_add, hx0, hy0, add_zero]
      rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule S3.hT_simple)) with ⟨t1, t2, ht⟩
      have ht1 : t1 = 0 := by
        have h : πT (σ t1) = t1 := lmCF hsec t1
        rw [← h, hπ0]; rfl
      have ht2 : t2 = 0 := by
        have h : πT (σ t2) = t2 := lmCF hsec t2
        rw [← h, hπ0]; rfl
      exact ht (ht1.trans ht2.symm)
    all_goals
      have hpσ_ne : pW.comp σ ≠ 0 := by
        intro h0
        have hσ_le : range σ ≤ range ιW := by
          rw [hexW]; rintro _ ⟨z, rfl⟩; exact lmCF h0 z
        let g : (S1.S b0).obj →ₗ[A] S3.T.obj :=
          (ofInjective ιW hιW_inj).symm.toLinearMap.comp
            (σ.codRestrict (range ιW) (fun z => hσ_le ⟨z, rfl⟩))
        have hg0 : g = 0 := simple_hom_zero_of_not_equiv (S1.hS_simple b0) S3.hT_simple hS0_ne_T g
        rcases (nontrivial_iff.mp (D.hM_ind b0 b0 le_rfl).1) with ⟨v1, v2, hv⟩
        have hσ0 : ∀ z, σ z = 0 := fun z => by
          have hgz : g z = 0 := lmCF hg0 z
          have h1 := congrArg ιW hgz
          have h2 : ιW (g z) = σ z :=
            congrArg Subtype.val ((ofInjective ιW hιW_inj).apply_symm_apply
              ⟨σ z, hσ_le ⟨z, rfl⟩⟩)
          rw [h2, map_zero] at h1; exact h1
        have hv1 : v1 = 0 := by
          have h : π0 (σ v1) = v1 := lmCF hsec v1
          rw [← h, hσ0, map_zero]
        have hv2 : v2 = 0 := by
          have h : π0 (σ v2) = v2 := lmCF hsec v2
          rw [← h, hσ0, map_zero]
        exact hv (hv1.trans hv2.symm)
      obtain ⟨c1, hc1⟩ := S1.hS_end b0 ((fst A _ _).comp (pW.comp σ))
      obtain ⟨c2, hc2⟩ := S1.hS_end b0 ((snd A _ _).comp (pW.comp σ))
      have hc12 : c1 ≠ 0 ∨ c2 ≠ 0 := by
        by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
        apply hpσ_ne; apply lmExt; intro z
        apply Prod.ext
        · change ((fst A _ _).comp (pW.comp σ)) z = 0
          rw [hc1 z, hboth.1, map_zero, zero_smul]
        · change ((snd A _ _).comp (pW.comp σ)) z = 0
          rw [hc2 z, hboth.2, map_zero, zero_smul]
      have _iP0 : MProj A (S3.P b0).obj := S3.hPp b0
      obtain ⟨h, hh⟩ := projective_lifting_property U.mkQ (σ.comp (S3.pS b0))
        (mkQ_surjective U)
      let h1 : (S3.P b0).obj →ₗ[A] (S3.P b0).obj := (fst A _ _).comp h
      let h2 : (S3.P b0).obj →ₗ[A] (S3.P b0).obj := (snd A _ _).comp h
      have hh1_eq : ∀ x : (S3.P b0).obj, h1 x = algebraMap K A c1 • x := by
        let d1 : (S3.P b0).obj →ₗ[A] (S3.P b0).obj :=
          { toFun := fun x => h1 x - algebraMap K A c1 • x
            map_add' := fun x y => by rw [map_add, smul_add]; abel
            map_smul' := fun a x => by
              simp only [RingHom.id_apply, map_smul, smul_sub, ← mul_smul, Algebra.commutes] }
        have hd1_mem : ∀ x, d1 x ∈ range S3.ι_T := fun x => by
          rw [S3.hι_T_range]; change S3.pS b0 (h1 x - algebraMap K A c1 • x) = 0
          rw [map_sub, map_smul]
          have hpx : pW (U.mkQ (h x)) = pW (σ (S3.pS b0 x)) := congrArg pW (lmCF hh x)
          have hfst : S3.pS b0 (h1 x) = (pW (σ (S3.pS b0 x))).1 := congrArg Prod.fst hpx
          have h1x : (pW (σ (S3.pS b0 x))).1 = algebraMap K A c1 • S3.pS b0 x := hc1 (S3.pS b0 x)
          rw [hfst, h1x, sub_self]
        let g1 : (S3.P b0).obj →ₗ[A] S3.T.obj :=
          (ofInjective S3.ι_T S3.hι_T_inj).symm.toLinearMap.comp
            (d1.codRestrict (range S3.ι_T) hd1_mem)
        have hg10 : g1 = 0 := hhom_P0_T g1
        intro x
        have hgx := congrArg S3.ι_T (lmCF hg10 x)
        have h2 : S3.ι_T (g1 x) = d1 x :=
          congrArg Subtype.val ((ofInjective S3.ι_T S3.hι_T_inj).apply_symm_apply
            ⟨d1 x, hd1_mem x⟩)
        simp only [lmZ, map_zero] at hgx
        rw [h2] at hgx
        exact sub_eq_zero.mp hgx
      have hh2_eq : ∀ x : (S3.P b0).obj, h2 x = algebraMap K A c2 • x := by
        let d2 : (S3.P b0).obj →ₗ[A] (S3.P b0).obj :=
          { toFun := fun x => h2 x - algebraMap K A c2 • x
            map_add' := fun x y => by rw [map_add, smul_add]; abel
            map_smul' := fun a x => by
              simp only [RingHom.id_apply, map_smul, smul_sub, ← mul_smul, Algebra.commutes] }
        have hd2_mem : ∀ x, d2 x ∈ range S3.ι_T := fun x => by
          rw [S3.hι_T_range]; change S3.pS b0 (h2 x - algebraMap K A c2 • x) = 0
          rw [map_sub, map_smul]
          have hpx : pW (U.mkQ (h x)) = pW (σ (S3.pS b0 x)) := congrArg pW (lmCF hh x)
          have hsnd : S3.pS b0 (h2 x) = (pW (σ (S3.pS b0 x))).2 := congrArg Prod.snd hpx
          have h2x : (pW (σ (S3.pS b0 x))).2 = algebraMap K A c2 • S3.pS b0 x := hc2 (S3.pS b0 x)
          rw [hsnd, h2x, sub_self]
        let g2 : (S3.P b0).obj →ₗ[A] S3.T.obj :=
          (ofInjective S3.ι_T S3.hι_T_inj).symm.toLinearMap.comp
            (d2.codRestrict (range S3.ι_T) hd2_mem)
        have hg20 : g2 = 0 := hhom_P0_T g2
        intro x
        have hgx := congrArg S3.ι_T (lmCF hg20 x)
        have h2' : S3.ι_T (g2 x) = d2 x :=
          congrArg Subtype.val ((ofInjective S3.ι_T S3.hι_T_inj).apply_symm_apply
            ⟨d2 x, hd2_mem x⟩)
        simp only [lmZ, map_zero] at hgx
        rw [h2'] at hgx
        exact sub_eq_zero.mp hgx
      have hrel : ∀ t : S3.T.obj, algebraMap K A c1 • f t = -(algebraMap K A c2 • t) := by
        intro t
        have hU0 : U.mkQ (h (S3.ι_T t)) = 0 := by
          have h1 : U.mkQ (h (S3.ι_T t)) = σ (S3.pS b0 (S3.ι_T t)) :=
            lmCF hh (S3.ι_T t)
          rw [h1, hιT_ker t, map_zero]
        have hmem : h (S3.ι_T t) ∈ U := (mk_eq_zero U).mp hU0
        have heq : h (S3.ι_T t) = (algebraMap K A c1 • S3.ι_T t, algebraMap K A c2 • S3.ι_T t) :=
          Prod.ext (hh1_eq _) (hh2_eq _)
        rw [heq] at hmem
        rcases hmem with ⟨s, hs⟩
        have hs1 : s = algebraMap K A c1 • t :=
          S3.hι_T_inj ((congrArg Prod.fst hs).trans (map_smul _ _ _).symm)
        have hs2 : -(f s) = algebraMap K A c2 • t := by
          apply S3.hι_T_inj
          rw [map_neg, map_smul]; exact congrArg Prod.snd hs
        rw [hs1, map_smul] at hs2
        exact neg_eq_iff_eq_neg.mp hs2
      have hc1_ne : c1 ≠ 0 := by
        intro hc10
        have hc20 : c2 = 0 := by
          rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule S3.hT_simple)) with ⟨t1, t2, ht⟩
          let t0 := t1 - t2
          have ht0 : t0 ≠ 0 := sub_ne_zero.mpr ht
          have h0 := hrel t0
          rw [hc10, map_zero, zero_smul] at h0
          have h2 : algebraMap K A c2 • t0 = 0 := neg_eq_zero.mp h0.symm
          by_contra hc2
          have := congrArg (fun v : S3.T.obj => algebraMap K A c2⁻¹ • v) h2
          simp only [smul_zero, ← mul_smul, ← map_mul,
            inv_mul_cancel₀ hc2, map_one, one_smul] at this
          exact ht0 this
        exact hc12.elim (fun h => h hc10) (fun h => h hc20)
      refine ⟨-(c1⁻¹ * c2), fun t => ?_⟩
      have := congrArg (fun v : S3.T.obj => algebraMap K A c1⁻¹ • v) (hrel t)
      rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hc1_ne, map_one, one_smul, smul_neg, ← mul_smul,
        ← map_mul] at this
      rw [map_neg, neg_smul]
      exact this
lemma case1_morita_upperTriangular {A : Type} [Ring A] [Algebra K A] [MFin K A]
    (hconn : IsConnected A) (n : ℕ) (hn : 2 ≤ n)
    (D : StableIntervalData K A (n - 1)) (S1 : Step1Data K A (n - 1) D)
    (S2 : Step2Data K A (n - 1) D S1) (S3 : Step3Data K A (n - 1) (by omega) D S1 S2)
    (hTp : MProj A S3.T.obj) :
    IsMoritaEquiv K A (UT K n) := by
  let m := n - 1
  have hm : 0 < m := by omega
  let b0 : Fin m := ⟨0, hm⟩
  have hT_kDim : kDimHom K A S3.T.obj S3.T.obj = 1 :=
    case1_kDimEnd_T_eq_one (K := K) hm D S1 S2 S3 hTp
  have hT_ne_S : ∀ r : Fin m, ¬ Nonempty (S3.T.obj ≃ₗ[A] (S1.S r).obj) := fun r ⟨e⟩ =>
    D.hM_nproj r r le_rfl (Module.Projective.of_equiv e)
  have hS_ne_T : ∀ r : Fin m, ¬ Nonempty ((S1.S r).obj ≃ₗ[A] S3.T.obj) := fun r ⟨e⟩ =>
    hT_ne_S r ⟨e.symm⟩
  let Q : Fin n → FG0 A
    | ⟨0, _⟩ => S3.T
    | ⟨k + 1, hk⟩ => S3.P ⟨k, by omega⟩
  have hQ_proj : ∀ i : Fin n, MProj A (Q i).obj ∧ IsIndecomp A (Q i).obj
    | ⟨0, _⟩ => ⟨hTp, simple_isIndecomp S3.hT_simple⟩
    | ⟨k + 1, hk⟩ => ⟨S3.hPp ⟨k, by omega⟩, S3.hPi ⟨k, by omega⟩⟩
  have hQ_factors : ∀ j : Fin n,
      (j.val = 0 → HasUniserialFactors A (Q j).obj [S3.T]) ∧
      (∀ hj : j.val ≠ 0, HasUniserialFactors A (Q j).obj
        (S3.T :: intervalList S1.S 0 j.val (by omega)))
    | ⟨0, _⟩ => ⟨fun _ => HasUniserialFactors.of_simple S3.hT_simple, fun h => (h rfl).elim⟩
    | ⟨k + 1, hk⟩ =>
      ⟨fun h => by change k + 1 = 0 at h; omega, fun _ => S3.hP_uniserial ⟨k, by omega⟩⟩
  have hT_rad : IsCoatom (⊥ : Submodule A S3.T.obj) := by
    have _iSimpleT : ISim A S3.T.obj := S3.hT_simple
    refine ⟨bot_ne_top, fun U hU =>
      (IsSimpleOrder.eq_bot_or_eq_top (a := U)).resolve_left (ne_of_gt hU)⟩
  have hQ_hom_T : ∀ i : Fin n, kDimHom K A (Q i).obj S3.T.obj = if i.val = 0 then 1 else 0
    | ⟨0, _⟩ => by rw [if_pos rfl]; exact hT_kDim
    | ⟨k + 1, hk⟩ => by
        rw [if_neg (by change ¬(k + 1 = 0); omega)]
        let a : Fin m := ⟨k, by omega⟩
        exact kDimHom_proj_simple_zero (K := K) (A := A) (S3.hPp a) (S3.hPi a)
          (ker (S3.pS a)) (S3.hradP_coat a) S3.hT_simple (fun ⟨e⟩ =>
            hS_ne_T a ⟨((S3.pS a).quotKerEquivOfSurjective (S3.hpS_surj a)).symm.trans e⟩)
  have hQ_hom_S : ∀ (i : Fin n) (r : Fin m),
      kDimHom K A (Q i).obj (S1.S r).obj = if i.val = r.val + 1 then 1 else 0
    | ⟨0, _⟩, r => by
        rw [if_neg (by change ¬(0 = r.val + 1); omega)]
        exact kDimHom_proj_simple_zero (K := K) (A := A) hTp (simple_isIndecomp S3.hT_simple)
          ⊥ hT_rad (S1.hS_simple r) (fun ⟨e⟩ =>
            hT_ne_S r ⟨(Submodule.quotEquivOfEqBot (⊥ : Submodule A S3.T.obj) rfl).symm.trans e⟩)
    | ⟨k + 1, hk⟩, r => by
        let a : Fin m := ⟨k, by omega⟩
        by_cases h : k + 1 = r.val + 1
        · rw [if_pos h]
          have har : a = r := Fin.ext (by dsimp [a]; omega)
          subst har
          rw [kDimHom_proj_simple_eq (K := K) (A := A) (S3.hPp a) (S3.hPi a)
            (ker (S3.pS a)) (S3.hradP_coat a) (S1.hS_simple a)
            ((S3.pS a).quotKerEquivOfSurjective (S3.hpS_surj a))]
          exact S1.hS_kDimEnd a
        · rw [if_neg h]
          have har : a ≠ r := fun he => h (by have := congrArg Fin.val he; dsimp [a] at this; omega)
          exact kDimHom_proj_simple_zero (K := K) (A := A) (S3.hPp a) (S3.hPi a)
            (ker (S3.pS a)) (S3.hradP_coat a) (S1.hS_simple r) (fun ⟨e⟩ =>
              har (D.hM_uniq ⟨((S3.pS a).quotKerEquivOfSurjective (S3.hpS_surj a)).symm.trans e⟩).1)
  have hQ_kDimHom : ∀ (i j : Fin n),
      kDimHom K A (Q i).obj (Q j).obj = if i ≤ j then 1 else 0 := by
    intro i j
    by_cases hj : j.val = 0
    · rw [HasUniserialFactors.kDimHom_proj_eq (K := K) (A := A) (hQ_proj i).1 ((hQ_factors j).1 hj)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hQ_hom_T i]
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos (by change i.val ≤ j.val; omega)]
      · rw [if_neg hi, if_neg (by change ¬(i.val ≤ j.val); omega)]
    · rw [HasUniserialFactors.kDimHom_proj_eq (K := K) (A := A) (hQ_proj i).1 ((hQ_factors j).2 hj)]
      simp only [List.map_cons, List.sum_cons, hQ_hom_T i]
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos (by change i.val ≤ j.val; omega)]
        have hzero : ((intervalList S1.S 0 j.val (by omega)).map
            (fun V => kDimHom K A (Q i).obj V.obj)).sum = 0 := by
          have hb0z : kDimHom K A (Q i).obj (S1.S b0).obj = 0 := by
            rw [hQ_hom_S i b0, if_neg (by dsimp [b0]; omega)]
          rw [intervalList_map_sum_single S1.S _ b0
              (fun r _ => by rw [hQ_hom_S i r, if_neg (by omega)]),
            hb0z]
          split_ifs <;> rfl
        rw [hzero, add_zero]
      · rw [if_neg hi, zero_add]
        let a : Fin m := ⟨i.val - 1, by omega⟩
        have hia : kDimHom K A (Q i).obj (S1.S a).obj = 1 := by
          rw [hQ_hom_S i a, if_pos (by dsimp [a]; omega)]
        rw [intervalList_map_sum_single S1.S _ a (fun r hr => by
          rw [hQ_hom_S i r, if_neg (fun he => hr (Fin.ext (by dsimp [a]; omega)))]), hia]
        by_cases hij : i ≤ j
        · rw [if_pos (by dsimp [a]; have : i.val ≤ j.val := hij; omega), if_pos hij]
        · rw [if_neg (by dsimp [a]; have : ¬(i.val ≤ j.val) := hij; omega), if_neg hij]
  let ι_Q : ∀ (i j : Fin n), i ≤ j → (Q i).obj →ₗ[A] (Q j).obj
    | ⟨0, _⟩, ⟨0, _⟩, _ => LinearMap.id
    | ⟨0, _⟩, ⟨k + 1, hk⟩, _ => (S3.ι_P b0 ⟨k, by omega⟩ (Nat.zero_le _)).comp S3.ι_T
    | ⟨k + 1, _⟩, ⟨0, _⟩, hij => absurd hij (by change ¬(k + 1 ≤ 0); omega)
    | ⟨a + 1, ha⟩, ⟨b + 1, hb⟩, hij =>
        S3.ι_P ⟨a, by omega⟩ ⟨b, by omega⟩ (by change a ≤ b; have : a + 1 ≤ b + 1 := hij; omega)
  have hιQ_id : ∀ i : Fin n, ι_Q i i le_rfl = LinearMap.id
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ => S3.hι_P_id ⟨k, by omega⟩
  have hιQ_comp : ∀ (i j l : Fin n) (hij : i ≤ j) (hjl : j ≤ l),
      (ι_Q j l hjl).comp (ι_Q i j hij) = ι_Q i l (hij.trans hjl)
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => LinearMap.comp_id _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _ => LinearMap.comp_id _
    | ⟨0, _⟩, ⟨k + 1, _⟩, ⟨0, _⟩, _, hjl => absurd hjl (by change ¬(k + 1 ≤ 0); omega)
    | ⟨0, _⟩, ⟨a + 1, _⟩, ⟨b + 1, _⟩, _, hjl => by
        change (S3.ι_P _ _ _).comp ((S3.ι_P _ _ _).comp S3.ι_T) = _
        rw [← LinearMap.comp_assoc, S3.hι_P_comp]
    | ⟨k + 1, _⟩, ⟨0, _⟩, _, hij, _ => absurd hij (by change ¬(k + 1 ≤ 0); omega)
    | ⟨_ + 1, _⟩, ⟨k + 1, _⟩, ⟨0, _⟩, _, hjl => absurd hjl (by change ¬(k + 1 ≤ 0); omega)
    | ⟨a + 1, _⟩, ⟨b + 1, _⟩, ⟨c + 1, _⟩, hij, hjl => S3.hι_P_comp _ _ _ _ _
  have hιQ_ne : ∀ (i j : Fin n) (hij : i ≤ j), ι_Q i j hij ≠ 0
    | ⟨0, _⟩, ⟨0, _⟩, _ => fun h0 => by
        rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule S3.hT_simple)) with ⟨t1, t2, ht⟩
        exact ht ((lmCF h0 t1).trans (lmCF h0 t2).symm)
    | ⟨0, _⟩, ⟨k + 1, hk⟩, _ => fun h0 => by
        rcases (nontrivial_iff.mp (nontrivial_of_isSimpleModule S3.hT_simple)) with ⟨t1, t2, ht⟩
        have hinj := (S3.hι_P_inj b0 ⟨k, by omega⟩ (Nat.zero_le _)).comp S3.hι_T_inj
        exact ht (hinj ((lmCF h0 t1).trans (lmCF h0 t2).symm))
    | ⟨k + 1, _⟩, ⟨0, _⟩, hij => absurd hij (by change ¬(k + 1 ≤ 0); omega)
    | ⟨a + 1, _⟩, ⟨b + 1, _⟩, _ => S3.hι_P_ne _ _ _
  have hblock : ∀ (R : Type) [ACG R] [Module A R] [MFin A R],
      MProj A R → IsIndecomp A R →
      (∃ i : Fin n, Nonempty (R ≃ₗ[A] (Q i).obj)) ∨
      (∀ i : Fin n, (∀ f : R →ₗ[A] (Q i).obj, f = 0) ∧ (∀ g : (Q i).obj →ₗ[A] R, g = 0)) := by
    intro R _ _ _ hRp hRi
    obtain ⟨radR, hradR, _⟩ := proj_indecomp_unique_maximal (K := K) (A := A) hRp hRi
    have _iFinV : MFin A (R ⧸ radR) :=
      of_surjective radR.mkQ (mkQ_surjective radR)
    let V : FG0 A := fgOf A (R ⧸ radR)
    have hVs : ISim A V.obj := isSimpleModule_quot_of_isCoatom hradR
    by_cases hVT : Nonempty (V.obj ≃ₗ[A] S3.T.obj)
    · left; refine ⟨⟨0, by omega⟩, ?_⟩
      obtain ⟨e⟩ := hVT
      exact proj_cover_unique (K := K) (A := A) S3.hT_simple hRp hRi hTp
        (simple_isIndecomp S3.hT_simple)
        (e.toLinearMap.comp radR.mkQ) (e.surjective.comp (mkQ_surjective radR))
        LinearMap.id Function.surjective_id
    · by_cases hVS : ∃ r : Fin m, Nonempty (V.obj ≃ₗ[A] (S1.S r).obj)
      · left; obtain ⟨r, ⟨e⟩⟩ := hVS
        refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
        exact proj_cover_unique (K := K) (A := A) (S1.hS_simple r) hRp hRi (S3.hPp r) (S3.hPi r)
          (e.toLinearMap.comp radR.mkQ) (e.surjective.comp (mkQ_surjective radR))
          (S3.pS r) (S3.hpS_surj r)
      · right
        have hVp : MProj A V.obj := by
          by_contra hVnp; exact hVS (S1.hSimple_class V hVs hVnp)
        have hradR_bot : radR = ⊥ := by
          by_contra hne
          obtain ⟨s, hs⟩ := projective_lifting_property radR.mkQ LinearMap.id
            (mkQ_surjective radR)
          exact not_split_of_indecomp_ker_ne_bot hRi (nontrivial_of_isSimpleModule hVs) radR.mkQ
            (by rw [ker_mkQ]; exact hne) s hs
        let eRV : R ≃ₗ[A] V.obj := (Submodule.quotEquivOfEqBot radR hradR_bot).symm
        have hRs : ISim A R := isSimpleModule_of_equiv eRV.symm hVs
        intro i; constructor
        · intro f
          apply hom_eq_zero_of_kDimHom_zero (K := K) (A := A) _ f
          by_cases hi : i.val = 0
          · rw [HasUniserialFactors.kDimHom_proj_eq (K := K) (A := A) hRp ((hQ_factors i).1 hi)]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact kDimHom_proj_simple_zero (K := K) (A := A) hRp hRi radR hradR S3.hT_simple hVT
          · rw [HasUniserialFactors.kDimHom_proj_eq (K := K) (A := A) hRp ((hQ_factors i).2 hi)]
            simp only [List.map_cons, List.sum_cons]
            rw [kDimHom_proj_simple_zero (K := K) (A := A)
              hRp hRi radR hradR S3.hT_simple hVT, zero_add]
            rw [intervalList_map_sum_single S1.S _ b0 (fun r _ =>
              kDimHom_proj_simple_zero (K := K) (A := A) hRp hRi radR hradR (S1.hS_simple r)
                (fun h => hVS ⟨r, h⟩))]
            rw [kDimHom_proj_simple_zero (K := K) (A := A) hRp hRi radR hradR (S1.hS_simple b0)
              (fun h => hVS ⟨b0, h⟩)]
            split_ifs <;> rfl
        · rcases i with ⟨_ | k, hi⟩
          · exact hom_proj_simple_eq_zero (K := K) (A := A) hTp (simple_isIndecomp S3.hT_simple)
              ⊥ hT_rad hRs (fun ⟨e⟩ =>
                hVT ⟨eRV.symm.trans (e.symm.trans
                  (Submodule.quotEquivOfEqBot (⊥ : Submodule A S3.T.obj) rfl))⟩)
          · let a : Fin m := ⟨k, by omega⟩
            exact hom_proj_simple_eq_zero (K := K) (A := A) (S3.hPp a) (S3.hPi a)
              (ker (S3.pS a)) (S3.hradP_coat a) hRs (fun ⟨e⟩ =>
                hVS ⟨a, ⟨eRV.symm.trans (e.symm.trans
                  ((S3.pS a).quotKerEquivOfSurjective (S3.hpS_surj a)))⟩⟩)
  obtain ⟨hPtot_proj, r, p, φ, hgen⟩ :=
    connected_progenerator_of_block (K := K) (A := A) hconn n (by omega) Q hQ_proj hblock
  let Ptot : FG0 A := fgOf A ((i : Fin n) → (Q i).obj)
  have hMorEnd : IsMoritaEquiv K A (Module.End A Ptot.obj)ᵐᵒᵖ :=
    isMoritaEquiv_end_op_of_progenerator (K := K) Ptot hPtot_proj r p φ hgen
  let eAlg : UT K n ≃ₐ[K] (Module.End A ((i : Fin n) → (Q i).obj))ᵐᵒᵖ :=
    algEquiv_upperTriangular_of_chain n Q ι_Q hιQ_id hιQ_comp hιQ_ne
      (fun i j hji f => hom_eq_zero_of_kDimHom_zero (K := K) (A := A)
        (by rw [hQ_kDimHom i j, if_neg (not_le_of_gt hji)]) f)
      (fun i j hij f => hom_eq_smul_of_kDimHom_one (K := K) (A := A)
        (by rw [hQ_kDimHom i j, if_pos hij]) (ι_Q i j hij) (hιQ_ne i j hij) f)
  exact isMoritaEquiv_of_algEquiv (K := K) hMorEnd eAlg
lemma case2_morita_cyclicUpperTriangular {A : Type} [Ring A] [Algebra K A] [MFin K A]
    (hconn : IsConnected A) (n : ℕ) (hn : 2 ≤ n)
    (D : StableIntervalData K A (n - 1)) (S1 : Step1Data K A (n - 1) D)
    (S2 : Step2Data K A (n - 1) D S1) (S3 : Step3Data K A (n - 1) (by omega) D S1 S2)
    (hTnp : ¬ MProj A S3.T.obj) :
    IsMoritaEquiv K A (CUT K n hn) := by
  let m := n - 1
  have hm : 0 < m := by omega
  let b0 : Fin m := ⟨0, hm⟩
  let bTop : Fin m := ⟨n - 2, by omega⟩
  obtain ⟨r, ⟨eTr⟩⟩ := S1.hSimple_class S3.T S3.hT_simple hTnp
  have hr_top : r = bTop := by
    apply Fin.ext; dsimp [bTop]
    by_contra hne
    have hlt : r.val + 1 < m := by omega
    exact case3_impossible (K := K) hm D S1 S2 S3 r hlt eTr.symm
  subst hr_top
  let eT : (S1.S bTop).obj ≃ₗ[A] S3.T.obj := eTr.symm
  let α : (S3.P bTop).obj →ₗ[A] (S3.P b0).obj :=
    S3.ι_T.comp (eT.toLinearMap.comp (S3.pS bTop))
  have hα_ne : α ≠ 0 := by
    intro h0
    rcases (nontrivial_iff.mp (D.hM_ind bTop bTop le_rfl).1) with ⟨v1, v2, hv⟩
    obtain ⟨x1, hx1⟩ := S3.hpS_surj bTop v1
    obtain ⟨x2, hx2⟩ := S3.hpS_surj bTop v2
    have h1 : α x1 = 0 := lmCF h0 x1
    have h2 : α x2 = 0 := lmCF h0 x2
    have hinj := S3.hι_T_inj.comp eT.injective
    exact hv (hx1.symm.trans ((hinj (h1.trans h2.symm)).trans hx2))
  have hα_kill_ι : ∀ (a : Fin m) (ha : a.val < n - 2),
      α.comp (S3.ι_P a bTop (by change a.val ≤ n - 2; omega)) = 0 := by
    intro a ha; apply lmExt; intro x
    have hlt : a < bTop := ha
    have hmem : S3.ι_P a bTop (le_of_lt hlt) x ∈ ker (S3.pS bTop) :=
      S3.hι_P_range_le a bTop hlt ⟨x, rfl⟩
    change S3.ι_T (eT (S3.pS bTop (S3.ι_P a bTop _ x))) = 0
    rw [LinearMap.mem_ker.mp hmem, map_zero, map_zero]
  have hα_range_le_rad0 : range α ≤ ker (S3.pS b0) := by
    rw [← S3.hι_T_range]; rintro _ ⟨x, rfl⟩; exact ⟨eT (S3.pS bTop x), rfl⟩
  have hι_α_in_radTop : ∀ x, S3.ι_P b0 bTop (Nat.zero_le _) (α x) ∈ ker (S3.pS bTop) := by
    intro x
    by_cases h0 : b0 = bTop
    · have haux : ∀ (c : Fin m) (hc : b0 = c) (y : (S3.P b0).obj),
          y ∈ ker (S3.pS b0) →
          S3.ι_P b0 c (Nat.zero_le _) y ∈ ker (S3.pS c) := fun c hc => by
        subst hc; intro y hy; rw [S3.hι_P_id]; exact hy
      exact haux bTop h0 (α x) (hα_range_le_rad0 ⟨x, rfl⟩)
    · have hlt : b0 < bTop := lt_of_le_of_ne (Nat.zero_le _) h0
      exact S3.hι_P_range_le b0 bTop hlt ⟨α x, rfl⟩
  have hα_kill_α : α.comp ((S3.ι_P b0 bTop (Nat.zero_le _)).comp α) = 0 := by
    apply lmExt; intro x
    change S3.ι_T (eT (S3.pS bTop (S3.ι_P b0 bTop (Nat.zero_le _) (α x)))) = 0
    rw [LinearMap.mem_ker.mp (hι_α_in_radTop x), map_zero, map_zero]
  have hP_hom_S : ∀ (a r : Fin m),
      kDimHom K A (S3.P a).obj (S1.S r).obj = if r = a then 1 else 0 := by
    intro a r; by_cases h : r = a
    · subst r; rw [if_pos rfl]
      rw [kDimHom_proj_simple_eq (K := K) (A := A) (S3.hPp a) (S3.hPi a)
        (ker (S3.pS a)) (S3.hradP_coat a) (S1.hS_simple a)
        ((S3.pS a).quotKerEquivOfSurjective (S3.hpS_surj a))]
      exact S1.hS_kDimEnd a
    · rw [if_neg h]
      exact kDimHom_proj_simple_zero (K := K) (A := A) (S3.hPp a) (S3.hPi a)
        (ker (S3.pS a)) (S3.hradP_coat a) (S1.hS_simple r) (fun ⟨e⟩ =>
          h (D.hM_uniq ⟨((S3.pS a).quotKerEquivOfSurjective (S3.hpS_surj a)).symm.trans e⟩).1.symm)
  have hP_hom_T : ∀ a : Fin m,
      kDimHom K A (S3.P a).obj S3.T.obj = if a = bTop then 1 else 0 := by
    intro a
    rw [kDimHom_eq_of_equiv (K := K) (A := A) eT.symm, hP_hom_S a bTop]
    by_cases h : a = bTop
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hP_kDimHom : ∀ (a b : Fin m),
      kDimHom K A (S3.P a).obj (S3.P b).obj =
        (if a = bTop then 1 else 0) + (if a ≤ b then 1 else 0) := by
    intro a b
    rw [HasUniserialFactors.kDimHom_proj_eq (K := K) (A := A) (S3.hPp a) (S3.hP_uniserial b)]
    simp only [List.map_cons, List.sum_cons, hP_hom_T a]
    congr 1
    rw [intervalList_map_sum_single S1.S _ a (fun r hr => by rw [hP_hom_S a r, if_neg hr]),
      hP_hom_S a a, if_pos rfl]
    by_cases hab : a ≤ b
    · rw [if_pos (by
        change 0 ≤ a.val ∧ a.val < 0 + (b.val + 1); have : a.val ≤ b.val := hab; omega),
        if_pos hab]
    · rw [if_neg (by
        change ¬(0 ≤ a.val ∧ a.val < 0 + (b.val + 1)); have : ¬(a.val ≤ b.val) := hab; omega),
        if_neg hab]
  have hblock : ∀ (R : Type) [ACG R] [Module A R] [MFin A R],
      MProj A R → IsIndecomp A R →
      (∃ b : Fin m, Nonempty (R ≃ₗ[A] (S3.P b).obj)) ∨
      (∀ b : Fin m, (∀ f : R →ₗ[A] (S3.P b).obj, f = 0) ∧ (∀ g : (S3.P b).obj →ₗ[A] R, g = 0)) := by
    intro R _ _ _ hRp hRi
    obtain ⟨radR, hradR, _⟩ := proj_indecomp_unique_maximal (K := K) (A := A) hRp hRi
    have _iFinV : MFin A (R ⧸ radR) :=
      of_surjective radR.mkQ (mkQ_surjective radR)
    let V : FG0 A := fgOf A (R ⧸ radR)
    have hVs : ISim A V.obj := isSimpleModule_quot_of_isCoatom hradR
    by_cases hVS : ∃ b : Fin m, Nonempty (V.obj ≃ₗ[A] (S1.S b).obj)
    · left; obtain ⟨b, ⟨e⟩⟩ := hVS
      exact ⟨b, proj_cover_unique (K := K) (A := A) (S1.hS_simple b) hRp hRi (S3.hPp b) (S3.hPi b)
        (e.toLinearMap.comp radR.mkQ) (e.surjective.comp (mkQ_surjective radR))
        (S3.pS b) (S3.hpS_surj b)⟩
    · right
      have hVp : MProj A V.obj := by
        by_contra hVnp; exact hVS (S1.hSimple_class V hVs hVnp)
      have hradR_bot : radR = ⊥ := by
        by_contra hne
        obtain ⟨s, hs⟩ := projective_lifting_property radR.mkQ LinearMap.id
          (mkQ_surjective radR)
        exact not_split_of_indecomp_ker_ne_bot hRi (nontrivial_of_isSimpleModule hVs) radR.mkQ
          (by rw [ker_mkQ]; exact hne) s hs
      let eRV : R ≃ₗ[A] V.obj := (Submodule.quotEquivOfEqBot radR hradR_bot).symm
      have hRs : ISim A R := isSimpleModule_of_equiv eRV.symm hVs
      intro b; constructor
      · intro f
        apply hom_eq_zero_of_kDimHom_zero (K := K) (A := A) _ f
        rw [HasUniserialFactors.kDimHom_proj_eq (K := K) (A := A) hRp (S3.hP_uniserial b)]
        simp only [List.map_cons, List.sum_cons]
        rw [kDimHom_eq_of_equiv (K := K) (A := A) eT.symm,
          kDimHom_proj_simple_zero (K := K) (A := A) hRp hRi radR hradR (S1.hS_simple bTop)
            (fun h => hVS ⟨bTop, h⟩), zero_add]
        rw [intervalList_map_sum_single S1.S _ b0 (fun r _ =>
          kDimHom_proj_simple_zero (K := K) (A := A) hRp hRi radR hradR (S1.hS_simple r)
            (fun h => hVS ⟨r, h⟩)),
          kDimHom_proj_simple_zero (K := K) (A := A) hRp hRi radR hradR (S1.hS_simple b0)
            (fun h => hVS ⟨b0, h⟩)]
        split_ifs <;> rfl
      · intro g
        exact hom_proj_simple_eq_zero (K := K) (A := A) (S3.hPp b) (S3.hPi b)
          (ker (S3.pS b)) (S3.hradP_coat b) hRs (fun ⟨e⟩ =>
            hVS ⟨b, ⟨eRV.symm.trans (e.symm.trans
              ((S3.pS b).quotKerEquivOfSurjective (S3.hpS_surj b)))⟩⟩) g
  obtain ⟨hPtot_proj, r_gen, p_gen, φ_gen, hgen⟩ :=
    connected_progenerator_of_block (K := K) (A := A) hconn m hm S3.P
      (fun b => ⟨S3.hPp b, S3.hPi b⟩) hblock
  let Ptot : FG0 A := fgOf A ((b : Fin m) → (S3.P b).obj)
  have hMorEnd : IsMoritaEquiv K A (Module.End A Ptot.obj)ᵐᵒᵖ :=
    isMoritaEquiv_end_op_of_progenerator (K := K) Ptot hPtot_proj r_gen p_gen φ_gen hgen
  let eAlg : CUT K n hn ≃ₐ[K] (Module.End A ((b : Fin m) → (S3.P b).obj))ᵐᵒᵖ :=
    algEquiv_cyclicUpperTriangular_of_chain n hn S3.P S3.ι_P S3.hι_P_id S3.hι_P_comp
      S3.hι_P_inj S3.hι_P_ne α hα_ne hα_kill_ι hα_kill_α
      (fun a b hab hnot f => by
        have ha_ne : a ≠ bTop := fun ha => hnot ⟨by rw [ha], by
          have h1 : bTop.val ≤ b.val := ha ▸ hab; have h2 := b.isLt; dsimp [bTop] at h1; omega⟩
        exact hom_eq_smul_of_kDimHom_one (K := K) (A := A)
          (by rw [hP_kDimHom a b, if_neg ha_ne, if_pos hab])
          (S3.ι_P a b hab) (S3.hι_P_ne a b hab) f)
      (fun a b hba ha f => by
        have ha_ne : a ≠ bTop := fun he => by
          have : a.val = n - 2 := congrArg Fin.val he; omega
        exact hom_eq_zero_of_kDimHom_zero (K := K) (A := A)
          (by rw [hP_kDimHom a b, if_neg ha_ne, if_neg (not_le_of_gt hba)]) f)
      (fun b hb f => by
        have hnot_le : ¬(bTop ≤ b) := fun h => by
          have : n - 2 ≤ b.val := h; omega
        have hg_ne : (S3.ι_P b0 b (Nat.zero_le b.val)).comp α ≠ 0 := by
          intro h0; apply hα_ne; apply lmExt; intro x
          exact S3.hι_P_inj b0 b (Nat.zero_le b.val)
            ((lmCF h0 x).trans (map_zero _).symm)
        exact hom_eq_smul_of_kDimHom_one (K := K) (A := A)
          (by rw [hP_kDimHom bTop b, if_pos rfl, if_neg hnot_le]) _ hg_ne f)
      (fun f => by
        have hg2_ne : (S3.ι_P b0 bTop (Nat.zero_le _)).comp α ≠ 0 := by
          intro h0; apply hα_ne; apply lmExt; intro x
          exact S3.hι_P_inj b0 bTop (Nat.zero_le _)
            ((lmCF h0 x).trans (map_zero _).symm)
        exact hom_eq_sum_of_kDimHom_two (K := K) (A := A)
          (by rw [hP_kDimHom bTop bTop, if_pos rfl, if_pos le_rfl])
          LinearMap.id ((S3.ι_P b0 bTop (Nat.zero_le _)).comp α)
          (fun c1 c2 hlin => by
            have hc1 : c1 = 0 := by
              rcases (nontrivial_iff.mp (D.hM_ind bTop bTop le_rfl).1) with ⟨v1, v2, hv⟩
              obtain ⟨x, hx⟩ := S3.hpS_surj bTop (v1 - v2)
              have h0 := congrArg (S3.pS bTop) (hlin x)
              simp only [map_add, map_smul, map_zero, LinearMap.id_apply, LinearMap.comp_apply,
                LinearMap.mem_ker.mp (hι_α_in_radTop x), smul_zero, add_zero, hx] at h0
              by_contra hc
              have := congrArg (fun v : (S1.S bTop).obj => algebraMap K A c1⁻¹ • v) h0
              simp only [smul_zero, ← mul_smul, ← map_mul,
                inv_mul_cancel₀ hc, map_one, one_smul] at this
              exact sub_ne_zero.mpr hv this
            refine ⟨hc1, ?_⟩
            by_contra hc2
            apply hg2_ne; apply lmExt; intro x
            have h0 := hlin x
            rw [hc1, map_zero, zero_smul, zero_add] at h0
            have := congrArg (fun v : (S3.P bTop).obj => algebraMap K A c2⁻¹ • v) h0
            simp only [smul_zero, ← mul_smul, ← map_mul,
              inv_mul_cancel₀ hc2, map_one, one_smul] at this
            exact this) f)
  exact isMoritaEquiv_of_algEquiv (K := K) hMorEnd eAlg
theorem classification_of_stably_equiv_ut {A : Type} [Ring A] [Algebra K A] [MFin K A]
    (hconn : IsConnected A) (n : ℕ) (hn : 2 ≤ n)
    (G : SM K A ≌ FG0 (UT K (n - 1)))
    [G.functor.Linear K]
    (hGab : ∀ (Y : FG0 (UT K (n - 1))),
      IsIndecomp (UT K (n - 1)) Y.obj →
      ∃ (a b : Fin (n - 1)), a ≤ b ∧
        Nonempty (Y.obj ≃ₗ[UT K (n - 1)] IntervalMod K (n - 1) a b)) :
    IsMoritaEquiv K A (UT K n) ∨
    IsMoritaEquiv K A (CUT K n hn) := by
  let D := buildStableIntervalData (K := K) G hGab
  let S1 := buildStep1Data (K := K) D
  let S2 := buildStep2Data (K := K) D S1
  let S3 := buildStep3Data (K := K) (by omega) D S1 S2
  by_cases hTp : MProj A S3.T.obj
  · exact Or.inl (case1_morita_upperTriangular (K := K) hconn n hn D S1 S2 S3 hTp)
  · exact Or.inr (case2_morita_cyclicUpperTriangular (K := K) hconn n hn D S1 S2 S3 hTp)
end Section6
end StageC
theorem OMA.solution : type_of% @OMA.S_mo_328768.main := by
  intro K _ n hn
  refine ⟨MO328768Proof.isConnected_upperTriangular n hn,
    MO328768Proof.isConnected_cyclicUpperTriangular n hn,
    MO328768Proof.isStablyEquiv_cyclic_upper n hn,
    MO328768Proof.not_isMoritaEquiv_upper_cyclic n hn, ?_⟩
  intro A _ _ _ hconn ⟨eA, _iA⟩
  obtain ⟨eB, _iB⟩ := MO328768Proof.exists_stableEquivUpperTriangular (K := K) n hn
  have _iBsymm : eB.symm.functor.Linear K := MO328768Proof.equivalence_inverse_linear eB
  have _iG : (eA.trans eB.symm).functor.Linear K :=
    MO328768Proof.equivalence_trans_linear eA eB.symm
  exact StageC.classification_of_stably_equiv_ut (K := K) hconn n hn (eA.trans eB.symm)
    (fun Y hY => MO328768Proof.ut_indecomp_iso_interval (n - 1) Y hY)
