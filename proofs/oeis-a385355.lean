import OMAStatements.S_oeis_a385355
import Mathlib

/-!
# Stable nullity of a uniform binary matrix (OEIS A385355)

We prove the exact finite formula for `probability n k`, its limit as `n -> infinity`,
and the disproof of the conjectured product limit at `k = 4`.

Key steps:
1. Count `GL_n(F_2)` by counting linearly independent tuples in `Fin n -> ZMod 2`,
   obtaining `|GL_n| = prod_{j < n} (2^n - 2^j) = 2^(n.choose 2) * qfactorial n`.
2. Establish the Fitting decomposition `V = ker(f^n) + range(f^n)` for any endomorphism
   `f` of `Fin n -> ZMod 2`, and construct an explicit fiber bijection showing
   `fit_card n k * GL_card k = GL_card n * Nil_card k` for `k <= n`.
3. Deduce the Fine-Herstein formula `Nil_card k = 2^(k*k - k)` by telescoping the total
   matrix count `sum_{k <= n} fit_card n k = 2^(n*n)`.
4. Derive the finite product formula, the `n -> infinity` limit via summability of the
   geometric series, and separate `ratio 4 * productLimit 1 <= 32/315 < 251/315 <= productLimit (ratio 4)`.
-/

namespace OMA.A385355Proof

open Finset Filter OMA.S_oeis_a385355
open scoped Topology BigOperators Classical

noncomputable section

abbrev F2 := ZMod 2
abbrev V (n : ℕ) := Fin n → F2

/-- Cardinality of `GL_n(F_2)` as linear equivalences on `V n`. -/
def GL_card (n : ℕ) : ℕ := Nat.card (V n ≃ₗ[F2] V n)

/-- Number of nilpotent endomorphisms `g` of `V k` (satisfying `g^k = 0`). -/
def Nil_card (k : ℕ) : ℕ := Nat.card {g : Module.End F2 (V k) // g ^ k = 0}

/-- Number of endomorphisms `f` of `V n` with `finrank (ker (f^n)) = k`. -/
def fit_card (n k : ℕ) : ℕ :=
  Nat.card {f : Module.End F2 (V n) // Module.finrank F2 (LinearMap.ker (f ^ n)) = k}

/-! ### Part 1: Cardinality of `GL_n(F_2)` -/

lemma card_linearIndependent (n : ℕ) :
    ∀ k : ℕ, Nat.card {v : Fin k → V n // LinearIndependent F2 v} =
      ∏ j ∈ range k, (2 ^ n - 2 ^ j)
  | 0 => by
    have : Unique {v : Fin 0 → V n // LinearIndependent F2 v} :=
      ⟨⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩, fun ⟨v, _⟩ => by
        ext i; exact Fin.elim0 i⟩
    simp
  | k + 1 => by
    let e : {v : Fin (k + 1) → V n // LinearIndependent F2 v} ≃
        Σ u : {u : Fin k → V n // LinearIndependent F2 u},
          {w : V n // w ∉ Submodule.span F2 (Set.range u.1)} :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨⟨v ∘ Fin.castSucc, hv.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
           ⟨v (Fin.last k), by
              intro hmem
              have hnot := linearIndependent_iff_notMem_span.mp hv (Fin.last k)
              apply hnot
              have hsub : Set.range (v ∘ Fin.castSucc) ⊆
                  v '' (Set.univ \ {Fin.last k} : Set (Fin (k + 1))) := by
                rintro _ ⟨i, rfl⟩
                exact ⟨Fin.castSucc i, ⟨trivial, Fin.castSucc_ne_last i⟩, rfl⟩
              exact Submodule.span_mono hsub hmem⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
          ⟨Fin.snoc u w, by
            rw [linearIndependent_iff_notMem_span]
            intro i
            refine Fin.lastCases ?_ ?_ i
            · intro hmem
              apply hw
              have hsub : Fin.snoc u w '' (Set.univ \ {Fin.last k} : Set (Fin (k + 1))) ⊆
                  Set.range u := by
                rintro _ ⟨j, ⟨_, hj⟩, rfl⟩
                obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
                exact ⟨j', by simp⟩
              rw [Fin.snoc_last] at hmem
              exact Submodule.span_mono hsub hmem
            · intro j hmem
              rw [Fin.snoc_castSucc] at hmem
              have hspan_eq :
                  Fin.snoc u w '' (Set.univ \ {Fin.castSucc j} : Set (Fin (k + 1))) =
                  insert w (u '' (Set.univ \ {j} : Set (Fin k))) := by
                ext x
                simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
                  true_and, Set.mem_insert_iff]
                constructor
                · rintro ⟨m, hm, rfl⟩
                  revert hm
                  refine Fin.lastCases ?_ ?_ m
                  · intro _; left; simp
                  · intro m' hm
                    right
                    refine ⟨m', ?_, by simp⟩
                    intro h; exact hm (by rw [h])
                · rintro (rfl | ⟨m', hm', rfl⟩)
                  · exact ⟨Fin.last k, (Fin.castSucc_ne_last j).symm, by simp⟩
                  · exact ⟨Fin.castSucc m', fun h => hm' (Fin.castSucc_injective k h), by simp⟩
              rw [hspan_eq, Submodule.mem_span_insert] at hmem
              rcases hmem with ⟨a, y, hy, hxy⟩
              by_cases ha : a = 0
              · rw [ha, zero_smul, zero_add] at hxy
                rw [← hxy] at hy
                exact linearIndependent_iff_notMem_span.mp hu j hy
              · have hw_mem : w ∈ Submodule.span F2 (Set.range u) := by
                  have h1 : a • w = u j - y := by rw [hxy]; abel
                  have h2 : w = a⁻¹ • (u j - y) := by rw [← h1, inv_smul_smul₀ ha]
                  rw [h2]
                  apply Submodule.smul_mem
                  apply Submodule.sub_mem
                  · exact Submodule.subset_span ⟨j, rfl⟩
                  · exact Submodule.span_mono (Set.image_subset_range u _) hy
                exact hw hw_mem⟩
        left_inv := fun ⟨v, _⟩ => by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨⟨u, _⟩, ⟨w, _⟩⟩ => by
          ext
          · simp
          · simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ u : {u : Fin k → V n // LinearIndependent F2 u},
        Fintype.card {w : V n // w ∉ Submodule.span F2 (Set.range u.1)} = 2 ^ n - 2 ^ k := by
      intro ⟨u, hu⟩
      let S := Submodule.span F2 (Set.range u)
      have hcardV : Fintype.card (V n) = 2 ^ n := by
        simp [V, F2, ZMod.card]
      have hfinrankS : Module.finrank F2 S = k := by
        rw [finrank_span_eq_card hu, Fintype.card_fin]
      have hcardS : Fintype.card S = 2 ^ k := by
        have h := Module.card_eq_pow_finrank (K := F2) (V := S)
        simp only [F2, ZMod.card, hfinrankS] at h
        exact h
      have hcompl := Fintype.card_subtype_compl (p := fun w : V n => w ∈ S)
      have hS_eq : Fintype.card {w : V n // w ∈ S} = Fintype.card S := rfl
      rw [hcompl, hcardV, hS_eq, hcardS]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        card_linearIndependent n k, Finset.prod_range_succ]

lemma GL_card_eq_prod (n : ℕ) :
    GL_card n = ∏ j ∈ range n, (2 ^ n - 2 ^ j) := by
  unfold GL_card
  let e : (V n ≃ₗ[F2] V n) ≃ {v : Fin n → V n // LinearIndependent F2 v} :=
    { toFun := fun f =>
        ⟨fun i => f (Pi.basisFun F2 (Fin n) i),
          (Pi.basisFun F2 (Fin n)).linearIndependent.map' f.toLinearMap f.ker⟩
      invFun := fun ⟨v, hv⟩ =>
        have hsp : ⊤ ≤ Submodule.span F2 (Set.range v) := by
          have heq : Submodule.span F2 (Set.range v) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              rw [finrank_span_eq_card hv, Fintype.card_fin]
              simp [V])
          exact le_of_eq heq.symm
        (Pi.basisFun F2 (Fin n)).equiv (Module.Basis.mk hv hsp) (Equiv.refl (Fin n))
      left_inv := fun f => by
        apply LinearEquiv.toLinearMap_injective
        apply (Pi.basisFun F2 (Fin n)).ext
        intro i
        change ((Pi.basisFun F2 (Fin n)).equiv (Module.Basis.mk _ _) (Equiv.refl (Fin n)))
          (Pi.basisFun F2 (Fin n) i) = f (Pi.basisFun F2 (Fin n) i)
        rw [Module.Basis.equiv_apply]
        simp
      right_inv := fun ⟨v, hv⟩ => by
        ext i j
        change ((Pi.basisFun F2 (Fin n)).equiv (Module.Basis.mk hv _) (Equiv.refl (Fin n)))
          (Pi.basisFun F2 (Fin n) i) j = v i j
        rw [Module.Basis.equiv_apply]
        simp }
  rw [Nat.card_congr e, card_linearIndependent n n]

lemma GL_card_pos (n : ℕ) : 0 < GL_card n := by
  rw [GL_card_eq_prod]
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_range] at hj
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) hj)

lemma GL_card_succ (n : ℕ) :
    GL_card (n + 1) = 2 ^ n * (2 ^ (n + 1) - 1) * GL_card n := by
  rw [GL_card_eq_prod (n + 1), GL_card_eq_prod n, Finset.prod_range_succ']
  have hterm : ∀ j ∈ range n, 2 ^ (n + 1) - 2 ^ (j + 1) = 2 * (2 ^ n - 2 ^ j) := by
    intro j _
    rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  simp only [pow_zero]
  ring

lemma GL_card_eq_qfactorial (n : ℕ) :
    GL_card n = 2 ^ (n.choose 2) * qfactorial n := by
  induction n with
  | zero => simp [GL_card_eq_prod, qfactorial]
  | succ n ih =>
    rw [GL_card_succ, ih]
    simp only [qfactorial, Finset.prod_range_succ]
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch, pow_add]
    ring

lemma GL_card_div_pow (n : ℕ) :
    (GL_card n : ℝ) / (2 : ℝ) ^ (n * n) = ∏ j ∈ range n, (1 - 1 / (2 : ℝ) ^ (j + 1)) := by
  induction n with
  | zero => simp [GL_card_eq_prod]
  | succ n ih =>
    rw [GL_card_succ, Finset.prod_range_succ, ← ih]
    have hsub : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      push_cast
      rfl
    push_cast
    rw [hsub]
    have hpow : (2 : ℝ) ^ ((n + 1) * (n + 1)) = (2 : ℝ) ^ (n * n) * (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [hpow]
    field_simp

/-! ### Part 2: Fitting decomposition for endomorphisms of finite-dimensional spaces -/

lemma ker_pow_le_ker_pow_succ {W : Type*} [AddCommGroup W] [Module F2 W]
    (f : Module.End F2 W) (m : ℕ) :
    LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ (m + 1)) := by
  intro x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  rw [pow_succ', Module.End.mul_apply, hx, map_zero]

lemma ker_pow_eq_succ_imp_next {W : Type*} [AddCommGroup W] [Module F2 W]
    (f : Module.End F2 W) (m : ℕ)
    (h : LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1))) :
    LinearMap.ker (f ^ (m + 1)) = LinearMap.ker (f ^ (m + 2)) := by
  apply le_antisymm (ker_pow_le_ker_pow_succ f (m + 1))
  intro x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  have h1 : f x ∈ LinearMap.ker (f ^ (m + 1)) := by
    simp only [LinearMap.mem_ker]
    rw [← Module.End.mul_apply, ← pow_succ]
    exact hx
  rw [← h] at h1
  simp only [LinearMap.mem_ker] at h1
  rw [pow_succ, Module.End.mul_apply]
  exact h1

lemma ker_pow_stabilizes {W : Type*} [AddCommGroup W] [Module F2 W] [Module.Finite F2 W]
    (f : Module.End F2 W) :
    LinearMap.ker (f ^ Module.finrank F2 W) = LinearMap.ker (f ^ (Module.finrank F2 W + 1)) := by
  set d := Module.finrank F2 W
  by_contra hne
  have hlt : ∀ j ≤ d, LinearMap.ker (f ^ j) < LinearMap.ker (f ^ (j + 1)) := by
    intro j hj
    apply lt_of_le_of_ne (ker_pow_le_ker_pow_succ f j)
    intro heq
    have hconst : ∀ m, LinearMap.ker (f ^ (j + m)) = LinearMap.ker (f ^ (j + m + 1)) := by
      intro m
      induction m with
      | zero => simpa using heq
      | succ m ihm => exact ker_pow_eq_succ_imp_next f (j + m) ihm
    have hd := hconst (d - j)
    rw [Nat.add_sub_cancel' hj] at hd
    exact hne hd
  have hfr : ∀ j ≤ d + 1, j ≤ Module.finrank F2 (LinearMap.ker (f ^ j)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := Nat.le_of_succ_le_succ hj
      have h1 := ih (Nat.le_trans hj' (Nat.le_succ d))
      have h2 := Submodule.finrank_lt_finrank_of_lt (hlt j hj')
      omega
  have hbound : Module.finrank F2 (LinearMap.ker (f ^ (d + 1))) ≤ d :=
    Submodule.finrank_le (LinearMap.ker (f ^ (d + 1)))
  have hbig := hfr (d + 1) (le_refl _)
  omega

lemma ker_pow_eq_of_ge {W : Type*} [AddCommGroup W] [Module F2 W] [Module.Finite F2 W]
    (f : Module.End F2 W) {m : ℕ} (hm : Module.finrank F2 W ≤ m) :
    LinearMap.ker (f ^ m) = LinearMap.ker (f ^ Module.finrank F2 W) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : ∀ t, LinearMap.ker (f ^ (Module.finrank F2 W + t)) =
        LinearMap.ker (f ^ (Module.finrank F2 W + t + 1)) := by
      intro t
      induction t with
      | zero => simpa using ker_pow_stabilizes f
      | succ t iht => exact ker_pow_eq_succ_imp_next f (Module.finrank F2 W + t) iht
    rw [← add_assoc, ← hstep r, ih]

lemma nilpotent_pow_finrank {W : Type*} [AddCommGroup W] [Module F2 W] [Module.Finite F2 W]
    (f : Module.End F2 W) {m : ℕ} (hm : f ^ m = 0) :
    f ^ Module.finrank F2 W = 0 := by
  have hmax : f ^ max m (Module.finrank F2 W) = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_left m (Module.finrank F2 W))
    rw [hr, pow_add, hm, zero_mul]
  have hker : LinearMap.ker (f ^ Module.finrank F2 W) = ⊤ := by
    rw [← ker_pow_eq_of_ge f (le_max_right m (Module.finrank F2 W)), hmax, LinearMap.ker_zero]
  ext x
  have hx : x ∈ LinearMap.ker (f ^ Module.finrank F2 W) := by rw [hker]; trivial
  simpa using hx

lemma fitting_isCompl {W : Type*} [AddCommGroup W] [Module F2 W] [Module.Finite F2 W]
    (f : Module.End F2 W) :
    IsCompl (LinearMap.ker (f ^ Module.finrank F2 W))
            (LinearMap.range (f ^ Module.finrank F2 W)) := by
  set d := Module.finrank F2 W
  have hdisj : Disjoint (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d)) := by
    rw [Submodule.disjoint_def]
    intro x hxk hxr
    rw [LinearMap.mem_ker] at hxk
    rcases LinearMap.mem_range.mp hxr with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (d + d)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
      exact hxk
    rw [ker_pow_eq_of_ge f (Nat.le_add_right d d)] at hy
    exact LinearMap.mem_ker.mp hy
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hrn := LinearMap.finrank_range_add_finrank_ker (f ^ d)
  omega

/-! ### Part 3: Fiber bijection for `fit_card n k` -/

/-- Standard linear equivalence `V n ≃ₗ V k × V (n - k)` for `k ≤ n`. -/
def splitEquiv {n k : ℕ} (hkn : k ≤ n) : V n ≃ₗ[F2] (V k × V (n - k)) :=
  (LinearEquiv.funCongrLeft F2 F2
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn)))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin (n - k)) F2 F2)

/-- Conjugating a block-diagonal map `g ⊕ h` by `P`. -/
def assembleEnd {n k : ℕ} (hkn : k ≤ n)
    (P : V n ≃ₗ[F2] V n)
    (g : Module.End F2 (V k))
    (h : V (n - k) ≃ₗ[F2] V (n - k)) : Module.End F2 (V n) :=
  P.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap ∘ₗ
    g.prodMap h.toLinearMap ∘ₗ (splitEquiv hkn).toLinearMap ∘ₗ P.symm.toLinearMap

lemma assembleEnd_apply {n k : ℕ} (hkn : k ≤ n)
    (P : V n ≃ₗ[F2] V n) (g : Module.End F2 (V k)) (h : V (n - k) ≃ₗ[F2] V (n - k))
    (x : V k) (y : V (n - k)) :
    assembleEnd hkn P g h (P ((splitEquiv hkn).symm (x, y))) =
      P ((splitEquiv hkn).symm (g x, h y)) := by
  simp [assembleEnd]

lemma assembleEnd_pow {n k : ℕ} (hkn : k ≤ n)
    (P : V n ≃ₗ[F2] V n) (g : Module.End F2 (V k)) (h : V (n - k) ≃ₗ[F2] V (n - k)) (m : ℕ) :
    (assembleEnd hkn P g h) ^ m =
      P.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap ∘ₗ
        (g ^ m).prodMap (h.toLinearMap ^ m) ∘ₗ
        (splitEquiv hkn).toLinearMap ∘ₗ P.symm.toLinearMap := by
  induction m with
  | zero =>
    apply LinearMap.ext; intro v
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply LinearMap.ext; intro v
    simp [assembleEnd, Module.End.mul_apply, pow_succ]

lemma ker_assembleEnd_pow {n k : ℕ} (hkn : k ≤ n)
    (P : V n ≃ₗ[F2] V n) (g : Module.End F2 (V k)) (hg : g ^ k = 0)
    (h : V (n - k) ≃ₗ[F2] V (n - k)) :
    LinearMap.ker ((assembleEnd hkn P g h) ^ n) =
      Submodule.map (P.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap)
        (LinearMap.ker (LinearMap.snd F2 (V k) (V (n - k)))) := by
  have hgn : g ^ n = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [pow_add, hg, zero_mul]
  have hhn_inj : ∀ m : ℕ, Function.Injective (h.toLinearMap ^ m) := by
    intro m
    induction m with
    | zero => exact Function.injective_id
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp h.injective
  rw [assembleEnd_pow, hgn]
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mem_map]
  constructor
  · intro hv
    have hv' : (splitEquiv hkn).symm
        (((0 : Module.End F2 (V k)).prodMap (h.toLinearMap ^ n)) (splitEquiv hkn (P.symm v))) = 0 :=
      P.injective (by simpa using hv)
    have hv'' : ((0 : Module.End F2 (V k)).prodMap (h.toLinearMap ^ n))
        (splitEquiv hkn (P.symm v)) = 0 :=
      (splitEquiv hkn).symm.injective (by simpa using hv')
    have hy : (h.toLinearMap ^ n) (splitEquiv hkn (P.symm v)).2 = 0 := by
      simpa using congrArg Prod.snd hv''
    have hy0 : (splitEquiv hkn (P.symm v)).2 = 0 := (hhn_inj n) (by simpa using hy)
    refine ⟨splitEquiv hkn (P.symm v), ?_, by simp⟩
    simpa using hy0
  · rintro ⟨⟨x, y⟩, hy, rfl⟩
    simp only [LinearMap.snd_apply] at hy
    subst hy
    simp

lemma range_assembleEnd_pow {n k : ℕ} (hkn : k ≤ n)
    (P : V n ≃ₗ[F2] V n) (g : Module.End F2 (V k)) (hg : g ^ k = 0)
    (h : V (n - k) ≃ₗ[F2] V (n - k)) :
    LinearMap.range ((assembleEnd hkn P g h) ^ n) =
      Submodule.map (P.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap)
        (LinearMap.ker (LinearMap.fst F2 (V k) (V (n - k)))) := by
  have hgn : g ^ n = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [pow_add, hg, zero_mul]
  have hhn_surj : ∀ m : ℕ, Function.Surjective (h.toLinearMap ^ m) := by
    intro m
    induction m with
    | zero => exact Function.surjective_id
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp h.surjective
  rw [assembleEnd_pow, hgn]
  ext v
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(0, (h.toLinearMap ^ n) (splitEquiv hkn (P.symm u)).2), ?_, by simp⟩
    simp
  · rintro ⟨⟨x, y⟩, hx, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.fst_apply] at hx
    subst hx
    obtain ⟨y', rfl⟩ := (hhn_surj n) y
    refine ⟨P ((splitEquiv hkn).symm (0, y')), by simp⟩

lemma finrank_ker_assembleEnd {n k : ℕ} (hkn : k ≤ n)
    (P : V n ≃ₗ[F2] V n) (g : Module.End F2 (V k)) (hg : g ^ k = 0)
    (h : V (n - k) ≃ₗ[F2] V (n - k)) :
    Module.finrank F2 (LinearMap.ker ((assembleEnd hkn P g h) ^ n)) = k := by
  rw [ker_assembleEnd_pow hkn P g hg h]
  let e : (V k × V (n - k)) ≃ₗ[F2] V n := (splitEquiv hkn).symm.trans P
  have he : P.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap = e.toLinearMap := rfl
  rw [he, LinearEquiv.finrank_map_eq]
  have hker_snd : LinearMap.ker (LinearMap.snd F2 (V k) (V (n - k))) =
      LinearMap.range (LinearMap.inl F2 (V k) (V (n - k))) := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [hker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  exact Module.finrank_fin_fun F2

lemma fit_card_mul_GL_card {n k : ℕ} (hkn : k ≤ n) :
    fit_card n k * GL_card k = GL_card n * Nil_card k := by
  let S := (V n ≃ₗ[F2] V n) × {g : Module.End F2 (V k) // g ^ k = 0} × (V (n - k) ≃ₗ[F2] V (n - k))
  let T := {f : Module.End F2 (V n) // Module.finrank F2 (LinearMap.ker (f ^ n)) = k}
  let Φ : S → T := fun ⟨P, ⟨g, hg⟩, h⟩ =>
    ⟨assembleEnd hkn P g h, finrank_ker_assembleEnd hkn P g hg h⟩
  have hfiber : ∀ t : T,
      Nat.card {s : S // Φ s = t} = GL_card k * GL_card (n - k) := by
    rintro ⟨f, hf⟩
    have hV : Module.finrank F2 (V n) = n := by simp [V]
    set K := LinearMap.ker (f ^ n)
    set I := LinearMap.range (f ^ n)
    have hKI : IsCompl K I := by
      have h := fitting_isCompl f
      rwa [hV] at h
    have hfinK : Module.finrank F2 K = k := hf
    have hfinI : Module.finrank F2 I = n - k := by
      have hrn : Module.finrank F2 I + Module.finrank F2 K = n := by
        simpa [hV, I, K] using LinearMap.finrank_range_add_finrank_ker (f ^ n)
      omega
    have eK : V k ≃ₗ[F2] K :=
      LinearEquiv.ofFinrankEq (V k) K (by simp [V, hfinK])
    have eI : V (n - k) ≃ₗ[F2] I :=
      LinearEquiv.ofFinrankEq (V (n - k)) I (by simp [V, hfinI])
    let P₀ : V n ≃ₗ[F2] V n :=
      (splitEquiv hkn).trans ((eK.prodCongr eI).trans (Submodule.prodEquivOfIsCompl K I hKI))
    have hK_inv : ∀ x ∈ K, f x ∈ K := by
      intro x hx
      simp only [K, LinearMap.mem_ker] at hx ⊢
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]
    have hI_inv : ∀ x ∈ I, f x ∈ I := by
      rintro x ⟨y, rfl⟩
      exact ⟨f y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
    let fK : Module.End F2 K := f.restrict hK_inv
    let fI : Module.End F2 I := f.restrict hI_inv
    have hfK_nil : fK ^ k = 0 := by
      have hfn : fK ^ n = 0 := by
        apply LinearMap.ext; rintro ⟨x, hx⟩
        apply Subtype.ext
        have hpow : ∀ m (v : K), ((fK ^ m) v : V n) = (f ^ m) (v : V n) := by
          intro m
          induction m with
          | zero => intro v; simp
          | succ m ihm =>
            intro v
            simp [pow_succ', Module.End.mul_apply, fK, ihm]
        simpa [hpow] using LinearMap.mem_ker.mp hx
      have h := nilpotent_pow_finrank fK hfn
      rwa [hfinK] at h
    have hfI_inj : Function.Injective fI := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨x, hx⟩ hfx
      have hfx' : f x = 0 := congrArg Subtype.val hfx
      apply Subtype.ext
      by_cases hn0 : n = 0
      · subst hn0
        ext i; exact Fin.elim0 i
      · have hxk : x ∈ K := by
          rw [LinearMap.mem_ker]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          rw [pow_succ, Module.End.mul_apply, hfx', map_zero]
        have hxbot : x ∈ (⊥ : Submodule F2 (V n)) := by
          rw [← hKI.disjoint.eq_bot]
          exact ⟨hxk, hx⟩
        simpa using hxbot
    let fI_equiv : I ≃ₗ[F2] I :=
      LinearEquiv.ofBijective fI ⟨hfI_inj, LinearMap.injective_iff_surjective.mp hfI_inj⟩
    let g₀ : Module.End F2 (V k) := eK.symm.toLinearMap ∘ₗ fK ∘ₗ eK.toLinearMap
    have hg₀ : g₀ ^ k = 0 := by
      have hpow : ∀ m, g₀ ^ m = eK.symm.toLinearMap ∘ₗ (fK ^ m) ∘ₗ eK.toLinearMap := by
        intro m
        induction m with
        | zero => apply LinearMap.ext; intro x; simp
        | succ m ih =>
          rw [pow_succ, ih]
          apply LinearMap.ext; intro x
          simp [g₀, Module.End.mul_apply, pow_succ]
      rw [hpow, hfK_nil]
      apply LinearMap.ext; intro x
      simp
    let h₀ : V (n - k) ≃ₗ[F2] V (n - k) := eI.trans (fI_equiv.trans eI.symm)
    have hP₀_eq : assembleEnd hkn P₀ g₀ h₀ = f := by
      apply LinearMap.ext; intro v
      obtain ⟨⟨x, y⟩, hv⟩ : ∃ p : V k × V (n - k), P₀ ((splitEquiv hkn).symm p) = v :=
        ⟨splitEquiv hkn (P₀.symm v), by simp⟩
      rw [← hv, assembleEnd_apply]
      simp [P₀, g₀, h₀, fK, fI_equiv, fI, map_add]
      rfl
    let e_fib : ((V k ≃ₗ[F2] V k) × (V (n - k) ≃ₗ[F2] V (n - k))) ≃ {s : S // Φ s = ⟨f, hf⟩} :=
      { toFun := fun ⟨Q₁, Q₂⟩ =>
          ⟨⟨(splitEquiv hkn).trans ((Q₁.prodCongr Q₂).trans ((splitEquiv hkn).symm.trans P₀)),
            ⟨Q₁.symm.toLinearMap ∘ₗ g₀ ∘ₗ Q₁.toLinearMap, by
              have hpow : ∀ m, (Q₁.symm.toLinearMap ∘ₗ g₀ ∘ₗ Q₁.toLinearMap) ^ m =
                  Q₁.symm.toLinearMap ∘ₗ (g₀ ^ m) ∘ₗ Q₁.toLinearMap := by
                intro m
                induction m with
                | zero => apply LinearMap.ext; intro x; simp
                | succ m ih =>
                  rw [pow_succ, ih]
                  apply LinearMap.ext; intro x
                  simp [Module.End.mul_apply, pow_succ]
              rw [hpow, hg₀]
              apply LinearMap.ext; intro x; simp⟩,
            Q₂.trans (h₀.trans Q₂.symm)⟩,
           by
            apply Subtype.ext
            show assembleEnd hkn _ _ _ = f
            rw [← hP₀_eq]
            apply LinearMap.ext; intro v
            obtain ⟨⟨x, y⟩, hv⟩ : ∃ p : V k × V (n - k),
                P₀ ((splitEquiv hkn).symm (Q₁ p.1, Q₂ p.2)) = v :=
              ⟨(Q₁.symm (splitEquiv hkn (P₀.symm v)).1, Q₂.symm (splitEquiv hkn (P₀.symm v)).2),
               by simp⟩
            rw [← hv]
            have h1 := assembleEnd_apply hkn
              ((splitEquiv hkn).trans ((Q₁.prodCongr Q₂).trans ((splitEquiv hkn).symm.trans P₀)))
              (Q₁.symm.toLinearMap ∘ₗ g₀ ∘ₗ Q₁.toLinearMap)
              (Q₂.trans (h₀.trans Q₂.symm)) x y
            simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
              LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
            rw [h1, assembleEnd_apply]⟩
        invFun := fun ⟨⟨P, ⟨g, hg⟩, h⟩, hΦ⟩ =>
          have hfeq : assembleEnd hkn P g h = f := congrArg Subtype.val hΦ
          let Q : (V k × V (n - k)) ≃ₗ[F2] (V k × V (n - k)) :=
            (splitEquiv hkn).symm.trans (P.trans (P₀.symm.trans (splitEquiv hkn)))
          have hQ_ker : ∀ x : V k, (Q (x, 0)).2 = 0 := by
            intro x
            have hx : P ((splitEquiv hkn).symm (x, 0)) ∈ K := by
              rw [show K = LinearMap.ker ((assembleEnd hkn P g h) ^ n) by rw [hfeq]]
              rw [ker_assembleEnd_pow hkn P g hg h]
              exact ⟨(x, 0), by simp, rfl⟩
            have hx' : P ((splitEquiv hkn).symm (x, 0)) ∈
                Submodule.map (P₀.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap)
                  (LinearMap.ker (LinearMap.snd F2 (V k) (V (n - k)))) := by
              rw [← ker_assembleEnd_pow hkn P₀ g₀ hg₀ h₀, hP₀_eq]
              exact hx
            rcases hx' with ⟨⟨x', y'⟩, hy', hxy⟩
            change y' = 0 at hy'
            subst hy'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hxy
            have hQeq : Q (x, 0) = (x', 0) := by
              simp only [Q, LinearEquiv.trans_apply]
              rw [← hxy]
              simp
            rw [hQeq]
          have hQ_rng : ∀ y : V (n - k), (Q (0, y)).1 = 0 := by
            intro y
            have hy : P ((splitEquiv hkn).symm (0, y)) ∈ I := by
              rw [show I = LinearMap.range ((assembleEnd hkn P g h) ^ n) by rw [hfeq]]
              rw [range_assembleEnd_pow hkn P g hg h]
              exact ⟨(0, y), by simp, rfl⟩
            have hy' : P ((splitEquiv hkn).symm (0, y)) ∈
                Submodule.map (P₀.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap)
                  (LinearMap.ker (LinearMap.fst F2 (V k) (V (n - k)))) := by
              rw [← range_assembleEnd_pow hkn P₀ g₀ hg₀ h₀, hP₀_eq]
              exact hy
            rcases hy' with ⟨⟨x', y'⟩, hx', hxy⟩
            change x' = 0 at hx'
            subst hx'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hxy
            have hQeq : Q (0, y) = (0, y') := by
              simp only [Q, LinearEquiv.trans_apply]
              rw [← hxy]
              simp
            rw [hQeq]
          let Q₁_lin : V k →ₗ[F2] V k :=
            LinearMap.fst F2 (V k) (V (n - k)) ∘ₗ Q.toLinearMap ∘ₗ LinearMap.inl F2 (V k) (V (n - k))
          let Q₂_lin : V (n - k) →ₗ[F2] V (n - k) :=
            LinearMap.snd F2 (V k) (V (n - k)) ∘ₗ Q.toLinearMap ∘ₗ LinearMap.inr F2 (V k) (V (n - k))
          have hQ₁_inj : Function.Injective Q₁_lin := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro x hx
            have h1 : (Q (x, 0)).1 = 0 := hx
            have h2 : (Q (x, 0)).2 = 0 := hQ_ker x
            have h3 : Q (x, 0) = (0, 0) := Prod.ext h1 h2
            have h4 : (x, (0 : V (n - k))) = (0, 0) :=
              Q.injective (by rw [h3]; exact (map_zero Q).symm)
            exact congrArg Prod.fst h4
          have hQ₂_inj : Function.Injective Q₂_lin := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro y hy
            have h1 : (Q (0, y)).1 = 0 := hQ_rng y
            have h2 : (Q (0, y)).2 = 0 := hy
            have h3 : Q (0, y) = (0, 0) := Prod.ext h1 h2
            have h4 : ((0 : V k), y) = (0, 0) :=
              Q.injective (by rw [h3]; exact (map_zero Q).symm)
            exact congrArg Prod.snd h4
          (LinearEquiv.ofBijective Q₁_lin ⟨hQ₁_inj, LinearMap.injective_iff_surjective.mp hQ₁_inj⟩,
           LinearEquiv.ofBijective Q₂_lin ⟨hQ₂_inj, LinearMap.injective_iff_surjective.mp hQ₂_inj⟩)
        left_inv := fun ⟨Q₁, Q₂⟩ => by
          apply Prod.ext
          · apply LinearEquiv.ext; intro x
            change (((splitEquiv hkn).symm.trans
              (((splitEquiv hkn).trans ((Q₁.prodCongr Q₂).trans ((splitEquiv hkn).symm.trans P₀))).trans
                (P₀.symm.trans (splitEquiv hkn)))) (x, 0)).1 = Q₁ x
            simp
          · apply LinearEquiv.ext; intro y
            change (((splitEquiv hkn).symm.trans
              (((splitEquiv hkn).trans ((Q₁.prodCongr Q₂).trans ((splitEquiv hkn).symm.trans P₀))).trans
                (P₀.symm.trans (splitEquiv hkn)))) (0, y)).2 = Q₂ y
            simp
        right_inv := fun ⟨⟨P, ⟨g, hg⟩, h⟩, hΦ⟩ => by
          have hfeq : assembleEnd hkn P g h = f := congrArg Subtype.val hΦ
          let Q : (V k × V (n - k)) ≃ₗ[F2] (V k × V (n - k)) :=
            (splitEquiv hkn).symm.trans (P.trans (P₀.symm.trans (splitEquiv hkn)))
          have hQ_ker : ∀ x : V k, (Q (x, 0)).2 = 0 := by
            intro x
            have hx : P ((splitEquiv hkn).symm (x, 0)) ∈ K := by
              rw [show K = LinearMap.ker ((assembleEnd hkn P g h) ^ n) by rw [hfeq]]
              rw [ker_assembleEnd_pow hkn P g hg h]
              exact ⟨(x, 0), by simp, rfl⟩
            have hx' : P ((splitEquiv hkn).symm (x, 0)) ∈
                Submodule.map (P₀.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap)
                  (LinearMap.ker (LinearMap.snd F2 (V k) (V (n - k)))) := by
              rw [← ker_assembleEnd_pow hkn P₀ g₀ hg₀ h₀, hP₀_eq]
              exact hx
            rcases hx' with ⟨⟨x', y'⟩, hy', hxy⟩
            change y' = 0 at hy'
            subst hy'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hxy
            have hQeq : Q (x, 0) = (x', 0) := by
              simp only [Q, LinearEquiv.trans_apply]
              rw [← hxy]
              simp
            rw [hQeq]
          have hQ_rng : ∀ y : V (n - k), (Q (0, y)).1 = 0 := by
            intro y
            have hy : P ((splitEquiv hkn).symm (0, y)) ∈ I := by
              rw [show I = LinearMap.range ((assembleEnd hkn P g h) ^ n) by rw [hfeq]]
              rw [range_assembleEnd_pow hkn P g hg h]
              exact ⟨(0, y), by simp, rfl⟩
            have hy' : P ((splitEquiv hkn).symm (0, y)) ∈
                Submodule.map (P₀.toLinearMap ∘ₗ (splitEquiv hkn).symm.toLinearMap)
                  (LinearMap.ker (LinearMap.fst F2 (V k) (V (n - k)))) := by
              rw [← range_assembleEnd_pow hkn P₀ g₀ hg₀ h₀, hP₀_eq]
              exact hy
            rcases hy' with ⟨⟨x', y'⟩, hx', hxy⟩
            change x' = 0 at hx'
            subst hx'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hxy
            have hQeq : Q (0, y) = (0, y') := by
              simp only [Q, LinearEquiv.trans_apply]
              rw [← hxy]
              simp
            rw [hQeq]
          have hQ_split : ∀ (x : V k) (y : V (n - k)),
              Q (x, y) = ((Q (x, 0)).1, (Q (0, y)).2) := by
            intro x y
            have hadd : (x, y) = (x, (0 : V (n - k))) + ((0 : V k), y) := by ext <;> simp
            rw [hadd, map_add]
            ext
            · simp [hQ_rng]
            · simp [hQ_ker]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · apply LinearEquiv.ext; intro v
            change P₀ ((splitEquiv hkn).symm
              ((Q ((splitEquiv hkn v).1, 0)).1, (Q (0, (splitEquiv hkn v).2)).2)) = P v
            rw [← hQ_split]
            simp [Q]
          · apply Subtype.ext
            apply LinearMap.ext; intro x
            have hP_eq : P ((splitEquiv hkn).symm (x, 0)) = P₀ ((splitEquiv hkn).symm (Q (x, 0))) := by
              simp [Q]
            have h1 := congrArg (fun M : Module.End F2 (V n) => M (P ((splitEquiv hkn).symm (x, 0))))
              (hfeq.trans hP₀_eq.symm)
            rw [assembleEnd_apply] at h1
            rw [hP_eq, hQ_split x 0] at h1
            simp only [map_zero] at h1
            rw [assembleEnd_apply] at h1
            have h2 := congrArg (fun v => (splitEquiv hkn (P₀.symm v)).1) h1
            simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h2
            have h3 : (Q (g x, 0)).1 = g₀ (Q (x, 0)).1 := by
              have : (splitEquiv hkn (P₀.symm (P ((splitEquiv hkn).symm (g x, 0))))).1 =
                  (Q (g x, 0)).1 := rfl
              rw [← this]
              convert h2 using 2
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
            exact (LinearEquiv.symm_apply_eq _).mpr h3.symm
          · apply LinearEquiv.ext; intro y
            have hP_eq : P ((splitEquiv hkn).symm (0, y)) = P₀ ((splitEquiv hkn).symm (Q (0, y))) := by
              simp [Q]
            have h1 := congrArg (fun M : Module.End F2 (V n) => M (P ((splitEquiv hkn).symm (0, y))))
              (hfeq.trans hP₀_eq.symm)
            rw [assembleEnd_apply] at h1
            rw [hP_eq, hQ_split 0 y] at h1
            simp only [map_zero] at h1
            rw [assembleEnd_apply] at h1
            have h2 := congrArg (fun v => (splitEquiv hkn (P₀.symm v)).2) h1
            simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h2
            have h3 : (Q (0, h y)).2 = h₀ (Q (0, y)).2 := by
              have : (splitEquiv hkn (P₀.symm (P ((splitEquiv hkn).symm (0, h y))))).2 =
                  (Q (0, h y)).2 := rfl
              rw [← this]
              convert h2 using 2
            simp only [LinearEquiv.trans_apply]
            exact (LinearEquiv.symm_apply_eq _).mpr h3.symm }
    rw [← Nat.card_congr e_fib, Nat.card_prod]
    rfl
  let _ : Fintype (Module.End F2 (V n)) := Fintype.ofEquiv _ Matrix.toLin'.toEquiv
  let _ : Fintype (Module.End F2 (V k)) := Fintype.ofEquiv _ Matrix.toLin'.toEquiv
  let _ : Fintype (Module.End F2 (V (n - k))) := Fintype.ofEquiv _ Matrix.toLin'.toEquiv
  have : Finite (V n ≃ₗ[F2] V n) :=
    Finite.of_injective LinearEquiv.toLinearMap LinearEquiv.toLinearMap_injective
  have : Finite (V (n - k) ≃ₗ[F2] V (n - k)) :=
    Finite.of_injective LinearEquiv.toLinearMap LinearEquiv.toLinearMap_injective
  let _ : Fintype (V n ≃ₗ[F2] V n) := Fintype.ofFinite _
  let _ : Fintype (V (n - k) ≃ₗ[F2] V (n - k)) := Fintype.ofFinite _
  have hS_card : Nat.card S = GL_card n * Nil_card k * GL_card (n - k) := by
    simp only [S, Nat.card_prod, GL_card, Nil_card, mul_assoc]
  have hS_fib : Nat.card S = fit_card n k * (GL_card k * GL_card (n - k)) := by
    let e_sig : S ≃ Σ t : T, {s : S // Φ s = t} :=
      { toFun := fun s => ⟨Φ s, ⟨s, rfl⟩⟩
        invFun := fun ⟨_, ⟨s, _⟩⟩ => s
        left_inv := fun _ => rfl
        right_inv := fun ⟨t, ⟨s, hs⟩⟩ => by subst hs; rfl }
    rw [Nat.card_congr e_sig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  have hpos : 0 < GL_card (n - k) := GL_card_pos (n - k)
  have hmul : fit_card n k * GL_card k * GL_card (n - k) = GL_card n * Nil_card k * GL_card (n - k) := by
    rw [mul_assoc, ← hS_fib, hS_card]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-! ### Part 4: Total count and Fine-Herstein theorem -/

lemma sum_fit_card (n : ℕ) :
    ∑ k ∈ range (n + 1), fit_card n k = 2 ^ (n * n) := by
  let _ : Fintype (Module.End F2 (V n)) := Fintype.ofEquiv _ Matrix.toLin'.toEquiv
  let e : Module.End F2 (V n) ≃
      Σ k : Fin (n + 1),
        {f : Module.End F2 (V n) // Module.finrank F2 (LinearMap.ker (f ^ n)) = k.1} :=
    { toFun := fun f =>
        ⟨⟨Module.finrank F2 (LinearMap.ker (f ^ n)),
          Nat.lt_succ_of_le (by
            have h := Submodule.finrank_le (LinearMap.ker (f ^ n))
            simpa [V] using h)⟩,
         ⟨f, rfl⟩⟩
      invFun := fun ⟨_, ⟨f, _⟩⟩ => f
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨k, hk⟩, ⟨f, hf⟩⟩ => by
        dsimp only
        change Module.finrank F2 (LinearMap.ker (f ^ n)) = k at hf
        subst hf
        rfl }
  have hcard : Nat.card (Module.End F2 (V n)) = 2 ^ (n * n) := by
    rw [Nat.card_congr (Matrix.toLin'.symm.toEquiv)]
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  rw [← hcard, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun k => Fintype.card {f : Module.End F2 (V n) //
    Module.finrank F2 (LinearMap.ker (f ^ n)) = k}) (n + 1)]
  apply Finset.sum_congr rfl
  intro k _
  rw [fit_card, Nat.card_eq_fintype_card]

lemma sum_nil_div_GL (n : ℕ) :
    ∑ k ∈ range (n + 1), (Nil_card k : ℝ) / (GL_card k : ℝ) =
      (2 : ℝ) ^ (n * n) / (GL_card n : ℝ) := by
  have hGLn : (GL_card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (GL_card_pos n))
  rw [eq_div_iff hGLn, Finset.sum_mul]
  have hterm : ∀ k ∈ range (n + 1),
      (Nil_card k : ℝ) / (GL_card k : ℝ) * (GL_card n : ℝ) = (fit_card n k : ℝ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hGLk : (GL_card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (GL_card_pos k))
    have h := congrArg (Nat.cast (R := ℝ)) (fit_card_mul_GL_card hkn)
    push_cast at h
    rw [div_mul_eq_mul_div, div_eq_iff hGLk]
    linarith
  rw [Finset.sum_congr rfl hterm]
  have hsum := congrArg (Nat.cast (R := ℝ)) (sum_fit_card n)
  push_cast at hsum
  exact hsum

lemma nil_card_eq (k : ℕ) : (Nil_card k : ℝ) = (2 : ℝ) ^ (k * k - k) := by
  cases k with
  | zero =>
    have h := sum_nil_div_GL 0
    simp only [mul_zero, pow_zero] at h
    have hGL0 : GL_card 0 = 1 := by simp [GL_card_eq_prod]
    simp [hGL0] at h
    simpa using h
  | succ n =>
    have h1 := sum_nil_div_GL (n + 1)
    have h0 := sum_nil_div_GL n
    rw [Finset.sum_range_succ, h0] at h1
    have hGLn : (GL_card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (GL_card_pos n))
    have hGLs : (GL_card (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (GL_card_pos (n + 1)))
    have hrec : (GL_card (n + 1) : ℝ) = (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) * (GL_card n : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (GL_card_succ n)
      push_cast at h
      have hsub : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        push_cast; rfl
      rw [hsub] at h
      exact h
    have hexp : (n + 1) * (n + 1) - (n + 1) = n * n + n := by
      have hsq : (n + 1) * (n + 1) = n * n + n + (n + 1) := by ring
      omega
    rw [hexp]
    have h2 : (Nil_card (n + 1) : ℝ) / (GL_card (n + 1) : ℝ) =
        (2 : ℝ) ^ ((n + 1) * (n + 1)) / (GL_card (n + 1) : ℝ) -
        (2 : ℝ) ^ (n * n) / (GL_card n : ℝ) := by linarith
    have hmul : (Nil_card (n + 1) : ℝ) =
        (2 : ℝ) ^ ((n + 1) * (n + 1)) - (2 : ℝ) ^ (n * n) / (GL_card n : ℝ) * (GL_card (n + 1) : ℝ) := by
      have h3 := congrArg (· * (GL_card (n + 1) : ℝ)) h2
      rw [div_mul_cancel₀ _ hGLs, sub_mul, div_mul_cancel₀ _ hGLs] at h3
      exact h3
    rw [hmul, hrec]
    have hpow1 : (2 : ℝ) ^ ((n + 1) * (n + 1)) = (2 : ℝ) ^ (n * n + n) * (2 : ℝ) ^ (n + 1) := by
      rw [← pow_add]; congr 1; ring
    have hpow2 : (2 : ℝ) ^ (n * n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n * n + n) := by
      rw [← pow_add]
    have hcancel : (2 : ℝ) ^ (n * n) / (GL_card n : ℝ) *
        ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) * (GL_card n : ℝ)) =
        (2 : ℝ) ^ (n * n) * (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) := by
      field_simp
    rw [hcancel, hpow1, hpow2]
    ring

/-! ### Part 5: Conjunct 1 (exact finite formula) -/

lemma probability_eq_fit_card (n k : ℕ) :
    probability n k = (fit_card n k : ℝ) / (2 : ℝ) ^ (n * n) := by
  unfold probability fit_card
  congr 2
  let e : {A : Matrix (Fin n) (Fin n) F2 // Module.finrank F2 (LinearMap.ker (Matrix.toLin' (A ^ n))) = k} ≃
      {f : Module.End F2 (V n) // Module.finrank F2 (LinearMap.ker (f ^ n)) = k} :=
    { toFun := fun ⟨A, hA⟩ => ⟨Matrix.toLin' A, by
        have hpow : Matrix.toLin' (A ^ n) = (Matrix.toLin' A) ^ n :=
          map_pow Matrix.toLinAlgEquiv' A n
        rwa [← hpow]⟩
      invFun := fun ⟨f, hf⟩ => ⟨Matrix.toLin'.symm f, by
        have hpow : Matrix.toLin' ((Matrix.toLin'.symm f) ^ n) = f ^ n := by
          have h1 : Matrix.toLin' ((Matrix.toLin'.symm f) ^ n) =
              (Matrix.toLin' (Matrix.toLin'.symm f)) ^ n :=
            map_pow Matrix.toLinAlgEquiv' (Matrix.toLin'.symm f) n
          rw [h1, LinearEquiv.apply_symm_apply]
        rwa [hpow]⟩
      left_inv := fun ⟨A, _⟩ => by ext i j; simp
      right_inv := fun ⟨f, _⟩ => by ext v i; simp }
  exact Nat.card_congr e

theorem conjunct1 :
    ∀ n k : ℕ, k ≤ n →
      probability n k = ratio k * (∏ j ∈ range n, (1 - 1 / (2 : ℝ) ^ (j + 1))) := by
  intro n k hkn
  rw [probability_eq_fit_card, ← GL_card_div_pow n]
  have hGLk : (GL_card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (GL_card_pos k))
  have hfit : (fit_card n k : ℝ) = (GL_card n : ℝ) * (Nil_card k : ℝ) / (GL_card k : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (fit_card_mul_GL_card hkn)
    push_cast at h
    rw [eq_div_iff hGLk]
    exact h
  rw [hfit, nil_card_eq k]
  have hq : (GL_card k : ℝ) = (2 : ℝ) ^ (k.choose 2) * (qfactorial k : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (GL_card_eq_qfactorial k)
    push_cast at h
    exact h
  have hq_ne : (qfactorial k : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact hGLk hq
  have hexp : k * k - k = k.choose 2 + k.choose 2 := by
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩
      exact Nat.mul_div_cancel' heven
    have hsub : k * (k - 1) = k * k - k := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hq, hexp, pow_add]
  unfold ratio
  field_simp

/-! ### Part 6: Conjunct 2 (convergence to `ratio k * productLimit 1`) -/

lemma multipliable_one_sub_div_pow (c : ℝ) :
    Multipliable (fun j : ℕ => 1 - c / (2 : ℝ) ^ (j + 1)) := by
  have hsum : Summable (fun j : ℕ => -c / (2 : ℝ) ^ (j + 1)) := by
    have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h := hgeom.mul_left (-c / 2)
    refine h.congr fun j => ?_
    rw [one_div, inv_pow, pow_succ']
    field_simp
  have hm := Real.multipliable_one_add_of_summable hsum
  refine hm.congr fun j => ?_
  ring

lemma tendsto_prod_productLimit (c : ℝ) :
    Tendsto (fun n => ∏ j ∈ range n, (1 - c / (2 : ℝ) ^ (j + 1))) atTop (𝓝 (productLimit c)) := by
  exact (multipliable_one_sub_div_pow c).hasProd.tendsto_prod_nat

theorem conjunct2 :
    ∀ k : ℕ, Tendsto (fun n => probability n k) atTop (𝓝 (ratio k * productLimit 1)) := by
  intro k
  have hlim : Tendsto (fun n => ratio k * ∏ j ∈ range n, (1 - 1 / (2 : ℝ) ^ (j + 1)))
      atTop (𝓝 (ratio k * productLimit 1)) :=
    (tendsto_prod_productLimit 1).const_mul (ratio k)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (conjunct1 n k hn).symm

/-! ### Part 7: Conjunct 3 (disproof at `k = 4`) -/

lemma ratio_four : ratio 4 = 64 / 315 := by
  unfold ratio qfactorial
  norm_num [Finset.prod_range_succ, Nat.choose]

lemma productLimit_one_le_half : productLimit 1 ≤ 1 / 2 := by
  refine le_of_tendsto (tendsto_prod_productLimit 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.prod_range_succ']
  have htail : ∏ x ∈ range m, (1 - 1 / (2 : ℝ) ^ (x + 1 + 1)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro x _
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (x + 1 + 1) := one_le_pow₀ (by norm_num)
      have h2 : 1 / (2 : ℝ) ^ (x + 1 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact h1
      linarith
    · intro x _
      have hpos : 0 ≤ 1 / (2 : ℝ) ^ (x + 1 + 1) := by positivity
      linarith
  have h0 : (1 : ℝ) - 1 / (2 : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
  rw [h0]
  nlinarith

lemma prod_one_sub_ge_one_sub_sum (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    ∀ n : ℕ, 1 - ∑ j ∈ range n, a j ≤ ∏ j ∈ range n, (1 - a j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have ih := prod_one_sub_ge_one_sub_sum a ha0 ha1 n
    have hsum_nonneg : 0 ≤ ∑ j ∈ range n, a j := Finset.sum_nonneg fun j _ => ha0 j
    have han0 : 0 ≤ a n := ha0 n
    have han1 : 0 ≤ 1 - a n := by linarith [ha1 n]
    have hmul : (1 - ∑ j ∈ range n, a j) * (1 - a n) ≤
        (∏ j ∈ range n, (1 - a j)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih han1
    nlinarith

lemma sum_inv_two_pow_le_one (n : ℕ) :
    ∑ j ∈ range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    simp only [one_div, inv_pow]
    field_simp
    ring

lemma productLimit_ratio_four_ge : 251 / 315 ≤ productLimit (ratio 4) := by
  refine ge_of_tendsto (tendsto_prod_productLimit (ratio 4)) ?_
  filter_upwards with n
  have ha0 : ∀ j : ℕ, 0 ≤ ratio 4 / (2 : ℝ) ^ (j + 1) := by
    intro j; rw [ratio_four]; positivity
  have ha1 : ∀ j : ℕ, ratio 4 / (2 : ℝ) ^ (j + 1) ≤ 1 := by
    intro j
    rw [ratio_four]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have h3 : (64 / 315 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 64 / 315 :=
      div_le_self (by norm_num) h2
    linarith
  have hbern := prod_one_sub_ge_one_sub_sum (fun j => ratio 4 / (2 : ℝ) ^ (j + 1)) ha0 ha1 n
  have hsum : ∑ j ∈ range n, ratio 4 / (2 : ℝ) ^ (j + 1) ≤ 64 / 315 := by
    have hpull : ∑ j ∈ range n, ratio 4 / (2 : ℝ) ^ (j + 1) =
        ratio 4 * ∑ j ∈ range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hpull, sum_inv_two_pow_le_one, ratio_four]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  linarith

theorem conjunct3 :
    ¬ Tendsto (fun n => probability n 4) atTop (𝓝 (productLimit (ratio 4))) := by
  intro h
  have heq : ratio 4 * productLimit 1 = productLimit (ratio 4) :=
    tendsto_nhds_unique (conjunct2 4) h
  have hup : ratio 4 * productLimit 1 ≤ 32 / 315 := by
    rw [ratio_four]
    linarith [productLimit_one_le_half]
  have hlo : 251 / 315 ≤ productLimit (ratio 4) := productLimit_ratio_four_ge
  linarith

end

end OMA.A385355Proof

open OMA.A385355Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a385355.main :=
  ⟨conjunct1, conjunct2, conjunct3⟩
