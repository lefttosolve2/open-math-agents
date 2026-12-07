import OMAStatements.S_mo_134030
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Disproof of MathOverflow 134030

We refute the statement for the second-countable, locally compact, Hausdorff, etale
Higson-Lafforgue-Skandalis group bundle `G = (⊔_{n ∈ ℕ} SL₂(ℤ/(2n + 3)ℤ)) ⊔ F₂` associated
with the Sanov embedding `F₂ ↪ SL₂(ℤ)`.

1. Using Kesten's spectral gap for the lazy symmetric random walk operator `walkOp` on
   `ℓ²(F₂)` (`0 ≤ walkOp_∞ ≤ 15/16`) together with trivial-representation fixed unit vectors on
   every finite fiber `ℓ²(SL₂(ℤ/(2n + 3)ℤ))`, Weierstrass polynomial approximation to
   `t ↦ max(0, 16 t - 15)` on `[0, 1]` yields a ghost element `b ∈ C*_red(G)` with `b_∞ = 0`
   and `‖b_n‖ ≥ 1` for all `n ∈ ℕ`.
2. Since `j(b)` is continuous on `G` and vanishes on `G_∞`, `j(b)(n, π_n(w)) → 0` as `n → ∞`
   for every `w ∈ F₂`. Enumerating `F₂` and choosing cutoffs `N_r` that separate distinct
   words modulo `2n + 3` while enforcing `|j(b)(n, π_n(w_r))| ≤ 2^{-(r + 3)}` for `n ≥ N_r`,
   we construct tail-supported operators `d_r ∈ C*_red(G)` with `‖d_r‖ ≤ 2^{-(r + 3)}` whose
   sum `d = ∑' r, d_r ∈ C*_red(G)` satisfies `‖d‖ ≤ 1/4` and cancels `j(b)` on an open
   bisection neighborhood of every point of `G_∞`.
3. For `a = b - d ∈ C*_red(G)`, the open support `{γ ∈ G | j(a)(γ) ≠ 0}` is already closed
   (clopen) in `G` and disjoint from `G_∞`, so `supp(a) = closure {γ | j(a)(γ) ≠ 0} ⊆ G_ℕ`.
   Any `s ∈ C_c(G)` with `supp(s) ⊆ supp(a)` is compactly supported in finitely many finite
   fibers, so for a fiber index `M` beyond that finite set we have `λ(s)_M = 0` and
   `‖a - λ(s)‖_red ≥ ‖b_M‖ - ‖d_M‖ ≥ 1 - 1/4 = 3/4 > 1/2`.
-/

namespace MO134030

open Filter Metric Set Topology
open OMA.S_mo_134030

/-! ### Section 1: Residual finiteness of `F₂` via Sanov matrices in `SL₂(ℤ)` -/

private abbrev F2 : Type := FreeGroup (Fin 2)

private abbrev FinGrp (n : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 * n + 3))

private instance finGrpNeZero (n : ℕ) : NeZero (2 * n + 3) :=
  ⟨by omega⟩

private def sanovGen (i : Fin 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  if i = 0 then
    ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩
  else
    ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

private def sanovHom : F2 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift sanovGen

/-- Compressing a word in `Fin 2 × Bool` into maximal non-cancelling blocks `(i, k)` (`k : ℤ`). -/
private def compressRuns : List (Fin 2 × Bool) → List (Fin 2 × ℤ)
  | [] => []
  | (i, b) :: tl =>
    let s : ℤ := if b then 1 else -1
    match compressRuns tl with
    | [] => [(i, s)]
    | (j, k) :: rest => if i = j then (j, k + s) :: rest else (i, s) :: (j, k) :: rest

private def evalRuns : List (Fin 2 × ℤ) → ℤ × ℤ → ℤ × ℤ
  | [], v => v
  | (i, k) :: rest, v =>
    let u := evalRuns rest v
    if i = 0 then (u.1 + 2 * k * u.2, u.2) else (u.1, 2 * k * u.1 + u.2)

private lemma sanov_vec_step (i : Fin 2) (b : Bool) (M : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    let N := (if b then (sanovGen i).1 else ((sanovGen i)⁻¹).1) * M
    let u := (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
    let s : ℤ := if b then 1 else -1
    (N 0 0 * v.1 + N 0 1 * v.2, N 1 0 * v.1 + N 1 1 * v.2) =
      if i = 0 then (u.1 + 2 * s * u.2, u.2) else (u.1, 2 * s * u.1 + u.2) := by
  have hinv0 : ((sanovGen 0)⁻¹).1 = !![1, -2; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext a c; fin_cases a <;> fin_cases c <;> simp [sanovGen]
  have hinv1 : ((sanovGen 1)⁻¹).1 = !![1, 0; -2, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext a c; fin_cases a <;> fin_cases c <;> simp [sanovGen]
  fin_cases i <;> cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hinv0, Fin.zero_eta, Fin.isValue]
    ext <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  · simp only [↓reduceIte, sanovGen, Fin.zero_eta, Fin.isValue]
    ext <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  · simp only [Bool.false_eq_true, ↓reduceIte, hinv1, Fin.mk_one, Fin.isValue, one_ne_zero]
    ext <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  · simp only [↓reduceIte, sanovGen, Fin.mk_one, Fin.isValue, one_ne_zero]
    ext <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma evalRuns_compress (L : List (Fin 2 × Bool)) (v : ℤ × ℤ) :
    let M := (sanovHom (FreeGroup.mk L)).1
    (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) =
      evalRuns (compressRuns L) v := by
  induction L with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
    simp [h1, compressRuns, evalRuns]
  | cons hd tl ih =>
    obtain ⟨i, b⟩ := hd
    have hmk : FreeGroup.mk ((i, b) :: tl) =
        (if b then FreeGroup.of i else (FreeGroup.of i)⁻¹) * FreeGroup.mk tl := by
      cases b <;> rfl
    have hM : (sanovHom (FreeGroup.mk ((i, b) :: tl))).1 =
        (if b then (sanovGen i).1 else ((sanovGen i)⁻¹).1) * (sanovHom (FreeGroup.mk tl)).1 := by
      rw [hmk, map_mul, Matrix.SpecialLinearGroup.coe_mul]
      cases b <;> simp [sanovHom]
    have hst := sanov_vec_step i b (sanovHom (FreeGroup.mk tl)).1 v
    dsimp only at hst ih ⊢
    have ih1 : (sanovHom (FreeGroup.mk tl)).1 0 0 * v.1 +
        (sanovHom (FreeGroup.mk tl)).1 0 1 * v.2 = (evalRuns (compressRuns tl) v).1 :=
      congr_arg Prod.fst ih
    have ih2 : (sanovHom (FreeGroup.mk tl)).1 1 0 * v.1 +
        (sanovHom (FreeGroup.mk tl)).1 1 1 * v.2 = (evalRuns (compressRuns tl) v).2 :=
      congr_arg Prod.snd ih
    rw [hM, hst, ih1, ih2]
    let s : ℤ := if b then 1 else -1
    change (if i = 0 then ((evalRuns (compressRuns tl) v).1 + 2 * s *
        (evalRuns (compressRuns tl) v).2, (evalRuns (compressRuns tl) v).2)
      else ((evalRuns (compressRuns tl) v).1, 2 * s * (evalRuns (compressRuns tl) v).1 +
        (evalRuns (compressRuns tl) v).2)) = evalRuns (compressRuns ((i, b) :: tl)) v
    simp only [compressRuns]
    cases hcr : compressRuns tl with
    | nil => simp [evalRuns, s]
    | cons p rest =>
      obtain ⟨j, k⟩ := p
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, evalRuns]
        fin_cases i <;> (simp; ring)
      · simp [hij, evalRuns, s]

/-- If a word `L` is reduced (no adjacent `(i, b), (i, !b)`), then `compressRuns L` alternates
generators and every exponent has the same sign as the leading letter (in particular is `≠ 0`). -/
private lemma compressRuns_spec :
    ∀ (L : List (Fin 2 × Bool)),
      List.IsChain (fun a c : Fin 2 × Bool => ¬ (a.1 = c.1 ∧ (!a.2) = c.2)) L →
      (∀ p ∈ compressRuns L, p.2 ≠ 0) ∧
      List.IsChain (fun p q : Fin 2 × ℤ => p.1 ≠ q.1) (compressRuns L) ∧
      (∀ (hd : Fin 2 × Bool), L.head? = some hd →
        ∃ (k : ℤ) (rest : List (Fin 2 × ℤ)),
          compressRuns L = (hd.1, k) :: rest ∧ (if hd.2 then 0 < k else k < 0))
  | [], _ => ⟨by simp [compressRuns], by simp [compressRuns], by simp⟩
  | [(i, b)], _ => by
    refine ⟨?_, by simp [compressRuns], ?_⟩
    · intro p hp
      simp only [compressRuns, List.mem_singleton] at hp
      rw [hp]; cases b <;> norm_num
    · intro hd hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      rw [← hhd]
      refine ⟨if b then 1 else -1, [], rfl, ?_⟩
      cases b <;> norm_num
  | (i, b) :: (i', b') :: tl, hch => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hadj, htl⟩ := hch
    obtain ⟨hnz, halt, hhead⟩ := compressRuns_spec ((i', b') :: tl) htl
    obtain ⟨k, rest, hcr, hksign⟩ := hhead (i', b') rfl
    dsimp only at hcr hksign
    by_cases hii : i = i'
    · subst hii
      have hbb : b = b' := by cases b <;> cases b' <;> simp at hadj ⊢
      subst hbb
      let s : ℤ := if b then 1 else -1
      have hcr2 : compressRuns ((i, b) :: (i, b) :: tl) = (i, k + s) :: rest := by
        rw [compressRuns, hcr]; simp [s]
      have hsign2 : if b then 0 < k + s else k + s < 0 := by
        cases b <;> simp [s] at hksign ⊢ <;> omega
      have hknz : k + s ≠ 0 := by cases b <;> simp at hsign2 <;> omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hcr2]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hknz
        · exact hnz p (hcr ▸ List.mem_cons_of_mem _ hrest)
      · rw [hcr2]
        rw [hcr] at halt
        cases rest with
        | nil => simp
        | cons q rs =>
          rw [List.isChain_cons_cons] at halt ⊢
          exact halt
      · intro hd hhd
        have heq : (i, b) = hd := Option.some.inj (by simpa using hhd)
        rw [← heq]
        exact ⟨k + s, rest, hcr2, hsign2⟩
    · let s : ℤ := if b then 1 else -1
      have hcr2 : compressRuns ((i, b) :: (i', b') :: tl) = (i, s) :: (i', k) :: rest := by
        rw [compressRuns, hcr]; simp [hii, s]
      have hsnz : s ≠ 0 := by cases b <;> simp [s]
      refine ⟨?_, ?_, ?_⟩
      · rw [hcr2]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hsnz
        · exact hnz p (hcr ▸ hrest)
      · rw [hcr2, List.isChain_cons_cons]
        exact ⟨hii, hcr ▸ halt⟩
      · intro hd hhd
        have heq : (i, b) = hd := Option.some.inj (by simpa using hhd)
        subst heq
        exact ⟨s, (i', k) :: rest, hcr2, by cases b <;> simp [s]⟩

private lemma pingpong_step {x y k : ℤ} (hk : k ≠ 0) (hxy : |x| < |y|) :
    |y| < |x + 2 * k * y| := by
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  have hmul : 2 * |y| ≤ |2 * k * y| := by
    rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 from rfl]
    nlinarith [abs_nonneg y]
  have htri : |2 * k * y| ≤ |x + 2 * k * y| + |x| := by
    have h := abs_add_le (x + 2 * k * y) (-x)
    have heq : x + 2 * k * y + -x = 2 * k * y := by ring
    rwa [heq, abs_neg] at h
  omega

private lemma evalRuns_pingpong :
    ∀ (R : List (Fin 2 × ℤ)), R ≠ [] →
      (∀ p ∈ R, p.2 ≠ 0) →
      List.IsChain (fun p q : Fin 2 × ℤ => p.1 ≠ q.1) R →
      ∀ p₀ : Fin 2 × ℤ, R.head? = some p₀ →
        let v := evalRuns R (1, 0)
        let w := evalRuns R (0, 1)
        (if p₀.1 = 0 then (|v.2| < |v.1| ∧ 1 < |v.1|) ∨ (|w.2| < |w.1| ∧ 1 < |w.1|)
         else (|v.1| < |v.2| ∧ 1 < |v.2|) ∨ (|w.1| < |w.2| ∧ 1 < |w.2|))
  | [], hne, _, _, _, _ => absurd rfl hne
  | [(i, k)], _, hnz, _, p₀, hp₀ => by
    have hp : (i, k) = p₀ := Option.some.inj (by simpa using hp₀)
    subst hp
    have hk1 : 1 ≤ |k| := Int.one_le_abs (hnz (i, k) (List.mem_singleton_self _))
    have h2k : 1 < |2 * k| := by rw [abs_mul, show |(2 : ℤ)| = 2 from rfl]; omega
    fin_cases i
    · simp only [evalRuns, Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, zero_add, abs_one]
      exact Or.inr ⟨h2k, h2k⟩
    · simp only [evalRuns, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, add_zero,
        abs_one]
      exact Or.inl ⟨h2k, h2k⟩
  | (i, k) :: (j, m) :: rest, _, hnz, hch, p₀, hp₀ => by
    have hp : (i, k) = p₀ := Option.some.inj (by simpa using hp₀)
    subst hp
    rw [List.isChain_cons_cons] at hch
    have hk : k ≠ 0 := hnz (i, k) (List.mem_cons_self ..)
    have hrec := evalRuns_pingpong ((j, m) :: rest) (List.cons_ne_nil _ _)
      (fun p hp => hnz p (List.mem_cons_of_mem _ hp)) hch.2 (j, m) rfl
    dsimp only [evalRuns] at hrec ⊢
    have hij : i ≠ j := hch.1
    have lift : ∀ {x y : ℤ}, |x| < |y| ∧ 1 < |y| → |y| < |x + 2 * k * y| ∧ 1 < |x + 2 * k * y| :=
      fun ⟨h1, h2⟩ => ⟨pingpong_step hk h1, lt_trans h2 (pingpong_step hk h1)⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at hrec
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact hrec.imp lift lift
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta] at hrec ⊢
      have hcomm : ∀ a c : ℤ, 2 * k * a + c = c + 2 * k * a := fun a c => add_comm _ _
      simp only [hcomm]
      exact hrec.imp lift lift
    · exact absurd rfl hij

private lemma sanovHom_injective : Function.Injective sanovHom := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  let L : List (Fin 2 × Bool) := FreeGroup.toWord w
  have hLne : L ≠ [] := fun h0 => hne (by
    rw [← FreeGroup.mk_toWord (x := w)]
    change FreeGroup.mk L = 1
    rw [h0]; rfl)
  have hch : List.IsChain (fun a c : Fin 2 × Bool => ¬ (a.1 = c.1 ∧ (!a.2) = c.2)) L := by
    have hr : List.IsChain (fun a c : Fin 2 × Bool => a.1 = c.1 → a.2 = c.2) L :=
      FreeGroup.isReduced_toWord (x := w)
    exact hr.imp fun a c h ⟨h1, h2⟩ => by have := h h1; cases a.2 <;> cases c.2 <;> simp_all
  cases hL : L with
  | nil => exact hLne hL
  | cons hd tl =>
    obtain ⟨hnz, halt, hhead⟩ := compressRuns_spec (hd :: tl) (hL ▸ hch)
    obtain ⟨k, rest, hcr, _⟩ := hhead hd rfl
    have hRne : compressRuns (hd :: tl) ≠ [] := by rw [hcr]; exact List.cons_ne_nil _ _
    have hpp := evalRuns_pingpong (compressRuns (hd :: tl)) hRne hnz halt (hd.1, k)
      (by rw [hcr]; rfl)
    have hmk : FreeGroup.mk (hd :: tl) = w := by
      rw [← hL]; exact FreeGroup.mk_toWord
    have hv : evalRuns (compressRuns (hd :: tl)) (1, 0) = (1, 0) := by
      have h := evalRuns_compress (hd :: tl) (1, 0)
      dsimp only at h; rw [hmk, hw] at h; simpa using h.symm
    have hw2 : evalRuns (compressRuns (hd :: tl)) (0, 1) = (0, 1) := by
      have h := evalRuns_compress (hd :: tl) (0, 1)
      dsimp only at h; rw [hmk, hw] at h; simpa using h.symm
    dsimp only at hpp
    rw [hv, hw2] at hpp
    by_cases h0 : hd.1 = 0
    · rw [if_pos h0] at hpp; norm_num at hpp
    · rw [if_neg h0] at hpp; norm_num at hpp

/-- Finite quotient homomorphisms `π_n : F₂ → SL₂(ℤ / (2n + 3)ℤ)`. -/
private def projHom (n : ℕ) : F2 →* FinGrp n :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 * n + 3)))).comp sanovHom

/-- Residual finiteness: distinct elements of `F₂` have distinct images in `FinGrp n` for all
sufficiently large `n`. -/
private lemma eventually_projHom_ne {w₁ w₂ : F2} (hne : w₁ ≠ w₂) :
    ∃ N : ℕ, ∀ n ≥ N, projHom n w₁ ≠ projHom n w₂ := by
  have hM : sanovHom (w₁ * w₂⁻¹) ≠ 1 := fun h1 =>
    hne (mul_inv_eq_one.mp (sanovHom_injective (h1.trans (map_one sanovHom).symm)))
  have hex : ∃ i j : Fin 2,
      (sanovHom (w₁ * w₂⁻¹)).1 i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    by_contra hall
    push Not at hall
    exact hM (Subtype.ext (Matrix.ext hall))
  obtain ⟨i, j, hij⟩ := hex
  let d : ℤ := (sanovHom (w₁ * w₂⁻¹)).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  have hd : d ≠ 0 := sub_ne_zero.mpr hij
  refine ⟨d.natAbs, fun n hn heq => ?_⟩
  have h1 : projHom n (w₁ * w₂⁻¹) = 1 := by
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  have hentry : ((d : ℤ) : ZMod (2 * n + 3)) = 0 := by
    have h0 := congr_arg (fun M : FinGrp n => M.1 i j) h1
    simp only [projHom, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at h0
    have hone : ((1 : FinGrp n).1 i j : ZMod (2 * n + 3)) =
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (2 * n + 3)) := by
      change (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 * n + 3))) i j = _
      fin_cases i <;> fin_cases j <;> simp
    rw [hone] at h0
    dsimp only [d]
    rw [Int.cast_sub, h0, sub_self]
  have hdvd : ((2 * n + 3 : ℕ) : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d _).mp hentry
  have hle : 2 * n + 3 ≤ d.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
  omega

/-! ### Section 2: The second-countable locally compact Hausdorff etale HLS groupoid `G` -/

/-- Underlying type of the HLS group bundle `(⊔_{n ∈ ℕ} SL₂(ℤ/(2n+3)ℤ)) ⊔ F₂`. -/
private def HLS : Type :=
  (Σ n : ℕ, FinGrp n) ⊕ F2

/-- Basic compact-open bisection neighborhood `U_{w, N}` of `inr w` in `HLS`. -/
private def tailBisect (w : F2) (N : ℕ) : Set HLS :=
  {Sum.inr w} ∪ {γ : HLS | ∃ n ≥ N, γ = Sum.inl ⟨n, projHom n w⟩}

private instance instTopHLS : TopologicalSpace HLS where
  IsOpen U := ∀ w : F2, Sum.inr w ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl ⟨n, projHom n w⟩ ∈ U
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter U V hU hV w hw := by
    obtain ⟨N₁, h1⟩ := hU w hw.1
    obtain ⟨N₂, h2⟩ := hV w hw.2
    exact ⟨max N₁ N₂, fun n hn =>
      ⟨h1 n (le_trans (le_max_left _ _) hn), h2 n (le_trans (le_max_right _ _) hn)⟩⟩
  isOpen_sUnion S hS w hw := by
    obtain ⟨U, hUS, hwU⟩ := hw
    obtain ⟨N, hN⟩ := hS U hUS w hwU
    exact ⟨N, fun n hn => ⟨U, hUS, hN n hn⟩⟩

private lemma isOpen_hls_iff {U : Set HLS} :
    IsOpen U ↔ ∀ w : F2, Sum.inr w ∈ U → ∃ N : ℕ, ∀ n ≥ N, Sum.inl ⟨n, projHom n w⟩ ∈ U :=
  Iff.rfl

private lemma isOpen_singleton_inl (x : Σ n : ℕ, FinGrp n) :
    IsOpen ({Sum.inl x} : Set HLS) := by
  rw [isOpen_hls_iff]
  intro w hw
  cases Set.mem_singleton_iff.mp hw

private lemma isOpen_tailBisect (w : F2) (N : ℕ) : IsOpen (tailBisect w N) := by
  rw [isOpen_hls_iff]
  intro w' hw'
  rcases hw' with h1 | ⟨n, _, h2⟩
  · have heq : w' = w := Sum.inr.inj (Set.mem_singleton_iff.mp h1)
    subst heq
    exact ⟨N, fun n hn => Or.inr ⟨n, hn, rfl⟩⟩
  · cases h2

private lemma mem_tailBisect_self (w : F2) (N : ℕ) : Sum.inr w ∈ tailBisect w N :=
  Or.inl rfl

private lemma isCompact_tailBisect (w : F2) (N : ℕ) : IsCompact (tailBisect w N) := by
  refine isCompact_iff_finite_subcover.mpr fun U hU hcov => ?_
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (mem_tailBisect_self w N))
  obtain ⟨M, hM⟩ := isOpen_hls_iff.mp (hU i₀) w hi₀
  let rest : Set HLS := (fun n : ℕ => Sum.inl ⟨n, projHom n w⟩) '' {n : ℕ | N ≤ n ∧ n < M}
  have hrest_fin : rest.Finite :=
    ((Set.finite_lt_nat M).subset fun _ h => h.2).image _
  have hrest_sub : rest ⊆ ⋃ i, U i := fun γ hγ => by
    obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hγ
    exact hcov (Or.inr ⟨n, hn, rfl⟩)
  obtain ⟨t, ht⟩ := hrest_fin.isCompact.elim_finite_subcover U hU hrest_sub
  classical
  refine ⟨insert i₀ t, fun γ hγ => ?_⟩
  simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
  rcases hγ with h1 | ⟨n, hn, rfl⟩
  · rw [Set.mem_singleton_iff.mp h1]; exact Or.inl hi₀
  · by_cases hlt : n < M
    · exact Or.inr (ht ⟨n, ⟨hn, hlt⟩, rfl⟩)
    · exact Or.inl (hM n (Nat.le_of_not_lt hlt))

private instance instT2HLS : T2Space HLS := by
  refine ⟨fun x y hxy => ?_⟩
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      refine ⟨{Sum.inl a}, {Sum.inl b}, isOpen_singleton_inl a, isOpen_singleton_inl b,
        rfl, rfl, Set.disjoint_singleton.mpr hxy⟩
    | inr w =>
      refine ⟨{Sum.inl a}, tailBisect w (a.1 + 1), isOpen_singleton_inl a,
        isOpen_tailBisect w (a.1 + 1), rfl, mem_tailBisect_self w _,
        Set.disjoint_singleton_left.mpr ?_⟩
      rintro (h1 | ⟨n, hn, h2⟩)
      · cases h1
      · have : a.1 = n := congr_arg Sigma.fst (Sum.inl.inj h2)
        omega
  | inr w₁ =>
    cases y with
    | inl b =>
      refine ⟨tailBisect w₁ (b.1 + 1), {Sum.inl b}, isOpen_tailBisect w₁ (b.1 + 1),
        isOpen_singleton_inl b, mem_tailBisect_self w₁ _, rfl,
        Set.disjoint_singleton_right.mpr ?_⟩
      rintro (h1 | ⟨n, hn, h2⟩)
      · cases h1
      · have : b.1 = n := congr_arg Sigma.fst (Sum.inl.inj h2)
        omega
    | inr w₂ =>
      obtain ⟨N, hN⟩ := eventually_projHom_ne (fun h => hxy (congr_arg Sum.inr h))
      refine ⟨tailBisect w₁ N, tailBisect w₂ N, isOpen_tailBisect w₁ N,
        isOpen_tailBisect w₂ N, mem_tailBisect_self w₁ N, mem_tailBisect_self w₂ N,
        Set.disjoint_left.mpr fun γ h1 h2 => ?_⟩
      rcases h1 with h1 | ⟨n₁, hn₁, rfl⟩ <;> rcases h2 with h2 | ⟨n₂, _, h2⟩
      · exact hxy ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
      · rw [Set.mem_singleton_iff.mp h1] at h2; cases h2
      · cases Set.mem_singleton_iff.mp h2
      · have hsig := Sum.inl.inj h2
        have hnn : n₁ = n₂ := congr_arg Sigma.fst hsig
        subst hnn
        exact hN n₁ hn₁ (eq_of_heq (Sigma.ext_iff.mp hsig).2)

private instance instLocallyCompactHLS : LocallyCompactSpace HLS := by
  have hwlc : WeaklyLocallyCompactSpace HLS := ⟨fun x => by
    cases x with
    | inl a =>
      exact ⟨{Sum.inl a}, isCompact_singleton, (isOpen_singleton_inl a).mem_nhds rfl⟩
    | inr w =>
      exact ⟨tailBisect w 0, isCompact_tailBisect w 0,
        (isOpen_tailBisect w 0).mem_nhds (mem_tailBisect_self w 0)⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

private instance instCountableF2 : Countable F2 := by
  have hsurj : Function.Surjective (FreeGroup.mk : List (Fin 2 × Bool) → F2) :=
    fun w => ⟨FreeGroup.toWord w, FreeGroup.mk_toWord⟩
  exact hsurj.countable

private instance instSecondCountableHLS : SecondCountableTopology HLS := by
  let B : Set (Set HLS) :=
    (Set.range fun a : Σ n : ℕ, FinGrp n => ({Sum.inl a} : Set HLS)) ∪
    (Set.range fun p : F2 × ℕ => tailBisect p.1 p.2)
  have hB_cnt : B.Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U (⟨a, rfl⟩ | ⟨⟨w, N⟩, rfl⟩)
      · exact isOpen_singleton_inl a
      · exact isOpen_tailBisect w N
    · intro x U hx hU
      cases x with
      | inl a =>
        exact ⟨{Sum.inl a}, Or.inl ⟨a, rfl⟩, rfl, Set.singleton_subset_iff.mpr hx⟩
      | inr w =>
        obtain ⟨N, hN⟩ := isOpen_hls_iff.mp hU w hx
        refine ⟨tailBisect w N, Or.inr ⟨(w, N), rfl⟩, mem_tailBisect_self w N, ?_⟩
        rintro γ (h1 | ⟨n, hn, rfl⟩)
        · rw [Set.mem_singleton_iff.mp h1]; exact hx
        · exact hN n hn
  exact ⟨⟨B, hB_cnt, hB_basis.eq_generateFrom⟩⟩

/-- Group bundle operations on `HLS`. -/
private def hlsSrc : HLS → HLS
  | Sum.inl ⟨n, _⟩ => Sum.inl ⟨n, 1⟩
  | Sum.inr _ => Sum.inr 1

private def hlsMul : HLS → HLS → HLS
  | Sum.inl ⟨n₁, g⟩, Sum.inl ⟨n₂, h⟩ =>
    if hnn : n₁ = n₂ then Sum.inl ⟨n₁, g * (hnn ▸ h)⟩ else Sum.inl ⟨n₁, g⟩
  | Sum.inr w₁, Sum.inr w₂ => Sum.inr (w₁ * w₂)
  | γ, _ => γ

private lemma hlsMul_inl_same (n : ℕ) (g k : FinGrp n) :
    hlsMul (Sum.inl ⟨n, g⟩) (Sum.inl ⟨n, k⟩) = Sum.inl ⟨n, g * k⟩ :=
  dif_pos rfl

private def hlsInv : HLS → HLS
  | Sum.inl ⟨n, g⟩ => Sum.inl ⟨n, g⁻¹⟩
  | Sum.inr w => Sum.inr w⁻¹

private lemma continuous_hlsSrc : Continuous hlsSrc := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_hls_iff]
  intro w hw
  obtain ⟨N, hN⟩ := isOpen_hls_iff.mp hU 1 hw
  refine ⟨N, fun n hn => ?_⟩
  change hlsSrc (Sum.inl ⟨n, projHom n w⟩) ∈ U
  have heq : hlsSrc (Sum.inl ⟨n, projHom n w⟩) = Sum.inl ⟨n, projHom n 1⟩ := by
    rw [map_one]; rfl
  rw [heq]; exact hN n hn

private lemma continuous_hlsInv : Continuous hlsInv := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_hls_iff]
  intro w hw
  obtain ⟨N, hN⟩ := isOpen_hls_iff.mp hU w⁻¹ hw
  refine ⟨N, fun n hn => ?_⟩
  change hlsInv (Sum.inl ⟨n, projHom n w⟩) ∈ U
  have heq : hlsInv (Sum.inl ⟨n, projHom n w⟩) = Sum.inl ⟨n, projHom n w⁻¹⟩ := by
    rw [map_inv]; rfl
  rw [heq]; exact hN n hn

private lemma continuousOn_hlsMul :
    ContinuousOn (fun p : HLS × HLS => hlsMul p.1 p.2)
      {p : HLS × HLS | hlsSrc p.1 = hlsSrc p.2} := by
  intro ⟨x, y⟩ hxy
  change hlsSrc x = hlsSrc y at hxy
  rw [ContinuousWithinAt, _root_.tendsto_nhds]
  intro V hV hmem
  cases x with
  | inl a =>
    cases y with
    | inr _ => cases hxy
    | inl b =>
      refine Filter.mem_inf_of_left
        (mem_nhds_prod_iff.mpr ⟨{Sum.inl a}, (isOpen_singleton_inl a).mem_nhds rfl,
          {Sum.inl b}, (isOpen_singleton_inl b).mem_nhds rfl, ?_⟩)
      rintro ⟨x', y'⟩ ⟨hx', hy'⟩
      have hx'' : x' = Sum.inl a := hx'
      have hy'' : y' = Sum.inl b := hy'
      change hlsMul x' y' ∈ V
      rw [hx'', hy'']; exact hmem
  | inr w₁ =>
    cases y with
    | inl _ => cases hxy
    | inr w₂ =>
      obtain ⟨N, hN⟩ := isOpen_hls_iff.mp hV (w₁ * w₂) hmem
      refine Filter.mem_inf_iff_superset.mpr
        ⟨tailBisect w₁ N ×ˢ tailBisect w₂ N,
          (isOpen_tailBisect w₁ N).prod (isOpen_tailBisect w₂ N) |>.mem_nhds
            ⟨mem_tailBisect_self w₁ N, mem_tailBisect_self w₂ N⟩,
          {p : HLS × HLS | hlsSrc p.1 = hlsSrc p.2}, Set.Subset.rfl, ?_⟩
      rintro ⟨x', y'⟩ ⟨⟨hx', hy'⟩, hcomp⟩
      change hlsSrc x' = hlsSrc y' at hcomp
      rcases hx' with hx1 | ⟨n₁, hn₁, hxeq⟩ <;> rcases hy' with hy1 | ⟨n₂, _, hyeq⟩
      · have hx'' : x' = Sum.inr w₁ := hx1
        have hy'' : y' = Sum.inr w₂ := hy1
        change hlsMul x' y' ∈ V; rw [hx'', hy'']; exact hmem
      · have hx'' : x' = Sum.inr w₁ := hx1
        have hy'' : y' = Sum.inl ⟨n₂, projHom n₂ w₂⟩ := hyeq
        rw [hx'', hy''] at hcomp; cases hcomp
      · have hx'' : x' = Sum.inl ⟨n₁, projHom n₁ w₁⟩ := hxeq
        have hy'' : y' = Sum.inr w₂ := hy1
        rw [hx'', hy''] at hcomp; cases hcomp
      · have hx'' : x' = Sum.inl ⟨n₁, projHom n₁ w₁⟩ := hxeq
        have hy'' : y' = Sum.inl ⟨n₂, projHom n₂ w₂⟩ := hyeq
        rw [hx'', hy''] at hcomp
        have hnn : n₁ = n₂ := congr_arg Sigma.fst (Sum.inl.inj hcomp)
        subst hnn
        change hlsMul x' y' ∈ V
        rw [hx'', hy'']
        have heq : hlsMul (Sum.inl ⟨n₁, projHom n₁ w₁⟩) (Sum.inl ⟨n₁, projHom n₁ w₂⟩) =
            Sum.inl ⟨n₁, projHom n₁ (w₁ * w₂)⟩ :=
          (hlsMul_inl_same n₁ _ _).trans
            (congr_arg (fun x : FinGrp n₁ => (Sum.inl ⟨n₁, x⟩ : HLS))
              (map_mul (projHom n₁) w₁ w₂)).symm
        rw [heq]; exact hN n₁ hn₁

private lemma isLocalHomeomorph_hlsSrc :
    IsLocalHomeomorph (Set.rangeFactorization hlsSrc) := by
  classical
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro γ
  cases γ with
  | inl a =>
    let S : Set HLS := {Sum.inl a}
    refine ⟨S, (isOpen_singleton_inl a).mem_nhds rfl, ?_⟩
    let g : S → Set.range hlsSrc := fun z => Set.rangeFactorization hlsSrc z.1
    let u₀ : Set.range hlsSrc := ⟨Sum.inl ⟨a.1, 1⟩, ⟨Sum.inl a, rfl⟩⟩
    have hinj : Function.Injective g :=
      fun ⟨_, h1⟩ ⟨_, h2⟩ _ => Subtype.ext
        ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm)
    have hcont : Continuous g :=
      (continuous_hlsSrc.subtype_mk _).comp continuous_subtype_val
    have hopen : IsOpenMap g := by
      intro W _
      rcases Set.eq_empty_or_nonempty W with rfl | ⟨⟨z, hz⟩, hzW⟩
      · simp
      · have himg : g '' W = {u₀} := by
          ext u
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨z', hz'⟩, _, rfl⟩
            have hza : z' = Sum.inl a := Set.mem_singleton_iff.mp hz'
            subst hza; rfl
          · intro hu
            rw [Set.mem_singleton_iff.mp hu]
            refine ⟨⟨z, hz⟩, hzW, ?_⟩
            have hza : z = Sum.inl a := Set.mem_singleton_iff.mp hz
            subst hza; rfl
        have hpre : ({u₀} : Set (Set.range hlsSrc)) =
            Subtype.val ⁻¹' ({Sum.inl ⟨a.1, 1⟩} : Set HLS) := by
          ext ⟨v, hv⟩
          exact Subtype.ext_iff
        rw [himg, hpre]
        exact isOpen_induced (isOpen_singleton_inl ⟨a.1, 1⟩)
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  | inr w =>
    let U : Set HLS := tailBisect w 0
    refine ⟨U, (isOpen_tailBisect w 0).mem_nhds (mem_tailBisect_self w 0), ?_⟩
    let f : U → Set.range hlsSrc := fun z => Set.rangeFactorization hlsSrc z.1
    have hcont : Continuous f := (continuous_hlsSrc.subtype_mk _).comp continuous_subtype_val
    have hinj : Function.Injective f := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      have hs : hlsSrc x = hlsSrc y := congr_arg Subtype.val hxy
      rcases hx with hx | ⟨n₁, _, rfl⟩ <;> rcases hy with hy | ⟨n₂, _, rfl⟩
      · exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
      · rw [Set.mem_singleton_iff.mp hx] at hs; cases hs
      · rw [Set.mem_singleton_iff.mp hy] at hs; cases hs
      · have hnn : n₁ = n₂ := congr_arg Sigma.fst (Sum.inl.inj hs)
        subst hnn; rfl
    have hopen : IsOpenMap f := by
      intro W hW
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
      let Aset : Set HLS := if Sum.inr w ∈ V then {Sum.inr (1 : F2)} else ∅
      let V' : Set HLS := Aset ∪
        {γ : HLS | ∃ n : ℕ, Sum.inl ⟨n, projHom n w⟩ ∈ V ∧ γ = Sum.inl ⟨n, 1⟩}
      have hV'_open : IsOpen V' := by
        rw [isOpen_hls_iff]
        intro w' hw'
        rcases hw' with h1 | ⟨n, _, h2⟩
        · by_cases hmem : Sum.inr w ∈ V
          · have h1' : (Sum.inr w' : HLS) = Sum.inr (1 : F2) := by
              change Sum.inr w' ∈ if Sum.inr w ∈ V then ({Sum.inr (1 : F2)} : Set HLS) else ∅ at h1
              rwa [if_pos hmem] at h1
            obtain ⟨N, hN⟩ := isOpen_hls_iff.mp hV w hmem
            rw [Sum.inr.inj h1']
            exact ⟨N, fun n hn => Or.inr ⟨n, hN n hn, by rw [map_one]⟩⟩
          · change Sum.inr w' ∈ if Sum.inr w ∈ V then _ else ∅ at h1
            rw [if_neg hmem] at h1; exact False.elim h1
        · cases h2
      have himg : f '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' V' := by
        ext ⟨u, hu⟩
        constructor
        · rintro ⟨⟨z, hzU⟩, hzV, hfz⟩
          have hsu : hlsSrc z = u := congr_arg Subtype.val hfz
          subst hsu
          change hlsSrc z ∈ V'
          rcases hzU with hz1 | ⟨n, _, rfl⟩
          · have hzw : z = Sum.inr w := Set.mem_singleton_iff.mp hz1
            subst hzw
            have hzV' : Sum.inr w ∈ V := hzV
            exact Or.inl (by simp only [Aset, hzV', ↓reduceIte]; rfl)
          · exact Or.inr ⟨n, hzV, rfl⟩
        · intro huV'
          rcases huV' with h1 | ⟨n, hnV, rfl⟩
          · by_cases hmem : Sum.inr w ∈ V
            · have h1' : u = Sum.inr (1 : F2) := by
                change u ∈ if Sum.inr w ∈ V then ({Sum.inr (1 : F2)} : Set HLS) else ∅ at h1
                rw [if_pos hmem] at h1
                exact h1
              subst h1'
              exact ⟨⟨Sum.inr w, mem_tailBisect_self w 0⟩, hmem, rfl⟩
            · change u ∈ if Sum.inr w ∈ V then _ else ∅ at h1
              rw [if_neg hmem] at h1; exact False.elim h1
          · exact ⟨⟨Sum.inl ⟨n, projHom n w⟩, Or.inr ⟨n, Nat.zero_le n, rfl⟩⟩, hnV, rfl⟩
      rw [himg]
      exact isOpen_induced hV'_open
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

private def hlsGroupoid : EtaleGroupoid HLS where
  src := hlsSrc
  rng := hlsSrc
  mul := hlsMul
  inv := hlsInv
  src_src γ := by rcases γ with ⟨n, _⟩ | _ <;> rfl
  rng_src γ := by rcases γ with ⟨n, _⟩ | _ <;> rfl
  src_rng γ := by rcases γ with ⟨n, _⟩ | _ <;> rfl
  rng_rng γ := by rcases γ with ⟨n, _⟩ | _ <;> rfl
  src_mul γ η h := by
    rcases γ with ⟨n₁, g⟩ | w₁ <;> rcases η with ⟨n₂, k⟩ | w₂
    · have hnn : n₁ = n₂ := congr_arg Sigma.fst (Sum.inl.inj h)
      subst hnn; rw [hlsMul_inl_same]; rfl
    · cases h
    · cases h
    · rfl
  rng_mul γ η h := by
    rcases γ with ⟨n₁, g⟩ | w₁ <;> rcases η with ⟨n₂, k⟩ | w₂
    · have hnn : n₁ = n₂ := congr_arg Sigma.fst (Sum.inl.inj h)
      subst hnn; rw [hlsMul_inl_same]; rfl
    · cases h
    · cases h
    · rfl
  mul_assoc α β γ h1 h2 := by
    rcases α with ⟨n₁, a⟩ | w₁ <;> rcases β with ⟨n₂, b⟩ | w₂ <;> rcases γ with ⟨n₃, c⟩ | w₃
    · have h12 : n₁ = n₂ := congr_arg Sigma.fst (Sum.inl.inj h1)
      have h23 : n₂ = n₃ := congr_arg Sigma.fst (Sum.inl.inj h2)
      subst h12; subst h23
      rw [hlsMul_inl_same, hlsMul_inl_same, hlsMul_inl_same, hlsMul_inl_same, _root_.mul_assoc]
    · cases h2
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · cases h2
    · exact congr_arg Sum.inr (_root_.mul_assoc w₁ w₂ w₃)
  mul_src γ := by
    rcases γ with ⟨n, g⟩ | w
    · change hlsMul (Sum.inl ⟨n, g⟩) (Sum.inl ⟨n, 1⟩) = _
      rw [hlsMul_inl_same, mul_one]
    · exact congr_arg Sum.inr (mul_one w)
  rng_mul_self γ := by
    rcases γ with ⟨n, g⟩ | w
    · change hlsMul (Sum.inl ⟨n, 1⟩) (Sum.inl ⟨n, g⟩) = _
      rw [hlsMul_inl_same, one_mul]
    · exact congr_arg Sum.inr (one_mul w)
  src_inv γ := by rcases γ with ⟨n, g⟩ | w <;> rfl
  rng_inv γ := by rcases γ with ⟨n, g⟩ | w <;> rfl
  mul_inv γ := by
    rcases γ with ⟨n, g⟩ | w
    · change hlsMul (Sum.inl ⟨n, g⟩) (Sum.inl ⟨n, g⁻¹⟩) = _
      rw [hlsMul_inl_same, mul_inv_cancel]; rfl
    · exact congr_arg Sum.inr (mul_inv_cancel w)
  inv_mul γ := by
    rcases γ with ⟨n, g⟩ | w
    · change hlsMul (Sum.inl ⟨n, g⁻¹⟩) (Sum.inl ⟨n, g⟩) = _
      rw [hlsMul_inl_same, inv_mul_cancel]; rfl
    · exact congr_arg Sum.inr (inv_mul_cancel w)
  continuousOn_mul := continuousOn_hlsMul
  continuous_inv := continuous_hlsInv
  isLocalHomeomorph_src := isLocalHomeomorph_hlsSrc

/-! ### Section 3: Left translations and bisection operators in `C*_red(HLS)` -/

private def unitFin (n : ℕ) : Set.range hlsGroupoid.src :=
  ⟨Sum.inl ⟨n, 1⟩, ⟨Sum.inl ⟨n, 1⟩, rfl⟩⟩

private def unitInf : Set.range hlsGroupoid.src :=
  ⟨Sum.inr 1, ⟨Sum.inr 1, rfl⟩⟩

private lemma units_cases (u : Set.range hlsGroupoid.src) :
    (∃ n : ℕ, u = unitFin n) ∨ u = unitInf := by
  obtain ⟨_, ⟨⟨n, _⟩ | _, rfl⟩⟩ := u
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr rfl

private def fiberFinEquiv (n : ℕ) : FinGrp n ≃ SourceFiber hlsGroupoid (unitFin n) where
  toFun g := ⟨Sum.inl ⟨n, g⟩, rfl⟩
  invFun γ := by
    rcases γ with ⟨⟨m, g⟩ | w, h⟩
    · exact Equiv.cast (congr_arg FinGrp (congr_arg Sigma.fst (Sum.inl.inj h))) g
    · exact False.elim (by cases h)
  left_inv g := rfl
  right_inv := by
    rintro ⟨⟨m, g⟩ | w, h⟩
    · have hmn : m = n := congr_arg Sigma.fst (Sum.inl.inj h)
      subst hmn; rfl
    · cases h

private def fiberInfEquiv : F2 ≃ SourceFiber hlsGroupoid unitInf where
  toFun w := ⟨Sum.inr w, rfl⟩
  invFun γ := by
    rcases γ with ⟨⟨_, _⟩ | w, h⟩
    · exact False.elim (by cases h)
    · exact w
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_, _⟩ | w, h⟩
    · cases h
    · rfl

/-- Unitary left-shift bounded operator on `ℓ²(X)` induced by a bijection `e : X ≃ X`. -/
private lemma shift_memℓp {X : Type*} (e : X ≃ X) (ξ : lp (fun _ : X => ℂ) 2) :
    Memℓp (fun x : X => ξ (e.symm x)) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h : Summable (fun x : X => ‖ξ x‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp ξ).summable hpos
  exact memℓp_gen (e.symm.summable_iff.mpr h)

private noncomputable def shiftLI {X : Type*} (e : X ≃ X) :
    lp (fun _ : X => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : X => ℂ) 2 where
  toFun ξ := ⟨fun x => ξ (e.symm x), shift_memℓp e ξ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ξ := by
    let ζ : lp (fun _ : X => ℂ) 2 := ⟨fun x => ξ (e.symm x), shift_memℓp e ξ⟩
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hpos ξ
    have h2 := lp.norm_rpow_eq_tsum hpos ζ
    have hts : (∑' x : X, ‖ζ x‖ ^ (2 : ENNReal).toReal) =
        ∑' x : X, ‖ξ x‖ ^ (2 : ENNReal).toReal :=
      e.symm.tsum_eq fun x => ‖ξ x‖ ^ (2 : ENNReal).toReal
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1 h2 hts
    have hsq : ‖ζ‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [h2, hts, ← h1]
    exact (sq_eq_sq₀ (norm_nonneg ζ) (norm_nonneg ξ)).mp hsq

private noncomputable def shiftOp {X : Type*} (e : X ≃ X) :
    lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2 :=
  (shiftLI e).toContinuousLinearMap

private lemma shiftOp_apply {X : Type*} (e : X ≃ X) (ξ : lp (fun _ : X => ℂ) 2) (x : X) :
    shiftOp e ξ x = ξ (e.symm x) :=
  rfl

private lemma norm_shiftOp_le {X : Type*} (e : X ≃ X) : ‖shiftOp e‖ ≤ 1 :=
  (shiftLI e).norm_toContinuousLinearMap_le

private lemma shiftOp_one {X : Type*} : shiftOp (Equiv.refl X) = 1 := by
  ext ξ x; rfl

private lemma shiftOp_mul {X : Type*} (e₁ e₂ : X ≃ X) :
    shiftOp e₁ * shiftOp e₂ = shiftOp (e₂.trans e₁) := by
  ext ξ x; rfl

private lemma adjoint_shiftOp {X : Type*} (e : X ≃ X) :
    ContinuousLinearMap.adjoint (shiftOp e) = shiftOp e.symm := by
  refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun ζ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← e.tsum_eq]
  exact tsum_congr fun x => by simp [shiftOp_apply]

/-- Left-multiplication bijection on `SourceFiber hlsGroupoid u` by `w : F₂`. -/
private def fiberMulEquiv (w : F2) (u : Set.range hlsGroupoid.src) :
    SourceFiber hlsGroupoid u ≃ SourceFiber hlsGroupoid u where
  toFun γ :=
    match γ with
    | ⟨Sum.inl ⟨n, g⟩, h⟩ => ⟨Sum.inl ⟨n, projHom n w * g⟩, h⟩
    | ⟨Sum.inr v, h⟩ => ⟨Sum.inr (w * v), h⟩
  invFun γ :=
    match γ with
    | ⟨Sum.inl ⟨n, g⟩, h⟩ => ⟨Sum.inl ⟨n, (projHom n w)⁻¹ * g⟩, h⟩
    | ⟨Sum.inr v, h⟩ => ⟨Sum.inr (w⁻¹ * v), h⟩
  left_inv := by rintro ⟨⟨n, g⟩ | v, _⟩ <;> simp
  right_inv := by rintro ⟨⟨n, g⟩ | v, _⟩ <;> simp

/-- Indicator function `1_{U_{w, 0}} ∈ C_c(HLS)` of the global clopen bisection `U_{w, 0}`. -/
private noncomputable def wordCc (w : F2) : Cc HLS := by
  classical
  refine ⟨fun γ => if γ ∈ tailBisect w 0 then 1 else 0, ?_, ?_⟩
  · have hclosed : IsClosed (tailBisect w 0) := (isCompact_tailBisect w 0).isClosed
    refine continuous_iff_continuousAt.mpr fun γ => ?_
    by_cases hγ : γ ∈ tailBisect w 0
    · exact (continuousAt_const (y := (1 : ℂ))).congr
        (Filter.eventually_of_mem ((isOpen_tailBisect w 0).mem_nhds hγ) fun z hz => by simp [hz])
    · exact (continuousAt_const (y := (0 : ℂ))).congr
        (Filter.eventually_of_mem (hclosed.isOpen_compl.mem_nhds hγ) fun z hz => by
          simp [show z ∉ tailBisect w 0 from hz])
  · refine HasCompactSupport.intro (isCompact_tailBisect w 0) fun γ hγ => ?_
    simp [hγ]

/-- Left regular operator `λ(1_{U_{w, 0}}) ∈ RedAmbient hlsGroupoid`. -/
private noncomputable def wordOp (w : F2) : RedAmbient hlsGroupoid :=
  ⟨fun u => shiftOp (fiberMulEquiv w u),
    memℓp_infty ⟨1, by rintro _ ⟨u, rfl⟩; exact norm_shiftOp_le _⟩⟩

private lemma isLeftRegOp_word (w : F2) :
    IsLeftRegOp hlsGroupoid (wordCc w) (wordOp w) := by
  classical
  intro u ξ γ
  let η₀ : SourceFiber hlsGroupoid u := (fiberMulEquiv w u).symm γ
  rw [tsum_eq_single η₀]
  · have hmem : hlsGroupoid.mul γ.1 (hlsGroupoid.inv η₀.1) ∈ tailBisect w 0 := by
      rcases γ with ⟨⟨n, g⟩ | v, h⟩
      · refine Or.inr ⟨n, Nat.zero_le n, ?_⟩
        change hlsMul (Sum.inl ⟨n, g⟩) (Sum.inl ⟨n, ((projHom n w)⁻¹ * g)⁻¹⟩) =
          Sum.inl ⟨n, projHom n w⟩
        rw [hlsMul_inl_same]
        refine congr_arg (fun x : FinGrp n => (Sum.inl ⟨n, x⟩ : HLS)) ?_
        group
      · refine Or.inl (Set.mem_singleton_iff.mpr ?_)
        change (Sum.inr (v * (w⁻¹ * v)⁻¹) : HLS) = Sum.inr w
        exact congr_arg (Sum.inr : F2 → HLS) (by group)
    simp [wordOp, shiftOp_apply, wordCc, hmem, η₀]
  · intro η hη
    have hnmem : hlsGroupoid.mul γ.1 (hlsGroupoid.inv η.1) ∉ tailBisect w 0 := by
      rcases γ with ⟨⟨n, g⟩ | v, hγ⟩ <;> rcases η with ⟨⟨m, k⟩ | z, hηu⟩
      · have hmn : m = n := congr_arg Sigma.fst (Sum.inl.inj (hηu.trans hγ.symm))
        subst hmn
        rintro (h1 | ⟨n', _, h2⟩)
        · change hlsMul (Sum.inl ⟨m, g⟩) (Sum.inl ⟨m, k⁻¹⟩) ∈ _ at h1
          rw [hlsMul_inl_same] at h1; cases Set.mem_singleton_iff.mp h1
        · change hlsMul (Sum.inl ⟨m, g⟩) (Sum.inl ⟨m, k⁻¹⟩) = _ at h2
          rw [hlsMul_inl_same] at h2
          have hsig := Sum.inl.inj h2
          have hnn : m = n' := congr_arg Sigma.fst hsig
          subst hnn
          have hgk : g * k⁻¹ = projHom m w := eq_of_heq (Sigma.ext_iff.mp hsig).2
          apply hη
          apply Subtype.ext
          change (Sum.inl ⟨m, k⟩ : HLS) = Sum.inl ⟨m, (projHom m w)⁻¹ * g⟩
          refine congr_arg (fun x : FinGrp m => (Sum.inl ⟨m, x⟩ : HLS)) ?_
          rw [← hgk]; group
      · cases hγ.trans hηu.symm
      · cases hγ.trans hηu.symm
      · rintro (h1 | ⟨_, _, h2⟩)
        · have h1' : (Sum.inr (v * z⁻¹) : HLS) = Sum.inr w := h1
          have hvz : v * z⁻¹ = w := Sum.inr.inj h1'
          apply hη
          apply Subtype.ext
          change (Sum.inr z : HLS) = Sum.inr (w⁻¹ * v)
          exact congr_arg (Sum.inr : F2 → HLS) (by rw [← hvz]; group)
        · change (Sum.inr (v * z⁻¹) : HLS) = Sum.inl _ at h2; cases h2
    simp [wordCc, hnmem]

private lemma wordOp_mem_range (w : F2) : wordOp w ∈ leftRegRange hlsGroupoid :=
  ⟨wordCc w, isLeftRegOp_word w⟩

private lemma wordOp_one_apply (u : Set.range hlsGroupoid.src) :
    wordOp 1 u = 1 := by
  have heq : fiberMulEquiv 1 u = Equiv.refl _ := by
    refine Equiv.ext ?_
    rintro ⟨⟨n, g⟩ | v, _⟩
    · exact Subtype.ext (congr_arg (fun x : FinGrp n => (Sum.inl ⟨n, x⟩ : HLS))
        (by rw [map_one, one_mul]))
    · exact Subtype.ext (congr_arg (Sum.inr : F2 → HLS) (one_mul v))
  change shiftOp (fiberMulEquiv 1 u) = 1
  rw [heq, shiftOp_one]

private lemma wordOp_mul_apply (w₁ w₂ : F2) (u : Set.range hlsGroupoid.src) :
    wordOp w₁ u * wordOp w₂ u = wordOp (w₁ * w₂) u := by
  change shiftOp (fiberMulEquiv w₁ u) * shiftOp (fiberMulEquiv w₂ u) =
    shiftOp (fiberMulEquiv (w₁ * w₂) u)
  rw [shiftOp_mul]
  congr 1
  refine Equiv.ext ?_
  rintro ⟨⟨n, g⟩ | v, _⟩
  · exact Subtype.ext (congr_arg (fun x : FinGrp n => (Sum.inl ⟨n, x⟩ : HLS))
      (by rw [map_mul, mul_assoc]))
  · exact Subtype.ext (congr_arg (Sum.inr : F2 → HLS) (mul_assoc w₁ w₂ v).symm)

/-- Closure of `leftRegRange 𝒢` under linear combinations. -/
private lemma leftRegRange_zero : (0 : RedAmbient hlsGroupoid) ∈ leftRegRange hlsGroupoid :=
  ⟨⟨0, continuous_const, HasCompactSupport.intro isCompact_empty fun _ _ => rfl⟩,
    fun _ _ _ => by simp⟩

private lemma leftRegRange_add {A B : RedAmbient hlsGroupoid}
    (hA : A ∈ leftRegRange hlsGroupoid) (hB : B ∈ leftRegRange hlsGroupoid) :
    A + B ∈ leftRegRange hlsGroupoid := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  refine ⟨⟨s.1 + t.1, s.2.1.add t.2.1, s.2.2.add t.2.2⟩, fun u ξ γ => ?_⟩
  have hfin : ∀ f : Cc HLS, (Function.support fun η : SourceFiber hlsGroupoid u =>
      f.1 (hlsGroupoid.mul γ.1 (hlsGroupoid.inv η.1)) * ξ η).Finite := by
    intro f
    obtain ⟨K, hK, hfK⟩ := exists_compact_iff_hasCompactSupport.mpr f.2.2
    -- Wait: on each fiber of HLS, compact sets intersect in finite sets!
    rcases γ with ⟨⟨n, g⟩ | v, hγ⟩
    · have : Finite (SourceFiber hlsGroupoid u) := by
        have hu : u = unitFin n := Subtype.ext hγ.symm
        subst hu
        exact Finite.of_equiv (FinGrp n) (fiberFinEquiv n)
      exact Set.toFinite _
    · have hu : u = unitInf := Subtype.ext hγ.symm
      subst hu
      let S : Set HLS := K ∩ Set.range (Sum.inr : F2 → HLS)
      have hS_fin : S.Finite := by
        let Ucov : HLS → Set HLS
          | Sum.inl a => {Sum.inl a}
          | Sum.inr w => tailBisect w 0
        have hUopen : ∀ x : HLS, IsOpen (Ucov x) := by
          rintro (a | w)
          · exact isOpen_singleton_inl a
          · exact isOpen_tailBisect w 0
        have hKcov : K ⊆ ⋃ x : HLS, Ucov x := fun x _ => Set.mem_iUnion.mpr ⟨x, by
          rcases x with a | w
          · exact rfl
          · exact mem_tailBisect_self w 0⟩
        obtain ⟨F, hF⟩ := hK.elim_finite_subcover Ucov hUopen hKcov
        refine F.finite_toSet.subset fun z hz => ?_
        obtain ⟨hzK, w, rfl⟩ := hz
        obtain ⟨x, hxF, hwx⟩ := Set.mem_iUnion₂.mp (hF hzK)
        rcases x with a | w'
        · cases Set.mem_singleton_iff.mp hwx
        · rcases hwx with h1 | ⟨_, _, h2⟩
          · rwa [Set.mem_singleton_iff.mp h1]
          · cases h2
      let gmap : SourceFiber hlsGroupoid unitInf → HLS := fun η =>
        hlsGroupoid.mul (Sum.inr v) (hlsGroupoid.inv η.1)
      refine (hS_fin.preimage (f := gmap) fun a _ b _ hab => ?_).subset ?_
      · rcases a with ⟨⟨_, _⟩ | w₁, ha⟩ <;> rcases b with ⟨⟨_, _⟩ | w₂, hb⟩
        · cases ha
        · cases ha
        · cases hb
        · have hab' : (Sum.inr (v * w₁⁻¹) : HLS) = Sum.inr (v * w₂⁻¹) := hab
          have hw : w₁ = w₂ := inv_inj.mp (mul_left_cancel (Sum.inr.inj hab'))
          subst hw; rfl
      · intro η hη
        rcases η with ⟨⟨_, _⟩ | w, hηu⟩
        · cases hηu
        · refine ⟨not_imp_comm.mp (hfK (gmap ⟨Sum.inr w, hηu⟩)) fun h0 =>
            hη (by change f.1 (gmap ⟨Sum.inr w, hηu⟩) * _ = 0; rw [h0, zero_mul]),
            ⟨v * w⁻¹, rfl⟩⟩
  change A u ξ γ + B u ξ γ = _
  rw [hs u ξ γ, ht u ξ γ, ← Summable.tsum_add (summable_of_hasFiniteSupport (hfin s))
    (summable_of_hasFiniteSupport (hfin t))]
  exact tsum_congr fun η => by simp [Pi.add_apply, add_mul]

private noncomputable def ambSmul (c : ℂ) (A : RedAmbient hlsGroupoid) :
    RedAmbient hlsGroupoid :=
  ⟨fun u => c • A u, memℓp_infty ⟨‖c‖ * ‖A‖, by
    rintro _ ⟨u, rfl⟩
    exact (norm_smul c (A u)).le.trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero A u) (norm_nonneg c))⟩⟩

private lemma ambSmul_zero (A : RedAmbient hlsGroupoid) : ambSmul 0 A = 0 :=
  lp.ext (funext fun u => ContinuousLinearMap.ext fun ξ =>
    lp.ext (funext fun γ => zero_mul (A u ξ γ)))

private lemma ambSmul_one (A : RedAmbient hlsGroupoid) : ambSmul 1 A = A :=
  lp.ext (funext fun u => ContinuousLinearMap.ext fun ξ =>
    lp.ext (funext fun γ => one_mul (A u ξ γ)))

private lemma ambSmul_add (c₁ c₂ : ℂ) (A : RedAmbient hlsGroupoid) :
    ambSmul (c₁ + c₂) A = ambSmul c₁ A + ambSmul c₂ A :=
  lp.ext (funext fun u => ContinuousLinearMap.ext fun ξ =>
    lp.ext (funext fun γ => add_mul c₁ c₂ (A u ξ γ)))

private lemma ambSmul_neg_one (A : RedAmbient hlsGroupoid) :
    -A = ambSmul (-1 : ℂ) A :=
  lp.ext (funext fun u => ContinuousLinearMap.ext fun ξ =>
    lp.ext (funext fun γ => (neg_one_mul (A u ξ γ)).symm))

private lemma leftRegRange_smul (c : ℂ) {A : RedAmbient hlsGroupoid}
    (hA : A ∈ leftRegRange hlsGroupoid) :
    ambSmul c A ∈ leftRegRange hlsGroupoid := by
  obtain ⟨s, hs⟩ := hA
  refine ⟨⟨fun γ => c * s.1 γ, continuous_const.mul s.2.1,
    HasCompactSupport.intro s.2.2 fun γ hγ => by
      simp [image_eq_zero_of_notMem_tsupport hγ]⟩, fun u ξ γ => ?_⟩
  change c * (A u ξ γ) = _
  rw [hs u ξ γ, ← tsum_mul_left]
  exact tsum_congr fun η => by ring

/-- Every `ℂ`-linear combination of `wordOp w` lies in `leftRegRange hlsGroupoid`, and the
subalgebra generated by `wordOp` is closed under multiplication. -/
private noncomputable def groupAlgEval (p : F2 →₀ ℂ) : RedAmbient hlsGroupoid :=
  p.sum fun w c => ambSmul c (wordOp w)

private lemma groupAlgEval_single (w : F2) (c : ℂ) :
    groupAlgEval (Finsupp.single w c) = ambSmul c (wordOp w) :=
  Finsupp.sum_single_index (h := fun x (d : ℂ) => ambSmul d (wordOp x)) (ambSmul_zero (wordOp w))

private lemma groupAlgEval_add (p q : F2 →₀ ℂ) :
    groupAlgEval (p + q) = groupAlgEval p + groupAlgEval q :=
  Finsupp.sum_add_index' (h := fun x (d : ℂ) => ambSmul d (wordOp x))
    (fun x => ambSmul_zero (wordOp x)) (fun x c₁ c₂ => ambSmul_add c₁ c₂ (wordOp x))

private lemma groupAlgEval_apply (p : F2 →₀ ℂ) (u : Set.range hlsGroupoid.src) :
    groupAlgEval p u = p.sum fun w c => c • wordOp w u := by
  classical
  let g : F2 → ℂ → FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u :=
    fun w c => c • wordOp w u
  have hg0 : ∀ w, g w 0 = 0 := fun w => zero_smul ℂ (wordOp w u)
  have hga : ∀ w c₁ c₂, g w (c₁ + c₂) = g w c₁ + g w c₂ :=
    fun w c₁ c₂ => add_smul c₁ c₂ (wordOp w u)
  show groupAlgEval p u = p.sum g
  refine Finsupp.induction p rfl ?_
  intro a b q _ _ ih
  rw [groupAlgEval_add, groupAlgEval_single,
    Finsupp.sum_add_index' hg0 hga, Finsupp.sum_single_index (hg0 a), ← ih]
  rfl

private lemma groupAlg_mem_range (p : F2 →₀ ℂ) :
    groupAlgEval p ∈ leftRegRange hlsGroupoid := by
  classical
  refine Finsupp.induction p leftRegRange_zero ?_
  intro w c q _ _ hq
  rw [groupAlgEval_add, groupAlgEval_single]
  exact leftRegRange_add (leftRegRange_smul c (wordOp_mem_range w)) hq

/-- Coordinatewise multiplication on `RedAmbient hlsGroupoid`. -/
private noncomputable def ambMul (A B : RedAmbient hlsGroupoid) : RedAmbient hlsGroupoid :=
  ⟨fun u => A u * B u, memℓp_infty ⟨‖A‖ * ‖B‖, by
    rintro _ ⟨u, rfl⟩
    exact le_trans (ContinuousLinearMap.opNorm_comp_le (A u) (B u))
      (mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero A u)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero B u) (norm_nonneg _) (norm_nonneg _))⟩⟩

private noncomputable def ambOne : RedAmbient hlsGroupoid := wordOp 1

private noncomputable def ambPow (A : RedAmbient hlsGroupoid) : ℕ → RedAmbient hlsGroupoid
  | 0 => ambOne
  | k + 1 => ambMul A (ambPow A k)

private lemma ambPow_apply (A : RedAmbient hlsGroupoid) (k : ℕ)
    (u : Set.range hlsGroupoid.src) :
    ambPow A k u = (A u) ^ k := by
  induction k with
  | zero => exact wordOp_one_apply u
  | succ k ih =>
    change A u * ambPow A k u = (A u) ^ (k + 1)
    rw [ih, _root_.pow_succ']

private lemma ambMul_groupAlg (p q : F2 →₀ ℂ) :
    ∃ r : F2 →₀ ℂ, ambMul (groupAlgEval p) (groupAlgEval q) = groupAlgEval r := by
  classical
  refine ⟨p.sum fun w₁ c₁ => q.sum fun w₂ c₂ => Finsupp.single (w₁ * w₂) (c₁ * c₂),
    lp.ext (funext fun u => ?_)⟩
  let g : F2 → ℂ → FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u :=
    fun w c => c • wordOp w u
  have hg0 : ∀ w, g w 0 = 0 := fun w => zero_smul ℂ (wordOp w u)
  have hga : ∀ w c₁ c₂, g w (c₁ + c₂) = g w c₁ + g w c₂ :=
    fun w c₁ c₂ => add_smul c₁ c₂ (wordOp w u)
  have hfs : ∀ (s : Finset F2) (f : F2 → F2 →₀ ℂ),
      (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hga, ih]
  have hprod : (p.sum fun w₁ c₁ => q.sum fun w₂ c₂ => Finsupp.single (w₁ * w₂) (c₁ * c₂)) =
      ∑ w₁ ∈ p.support, ∑ w₂ ∈ q.support, Finsupp.single (w₁ * w₂) (p w₁ * q w₂) := by
    simp only [Finsupp.sum]
  have hrhs : (p.sum fun w₁ c₁ => q.sum fun w₂ c₂ =>
      Finsupp.single (w₁ * w₂) (c₁ * c₂)).sum g = p.sum g * q.sum g := by
    rw [hprod, hfs]
    simp_rw [hfs, Finsupp.sum_single_index (hg0 _)]
    change (∑ w₁ ∈ p.support, ∑ w₂ ∈ q.support,
        (p w₁ * q w₂) • wordOp (w₁ * w₂) u) =
      (∑ w₁ ∈ p.support, p w₁ • wordOp w₁ u) * (∑ w₂ ∈ q.support, q w₂ • wordOp w₂ u)
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, wordOp_mul_apply]
  rw [groupAlgEval_apply]
  exact ((show ambMul (groupAlgEval p) (groupAlgEval q) u = p.sum g * q.sum g by
    rw [← groupAlgEval_apply, ← groupAlgEval_apply]; rfl)).trans hrhs.symm

private lemma ambPow_groupAlg (p : F2 →₀ ℂ) (k : ℕ) :
    ∃ r : F2 →₀ ℂ, ambPow (groupAlgEval p) k = groupAlgEval r := by
  induction k with
  | zero =>
    exact ⟨Finsupp.single 1 1, by
      rw [groupAlgEval_single, ambSmul_one]; rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    change ∃ r', ambMul _ (ambPow _ k) = _
    rw [hr]
    exact ambMul_groupAlg p r

private noncomputable def ambPolySum (P : Polynomial ℝ) (A : RedAmbient hlsGroupoid) :
    ℕ → RedAmbient hlsGroupoid
  | 0 => 0
  | n + 1 => ambPolySum P A n + ambSmul (P.coeff n : ℂ) (ambPow A n)

private noncomputable def ambPolyEval (P : Polynomial ℝ) (A : RedAmbient hlsGroupoid) :
    RedAmbient hlsGroupoid :=
  ambPolySum P A (P.natDegree + 1)

private lemma ambPolyEval_apply (P : Polynomial ℝ) (A : RedAmbient hlsGroupoid)
    (u : Set.range hlsGroupoid.src) :
    ambPolyEval P A u =
      Polynomial.aeval (A u) (P.map (algebraMap ℝ ℂ)) := by
  have hsum : ∀ n : ℕ, ambPolySum P A n u =
      ∑ k ∈ Finset.range n, ((P.coeff k : ℂ)) • (A u) ^ k := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, ← ambPow_apply]
      rfl
  unfold ambPolyEval
  rw [hsum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_map]; rfl

private lemma ambPolyEval_mem_range (P : Polynomial ℝ) (p : F2 →₀ ℂ) :
    ambPolyEval P (groupAlgEval p) ∈ leftRegRange hlsGroupoid := by
  suffices h : ∀ n : ℕ, ambPolySum P (groupAlgEval p) n ∈ leftRegRange hlsGroupoid from
    h (P.natDegree + 1)
  intro n
  induction n with
  | zero => exact leftRegRange_zero
  | succ n ih =>
    obtain ⟨r, hr⟩ := ambPow_groupAlg p n
    change ambPolySum P (groupAlgEval p) n +
      ambSmul (P.coeff n : ℂ) (ambPow (groupAlgEval p) n) ∈ leftRegRange hlsGroupoid
    rw [hr]
    exact leftRegRange_add ih (leftRegRange_smul _ (groupAlg_mem_range r))

/-! ### Section 4: Self-adjoint polynomial spectral bound & Kesten's bound on `F₂` -/

/-- A bounded operator on a complex Hilbert space that is bounded below with bounded-below
adjoint is invertible. -/
private lemma isUnit_of_bounded_below {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ ξ : H, c * ‖ξ‖ ≤ ‖T ξ‖)
    (h2 : ∀ ξ : H, c * ‖ξ‖ ≤ ‖ContinuousLinearMap.adjoint T ξ‖) :
    IsUnit T := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (le_inv_mul_iff₀ hc).mpr (h1 (x - y))
  have hinj : Function.Injective T := hanti.injective
  have hclosed : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
  let K : Submodule ℂ H := LinearMap.range T.toLinearMap
  have hK_closed : IsClosed (K : Set H) := hclosed
  have : K.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ K
    hK_closed.completeSpace_coe
  have hsurj : Function.Surjective T := by
    intro y
    obtain ⟨v, hvK, w, hwO, rfl⟩ := K.exists_add_mem_mem_orthogonal y
    have hw0 : w = 0 := by
      have hadj0 : ContinuousLinearMap.adjoint T w = 0 := by
        refine ext_inner_left ℂ fun x => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        rw [← inner_conj_symm, (K.mem_orthogonal' w).mp hwO (T x) ⟨x, rfl⟩, map_zero]
      have hle := h2 w
      rw [hadj0, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg w))
    rw [hw0, add_zero]
    exact hvK
  let e0 : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let Tinv : H →L[ℂ] H := e0.symm.toLinearMap.mkContinuous c⁻¹ fun y => by
    have h := h1 (e0.symm y)
    have hTy : T (e0.symm y) = y := e0.apply_symm_apply y
    rw [hTy] at h
    exact (le_inv_mul_iff₀ hc).mpr h
  exact ⟨Units.mk T Tinv (ContinuousLinearMap.ext e0.apply_symm_apply)
    (ContinuousLinearMap.ext e0.symm_apply_apply), rfl⟩

/-- Spectrum inclusion `spectrum ℂ B ⊆ [0, r]` from numerical range `0 ≤ ⟨ξ, B ξ⟩ ≤ r ‖ξ‖²`. -/
private lemma spectrum_subset_Icc_of_inner_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {r : ℝ}
    (hsym : ContinuousLinearMap.adjoint B = B)
    (hlo : ∀ ξ : H, 0 ≤ (inner ℂ ξ (B ξ)).re)
    (hhi : ∀ ξ : H, (inner ℂ ξ (B ξ)).re ≤ r * ‖ξ‖ ^ 2) :
    spectrum ℂ B ⊆ Complex.ofReal '' Set.Icc 0 r := by
  intro z hz
  have him_zero : ∀ ξ : H, (inner ℂ ξ (B ξ)).im = 0 := fun ξ => by
    have h1 : inner ℂ ξ (B ξ) = starRingEnd ℂ (inner ℂ ξ (B ξ)) := by
      conv_lhs => rw [← hsym, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    have := congr_arg Complex.im h1
    simp only [Complex.conj_im] at this
    linarith
  have hlow : ∀ w : ℂ, ∀ δ : ℝ, 0 < δ →
      (∀ ξ : H, δ * ‖ξ‖ ^ 2 ≤ ‖inner ℂ ξ ((w • (1 : H →L[ℂ] H) - B) ξ)‖) →
      ∀ ξ : H, δ * ‖ξ‖ ≤ ‖(w • (1 : H →L[ℂ] H) - B) ξ‖ := by
    intro w δ _ hbd ξ
    by_cases h0 : ξ = 0
    · simp [h0]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      have h1 := le_trans (hbd ξ) (norm_inner_le_norm ξ ((w • (1 : H →L[ℂ] H) - B) ξ))
      exact le_of_mul_le_mul_left (by nlinarith) hn
  have hinner_eq : ∀ (w : ℂ) (ξ : H),
      inner ℂ ξ ((w • (1 : H →L[ℂ] H) - B) ξ) =
        w * (↑(‖ξ‖ ^ 2) : ℂ) - inner ℂ ξ (B ξ) := fun w ξ => by
    change inner ℂ ξ (w • ξ - B ξ) = w * (↑(‖ξ‖ ^ 2) : ℂ) - inner ℂ ξ (B ξ)
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  by_cases him : z.im ≠ 0
  · exfalso
    apply hz
    have hδ : 0 < |z.im| := abs_pos.mpr him
    have hbd_im : ∀ w : ℂ, |w.im| = |z.im| → ∀ ξ : H,
        |z.im| * ‖ξ‖ ≤ ‖(w • (1 : H →L[ℂ] H) - B) ξ‖ := fun w hw =>
      hlow w |z.im| hδ fun ξ => by
        have him_w : (inner ℂ ξ ((w • (1 : H →L[ℂ] H) - B) ξ)).im = w.im * ‖ξ‖ ^ 2 := by
          rw [hinner_eq, Complex.sub_im, him_zero ξ, sub_zero, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        calc |z.im| * ‖ξ‖ ^ 2 = |w.im * ‖ξ‖ ^ 2| := by
              rw [abs_mul, hw, abs_of_nonneg (sq_nonneg ‖ξ‖)]
          _ = |(inner ℂ ξ ((w • (1 : H →L[ℂ] H) - B) ξ)).im| := by rw [him_w]
          _ ≤ ‖inner ℂ ξ ((w • (1 : H →L[ℂ] H) - B) ξ)‖ := Complex.abs_im_le_norm _
    have hadj : ContinuousLinearMap.adjoint (z • (1 : H →L[ℂ] H) - B) =
        (starRingEnd ℂ z) • (1 : H →L[ℂ] H) - B := by
      rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one, hsym]
    have hbd2 : ∀ ξ : H, |z.im| * ‖ξ‖ ≤
        ‖(ContinuousLinearMap.adjoint (z • (1 : H →L[ℂ] H) - B)) ξ‖ := by
      rw [hadj]; exact hbd_im (starRingEnd ℂ z) (by simp)
    exact isUnit_of_bounded_below hδ (hbd_im z rfl) hbd2
  · push Not at him
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    refine ⟨z.re, ?_, hz_eq.symm⟩
    by_contra hnot
    apply hz
    rw [hz_eq]
    have hadj : ContinuousLinearMap.adjoint ((z.re : ℂ) • (1 : H →L[ℂ] H) - B) =
        (z.re : ℂ) • (1 : H →L[ℂ] H) - B := by
      rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one, hsym, Complex.conj_ofReal]
    have hcases : z.re < 0 ∨ r < z.re := by
      by_cases h1 : 0 ≤ z.re
      · exact Or.inr (lt_of_not_ge fun h2 => hnot ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    rcases hcases with hlt | hgt
    · have hbd := hlow (z.re : ℂ) (-z.re) (by linarith) fun ξ => by
        have hre : (inner ℂ ξ (((z.re : ℂ) • (1 : H →L[ℂ] H) - B) ξ)).re =
            z.re * ‖ξ‖ ^ 2 - (inner ℂ ξ (B ξ)).re := by
          rw [hinner_eq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        calc (-z.re) * ‖ξ‖ ^ 2 ≤ -(z.re * ‖ξ‖ ^ 2 - (inner ℂ ξ (B ξ)).re) := by
              linarith [hlo ξ]
          _ ≤ |z.re * ‖ξ‖ ^ 2 - (inner ℂ ξ (B ξ)).re| := neg_le_abs _
          _ = |(inner ℂ ξ (((z.re : ℂ) • (1 : H →L[ℂ] H) - B) ξ)).re| := by rw [hre]
          _ ≤ ‖inner ℂ ξ (((z.re : ℂ) • (1 : H →L[ℂ] H) - B) ξ)‖ := Complex.abs_re_le_norm _
      exact isUnit_of_bounded_below (by linarith) hbd
        (fun ξ => by have h := hbd ξ; rwa [← hadj] at h)
    · have hbd := hlow (z.re : ℂ) (z.re - r) (by linarith) fun ξ => by
        have hre : (inner ℂ ξ (((z.re : ℂ) • (1 : H →L[ℂ] H) - B) ξ)).re =
            z.re * ‖ξ‖ ^ 2 - (inner ℂ ξ (B ξ)).re := by
          rw [hinner_eq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        calc (z.re - r) * ‖ξ‖ ^ 2 ≤ z.re * ‖ξ‖ ^ 2 - (inner ℂ ξ (B ξ)).re := by
              linarith [hhi ξ]
          _ ≤ |z.re * ‖ξ‖ ^ 2 - (inner ℂ ξ (B ξ)).re| := le_abs_self _
          _ = |(inner ℂ ξ (((z.re : ℂ) • (1 : H →L[ℂ] H) - B) ξ)).re| := by rw [hre]
          _ ≤ ‖inner ℂ ξ (((z.re : ℂ) • (1 : H →L[ℂ] H) - B) ξ)‖ := Complex.abs_re_le_norm _
      exact isUnit_of_bounded_below (by linarith) hbd
        (fun ξ => by have h := hbd ξ; rwa [← hadj] at h)

/-- Operator norm equals spectral radius for every self-adjoint bounded operator. -/
private lemma norm_le_of_spectrum_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H} {M : ℝ}
    (hM : 0 ≤ M) (hsym : IsSelfAdjoint T) (hsp : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ M) :
    ‖T‖ ≤ M := by
  have hpow : ∀ n : ℕ, ‖T ^ (2 ^ n)‖ = ‖T‖ ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsq : T ^ (2 ^ (n + 1)) = star (T ^ (2 ^ n)) * (T ^ (2 ^ n)) := by
        rw [(hsym.pow (2 ^ n)).star_eq, ← pow_add, ← two_mul, _root_.pow_succ']
      have hcs : ‖star (T ^ (2 ^ n)) * T ^ (2 ^ n)‖ = ‖T ^ (2 ^ n)‖ * ‖T ^ (2 ^ n)‖ :=
        CStarRing.norm_star_mul_self
      rw [hsq, hcs, ih, ← pow_add, ← two_mul, ← _root_.pow_succ']
  have hsr : spectralRadius ℂ T ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun z hz => ?_
    calc (‖z‖₊ : ENNReal) = ENNReal.ofReal (‖z‖₊ : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ = ENNReal.ofReal ‖z‖ := rfl
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hsp z hz)
  have htend : Tendsto (fun n : ℕ => ((‖T ^ (2 ^ n)‖₊ : ENNReal)) ^ (1 / (2 ^ n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ T)) := by
    have hcomp := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius T).comp
      (StrictMono.tendsto_atTop (fun _ _ h => Nat.pow_lt_pow_right (by norm_num : 1 < 2) h))
    exact hcomp.congr fun n => by dsimp [Function.comp]; push_cast; rfl
  have hconst : ∀ n : ℕ, ((‖T ^ (2 ^ n)‖₊ : ENNReal)) ^ (1 / (2 ^ n : ℝ)) = (‖T‖₊ : ENNReal) := by
    intro n
    have h1 : (‖T ^ (2 ^ n)‖₊ : ENNReal) = (‖T‖₊ : ENNReal) ^ (2 ^ n : ℕ) := by
      have hnn : ‖T ^ (2 ^ n)‖₊ = ‖T‖₊ ^ (2 ^ n) := Subtype.ext (hpow n)
      rw [hnn, ENNReal.coe_pow]
    rw [h1, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [mul_one_div_cancel hne, ENNReal.rpow_one]
  simp_rw [hconst] at htend
  have hle_enn : (‖T‖₊ : ENNReal) ≤ ENNReal.ofReal M := by
    rw [tendsto_nhds_unique htend tendsto_const_nhds] at hsr
    exact hsr
  have hle2 : ENNReal.ofReal ‖T‖ ≤ ENNReal.ofReal M := by
    calc ENNReal.ofReal ‖T‖ = ENNReal.ofReal (‖T‖₊ : ℝ) := rfl
      _ = (‖T‖₊ : ENNReal) := ENNReal.ofReal_coe_nnreal
      _ ≤ ENNReal.ofReal M := hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hle2

/-- Polynomial functional calculus bound for self-adjoint operators with `0 ≤ B ≤ r`. -/
private lemma norm_poly_selfAdjoint_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {B : H →L[ℂ] H} {r M : ℝ}
    (hM : 0 ≤ M) (hsym : ContinuousLinearMap.adjoint B = B)
    (hlo : ∀ ξ : H, 0 ≤ (inner ℂ ξ (B ξ)).re)
    (hhi : ∀ ξ : H, (inner ℂ ξ (B ξ)).re ≤ r * ‖ξ‖ ^ 2)
    (Q : Polynomial ℝ) (hQ : ∀ t ∈ Set.Icc 0 r, |Q.eval t| ≤ M) :
    ‖Polynomial.aeval B (Q.map (algebraMap ℝ ℂ))‖ ≤ M := by
  have hBsa : IsSelfAdjoint B :=
    (ContinuousLinearMap.star_eq_adjoint B).trans hsym
  have hQsa : IsSelfAdjoint (Polynomial.aeval B (Q.map (algebraMap ℝ ℂ))) := by
    rw [IsSelfAdjoint, Polynomial.aeval_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map, Complex.coe_algebraMap, star_smul,
      Complex.star_def, Complex.conj_ofReal, (hBsa.pow k).star_eq]
  refine norm_le_of_spectrum_bound hM hQsa fun z hz => ?_
  have hmap : spectrum ℂ (Polynomial.aeval B (Q.map (algebraMap ℝ ℂ))) =
      (Q.map (algebraMap ℝ ℂ)).eval '' spectrum ℂ B :=
    spectrum.map_polynomial_aeval B (Q.map (algebraMap ℝ ℂ))
  rw [hmap] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨t, ht, rfl⟩ := spectrum_subset_Icc_of_inner_bounds hsym hlo hhi hw
  have heval : Polynomial.eval (t : ℂ) (Polynomial.map (algebraMap ℝ ℂ) Q) =
      ((Q.eval t : ℝ) : ℂ) := by
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_hom,
      Complex.coe_algebraMap]
  change ‖Polynomial.eval (t : ℂ) (Polynomial.map (algebraMap ℝ ℂ) Q)‖ ≤ M
  rw [heval, Complex.norm_real, Real.norm_eq_abs]
  exact hQ t ht

/-- Symmetric generator list `[g₀, g₀⁻¹, g₁, g₁⁻¹]` of `F₂`. -/
private def symGens : Fin 4 → F2
  | 0 => FreeGroup.of 0
  | 1 => (FreeGroup.of 0)⁻¹
  | 2 => FreeGroup.of 1
  | 3 => (FreeGroup.of 1)⁻¹

private def invIdx : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private lemma invIdx_involutive : Function.Involutive invIdx := by
  intro i; fin_cases i <;> rfl

private lemma symGens_inv (i : Fin 4) : (symGens i)⁻¹ = symGens (invIdx i) := by
  fin_cases i <;> rfl

/-- Exact reduced word-length sum `∑_{i : Fin 4} 3^{-|g_i⁻¹ w| / 2} ≤ 2 √3 · 3^{-|w| / 2}`. -/
private lemma kesten_weight_sum (w : F2) :
    ∑ i : Fin 4, (Real.sqrt 3) ^ (-(↑((FreeGroup.toWord (symGens i * w)).length) : ℤ)) ≤
      2 * Real.sqrt 3 * (Real.sqrt 3) ^ (-(↑((FreeGroup.toWord w).length) : ℤ)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let pairOf : Fin 4 → Fin 2 × Bool
    | 0 => (0, true)
    | 1 => (0, false)
    | 2 => (1, true)
    | 3 => (1, false)
  have hgen_word : ∀ i : Fin 4, FreeGroup.toWord (symGens i) = [pairOf i] := by
    intro i; fin_cases i <;> rfl
  cases hw : FreeGroup.toWord w with
  | nil =>
    have hw1 : w = 1 := by
      rw [← FreeGroup.mk_toWord (x := w), hw]; rfl
    have hlen : ∀ i : Fin 4, (FreeGroup.toWord (symGens i * w)).length = 1 := by
      intro i; rw [hw1, mul_one, hgen_word]; rfl
    simp only [hlen, Nat.cast_one, zpow_neg, zpow_one, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, List.length_nil, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    rw [← mul_le_mul_iff_left₀ hs3]
    calc 4 * (Real.sqrt 3)⁻¹ * Real.sqrt 3 = 4 := by field_simp [hs3.ne']
      _ ≤ 6 := by norm_num
      _ = 2 * Real.sqrt 3 * Real.sqrt 3 := by nlinarith [hsq]
  | cons hd tl =>
    let k : ℕ := tl.length
    have hwlen : (hd :: tl).length = k + 1 := rfl
    have hred : FreeGroup.IsReduced (hd :: tl) := hw ▸ FreeGroup.isReduced_toWord
    -- Find unique `i₀ : Fin 4` cancelling `hd = (hd.1, hd.2)`.
    let i₀ : Fin 4 :=
      match hd with
      | (0, true) => 1
      | (0, false) => 0
      | (1, true) => 3
      | (1, false) => 2
    have hlen_i : ∀ i : Fin 4, (FreeGroup.toWord (symGens i * w)).length =
        if i = i₀ then k else k + 2 := by
      intro i
      have hmul_eq : symGens i * w = FreeGroup.mk (pairOf i :: hd :: tl) := by
        have h1 : symGens i = FreeGroup.mk [pairOf i] := by
          rw [← hgen_word i]; exact FreeGroup.mk_toWord.symm
        have h2 : w = FreeGroup.mk (hd :: tl) := by
          rw [← hw]; exact FreeGroup.mk_toWord.symm
        rw [h1, h2]; rfl
      by_cases hi : i = i₀
      · subst hi
        have hcancel : FreeGroup.mk (pairOf i₀ :: hd :: tl) = FreeGroup.mk tl := by
          obtain ⟨j, b⟩ := hd
          fin_cases j <;> cases b <;>
            exact Quot.sound (@FreeGroup.Red.Step.not (Fin 2) [] tl _ _)
        have hred_tl : FreeGroup.IsReduced tl :=
          List.IsChain.tail hred
        rw [hmul_eq, hcancel, FreeGroup.toWord_mk,
          FreeGroup.isReduced_iff_reduce_eq.mp hred_tl, if_pos rfl]
      · have hred_cons : FreeGroup.IsReduced (pairOf i :: hd :: tl) := by
          rw [FreeGroup.isReduced_cons_cons]
          refine ⟨?_, hred⟩
          obtain ⟨j, b⟩ := hd
          fin_cases j <;> cases b <;> fin_cases i <;> simp [i₀, pairOf] at hi ⊢
        rw [hmul_eq, FreeGroup.toWord_mk,
          FreeGroup.isReduced_iff_reduce_eq.mp hred_cons, if_neg hi]
        rfl
    simp_rw [hlen_i]
    rw [hwlen]
    let base : ℝ := (Real.sqrt 3) ^ (-(↑(k + 1) : ℤ))
    have hbase : 0 < base := zpow_pos hs3 _
    have hterm_eq : (Real.sqrt 3) ^ (-(↑k : ℤ)) = Real.sqrt 3 * base := by
      have he : (-(↑(k + 1) : ℤ)) = (-(↑k : ℤ)) + (-1) := by push_cast; ring
      have hb : base = (Real.sqrt 3) ^ (-(↑k : ℤ)) * (Real.sqrt 3)⁻¹ := by
        change (Real.sqrt 3) ^ (-(↑(k + 1) : ℤ)) = _
        rw [he, zpow_add₀ hs3.ne', zpow_neg_one]
      rw [hb]; field_simp [hs3.ne']
    have hterm_ne : (Real.sqrt 3) ^ (-(↑(k + 2) : ℤ)) = (Real.sqrt 3)⁻¹ * base := by
      have : (-(↑(k + 2) : ℤ)) = (-(↑(k + 1) : ℤ)) + (-1) := by push_cast; ring
      rw [this, zpow_add₀ hs3.ne', zpow_neg_one, mul_comm]
    have hsum_val : (∑ i : Fin 4,
        (Real.sqrt 3) ^ (-(↑(if i = i₀ then k else k + 2) : ℤ))) =
        (Real.sqrt 3 + 3 * (Real.sqrt 3)⁻¹) * base := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_pos rfl, hterm_eq]
      have herase : Finset.univ.erase i₀ = Finset.univ \ {i₀} :=
        (Finset.sdiff_singleton_eq_erase i₀ Finset.univ).symm
      rw [herase]
      have hrest : ∑ x ∈ Finset.univ \ {i₀},
          (Real.sqrt 3) ^ (-(↑(if x = i₀ then k else k + 2) : ℤ)) =
          3 * ((Real.sqrt 3)⁻¹ * base) := by
        have hcard : (Finset.univ \ {i₀} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_singleton]
        calc _ = ∑ _x ∈ Finset.univ \ {i₀}, (Real.sqrt 3)⁻¹ * base :=
              Finset.sum_congr rfl fun x hx => by
                have hne : x ≠ i₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
                rw [if_neg hne, hterm_ne]
          _ = 3 * ((Real.sqrt 3)⁻¹ * base) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      rw [hrest]; ring
    rw [hsum_val]
    have hcoeff : Real.sqrt 3 + 3 * (Real.sqrt 3)⁻¹ = 2 * Real.sqrt 3 := by
      apply mul_right_cancel₀ hs3.ne'
      calc (Real.sqrt 3 + 3 * (Real.sqrt 3)⁻¹) * Real.sqrt 3
          = Real.sqrt 3 * Real.sqrt 3 + 3 * ((Real.sqrt 3)⁻¹ * Real.sqrt 3) := by ring
        _ = 3 + 3 * 1 := by rw [hsq, inv_mul_cancel₀ hs3.ne']
        _ = 2 * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq]; ring
        _ = 2 * Real.sqrt 3 * Real.sqrt 3 := by ring
    rw [hcoeff]

/-- The lazy symmetric random-walk operator `S = (1/2) · 1 + (1/8) ∑_{i=0}^3 λ(g_i)`. -/
private noncomputable def walkCoeffs : F2 →₀ ℂ :=
  Finsupp.single 1 (1 / 2 : ℂ) +
    ∑ i : Fin 4, Finsupp.single (symGens i) (1 / 8 : ℂ)

private noncomputable def walkOp : RedAmbient hlsGroupoid :=
  groupAlgEval walkCoeffs

private lemma walkOp_apply (u : Set.range hlsGroupoid.src) :
    walkOp u = (1 / 2 : ℂ) • (1 : FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u) +
      ∑ i : Fin 4, (1 / 8 : ℂ) • wordOp (symGens i) u := by
  let g : F2 → ℂ → FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u :=
    fun w c => c • wordOp w u
  have hg0 : ∀ w, g w 0 = 0 := fun w => zero_smul ℂ (wordOp w u)
  have hga : ∀ w c₁ c₂, g w (c₁ + c₂) = g w c₁ + g w c₂ :=
    fun w c₁ c₂ => add_smul c₁ c₂ (wordOp w u)
  unfold walkOp
  rw [groupAlgEval_apply]
  change walkCoeffs.sum g = _
  rw [walkCoeffs, Finsupp.sum_add_index' hg0 hga, Finsupp.sum_single_index (hg0 1)]
  change (1 / 2 : ℂ) • wordOp 1 u + _ = _
  rw [wordOp_one_apply]
  congr 1
  simp only [Fin.sum_univ_four]
  rw [Finsupp.sum_add_index' hg0 hga, Finsupp.sum_add_index' hg0 hga,
    Finsupp.sum_add_index' hg0 hga, Finsupp.sum_single_index (hg0 _),
    Finsupp.sum_single_index (hg0 _), Finsupp.sum_single_index (hg0 _),
    Finsupp.sum_single_index (hg0 _)]

private lemma adjoint_walkOp (u : Set.range hlsGroupoid.src) :
    ContinuousLinearMap.adjoint (walkOp u) = walkOp u := by
  have hadj_word : ∀ w : F2, ContinuousLinearMap.adjoint (wordOp w u) = wordOp w⁻¹ u := by
    intro w
    change ContinuousLinearMap.adjoint (shiftOp (fiberMulEquiv w u)) =
      shiftOp (fiberMulEquiv w⁻¹ u)
    rw [adjoint_shiftOp]
    congr 1
    refine Equiv.ext ?_
    rintro ⟨⟨n, g⟩ | v, _⟩
    · exact Subtype.ext (congr_arg (fun x : FinGrp n => (Sum.inl ⟨n, x⟩ : HLS))
        (by rw [map_inv]))
    · rfl
  rw [walkOp_apply, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_one,
    map_sum]
  simp only [map_smulₛₗ, hadj_word, symGens_inv]
  have h1 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [Complex.ext_iff]
  have h8 : (starRingEnd ℂ) (1 / 8 : ℂ) = 1 / 8 := by simp [Complex.ext_iff]
  rw [h1, h8]
  refine congr_arg ((1 / 2 : ℂ) • (1 : FiberHilbert hlsGroupoid u →L[ℂ] _) + ·) ?_
  exact Fintype.sum_bijective invIdx invIdx_involutive.bijective _ _ fun i => rfl

private lemma walkOp_inner_bounds (u : Set.range hlsGroupoid.src)
    (ξ : FiberHilbert hlsGroupoid u) :
    0 ≤ (inner ℂ ξ (walkOp u ξ)).re ∧ (inner ℂ ξ (walkOp u ξ)).re ≤ 1 * ‖ξ‖ ^ 2 := by
  have hword : ∀ i : Fin 4, |(inner ℂ ξ (wordOp (symGens i) u ξ)).re| ≤ ‖ξ‖ ^ 2 := fun i => by
    calc |(inner ℂ ξ (wordOp (symGens i) u ξ)).re|
        ≤ ‖inner ℂ ξ (wordOp (symGens i) u ξ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ξ‖ * ‖wordOp (symGens i) u ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖wordOp (symGens i) u‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖ξ‖ * (1 * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_shiftOp_le _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖ξ‖ ^ 2 := by ring
  have hre : (inner ℂ ξ (walkOp u ξ)).re =
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 +
        (1 / 8 : ℝ) * ∑ i : Fin 4, (inner ℂ ξ (wordOp (symGens i) u ξ)).re := by
    rw [walkOp_apply, add_apply, smul_apply, sum_apply]
    change (inner ℂ ξ ((1 / 2 : ℂ) • ξ + _)).re = _
    rw [ inner_add_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, inner_sum]
    simp only [smul_apply, inner_smul_right, Complex.add_re, Complex.re_sum,
      Finset.mul_sum]
    congr 1
    · simp [sq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : ((1 / 8 : ℂ) * inner ℂ ξ (wordOp (symGens i) u ξ)).re =
          (1 / 8 : ℝ) * (inner ℂ ξ (wordOp (symGens i) u ξ)).re := by
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      exact this
  rw [hre]
  have h0 := abs_le.mp (hword 0); have h1 := abs_le.mp (hword 1)
  have h2 := abs_le.mp (hword 2); have h3 := abs_le.mp (hword 3)
  simp only [Fin.sum_univ_four]
  constructor <;> linarith

private lemma inner_lp_re_le {X : Type*} (e : F2 ≃ X) (ξ ζ : lp (fun _ : X => ℂ) 2)
    (w₀ : F2) (hζ : ∀ w : F2, ζ (e w) = ξ (e (w₀⁻¹ * w)))
    (hsm : Summable (fun w : F2 => ‖ξ (e w)‖ * ‖ξ (e (w₀⁻¹ * w))‖)) :
    (inner ℂ ξ ζ).re ≤ ∑' w : F2, ‖ξ (e w)‖ * ‖ξ (e (w₀⁻¹ * w))‖ := by
  have hsm_in : Summable (fun w : F2 => inner ℂ (ξ (e w)) (ζ (e w))) :=
    e.summable_iff.mpr (lp.summable_inner ξ ζ)
  have hterm : ∀ w : F2,
      (inner ℂ (ξ (e w)) (ζ (e w))).re ≤ ‖ξ (e w)‖ * ‖ξ (e (w₀⁻¹ * w))‖ := fun w =>
    calc (inner ℂ (ξ (e w)) (ζ (e w))).re
        ≤ ‖inner ℂ (ξ (e w)) (ζ (e w))‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ ‖ξ (e w)‖ * ‖ζ (e w)‖ := norm_inner_le_norm _ _
      _ = ‖ξ (e w)‖ * ‖ξ (e (w₀⁻¹ * w))‖ := by rw [hζ w]
  have hhs_re : HasSum (fun w : F2 => (inner ℂ (ξ (e w)) (ζ (e w))).re)
      (∑' w : F2, inner ℂ (ξ (e w)) (ζ (e w))).re :=
    (Complex.hasSum_re hsm_in.hasSum)
  rw [lp.inner_eq_tsum, ← e.tsum_eq, ← hhs_re.tsum_eq]
  exact Summable.tsum_le_tsum hterm hhs_re.summable hsm

/-- Kesten's spectral gap on `u = unitInf`: `⟨ξ, walkOp unitInf ξ⟩ ≤ (15 / 16) ‖ξ‖²`. -/
private lemma walkOp_inf_upper (ξ : FiberHilbert hlsGroupoid unitInf) :
    (inner ℂ ξ (walkOp unitInf ξ)).re ≤ (15 / 16 : ℝ) * ‖ξ‖ ^ 2 := by
  let φ : F2 → ℝ := fun w => (Real.sqrt 3) ^ (-(↑((FreeGroup.toWord w).length) : ℤ))
  have hφ_pos : ∀ w : F2, 0 < φ w := fun w => zpow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  let f : F2 → ℝ := fun w => ‖ξ (fiberInfEquiv w)‖
  have hf_sum : Summable (fun w : F2 => f w ^ 2) := by
    have hmem : Summable (fun x : SourceFiber hlsGroupoid unitInf =>
        ‖ξ x‖ ^ (2 : ENNReal).toReal) :=
      (lp.memℓp ξ).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hmem
    exact fiberInfEquiv.summable_iff.mpr hmem
  have hnorm_sq : ∑' w : F2, f w ^ 2 = ‖ξ‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) ξ
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
    rw [h1]
    exact fiberInfEquiv.tsum_eq fun x => ‖ξ x‖ ^ 2
  have hpair : ∀ (i : Fin 4) (w : F2),
      f w * f ((symGens i)⁻¹ * w) ≤
        (1 / 2 : ℝ) * (f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w) +
          f ((symGens i)⁻¹ * w) ^ 2 * (φ w / φ ((symGens i)⁻¹ * w))) := by
    intro i w
    let r : ℝ := Real.sqrt (φ ((symGens i)⁻¹ * w) / φ w)
    have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (hφ_pos _) (hφ_pos _))
    have hrsq : r ^ 2 = φ ((symGens i)⁻¹ * w) / φ w :=
      Real.sq_sqrt (div_pos (hφ_pos _) (hφ_pos _)).le
    have hrinv : (r⁻¹) ^ 2 = φ w / φ ((symGens i)⁻¹ * w) := by
      rw [inv_pow, hrsq, inv_div]
    have hsq_nn : 0 ≤ (f w * r - f ((symGens i)⁻¹ * w) * r⁻¹) ^ 2 := sq_nonneg _
    have hprod : (f w * r) * (f ((symGens i)⁻¹ * w) * r⁻¹) = f w * f ((symGens i)⁻¹ * w) := by
      field_simp [hr.ne']
    rw [← hrsq, ← hrinv]
    nlinarith
  have hsum_i : ∀ i : Fin 4,
      (inner ℂ ξ (wordOp (symGens i) unitInf ξ)).re ≤
        (1 / 2 : ℝ) * (∑' w : F2, f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w)) +
        (1 / 2 : ℝ) * (∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w)) := by
    intro i
    have hs1 : Summable (fun w : F2 => f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w)) := by
      refine Summable.of_nonneg_of_le (fun w => by positivity) (fun w => ?_)
        (hf_sum.mul_right (2 * Real.sqrt 3))
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (f w))
      rw [div_le_iff₀ (hφ_pos w), symGens_inv]
      have hsingle : φ (symGens (invIdx i) * w) ≤ ∑ j : Fin 4, φ (symGens j * w) :=
        Finset.single_le_sum (f := fun j : Fin 4 => φ (symGens j * w))
          (fun j _ => (hφ_pos _).le) (Finset.mem_univ (invIdx i))
      exact le_trans hsingle (kesten_weight_sum w)
    have hs2_raw : Summable (fun w : F2 => f w ^ 2 * (φ (symGens i * w) / φ w)) := by
      refine Summable.of_nonneg_of_le (fun w => by positivity) (fun w => ?_)
        (hf_sum.mul_right (2 * Real.sqrt 3))
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (f w))
      rw [div_le_iff₀ (hφ_pos w)]
      have hsingle : φ (symGens i * w) ≤ ∑ j : Fin 4, φ (symGens j * w) :=
        Finset.single_le_sum (f := fun j : Fin 4 => φ (symGens j * w))
          (fun j _ => (hφ_pos _).le) (Finset.mem_univ i)
      exact le_trans hsingle (kesten_weight_sum w)
    let mulE : F2 ≃ F2 := Equiv.mulLeft (symGens i)⁻¹
    have hs2 : Summable (fun w : F2 =>
        f ((symGens i)⁻¹ * w) ^ 2 * (φ w / φ ((symGens i)⁻¹ * w))) := by
      refine (mulE.summable_iff.mpr hs2_raw).congr fun w => ?_
      simp [mulE]
    have htsum2 : (∑' w : F2, f ((symGens i)⁻¹ * w) ^ 2 * (φ w / φ ((symGens i)⁻¹ * w))) =
        ∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w) := by
      rw [← mulE.tsum_eq (fun u => f u ^ 2 * (φ (symGens i * u) / φ u))]
      exact tsum_congr fun w => by simp [mulE]
    have hsm_pair : Summable (fun w : F2 => f w * f ((symGens i)⁻¹ * w)) :=
      Summable.of_nonneg_of_le (fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (hpair i) ((hs1.add hs2).mul_left (1 / 2))
    have hinner_sum : (inner ℂ ξ (wordOp (symGens i) unitInf ξ)).re ≤
        ∑' w : F2, f w * f ((symGens i)⁻¹ * w) :=
      inner_lp_re_le fiberInfEquiv ξ (wordOp (symGens i) unitInf ξ) (symGens i) (fun _ => rfl)
        hsm_pair

    calc (inner ℂ ξ (wordOp (symGens i) unitInf ξ)).re
        ≤ ∑' w : F2, f w * f ((symGens i)⁻¹ * w) := hinner_sum
      _ ≤ ∑' w : F2, (1 / 2 : ℝ) * (f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w) +
            f ((symGens i)⁻¹ * w) ^ 2 * (φ w / φ ((symGens i)⁻¹ * w))) :=
          Summable.tsum_le_tsum (hpair i) hsm_pair ((hs1.add hs2).mul_left (1 / 2))
      _ = (1 / 2 : ℝ) * (∑' w : F2, f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w)) +
            (1 / 2 : ℝ) * (∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w)) := by
          rw [tsum_mul_left, Summable.tsum_add hs1 hs2, mul_add, htsum2]
  have hsum4 : ∑ i : Fin 4, (inner ℂ ξ (wordOp (symGens i) unitInf ξ)).re ≤
      2 * Real.sqrt 3 * ‖ξ‖ ^ 2 := by
    have hterm_sm : ∀ i : Fin 4, Summable (fun w : F2 => f w ^ 2 * (φ (symGens i * w) / φ w)) := by
      intro i
      refine Summable.of_nonneg_of_le (fun w => by positivity) (fun w => ?_)
        (hf_sum.mul_right (2 * Real.sqrt 3))
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (f w))
      rw [div_le_iff₀ (hφ_pos w)]
      have hsingle : φ (symGens i * w) ≤ ∑ j : Fin 4, φ (symGens j * w) :=
        Finset.single_le_sum (f := fun j : Fin 4 => φ (symGens j * w))
          (fun j _ => (hφ_pos _).le) (Finset.mem_univ i)
      exact le_trans hsingle (kesten_weight_sum w)
    have hinv_eq : (∑ i : Fin 4, ∑' w : F2, f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w)) =
        ∑ i : Fin 4, ∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w) := by
      simp_rw [symGens_inv]
      exact Fintype.sum_bijective invIdx invIdx_involutive.bijective _ _ fun _ => rfl
    have htotal : (∑ i : Fin 4, ∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w)) ≤
        2 * Real.sqrt 3 * ‖ξ‖ ^ 2 := by
      rw [← Summable.tsum_finsetSum (fun i _ => hterm_sm i), ← hnorm_sq, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun w => ?_)
        (summable_sum fun i _ => hterm_sm i) (hf_sum.mul_left (2 * Real.sqrt 3))
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have hk : (∑ i : Fin 4, φ (symGens i * w)) / φ w ≤ 2 * Real.sqrt 3 :=
        (div_le_iff₀ (hφ_pos w)).mpr (kesten_weight_sum w)
      nlinarith [sq_nonneg (f w)]
    calc ∑ i : Fin 4, (inner ℂ ξ (wordOp (symGens i) unitInf ξ)).re
        ≤ ∑ i : Fin 4, ((1 / 2 : ℝ) * (∑' w : F2, f w ^ 2 * (φ ((symGens i)⁻¹ * w) / φ w)) +
            (1 / 2 : ℝ) * (∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w))) :=
          Finset.sum_le_sum fun i _ => hsum_i i
      _ = ∑ i : Fin 4, ∑' w : F2, f w ^ 2 * (φ (symGens i * w) / φ w) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinv_eq]; ring
      _ ≤ 2 * Real.sqrt 3 * ‖ξ‖ ^ 2 := htotal
  have hre : (inner ℂ ξ (walkOp unitInf ξ)).re =
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 +
        (1 / 8 : ℝ) * ∑ i : Fin 4, (inner ℂ ξ (wordOp (symGens i) unitInf ξ)).re := by
    rw [walkOp_apply, add_apply, smul_apply, sum_apply]
    change (inner ℂ ξ ((1 / 2 : ℂ) • ξ + _)).re = _
    rw [ inner_add_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, inner_sum]
    simp only [smul_apply, inner_smul_right, Complex.add_re, Complex.re_sum,
      Finset.mul_sum]
    congr 1
    · simp [sq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hsqrt3 : Real.sqrt 3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hre]
  nlinarith [sq_nonneg ‖ξ‖]

/-- Constant unit vector `ξ_n ∈ ℓ²(G_n)` fixed by `walkOp (unitFin n)`. -/
private noncomputable def constUnitVal (n : ℕ) : ℂ :=
  ((Real.sqrt (Fintype.card (FinGrp n) : ℝ))⁻¹ : ℂ)

private noncomputable def constUnitVec (n : ℕ) : FiberHilbert hlsGroupoid (unitFin n) :=
  ⟨fun _ => constUnitVal n, by
    have : Finite (SourceFiber hlsGroupoid (unitFin n)) :=
      Finite.of_equiv (FinGrp n) (fiberFinEquiv n)
    exact memℓp_gen (Summable.of_finite)⟩

private lemma norm_constUnitVec (n : ℕ) : ‖constUnitVec n‖ = 1 := by
  have hpos : 0 < (Fintype.card (FinGrp n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (constUnitVec n)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
  have hsq : ‖constUnitVec n‖ ^ 2 = 1 := by
    rw [h1, ← (fiberFinEquiv n).tsum_eq, tsum_fintype]
    have hterm : ∀ g : FinGrp n, ‖(constUnitVec n) (fiberFinEquiv n g)‖ ^ 2 =
        (Fintype.card (FinGrp n) : ℝ)⁻¹ := fun _ => by
      change ‖((Real.sqrt (Fintype.card (FinGrp n) : ℝ))⁻¹ : ℂ)‖ ^ 2 = _
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hpos.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (constUnitVec n)]

private lemma walkOp_constUnitVec (n : ℕ) :
    walkOp (unitFin n) (constUnitVec n) = constUnitVec n := by
  have hshift : ∀ w : F2, wordOp w (unitFin n) (constUnitVec n) = constUnitVec n := by
    intro w; ext γ; rfl
  rw [walkOp_apply, add_apply, smul_apply, sum_apply]
  change (1 / 2 : ℂ) • constUnitVec n +
    (∑ i : Fin 4, ((1 / 8 : ℂ) • wordOp (symGens i) (unitFin n)) (constUnitVec n)) =
    constUnitVec n
  simp only [smul_apply, hshift, Finset.sum_const, Finset.card_fin]
  rw [show (4 : ℕ) • (1 / 8 : ℂ) • constUnitVec n = (4 * (1 / 8 : ℂ)) • constUnitVec n by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_cast, ← add_smul]
  norm_num

/-! ### Section 5: Constructing `b = f(walkOp) ∈ C*_red(HLS)` and the counterexample `a = b - d` -/

private lemma exists_ghost_element :
    ∃ b : RedAmbient hlsGroupoid,
      b ∈ reducedCStar hlsGroupoid ∧
      b unitInf = 0 ∧
      ∀ n : ℕ, 1 ≤ ‖b (unitFin n)‖ := by
  let f : ℝ → ℝ := fun t => max 0 (16 * t - 15)
  have hf_cont : Continuous f :=
    continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
  have hpoly : ∀ k : ℕ, ∃ P : Polynomial ℝ,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t - f t| < 1 / ((k : ℝ) + 1) := fun k =>
    exists_polynomial_near_of_continuousOn 0 1 f hf_cont.continuousOn
      (1 / ((k : ℝ) + 1)) (by positivity)
  choose P hP using hpoly
  let seq : ℕ → RedAmbient hlsGroupoid := fun k => ambPolyEval (P k) walkOp
  have hnt : ∀ u : Set.range hlsGroupoid.src,
      Nontrivial (FiberHilbert hlsGroupoid u) := fun u => by
    classical
    let x₀ : SourceFiber hlsGroupoid u :=
      ⟨u.1, by obtain ⟨_, ⟨γ, rfl⟩⟩ := u; exact hlsGroupoid.src_src γ⟩
    refine ⟨0, lp.single 2 x₀ 1, fun h => ?_⟩
    have h0 := congr_arg (fun v : FiberHilbert hlsGroupoid u => v x₀) h
    simp only [lp.coeFn_zero, Pi.zero_apply, lp.single_apply, Pi.single_eq_same, zero_ne_one] at h0
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun k hk m hm => ?_⟩
    have hM_pos : 0 < 1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by positivity
    have hdist_le : dist (seq k) (seq m) ≤ 1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
      rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le hM_pos.le fun u => ?_
      have := hnt u
      have hsub : (seq k - seq m) u =
          Polynomial.aeval (walkOp u) ((P k - P m).map (algebraMap ℝ ℂ)) := by
        change seq k u - seq m u = _
        rw [ambPolyEval_apply, ambPolyEval_apply, Polynomial.map_sub, map_sub]
      rw [hsub]
      exact norm_poly_selfAdjoint_le hM_pos.le (adjoint_walkOp u)
        (fun ξ => (walkOp_inner_bounds u ξ).1) (fun ξ => (walkOp_inner_bounds u ξ).2)
        (P k - P m) fun t ht => by
          rw [Polynomial.eval_sub]
          calc |(P k).eval t - (P m).eval t|
              = |((P k).eval t - f t) - ((P m).eval t - f t)| := by ring_nf
            _ ≤ |(P k).eval t - f t| + |(P m).eval t - f t| := abs_sub _ _
            _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) + 1) :=
                add_le_add (hP k t ht).le (hP m t ht).le
    have h1 : 1 / ((k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hN' : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have h2 : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      have hN' : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    linarith
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hb_mem : b ∈ reducedCStar hlsGroupoid :=
    mem_closure_of_tendsto hb
      (Eventually.of_forall fun k => ambPolyEval_mem_range (P k) walkCoeffs)
  have htend_u : ∀ u : Set.range hlsGroupoid.src, Tendsto (fun k => seq k u) atTop (𝓝 (b u)) := by
    intro u
    rw [Metric.tendsto_atTop] at hb ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hb ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖(seq k - b) u‖ ≤ ‖seq k - b‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (seq k - b) u
    have h2 : ‖seq k - b‖ < ε := by simpa only [dist_eq_norm] using hN k hk
    exact lt_of_le_of_lt h1 h2
  have hb_inf : b unitInf = 0 := by
    have := hnt unitInf
    have h0 : Tendsto (fun k => seq k unitInf) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_zero_right]
      have hle : ‖seq k unitInf‖ ≤ 1 / ((k : ℝ) + 1) := by
        rw [ambPolyEval_apply]
        refine norm_poly_selfAdjoint_le (by positivity) (adjoint_walkOp unitInf)
          (fun ξ => (walkOp_inner_bounds unitInf ξ).1) walkOp_inf_upper (P k) fun t ht => ?_
        have hf0 : f t = 0 := max_eq_left (by linarith [ht.2])
        have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
        simpa [hf0] using (hP k t ht1).le
      have hlt : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact lt_of_le_of_lt hle hlt
    exact tendsto_nhds_unique (htend_u unitInf) h0
  have hb_fin : ∀ n : ℕ, 1 ≤ ‖b (unitFin n)‖ := by
    intro n
    let ξ := constUnitVec n
    have hpow_ξ : ∀ m : ℕ, (walkOp (unitFin n) ^ m) ξ = ξ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [_root_.pow_succ']
        change walkOp (unitFin n) ((walkOp (unitFin n) ^ m) ξ) = ξ
        rw [ih, walkOp_constUnitVec]
    have hseq_ξ : ∀ k : ℕ, seq k (unitFin n) ξ = (((P k).eval 1 : ℝ) : ℂ) • ξ := by
      intro k
      rw [ambPolyEval_apply, Polynomial.aeval_eq_sum_range, sum_apply]
      simp only [Polynomial.coeff_map, Complex.coe_algebraMap,
        smul_apply, hpow_ξ, ← Finset.sum_smul]
      congr 1
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
        Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [one_pow]
    have hP1 : Tendsto (fun k => (((P k).eval 1 : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      have hf1 : f 1 = 1 := by simp [f]; norm_num
      have h1 : |(P k).eval 1 - 1| < 1 / ((k : ℝ) + 1) := by
        simpa [hf1] using hP k 1 ⟨zero_le_one, le_rfl⟩
      have hlt : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      have hdist : dist (((P k).eval 1 : ℝ) : ℂ) 1 = |(P k).eval 1 - 1| := by
        rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hdist]; exact lt_trans h1 hlt
    have hlim1 : Tendsto (fun k => seq k (unitFin n) ξ) atTop (𝓝 (b (unitFin n) ξ)) :=
      (ContinuousLinearMap.apply ℂ _ ξ).continuous.tendsto _ |>.comp (htend_u (unitFin n))
    have hlim2 : Tendsto (fun k => seq k (unitFin n) ξ) atTop (𝓝 ξ) := by
      simp_rw [hseq_ξ]
      simpa using hP1.smul_const ξ
    have hfix : b (unitFin n) ξ = ξ := tendsto_nhds_unique hlim1 hlim2
    have hle := ContinuousLinearMap.le_opNorm (b (unitFin n)) ξ
    rw [hfix, norm_constUnitVec n, mul_one] at hle
    exact hle
  exact ⟨b, hb_mem, hb_inf, hb_fin⟩

/-! ### Section 6: Continuity of `jEval` and subtracting the tail diagonal `d` -/

private lemma norm_jEval_le (a : RedAmbient hlsGroupoid) (γ : HLS) :
    ‖jEval hlsGroupoid a γ‖ ≤ ‖a‖ := by
  let u : Set.range hlsGroupoid.src := ⟨hlsGroupoid.src γ, ⟨γ, rfl⟩⟩
  let dec : DecidableEq (SourceFiber hlsGroupoid u) := Classical.decEq _
  let e₀ : FiberHilbert hlsGroupoid u :=
    @lp.single _ (fun _ : SourceFiber hlsGroupoid u => ℂ) _ dec 2
      ⟨u.1, hlsGroupoid.src_src γ⟩ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    classical
    have heq : e₀ = lp.single 2 (⟨u.1, hlsGroupoid.src_src γ⟩ : SourceFiber hlsGroupoid u) 1 := by
      ext x; simp [e₀, lp.single_apply, Pi.single_apply]
    rw [heq, lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  calc ‖jEval hlsGroupoid a γ‖
      ≤ ‖a u e₀‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (a u e₀) ⟨γ, rfl⟩
    _ ≤ ‖a u‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm (a u) e₀
    _ = ‖a u‖ := by rw [he₀, mul_one]
    _ ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a u

private lemma jEval_sub (a b : RedAmbient hlsGroupoid) (γ : HLS) :
    jEval hlsGroupoid (a - b) γ = jEval hlsGroupoid a γ - jEval hlsGroupoid b γ :=
  rfl

private lemma jEval_of_isLeftRegOp {s : Cc HLS} {A : RedAmbient hlsGroupoid}
    (hA : IsLeftRegOp hlsGroupoid s A) (γ : HLS) :
    jEval hlsGroupoid A γ = s.1 γ := by
  let u : Set.range hlsGroupoid.src := ⟨hlsGroupoid.src γ, ⟨γ, rfl⟩⟩
  let dec : DecidableEq (SourceFiber hlsGroupoid u) := Classical.decEq _
  let η₀ : SourceFiber hlsGroupoid u := ⟨u.1, hlsGroupoid.src_src γ⟩
  let e₀ : FiberHilbert hlsGroupoid u :=
    @lp.single _ (fun _ : SourceFiber hlsGroupoid u => ℂ) _ dec 2 η₀ (1 : ℂ)
  change (A u e₀) ⟨γ, rfl⟩ = s.1 γ
  rw [hA u e₀ ⟨γ, rfl⟩, tsum_eq_single η₀]
  · have hinv : hlsGroupoid.inv u.1 = u.1 := by
      rcases γ with ⟨n, _⟩ | _
      · exact congr_arg (fun x : FinGrp n => (Sum.inl ⟨n, x⟩ : HLS)) inv_one
      · exact congr_arg (Sum.inr : F2 → HLS) inv_one
    have he1 : e₀ η₀ = 1 := by simp [e₀, lp.single_apply]
    rw [he1, mul_one]
    change s.1 (hlsGroupoid.mul γ (hlsGroupoid.inv u.1)) = s.1 γ
    rw [hinv, hlsGroupoid.mul_src]
  · intro η hη
    have he0 : e₀ η = 0 := by simp [e₀, lp.single_apply, hη]
    rw [he0, mul_zero]

private lemma continuous_jEval {a : RedAmbient hlsGroupoid} (ha : a ∈ reducedCStar hlsGroupoid) :
    Continuous (jEval hlsGroupoid a) := by
  refine continuous_iff_continuousAt.mpr fun γ => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨A, ⟨s, hs⟩, hdist⟩ := Metric.mem_closure_iff.mp ha (ε / 3) (by linarith)
  have hsc : ContinuousAt s.1 γ := s.2.1.continuousAt
  have hV := Metric.continuousAt_iff'.mp hsc (ε / 3) (by linarith)
  refine Filter.mem_of_superset hV fun γ' hγ' => ?_
  have h1 : ‖jEval hlsGroupoid a γ' - s.1 γ'‖ < ε / 3 := by
    rw [← jEval_of_isLeftRegOp hs γ', ← jEval_sub]
    exact lt_of_le_of_lt (norm_jEval_le (a - A) γ') (by rwa [dist_eq_norm] at hdist)
  have h2 : ‖jEval hlsGroupoid a γ - s.1 γ‖ < ε / 3 := by
    rw [← jEval_of_isLeftRegOp hs γ, ← jEval_sub]
    exact lt_of_le_of_lt (norm_jEval_le (a - A) γ) (by rwa [dist_eq_norm] at hdist)
  have h3 : ‖s.1 γ' - s.1 γ‖ < ε / 3 := by simpa [dist_eq_norm] using hγ'
  change dist (jEval hlsGroupoid a γ') (jEval hlsGroupoid a γ) < ε
  rw [dist_eq_norm]
  calc ‖jEval hlsGroupoid a γ' - jEval hlsGroupoid a γ‖
      = ‖(jEval hlsGroupoid a γ' - s.1 γ') + (s.1 γ' - s.1 γ) -
          (jEval hlsGroupoid a γ - s.1 γ)‖ := by ring_nf
    _ ≤ ‖jEval hlsGroupoid a γ' - s.1 γ'‖ + ‖s.1 γ' - s.1 γ‖ +
          ‖jEval hlsGroupoid a γ - s.1 γ‖ := by
        exact le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- Single-point operator on finite fiber `n` for `c · 1_{inl ⟨n, g⟩} ∈ C_c(HLS)`. -/
private def singleFinShift (n : ℕ) (g : FinGrp n) :
    SourceFiber hlsGroupoid (unitFin n) ≃ SourceFiber hlsGroupoid (unitFin n) :=
  ((fiberFinEquiv n).symm.trans (Equiv.mulLeft g)).trans (fiberFinEquiv n)

/-- Given `w : F₂`, `N : ℕ`, and `c : ℕ → ℂ` with `c n → 0` and `∀ n ≥ N, ‖c n‖ ≤ M` (`M ≥ 0`),
the tail-bisection element `d = ∑_{n ≥ N} c(n) δ_{(n, π_n w)}` lies in `reducedCStar hlsGroupoid`
with `‖d‖ ≤ M` and exact `jEval` values. -/
private lemma exists_tail_diag (w : F2) (N : ℕ) (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hc_lim : Tendsto c atTop (𝓝 0)) (hc_le : ∀ n ≥ N, ‖c n‖ ≤ M) :
    ∃ d : RedAmbient hlsGroupoid,
      d ∈ reducedCStar hlsGroupoid ∧
      ‖d‖ ≤ M ∧
      (∀ γ : HLS, jEval hlsGroupoid d γ =
        match γ with
        | Sum.inl ⟨n, g⟩ => if N ≤ n ∧ g = projHom n w then c n else 0
        | Sum.inr _ => 0) := by
  classical
  let dFun : ∀ u : Set.range hlsGroupoid.src,
      FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u := fun u =>
    if h : ∃ n : ℕ, N ≤ n ∧ u = unitFin n then
      let n := Classical.choose h
      (c n) • shiftOp (singleFinShift n (projHom n w)) |> fun op =>
        (Classical.choose_spec h).2.symm ▸ op
    else 0
  have hd_norm : ∀ u, ‖dFun u‖ ≤ M := by
    intro u
    by_cases h : ∃ n : ℕ, N ≤ n ∧ u = unitFin n
    · have hcast : ∀ (n : ℕ) (hu : u = unitFin n)
          (T : FiberHilbert hlsGroupoid (unitFin n) →L[ℂ] FiberHilbert hlsGroupoid (unitFin n)),
          ‖(hu ▸ T : FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u)‖ = ‖T‖ := by
        rintro n rfl T; rfl
      dsimp only [dFun]
      rw [dif_pos h, hcast _ (Classical.choose_spec h).2 _, norm_smul]
      calc ‖c (Classical.choose h)‖ *
              ‖shiftOp (singleFinShift (Classical.choose h) (projHom (Classical.choose h) w))‖
          ≤ ‖c (Classical.choose h)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_shiftOp_le _) (norm_nonneg _)
        _ = ‖c (Classical.choose h)‖ := mul_one _
        _ ≤ M := hc_le _ (Classical.choose_spec h).1
    · simp [dFun, dif_neg h, hM]
  let d : RedAmbient hlsGroupoid := ⟨dFun, memℓp_infty ⟨M, by rintro _ ⟨u, rfl⟩; exact hd_norm u⟩⟩
  have hd_fin_ge : ∀ n ≥ N,
      d (unitFin n) = c n • shiftOp (singleFinShift n (projHom n w)) := by
    intro n hn
    have h : ∃ m : ℕ, N ≤ m ∧ unitFin n = unitFin m := ⟨n, hn, rfl⟩
    have hcast_eq : ∀ (m : ℕ) (heq : unitFin n = unitFin m) (hmn : m = n),
        (heq.symm ▸ (c m • shiftOp (singleFinShift m (projHom m w))) :
          FiberHilbert hlsGroupoid (unitFin n) →L[ℂ] FiberHilbert hlsGroupoid (unitFin n)) =
          c n • shiftOp (singleFinShift n (projHom n w)) := by
      rintro m heq rfl
      have : heq = rfl := Subsingleton.elim _ _
      subst this; rfl
    dsimp only [d, dFun]
    rw [dif_pos h]
    exact hcast_eq (Classical.choose h) (Classical.choose_spec h).2
      (congr_arg Sigma.fst (Sum.inl.inj
        (congr_arg Subtype.val (Classical.choose_spec h).2))).symm
  have hd_fin_lt : ∀ n < N, d (unitFin n) = 0 := by
    intro n hn
    have h : ¬ ∃ m : ℕ, N ≤ m ∧ unitFin n = unitFin m := by
      rintro ⟨m, hm, heq⟩
      have : n = m := congr_arg Sigma.fst (Sum.inl.inj (congr_arg Subtype.val heq))
      omega
    change dFun (unitFin n) = 0
    simp [dFun, dif_neg h]
  have hd_inf : d unitInf = 0 := by
    have h : ¬ ∃ m : ℕ, N ≤ m ∧ unitInf = unitFin m := by
      rintro ⟨_, _, heq⟩; cases congr_arg Subtype.val heq
    change dFun unitInf = 0
    simp [dFun, dif_neg h]
  -- Finite truncations `d_K ∈ leftRegRange hlsGroupoid` approximate `d` in norm.
  have htrunc : ∀ K : ℕ, ∃ A : RedAmbient hlsGroupoid,
      A ∈ leftRegRange hlsGroupoid ∧
      (∀ n < K, A (unitFin n) = d (unitFin n)) ∧
      (∀ n ≥ K, A (unitFin n) = 0) ∧
      A unitInf = 0 := by
    intro K
    let sFun : HLS → ℂ := fun γ =>
      match γ with
      | Sum.inl ⟨n, g⟩ => if N ≤ n ∧ n < K ∧ g = projHom n w then c n else 0
      | Sum.inr _ => 0
    have hs_cont : Continuous sFun := by
      refine continuous_iff_continuousAt.mpr fun γ => ?_
      cases γ with
      | inl a =>
        exact continuousAt_const.congr
          (Filter.eventually_of_mem ((isOpen_singleton_inl a).mem_nhds rfl) fun z hz => by
            rw [Set.mem_singleton_iff.mp hz])
      | inr v =>
        exact continuousAt_const.congr
          (Filter.eventually_of_mem ((isOpen_tailBisect v K).mem_nhds (mem_tailBisect_self v K))
            fun z hz => by
              rcases hz with h1 | ⟨n, hn, rfl⟩
              · rw [Set.mem_singleton_iff.mp h1]
              · simp only [sFun]; split_ifs with h <;> [omega; rfl])
    let suppFin : Set HLS :=
      (fun n : ℕ => (Sum.inl ⟨n, projHom n w⟩ : HLS)) '' {n : ℕ | N ≤ n ∧ n < K}
    have hsupp_comp : IsCompact suppFin :=
      (((Set.finite_lt_nat K).subset fun _ h => h.2).image _).isCompact
    have hs_cs : HasCompactSupport sFun :=
      HasCompactSupport.intro hsupp_comp fun γ hγ => by
        rcases γ with ⟨n, g⟩ | v
        · simp only [sFun]
          split_ifs with h
          · exact False.elim (hγ ⟨n, ⟨h.1, h.2.1⟩, by rw [h.2.2]⟩)
          · rfl
        · rfl
    let AFun : ∀ u : Set.range hlsGroupoid.src,
        FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u := fun u =>
      if h : ∃ n : ℕ, n < K ∧ u = unitFin n then
        (Classical.choose_spec h).2.symm ▸ d (unitFin (Classical.choose h))
      else 0
    let A : RedAmbient hlsGroupoid := ⟨AFun, memℓp_infty ⟨M, by
      rintro _ ⟨u, rfl⟩
      by_cases h : ∃ n : ℕ, n < K ∧ u = unitFin n
      · have hcast : ∀ (m : ℕ) (hu : u = unitFin m)
            (T : FiberHilbert hlsGroupoid (unitFin m) →L[ℂ] FiberHilbert hlsGroupoid (unitFin m)),
            ‖(hu ▸ T : FiberHilbert hlsGroupoid u →L[ℂ] FiberHilbert hlsGroupoid u)‖ = ‖T‖ := by
          rintro m rfl T; rfl
        dsimp only [AFun]
        rw [dif_pos h, hcast _ (Classical.choose_spec h).2 _]
        exact hd_norm (unitFin (Classical.choose h))
      · simp [AFun, dif_neg h, hM]⟩⟩
    have hA_lt : ∀ n < K, A (unitFin n) = d (unitFin n) := by
      intro n hn
      have h : ∃ m : ℕ, m < K ∧ unitFin n = unitFin m := ⟨n, hn, rfl⟩
      have hcast_eq : ∀ (m : ℕ) (heq : unitFin n = unitFin m) (hmn : m = n),
          (heq.symm ▸ d (unitFin m) :
            FiberHilbert hlsGroupoid (unitFin n) →L[ℂ] FiberHilbert hlsGroupoid (unitFin n)) =
            d (unitFin n) := by
        rintro m heq rfl
        have : heq = rfl := Subsingleton.elim _ _
        subst this; rfl
      dsimp only [A, AFun]
      rw [dif_pos h]
      exact hcast_eq (Classical.choose h) (Classical.choose_spec h).2
        (congr_arg Sigma.fst (Sum.inl.inj
          (congr_arg Subtype.val (Classical.choose_spec h).2))).symm
    have hA_ge : ∀ n ≥ K, A (unitFin n) = 0 := by
      intro n hn
      have h : ¬ ∃ m : ℕ, m < K ∧ unitFin n = unitFin m := by
        rintro ⟨m, hm, heq⟩
        have : n = m := congr_arg Sigma.fst (Sum.inl.inj (congr_arg Subtype.val heq))
        omega
      change AFun (unitFin n) = 0; simp [AFun, dif_neg h]
    have hA_inf : A unitInf = 0 := by
      have h : ¬ ∃ m : ℕ, m < K ∧ unitInf = unitFin m := by
        rintro ⟨_, _, heq⟩; cases congr_arg Subtype.val heq
      change AFun unitInf = 0; simp [AFun, dif_neg h]
    have hA_reg : IsLeftRegOp hlsGroupoid ⟨sFun, hs_cont, hs_cs⟩ A := by
      intro u ξ γ
      rcases units_cases u with ⟨n, rfl⟩ | rfl
      · obtain ⟨g, rfl⟩ := (fiberFinEquiv n).surjective γ
        by_cases hrange : N ≤ n ∧ n < K
        · rw [hA_lt n hrange.2, hd_fin_ge n hrange.1]
          let η₀ : SourceFiber hlsGroupoid (unitFin n) :=
            fiberFinEquiv n ((projHom n w)⁻¹ * g)
          rw [tsum_eq_single η₀]
          · have hmul_eq : hlsGroupoid.mul (fiberFinEquiv n g).1 (hlsGroupoid.inv η₀.1) =
                Sum.inl ⟨n, projHom n w⟩ := by
              change hlsMul (Sum.inl ⟨n, g⟩) (Sum.inl ⟨n, ((projHom n w)⁻¹ * g)⁻¹⟩) =
                Sum.inl ⟨n, projHom n w⟩
              rw [hlsMul_inl_same]
              refine congr_arg (fun x : FinGrp n => (Sum.inl ⟨n, x⟩ : HLS)) ?_
              group
            rw [hmul_eq]
            simp [sFun, hrange.1, hrange.2, shiftOp_apply, singleFinShift, η₀]
          · intro η hη
            obtain ⟨k, rfl⟩ := (fiberFinEquiv n).surjective η
            have hne_gk : g * k⁻¹ ≠ projHom n w := fun heq => hη (by
              simp only [η₀, ← heq]; congr 1; group)
            have hm : hlsGroupoid.mul (fiberFinEquiv n g).1
                (hlsGroupoid.inv (fiberFinEquiv n k).1) =
              (Sum.inl ⟨n, g * k⁻¹⟩ : HLS) := hlsMul_inl_same n g k⁻¹
            rw [hm]; simp [sFun, hne_gk]
        · have hA0 : A (unitFin n) = 0 := by
            by_cases hlt : n < K
            · rw [hA_lt n hlt, hd_fin_lt n (by omega)]
            · exact hA_ge n (by omega)
          have hs0 : ∀ η : SourceFiber hlsGroupoid (unitFin n),
              sFun (hlsGroupoid.mul (fiberFinEquiv n g).1 (hlsGroupoid.inv η.1)) = 0 := by
            intro η
            obtain ⟨k, rfl⟩ := (fiberFinEquiv n).surjective η
            have hm : hlsGroupoid.mul (fiberFinEquiv n g).1
                (hlsGroupoid.inv (fiberFinEquiv n k).1) =
              (Sum.inl ⟨n, g * k⁻¹⟩ : HLS) := hlsMul_inl_same n g k⁻¹
            rw [hm]
            simp only [sFun]; split_ifs with h <;> [exact False.elim (hrange ⟨h.1, h.2.1⟩); rfl]
          simp [hA0, hs0]
      · obtain ⟨v, rfl⟩ := fiberInfEquiv.surjective γ
        have hs0 : ∀ η : SourceFiber hlsGroupoid unitInf,
            sFun (hlsGroupoid.mul (fiberInfEquiv v).1 (hlsGroupoid.inv η.1)) = 0 := by
          intro η
          obtain ⟨z, rfl⟩ := fiberInfEquiv.surjective η
          rfl
        simp [hA_inf, hs0]
    exact ⟨A, ⟨⟨sFun, hs_cont, hs_cs⟩, hA_reg⟩, hA_lt, hA_ge, hA_inf⟩
  have hd_mem : d ∈ reducedCStar hlsGroupoid := by
    unfold reducedCStar; rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hc_lim) (ε / 2) (half_pos hε)
    obtain ⟨A, hAmem, hAlt, hAge, hAinf⟩ := htrunc (max K N)
    refine ⟨A, hAmem, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun u => ?_) (half_lt_self hε)
    rcases units_cases u with ⟨n, rfl⟩ | rfl
    · by_cases hlt : n < max K N
      · change ‖d (unitFin n) - A (unitFin n)‖ ≤ ε / 2
        rw [hAlt n hlt, sub_self, norm_zero]; exact (half_pos hε).le
      · have hnK : K ≤ n := le_trans (le_max_left _ _) (Nat.le_of_not_lt hlt)
        have hnN : N ≤ n := le_trans (le_max_right _ _) (Nat.le_of_not_lt hlt)
        change ‖d (unitFin n) - A (unitFin n)‖ ≤ ε / 2
        rw [hAge n (Nat.le_of_not_lt hlt), sub_zero, hd_fin_ge n hnN, norm_smul]
        have hcn : ‖c n‖ < ε / 2 := by simpa [dist_zero_right] using hK n hnK
        calc ‖c n‖ * ‖shiftOp (singleFinShift n (projHom n w))‖
            ≤ ‖c n‖ * 1 := mul_le_mul_of_nonneg_left (norm_shiftOp_le _) (norm_nonneg _)
          _ ≤ ε / 2 := by linarith
    · change ‖d unitInf - A unitInf‖ ≤ ε / 2
      rw [hd_inf, hAinf, sub_self, norm_zero]; exact (half_pos hε).le
  have hd_jeval : ∀ γ : HLS, jEval hlsGroupoid d γ =
      match γ with
      | Sum.inl ⟨n, g⟩ => if N ≤ n ∧ g = projHom n w then c n else 0
      | Sum.inr _ => 0 := by
    intro γ
    rcases γ with ⟨n, g⟩ | v
    · by_cases hn : N ≤ n
      · let dec : DecidableEq (SourceFiber hlsGroupoid (unitFin n)) := Classical.decEq _
        let e₁ : FiberHilbert hlsGroupoid (unitFin n) :=
          @lp.single _ (fun _ : SourceFiber hlsGroupoid (unitFin n) => ℂ) _ dec 2
            (fiberFinEquiv n 1) (1 : ℂ)
        change (d (unitFin n) e₁) (fiberFinEquiv n g) =
          if N ≤ n ∧ g = projHom n w then c n else 0
        rw [hd_fin_ge n hn]
        have hval : ((c n • shiftOp (singleFinShift n (projHom n w))) e₁) (fiberFinEquiv n g) =
            c n * e₁ (fiberFinEquiv n ((projHom n w)⁻¹ * g)) := rfl
        rw [hval]
        have he1_app : e₁ (fiberFinEquiv n ((projHom n w)⁻¹ * g)) =
            if fiberFinEquiv n ((projHom n w)⁻¹ * g) = fiberFinEquiv n 1 then (1 : ℂ) else 0 := by
          simp [e₁, lp.single_apply, Pi.single_apply]
        rw [he1_app]
        have heq_iff : (fiberFinEquiv n ((projHom n w)⁻¹ * g) = fiberFinEquiv n 1) ↔
            g = projHom n w := by
          rw [Equiv.apply_eq_iff_eq, inv_mul_eq_one, eq_comm]
        by_cases hg : g = projHom n w
        · rw [if_pos (heq_iff.mpr hg), if_pos ⟨hn, hg⟩, mul_one]
        · rw [if_neg (mt heq_iff.mp hg), if_neg (fun h => hg h.2), mul_zero]
      · change (d (unitFin n) _) _ = if N ≤ n ∧ g = projHom n w then c n else 0
        rw [hd_fin_lt n (Nat.lt_of_not_ge hn), if_neg (fun h => hn h.1)]; rfl
    · change (d unitInf _) _ = 0
      rw [hd_inf]; rfl
  exact ⟨d, hd_mem, lp.norm_le_of_forall_le hM hd_norm, hd_jeval⟩

/-! ### Section 7: Final assembly of the counterexample `a = b - ∑' r, d_r` -/

private lemma reducedCStar_isClosed : IsClosed (reducedCStar hlsGroupoid) :=
  isClosed_closure

private lemma reducedCStar_add {a b : RedAmbient hlsGroupoid}
    (ha : a ∈ reducedCStar hlsGroupoid) (hb : b ∈ reducedCStar hlsGroupoid) :
    a + b ∈ reducedCStar hlsGroupoid := by
  unfold reducedCStar; rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨A, hA, hdA⟩ := Metric.mem_closure_iff.mp ha (ε / 2) (half_pos hε)
  obtain ⟨B, hB, hdB⟩ := Metric.mem_closure_iff.mp hb (ε / 2) (half_pos hε)
  refine ⟨A + B, leftRegRange_add hA hB, ?_⟩
  rw [dist_eq_norm] at hdA hdB ⊢
  calc ‖a + b - (A + B)‖ = ‖(a - A) + (b - B)‖ := congr_arg norm (add_sub_add_comm a b A B)
    _ ≤ ‖a - A‖ + ‖b - B‖ := norm_add_le _ _
    _ < ε := by linarith

private lemma reducedCStar_sub {a b : RedAmbient hlsGroupoid}
    (ha : a ∈ reducedCStar hlsGroupoid) (hb : b ∈ reducedCStar hlsGroupoid) :
    a - b ∈ reducedCStar hlsGroupoid := by
  have hneg : -b ∈ reducedCStar hlsGroupoid := by
    unfold reducedCStar; rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨B, hB, hdB⟩ := Metric.mem_closure_iff.mp hb ε hε
    have hnb : -B = ambSmul (-1 : ℂ) B := ambSmul_neg_one B
    have hmemB : ambSmul (-1 : ℂ) B ∈ leftRegRange hlsGroupoid := leftRegRange_smul (-1) hB
    rw [← hnb] at hmemB
    refine ⟨-B, hmemB, ?_⟩
    have hdist : dist (-b) (-B) = dist b B := dist_neg_neg b B
    rw [hdist]; exact hdB
  rw [sub_eq_add_neg]
  exact reducedCStar_add ha hneg

private lemma jEval_add (a b : RedAmbient hlsGroupoid) (γ : HLS) :
    jEval hlsGroupoid (a + b) γ = jEval hlsGroupoid a γ + jEval hlsGroupoid b γ :=
  rfl

private lemma jEval_tsum (f : ℕ → RedAmbient hlsGroupoid)
    (hsm : Summable (fun r : ℕ => ‖f r‖)) (γ : HLS) :
    jEval hlsGroupoid (∑' r : ℕ, f r) γ = ∑' r : ℕ, jEval hlsGroupoid (f r) γ := by
  have hf : Summable f := Summable.of_norm hsm
  have hsum_j : ∀ k : ℕ, jEval hlsGroupoid (∑ r ∈ Finset.range k, f r) γ =
      ∑ r ∈ Finset.range k, jEval hlsGroupoid (f r) γ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, jEval_add, ih]
  have hlin : Tendsto (fun k : ℕ => ∑ r ∈ Finset.range k, jEval hlsGroupoid (f r) γ)
      atTop (𝓝 (jEval hlsGroupoid (∑' r : ℕ, f r) γ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hf.hasSum.tendsto_sum_nat) ε hε
    refine ⟨K, fun k hk => ?_⟩
    rw [dist_eq_norm, ← hsum_j k, ← jEval_sub]
    refine lt_of_le_of_lt (norm_jEval_le _ γ) ?_
    have hk' := hK k hk
    rwa [dist_eq_norm] at hk'
  have hsm_j : Summable (fun r : ℕ => jEval hlsGroupoid (f r) γ) :=
    Summable.of_norm_bounded hsm fun r => norm_jEval_le (f r) γ
  exact tendsto_nhds_unique hlin hsm_j.hasSum.tendsto_sum_nat

theorem not_main : ¬ (type_of% @OMA.S_mo_134030.main) := by
  intro hmain
  obtain ⟨b, hb_mem, hb_inf, hb_fin⟩ := exists_ghost_element
  have hj_cont : Continuous (jEval hlsGroupoid b) := continuous_jEval hb_mem
  have hj_inf : ∀ w : F2, jEval hlsGroupoid b (Sum.inr w) = 0 := fun w => by
    change (b unitInf _) _ = 0
    rw [hb_inf]; rfl
  have hj_lim : ∀ w : F2,
      Tendsto (fun n : ℕ => jEval hlsGroupoid b (Sum.inl ⟨n, projHom n w⟩)) atTop (𝓝 0) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro ε hε
    let xw : HLS := Sum.inr w
    have hball : Metric.ball (jEval hlsGroupoid b xw) ε ∈ 𝓝 (jEval hlsGroupoid b xw) :=
      Metric.ball_mem_nhds _ hε
    have hpre : (jEval hlsGroupoid b) ⁻¹' Metric.ball (0 : ℂ) ε ∈ @nhds HLS instTopHLS xw := by
      have h := (hj_cont.tendsto xw) hball
      rwa [show jEval hlsGroupoid b xw = 0 from hj_inf w] at h
    obtain ⟨V, hVsub, hV_open, hwV⟩ := (@_root_.mem_nhds_iff HLS instTopHLS xw _).mp hpre
    obtain ⟨N, hN⟩ := isOpen_hls_iff.mp hV_open w hwV
    exact ⟨N, fun n hn => by
      exact hVsub (hN n hn)⟩
  -- Enumerate F₂ surjectively by `enum : ℕ → F₂` (choosing distinct cutoff indices).
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat F2
  have hcut : ∀ r : ℕ, ∃ N : ℕ,
      (∀ n ≥ N, ‖jEval hlsGroupoid b (Sum.inl ⟨n, projHom n (enum r)⟩)‖ ≤
        (1 / 2 : ℝ) ^ (r + 3)) ∧
      (∀ q < r, enum q ≠ enum r → ∀ n ≥ N, projHom n (enum q) ≠ projHom n (enum r)) := by
    intro r
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hj_lim (enum r)))
      ((1 / 2 : ℝ) ^ (r + 3)) (by positivity)
    have hsep : ∀ q : Fin r, ∃ M : ℕ,
        enum q.1 ≠ enum r → ∀ n ≥ M, projHom n (enum q.1) ≠ projHom n (enum r) := fun q => by
      by_cases hne : enum q.1 ≠ enum r
      · obtain ⟨M, hM⟩ := eventually_projHom_ne hne
        exact ⟨M, fun _ => hM⟩
      · exact ⟨0, fun h => absurd h hne⟩
    choose M hM using hsep
    let N : ℕ := max N₀ (Finset.univ.sup M)
    refine ⟨N, fun n hn => ?_, fun q hq hne n hn => ?_⟩
    · have := hN₀ n (le_trans (le_max_left _ _) hn)
      rw [dist_zero_right] at this; exact this.le
    · exact hM ⟨q, hq⟩ hne n
        (le_trans (Finset.le_sup (f := M) (Finset.mem_univ (⟨q, hq⟩ : Fin r)))
          (le_trans (le_max_right _ _) hn))
  choose Ncut hNcut using hcut
  -- Pick only the FIRST index `r` where each `w` appears so supports are strictly disjoint.
  have hd_ex : ∀ r : ℕ, ∃ d : RedAmbient hlsGroupoid,
      d ∈ reducedCStar hlsGroupoid ∧
      ‖d‖ ≤ (1 / 2 : ℝ) ^ (r + 3) ∧
      (∀ γ : HLS, jEval hlsGroupoid d γ =
        if ∀ q < r, enum q ≠ enum r then
          match γ with
          | Sum.inl ⟨n, g⟩ => if Ncut r ≤ n ∧ g = projHom n (enum r) then
              jEval hlsGroupoid b (Sum.inl ⟨n, projHom n (enum r)⟩) else 0
          | Sum.inr _ => 0
        else 0) := by
    intro r
    classical
    by_cases hfirst : ∀ q < r, enum q ≠ enum r
    · obtain ⟨d, hdm, hdn, hdj⟩ := exists_tail_diag (enum r) (Ncut r)
        (fun n => jEval hlsGroupoid b (Sum.inl ⟨n, projHom n (enum r)⟩))
        ((1 / 2 : ℝ) ^ (r + 3)) (by positivity) (hj_lim (enum r)) (hNcut r).1
      exact ⟨d, hdm, hdn, fun γ => by rw [if_pos hfirst]; exact hdj γ⟩
    · exact ⟨0, subset_closure leftRegRange_zero, by rw [norm_zero]; positivity,
        fun γ => by rw [if_neg hfirst]; rfl⟩
  choose dSeq hd_mem hd_norm hd_jeval using hd_ex
  have hgeom : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 3)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (add_left_injective 3)
  have hd_sum_norm : Summable (fun r : ℕ => ‖dSeq r‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd_norm hgeom
  have hd_sum : Summable dSeq := hd_sum_norm.of_norm
  let d : RedAmbient hlsGroupoid := ∑' r : ℕ, dSeq r
  have hd_in : d ∈ reducedCStar hlsGroupoid := by
    have hfin_mem : ∀ k : ℕ, (∑ r ∈ Finset.range k, dSeq r) ∈ reducedCStar hlsGroupoid := by
      intro k
      induction k with
      | zero => exact subset_closure leftRegRange_zero
      | succ k ih =>
        rw [Finset.sum_range_succ]; exact reducedCStar_add ih (hd_mem k)
    exact reducedCStar_isClosed.mem_of_tendsto hd_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall hfin_mem)
  have hd_le : ‖d‖ ≤ 1 / 4 := by
    have htsum_eq : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 3)) = 1 / 4 := by
      have h1 : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 3)) =
          fun r : ℕ => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ r := funext fun r => by
        rw [pow_add]; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    calc ‖d‖ ≤ ∑' r : ℕ, ‖dSeq r‖ := norm_tsum_le_tsum_norm hd_sum_norm
      _ ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 3) := Summable.tsum_le_tsum hd_norm hd_sum_norm hgeom
      _ = 1 / 4 := htsum_eq
  have hj_d : ∀ γ : HLS, jEval hlsGroupoid d γ = ∑' r : ℕ, jEval hlsGroupoid (dSeq r) γ :=
    jEval_tsum dSeq hd_sum_norm
  let a : RedAmbient hlsGroupoid := b - d
  have ha_mem : a ∈ reducedCStar hlsGroupoid := reducedCStar_sub hb_mem hd_in
  -- Key property: `elemSupport hlsGroupoid a` contains no point `Sum.inr w` of the limit fiber.
  have hno_inf : ∀ w : F2, Sum.inr w ∉ elemSupport hlsGroupoid a := by
    classical
    intro w
    let r₀ : ℕ := Nat.find (henum_surj w)
    have hr₀_eq : enum r₀ = w := Nat.find_spec (henum_surj w)
    have hr₀_first : ∀ q < r₀, enum q ≠ enum r₀ := fun q hq heq =>
      Nat.find_min (henum_surj w) hq (heq.trans hr₀_eq)
    have hzero_on : ∀ γ ∈ tailBisect w (Ncut r₀), jEval hlsGroupoid a γ = 0 := by
      intro γ hγ
      rw [jEval_sub, hj_d γ]
      rcases hγ with h1 | ⟨n, hn, hγeq⟩
      · rw [Set.mem_singleton_iff.mp h1, hj_inf w]
        have hall0 : ∀ r : ℕ, jEval hlsGroupoid (dSeq r) (Sum.inr w : HLS) = 0 := fun r => by
          have hdr := hd_jeval r (Sum.inr w : HLS)
          split_ifs at hdr <;> exact hdr
        simp [hall0]
      · rw [hγeq, ← hr₀_eq, tsum_eq_single r₀]
        · have hval : jEval hlsGroupoid (dSeq r₀) (Sum.inl ⟨n, projHom n (enum r₀)⟩ : HLS) =
              jEval hlsGroupoid b (Sum.inl ⟨n, projHom n (enum r₀)⟩ : HLS) := by
            have hd0 := hd_jeval r₀ (Sum.inl ⟨n, projHom n (enum r₀)⟩ : HLS)
            rw [if_pos hr₀_first] at hd0
            dsimp only at hd0
            rw [if_pos ⟨hn, rfl⟩] at hd0
            exact hd0
          exact sub_eq_zero.mpr hval.symm
        · intro r hr
          have hdr := hd_jeval r (Sum.inl ⟨n, projHom n (enum r₀)⟩ : HLS)
          by_cases hfirst : ∀ q < r, enum q ≠ enum r
          · rw [if_pos hfirst] at hdr
            dsimp only at hdr
            by_cases hcond : Ncut r ≤ n ∧ projHom n (enum r₀) = projHom n (enum r)
            · exfalso
              rcases lt_or_gt_of_ne hr with hlt | hgt
              · exact (hNcut r₀).2 r hlt (hr₀_first r hlt) n hn hcond.2.symm
              · exact (hNcut r).2 r₀ hgt (hfirst r₀ hgt) n hcond.1 hcond.2
            · rwa [if_neg hcond] at hdr
          · rwa [if_neg hfirst] at hdr
    intro hmem
    have hmem' : (Sum.inr w : HLS) ∈ @closure HLS instTopHLS
        (Function.support (jEval hlsGroupoid a)) := hmem
    obtain ⟨γ, hγU, hγsupp⟩ :=
      (@mem_closure_iff HLS instTopHLS _ _).mp hmem' (tailBisect w (Ncut r₀))
        (isOpen_tailBisect w (Ncut r₀)) (mem_tailBisect_self w (Ncut r₀))
    exact hγsupp (hzero_on γ hγU)
  -- Apply the assumed statement to `a` with `ε = 1 / 2`.
  obtain ⟨s, A, hA_reg, hA_norm, hA_supp⟩ :=
    hmain HLS hlsGroupoid a ha_mem (1 / 2 : ℝ) (by norm_num)
  -- Since `tsupport s.1` is compact and disjoint from `G_∞`, it touches only finitely many fibers.
  let fibSet : ℕ → Set HLS := fun n => {γ : HLS | ∃ g : FinGrp n, γ = Sum.inl ⟨n, g⟩}
  have hfib_open : ∀ n : ℕ, IsOpen (fibSet n) := fun n => by
    rw [isOpen_hls_iff]; rintro w ⟨_, h⟩; cases h
  have hcov : tsupport s.1 ⊆ ⋃ n : ℕ, fibSet n := fun γ hγ => by
    rcases γ with ⟨n, g⟩ | w
    · exact Set.mem_iUnion.mpr ⟨n, g, rfl⟩
    · exact False.elim (hno_inf w (hA_supp hγ))
  obtain ⟨F, hF⟩ := s.2.2.elim_finite_subcover fibSet hfib_open hcov
  let M : ℕ := F.sup id + 1
  have hs_M : ∀ g : FinGrp M, s.1 (Sum.inl ⟨M, g⟩ : HLS) = 0 := fun g => by
    by_contra hne
    have hmem : (Sum.inl ⟨M, g⟩ : HLS) ∈ tsupport s.1 := subset_tsupport s.1 hne
    obtain ⟨n, hnF, g', heq⟩ := Set.mem_iUnion₂.mp (hF hmem)
    have hMn : M = n := congr_arg Sigma.fst (Sum.inl.inj heq)
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
    omega
  have hA_M : A (unitFin M) = 0 := by
    ext ξ γ
    rw [hA_reg (unitFin M) ξ γ]
    obtain ⟨g, rfl⟩ := (fiberFinEquiv M).surjective γ
    have hall0 : ∀ η : SourceFiber hlsGroupoid (unitFin M),
        s.1 (hlsGroupoid.mul (fiberFinEquiv M g).1 (hlsGroupoid.inv η.1)) * ξ η = 0 := by
      intro η
      obtain ⟨k, rfl⟩ := (fiberFinEquiv M).surjective η
      have hmul : hlsGroupoid.mul (fiberFinEquiv M g).1 (hlsGroupoid.inv (fiberFinEquiv M k).1) =
          (Sum.inl ⟨M, g * k⁻¹⟩ : HLS) := hlsMul_inl_same M g k⁻¹
      rw [hmul, hs_M, zero_mul]
    simp [hall0]
  have hlow : (3 / 4 : ℝ) ≤ ‖a - A‖ := by
    have h1 : ‖(a - A) (unitFin M)‖ ≤ ‖a - A‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (a - A) (unitFin M)
    have h2 : (a - A) (unitFin M) = b (unitFin M) - d (unitFin M) := by
      change (b (unitFin M) - d (unitFin M)) - A (unitFin M) = _
      rw [hA_M, sub_zero]
    have h3 : ‖b (unitFin M)‖ - ‖d (unitFin M)‖ ≤ ‖b (unitFin M) - d (unitFin M)‖ :=
      norm_sub_norm_le _ _
    have h4 : ‖d (unitFin M)‖ ≤ 1 / 4 :=
      le_trans (lp.norm_apply_le_norm ENNReal.top_ne_zero d (unitFin M)) hd_le
    have h5 : 1 ≤ ‖b (unitFin M)‖ := hb_fin M
    rw [h2] at h1
    linarith
  linarith

end MO134030

/-- Disproof of MathOverflow 134030. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134030.main) :=
  MO134030.not_main
