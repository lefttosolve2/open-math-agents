import OMAStatements.S_mo_203977

/-!
# Disproof of MathOverflow 203977

We construct a free, ergodic, measure-preserving, Ozawa–Popa weakly compact action of the countable
discrete free group `F₂ = FreeGroup (Fin 2)` on a compact metrizable (non-atomic) probability group
`(K, μK)` whose Calkin-projected Koopman representation is not weakly contained in `λ_{F₂}`.

- `K` is the closure of the image of `ρ : F₂ → (∏ k, ZMod (2^(k+1))) × (∏ m, SL₂(ZMod (m+2)))`,
  where the second factor is the residual-finiteness reduction of Sanov's faithful representation
  `a ↦ [[1,2],[0,1]]`, `b ↦ [[1,0],[2,1]]` into `SL₂(ℤ)`, and the first factor sends `a ↦ 1`,
  `b ↦ 0` in each `ZMod (2^(k+1))`.
- Normalized Haar measure `μK` on `K` is a non-atomic, left/right/inverse-invariant probability
  measure; left translation by `ρ(F₂)` is everywhere free, ergodic (by density of `ρ(F₂)` and
  continuity of translation on `L²(K, μK)`), and Ozawa–Popa weakly compact (via symmetric diagonal
  kernels `η_U(x, y) = μK(U)^(-1/2) 1_U(x⁻¹ y)`).
- The characters `ψ_k(x) = exp(2πi · val(x_k) / 2^(k+1))` form an orthonormal sequence in
  `L²(K, μK)` with `‖(π(a) + π(a⁻¹) + π(b) + π(b⁻¹)) ψ_k‖ = 2 + 2 cos(2π / 2^(k+1)) → 4`, giving
  `calkinNorm T ≥ 4` via compactness + Bessel's inequality.
- Schur's test with weight `w(h) = (1/2)^|h|` on the Cayley tree of `F₂` gives
  `leftRegNorm {a, a⁻¹, b, b⁻¹} 1 ≤ 7/2 < 4`.
-/

open MeasureTheory

namespace Disproof203977

open OMA.S_mo_203977

/-! ### Part 1: Free group `F₂`, Sanov representation, and Schur bound `leftRegNorm ≤ 7 / 2` -/

abbrev F2 : Type := FreeGroup (Fin 2)

def ga : F2 := FreeGroup.of 0
def gb : F2 := FreeGroup.of 1

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

def matA : SL2Z := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩
def matB : SL2Z := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

def sanovHom : F2 →* SL2Z :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then matA else matB)

def actSL (M : SL2Z) (p : ℤ × ℤ) : ℤ × ℤ :=
  (M.1 0 0 * p.1 + M.1 0 1 * p.2, M.1 1 0 * p.1 + M.1 1 1 * p.2)

lemma actSL_one (p : ℤ × ℤ) : actSL 1 p = p := by
  simp [actSL]

lemma actSL_mul (M N : SL2Z) (p : ℤ × ℤ) :
    actSL (M * N) p = actSL M (actSL N p) := by
  ext <;> simp [actSL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma actSL_matA (p : ℤ × ℤ) : actSL matA p = (p.1 + 2 * p.2, p.2) := by
  simp [actSL, matA]

lemma actSL_matA_inv (p : ℤ × ℤ) : actSL matA⁻¹ p = (p.1 - 2 * p.2, p.2) := by
  have h : actSL matA (p.1 - 2 * p.2, p.2) = p := by simp [actSL_matA]
  have h2 := congrArg (actSL matA⁻¹) h
  rw [← actSL_mul, inv_mul_cancel, actSL_one] at h2
  exact h2.symm

lemma actSL_matB (p : ℤ × ℤ) : actSL matB p = (p.1, 2 * p.1 + p.2) := by
  simp [actSL, matB]

lemma actSL_matB_inv (p : ℤ × ℤ) : actSL matB⁻¹ p = (p.1, -2 * p.1 + p.2) := by
  have h : actSL matB (p.1, -2 * p.1 + p.2) = p := by simp [actSL_matB]
  have h2 := congrArg (actSL matB⁻¹) h
  rw [← actSL_mul, inv_mul_cancel, actSL_one] at h2
  exact h2.symm

lemma actSL_matA_zpow (n : ℤ) (p : ℤ × ℤ) :
    actSL (matA ^ n) p = (p.1 + 2 * n * p.2, p.2) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp [actSL_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, actSL_mul, actSL_matA, ih]
    ext
    · simp; ring
    · simp
  | pred k ih =>
    rw [zpow_sub, zpow_one, actSL_mul, actSL_matA_inv, ih]
    ext
    · simp; ring
    · simp

lemma actSL_matB_zpow (n : ℤ) (p : ℤ × ℤ) :
    actSL (matB ^ n) p = (p.1, 2 * n * p.1 + p.2) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp [actSL_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, actSL_mul, actSL_matB, ih]
    ext
    · simp
    · simp; ring
  | pred k ih =>
    rw [zpow_sub, zpow_one, actSL_mul, actSL_matB_inv, ih]
    ext
    · simp
    · simp; ring

lemma ping_matA {n : ℤ} (hn : n ≠ 0) {p : ℤ × ℤ} (hp : |p.1| < |p.2|) :
    |(actSL (matA ^ n) p).2| < |(actSL (matA ^ n) p).1| ∧
    |p.1| + |p.2| < |(actSL (matA ^ n) p).1| + |(actSL (matA ^ n) p).2| := by
  rw [actSL_matA_zpow]
  have hn1 : 1 ≤ |n| := Int.one_le_abs hn
  have h1 : |2 * n * p.2| = 2 * |n| * |p.2| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  have h2 : 2 * |p.2| ≤ |2 * n * p.2| := by rw [h1]; nlinarith [abs_nonneg p.2]
  have h3 : |2 * n * p.2| - |p.1| ≤ |p.1 + 2 * n * p.2| := by
    have := abs_sub_abs_le_abs_sub (2 * n * p.2) (-p.1)
    simp only [sub_neg_eq_add, abs_neg] at this
    linarith [show |2 * n * p.2 + p.1| = |p.1 + 2 * n * p.2| by rw [add_comm]]
  exact ⟨by linarith, by linarith⟩

lemma ping_matB {n : ℤ} (hn : n ≠ 0) {p : ℤ × ℤ} (hp : |p.2| < |p.1|) :
    |(actSL (matB ^ n) p).1| < |(actSL (matB ^ n) p).2| ∧
    |p.1| + |p.2| < |(actSL (matB ^ n) p).1| + |(actSL (matB ^ n) p).2| := by
  rw [actSL_matB_zpow]
  have hn1 : 1 ≤ |n| := Int.one_le_abs hn
  have h1 : |2 * n * p.1| = 2 * |n| * |p.1| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  have h2 : 2 * |p.1| ≤ |2 * n * p.1| := by rw [h1]; nlinarith [abs_nonneg p.1]
  have h3 : |2 * n * p.1| - |p.2| ≤ |2 * n * p.1 + p.2| := by
    have := abs_sub_abs_le_abs_sub (2 * n * p.1) (-p.2)
    simp only [sub_neg_eq_add, abs_neg] at this
    linarith
  exact ⟨by linarith, by linarith⟩

def splitRun (i : Fin 2) (b : Bool) : List (Fin 2 × Bool) → ℕ × List (Fin 2 × Bool)
  | [] => (0, [])
  | (j, c) :: rest =>
    if j = i ∧ c = b then
      let (k, r) := splitRun i b rest
      (k + 1, r)
    else
      (0, (j, c) :: rest)

lemma splitRun_spec (i : Fin 2) (b : Bool) (L : List (Fin 2 × Bool)) :
    L = List.replicate (splitRun i b L).1 (i, b) ++ (splitRun i b L).2 ∧
    ((splitRun i b L).2 = [] ∨ (splitRun i b L).2.head? ≠ some (i, b)) := by
  induction L with
  | nil => simp [splitRun]
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    simp only [splitRun]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rcases ih with ⟨h1, h2⟩
      exact ⟨by simpa [List.replicate_succ] using congrArg (List.cons (j, c)) h1, h2⟩
    · refine ⟨by simp, Or.inr ?_⟩
      intro heq
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at heq
      exact h heq

lemma sanovHom_mk_replicate (i : Fin 2) (b : Bool) (k : ℕ) :
    sanovHom (FreeGroup.mk (List.replicate k (i, b))) =
      (if i = 0 then matA else matB) ^ (if b then (k : ℤ) else -(k : ℤ)) := by
  induction k with
  | zero =>
    change sanovHom 1 = _
    simp
  | succ k ih =>
    have hmk : FreeGroup.mk (List.replicate (k + 1) (i, b)) =
        FreeGroup.mk [(i, b)] * FreeGroup.mk (List.replicate k (i, b)) := by
      simp [List.replicate_succ, FreeGroup.mul_mk]
    rw [hmk, map_mul, ih]
    have h1 : sanovHom (FreeGroup.mk [(i, b)]) =
        if b then (if i = 0 then matA else matB) else (if i = 0 then matA else matB)⁻¹ := by
      cases b with
      | true =>
        change sanovHom (FreeGroup.of i) = _
        simp [sanovHom]
      | false =>
        change sanovHom (FreeGroup.of i)⁻¹ = _
        simp [sanovHom]
    rw [h1]
    cases b with
    | true =>
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [show -((k : ℤ) + 1) = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one]

lemma isReduced_tail_of_append {L1 L2 : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced (L1 ++ L2)) : FreeGroup.IsReduced L2 := by
  induction L1 with
  | nil => exact h
  | cons a t ih => exact ih (List.IsChain.tail h)

lemma ping_pong_reduced : ∀ (N : ℕ) (L : List (Fin 2 × Bool)),
    L.length ≤ N → FreeGroup.IsReduced L →
    ∀ (i : Fin 2) (b : Bool) (tl : List (Fin 2 × Bool)), L = (i, b) :: tl →
      ∃ p : ℤ × ℤ,
        |p.1| + |p.2| < |(actSL (sanovHom (FreeGroup.mk L)) p).1| +
          |(actSL (sanovHom (FreeGroup.mk L)) p).2| ∧
        (i = 0 → |(actSL (sanovHom (FreeGroup.mk L)) p).2| <
          |(actSL (sanovHom (FreeGroup.mk L)) p).1|) ∧
        (i = 1 → |(actSL (sanovHom (FreeGroup.mk L)) p).1| <
          |(actSL (sanovHom (FreeGroup.mk L)) p).2|) := by
  intro N
  induction N with
  | zero =>
    intro L hlen _ i b tl hL; subst hL; simp at hlen
  | succ N ih =>
    intro L hlen hred i b tl hL
    have hsp := splitRun_spec i b tl
    set k := (splitRun i b tl).1
    set r := (splitRun i b tl).2
    have hL_eq : L = List.replicate (k + 1) (i, b) ++ r := by
      rw [hL, hsp.1, List.replicate_succ, List.cons_append]
    have hr_len : r.length ≤ N := by
      have := congrArg List.length hL_eq
      simp only [List.length_append, List.length_replicate] at this
      omega
    have hr_red : FreeGroup.IsReduced r := by
      rw [hL_eq] at hred; exact isReduced_tail_of_append hred
    set m : ℤ := if b then ((k + 1 : ℕ) : ℤ) else -((k + 1 : ℕ) : ℤ)
    have hne : m ≠ 0 := by cases b <;> simp [m] <;> omega
    have hmk : sanovHom (FreeGroup.mk L) =
        (if i = 0 then matA else matB) ^ m * sanovHom (FreeGroup.mk r) := by
      rw [hL_eq, ← FreeGroup.mul_mk, map_mul, sanovHom_mk_replicate]
    cases hr : r with
    | nil =>
      have hmk0 : sanovHom (FreeGroup.mk L) = (if i = 0 then matA else matB) ^ m := by
        rw [hmk, hr]; change _ * sanovHom 1 = _; simp
      fin_cases i
      · refine ⟨(0, 1), ?_, ?_, ?_⟩
        · rw [hmk0]; simp only [Fin.zero_eta, ↓reduceIte]
          exact (ping_matA hne (by norm_num : |(0 : ℤ)| < |(1 : ℤ)|)).2
        · intro _; rw [hmk0]; simp only [Fin.zero_eta, ↓reduceIte]
          exact (ping_matA hne (by norm_num : |(0 : ℤ)| < |(1 : ℤ)|)).1
        · intro h; exact absurd h (by decide)
      · refine ⟨(1, 0), ?_, ?_, ?_⟩
        · rw [hmk0]; simp only [Fin.mk_one, Fin.one_eq_zero_iff]
          exact (ping_matB hne (by norm_num : |(0 : ℤ)| < |(1 : ℤ)|)).2
        · intro h; exact absurd h (by decide)
        · intro _; rw [hmk0]; simp only [Fin.mk_one, Fin.one_eq_zero_iff]
          exact (ping_matB hne (by norm_num : |(0 : ℤ)| < |(1 : ℤ)|)).1
    | cons hd2 tl2 =>
      rcases hd2 with ⟨j, c⟩
      have hji : j ≠ i := by
        intro hjeq; subst hjeq
        have hnc : c ≠ b := by
          intro hceq; subst hceq
          rcases hsp.2 with hnil | hhd
          · exact List.cons_ne_nil _ _ (hr.symm.trans hnil)
          · exact hhd (by simp [hr])
        have hchain : FreeGroup.IsReduced ((j, b) :: (j, c) :: tl2) := by
          have hrep : List.replicate (k + 1) (j, b) = List.replicate k (j, b) ++ [(j, b)] :=
            List.replicate_succ'
          rw [hL_eq, hr, hrep, List.append_assoc] at hred
          exact isReduced_tail_of_append hred
        have hrel := List.IsChain.rel hchain
        cases b <;> cases c <;> simp_all
      rcases ih r hr_len hr_red j c tl2 hr with ⟨p, hgrow, h0, h1⟩
      set q := actSL (sanovHom (FreeGroup.mk r)) p
      refine ⟨p, ?_, ?_, ?_⟩
      · rw [hmk, actSL_mul]
        fin_cases i
        · have hj1 : j = 1 := by fin_cases j <;> simp_all
          simp only [Fin.zero_eta, ↓reduceIte]
          exact lt_trans hgrow (ping_matA hne (h1 hj1)).2
        · have hj0 : j = 0 := by fin_cases j <;> simp_all
          simp only [Fin.mk_one, Fin.one_eq_zero_iff]
          exact lt_trans hgrow (ping_matB hne (h0 hj0)).2
      · intro hi; subst hi
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        rw [hmk, actSL_mul]; simp only [↓reduceIte]
        exact (ping_matA hne (h1 hj1)).1
      · intro hi; subst hi
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        rw [hmk, actSL_mul]; simp only [Fin.one_eq_zero_iff]
        exact (ping_matB hne (h0 hj0)).1

lemma sanovHom_injective : Function.Injective sanovHom := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  cases htw : w.toWord with
  | nil =>
    rw [← hmk, htw]
    rfl
  | cons hd tl =>
    rcases hd with ⟨i, b⟩
    rcases ping_pong_reduced w.toWord.length w.toWord le_rfl FreeGroup.isReduced_toWord
      i b tl htw with ⟨p, hgrow, _, _⟩
    rw [hmk, hw, actSL_one] at hgrow
    exact absurd hgrow (lt_irrefl _)

/-! ### Schur's test upper bound: `leftRegNorm S_gen (fun _ => 1) ≤ 7 / 2` -/

def Sgen : Finset F2 := {ga, ga⁻¹, gb, gb⁻¹}

lemma Sgen_distinct :
    ga ≠ ga⁻¹ ∧ ga ≠ gb ∧ ga ≠ gb⁻¹ ∧ ga⁻¹ ≠ gb ∧ ga⁻¹ ≠ gb⁻¹ ∧ gb ≠ gb⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg FreeGroup.toWord h; simp [ga, gb, FreeGroup.invRev] at this)

lemma inv_mem_Sgen {g : F2} (hg : g ∈ Sgen) : g⁻¹ ∈ Sgen := by
  simp only [Sgen, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl <;> simp

noncomputable def treeWeight (h : F2) : ℝ :=
  (1 / 2 : ℝ) ^ h.toWord.length

lemma treeWeight_pos (h : F2) : 0 < treeWeight h := by
  unfold treeWeight; positivity

lemma toWord_gen_mul (i : Fin 2) (b : Bool) (h : F2) :
    (FreeGroup.mk [(i, b)] * h).toWord.length =
      match h.toWord with
      | [] => 1
      | y :: rest => if i = y.1 ∧ b = !y.2 then rest.length else rest.length + 2 := by
  have hred_eq : FreeGroup.reduce h.toWord = h.toWord := by
    rw [← FreeGroup.toWord_mk, FreeGroup.mk_toWord]
  have h1 : (FreeGroup.mk [(i, b)] * h).toWord = FreeGroup.reduce ((i, b) :: h.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := h)]
    rw [FreeGroup.mul_mk, FreeGroup.toWord_mk, List.singleton_append]
  rw [h1, FreeGroup.reduce.cons, hred_eq]
  cases h.toWord with
  | nil => simp
  | cons y rest =>
    dsimp only
    split_ifs <;> simp

lemma sum_treeWeight_ratio (h : F2) :
    ∑ g ∈ Sgen, treeWeight (g⁻¹ * h) / treeWeight h ≤ 7 / 2 := by
  rcases Sgen_distinct with ⟨h1, h2, h3, h4, h5, h6⟩
  have hsum : ∑ g ∈ Sgen, treeWeight (g⁻¹ * h) / treeWeight h =
      treeWeight (ga⁻¹ * h) / treeWeight h +
      treeWeight (ga * h) / treeWeight h +
      treeWeight (gb⁻¹ * h) / treeWeight h +
      treeWeight (gb * h) / treeWeight h := by
    simp only [Sgen, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h1, h2, h3, h4, h5, h6, or_self, not_false_eq_true, Finset.sum_singleton, inv_inv]
    ring
  rw [hsum]
  have hga : ga = FreeGroup.mk [(0, true)] := rfl
  have hgai : ga⁻¹ = FreeGroup.mk [(0, false)] := rfl
  have hgb : gb = FreeGroup.mk [(1, true)] := rfl
  have hgbi : gb⁻¹ = FreeGroup.mk [(1, false)] := rfl
  have l1 := toWord_gen_mul 0 false h
  have l2 := toWord_gen_mul 0 true h
  have l3 := toWord_gen_mul 1 false h
  have l4 := toWord_gen_mul 1 true h
  rw [← hgai] at l1; rw [← hga] at l2; rw [← hgbi] at l3; rw [← hgb] at l4
  unfold treeWeight
  cases hw : h.toWord with
  | nil =>
    rw [hw] at l1 l2 l3 l4
    simp only [List.length_nil] at l1 l2 l3 l4 ⊢
    rw [l1, l2, l3, l4]
    norm_num
  | cons y rest =>
    rw [hw] at l1 l2 l3 l4
    rcases y with ⟨yi, yb⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ rest.length := by positivity
    have hden : (1 / 2 : ℝ) ^ (rest.length + 1) = (1 / 2 : ℝ) ^ rest.length * (1 / 2) := by
      rw [pow_succ]
    have hpow2 : (1 / 2 : ℝ) ^ (rest.length + 2) = (1 / 2 : ℝ) ^ rest.length * (1 / 4) := by
      rw [pow_succ, pow_succ]; ring
    simp only [List.length_cons]
    fin_cases yi <;> cases yb <;> simp at l1 l2 l3 l4 <;>
      rw [l1, l2, l3, l4, hden, hpow2] <;> field_simp <;> linarith

lemma sum_treeWeight_ratio_mul (h : F2) :
    ∑ g ∈ Sgen, treeWeight (g * h) / treeWeight h ≤ 7 / 2 := by
  have heq : ∑ g ∈ Sgen, treeWeight (g * h) / treeWeight h =
      ∑ g ∈ Sgen, treeWeight (g⁻¹ * h) / treeWeight h := by
    refine Finset.sum_bij (fun g _ => g⁻¹) (fun g hg => inv_mem_Sgen hg)
      (fun a _ b _ hab => inv_injective hab)
      (fun b hb => ⟨b⁻¹, inv_mem_Sgen hb, inv_inv b⟩)
      (fun g _ => by simp)
  rw [heq]
  exact sum_treeWeight_ratio h

lemma leftRegNorm_Sgen_le : leftRegNorm Sgen (fun _ => 1) ≤ 7 / 2 := by
  unfold leftRegNorm
  refine csSup_le ?_ ?_
  · refine ⟨0, 0, by simp, ?_⟩
    simp
  · rintro r ⟨f, hf, rfl⟩
    have hf_summ : Summable (fun h : F2 => ‖f h‖ ^ 2) := by
      have hmem := lp.memℓp f
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hmem
      simpa using hmem
    have hf_tsum : ∑' h : F2, ‖f h‖ ^ 2 ≤ 1 := by
      have hsq := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      rw [← hsq]
      nlinarith [norm_nonneg f]
    have hpt : ∀ h : F2, ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2 ≤
        (7 / 2 : ℝ) * ∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2 := by
      intro h
      have htri : ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ≤
          ∑ g ∈ Sgen, Real.sqrt (treeWeight (g⁻¹ * h) / treeWeight h) *
            (Real.sqrt (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖) := by
        calc ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖
            ≤ ∑ g ∈ Sgen, ‖(1 : ℂ) * f (g⁻¹ * h)‖ := norm_sum_le _ _
          _ = ∑ g ∈ Sgen, Real.sqrt (treeWeight (g⁻¹ * h) / treeWeight h) *
                (Real.sqrt (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              have hp1 := treeWeight_pos h
              have hp2 := treeWeight_pos (g⁻¹ * h)
              rw [one_mul, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
              have hcancel : (treeWeight (g⁻¹ * h) / treeWeight h) *
                  (treeWeight h / treeWeight (g⁻¹ * h)) = 1 := by field_simp
              rw [hcancel, Real.sqrt_one, one_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sgen
        (fun g => Real.sqrt (treeWeight (g⁻¹ * h) / treeWeight h))
        (fun g => Real.sqrt (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖)
      have hsq_le : ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2 ≤
          (∑ g ∈ Sgen, treeWeight (g⁻¹ * h) / treeWeight h) *
          (∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2) := by
        calc ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2
            ≤ (∑ g ∈ Sgen, Real.sqrt (treeWeight (g⁻¹ * h) / treeWeight h) *
                (Real.sqrt (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖)) ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ g ∈ Sgen, Real.sqrt (treeWeight (g⁻¹ * h) / treeWeight h) ^ 2) *
              (∑ g ∈ Sgen, (Real.sqrt (treeWeight h / treeWeight (g⁻¹ * h)) *
                ‖f (g⁻¹ * h)‖) ^ 2) := hcs
          _ = (∑ g ∈ Sgen, treeWeight (g⁻¹ * h) / treeWeight h) *
              (∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2) := by
              congr 1
              · refine Finset.sum_congr rfl fun g _ => ?_
                have hp1 := treeWeight_pos h; have hp2 := treeWeight_pos (g⁻¹ * h)
                exact Real.sq_sqrt (by positivity)
              · refine Finset.sum_congr rfl fun g _ => ?_
                have hp1 := treeWeight_pos h; have hp2 := treeWeight_pos (g⁻¹ * h)
                rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h2nd_nn : 0 ≤ ∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2 :=
        Finset.sum_nonneg fun g _ => by
          have hp1 := treeWeight_pos h; have hp2 := treeWeight_pos (g⁻¹ * h); positivity
      exact le_trans hsq_le (mul_le_mul_of_nonneg_right (sum_treeWeight_ratio h) h2nd_nn)
    have hsumm_g : ∀ g ∈ Sgen,
        Summable (fun h : F2 => (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2) := by
      intro g _
      have hshift : Summable (fun h : F2 => ‖f (g⁻¹ * h)‖ ^ 2) :=
        hf_summ.comp_injective (mul_right_injective g⁻¹)
      refine Summable.of_nonneg_of_le (fun h => by
          have hp1 := treeWeight_pos h; have hp2 := treeWeight_pos (g⁻¹ * h); positivity)
        (fun h => ?_) (hshift.mul_left (7 / 2))
      have hratio : treeWeight h / treeWeight (g⁻¹ * h) ≤ 7 / 2 := by
        have := sum_treeWeight_ratio_mul (g⁻¹ * h)
        have hle : treeWeight (g * (g⁻¹ * h)) / treeWeight (g⁻¹ * h) ≤
            ∑ g' ∈ Sgen, treeWeight (g' * (g⁻¹ * h)) / treeWeight (g⁻¹ * h) :=
          Finset.single_le_sum
            (f := fun g' => treeWeight (g' * (g⁻¹ * h)) / treeWeight (g⁻¹ * h))
            (fun g' _ => by
              have hp1 := treeWeight_pos (g' * (g⁻¹ * h)); have hp2 := treeWeight_pos (g⁻¹ * h)
              positivity) ‹g ∈ Sgen›
        simpa [mul_inv_cancel_left] using le_trans hle this
      exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have hsumm_rhs : Summable (fun h : F2 =>
        (7 / 2 : ℝ) * ∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2) :=
      (summable_sum hsumm_g).mul_left (7 / 2)
    have hsumm_lhs : Summable (fun h : F2 => ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hsumm_rhs
    have htsum_le : ∑' h : F2, ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
      calc ∑' h : F2, ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2
          ≤ ∑' h : F2, (7 / 2 : ℝ) *
              ∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2 :=
            hsumm_lhs.tsum_le_tsum hpt hsumm_rhs
        _ = (7 / 2 : ℝ) * ∑' h : F2,
              ∑ g ∈ Sgen, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2 :=
            tsum_mul_left
        _ = (7 / 2 : ℝ) * ∑ g ∈ Sgen,
              ∑' h : F2, (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2 := by
            rw [Summable.tsum_finsetSum hsumm_g]
        _ = (7 / 2 : ℝ) * ∑ g ∈ Sgen,
              ∑' u : F2, (treeWeight (g * u) / treeWeight u) * ‖f u‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            have := (Equiv.mulLeft g).tsum_eq
              (fun h : F2 => (treeWeight h / treeWeight (g⁻¹ * h)) * ‖f (g⁻¹ * h)‖ ^ 2)
            simpa [Equiv.coe_mulLeft, inv_mul_cancel_left] using this.symm
        _ = (7 / 2 : ℝ) * ∑' u : F2,
              (∑ g ∈ Sgen, treeWeight (g * u) / treeWeight u) * ‖f u‖ ^ 2 := by
            have hsumm_u : ∀ g ∈ Sgen,
                Summable (fun u : F2 => (treeWeight (g * u) / treeWeight u) * ‖f u‖ ^ 2) := by
              intro g hg
              have := (hsumm_g g hg).comp_injective (mul_right_injective g)
              simpa [Function.comp_def, inv_mul_cancel_left] using this
            rw [← Summable.tsum_finsetSum hsumm_u]
            congr 1
            refine tsum_congr fun u => ?_
            rw [Finset.sum_mul]
        _ ≤ (7 / 2 : ℝ) * ∑' u : F2, (7 / 2 : ℝ) * ‖f u‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hsumm_u : Summable (fun u : F2 =>
                (∑ g ∈ Sgen, treeWeight (g * u) / treeWeight u) * ‖f u‖ ^ 2) := by
              have hsu : ∀ g ∈ Sgen,
                  Summable (fun u : F2 => (treeWeight (g * u) / treeWeight u) * ‖f u‖ ^ 2) := by
                intro g hg
                have := (hsumm_g g hg).comp_injective (mul_right_injective g)
                simpa [Function.comp_def, inv_mul_cancel_left] using this
              simpa [Finset.sum_mul] using summable_sum hsu
            exact hsumm_u.tsum_le_tsum
              (fun u => mul_le_mul_of_nonneg_right (sum_treeWeight_ratio_mul u) (sq_nonneg _))
              (hf_summ.mul_left (7 / 2))
        _ = (7 / 2 : ℝ) ^ 2 * ∑' u : F2, ‖f u‖ ^ 2 := by rw [tsum_mul_left]; ring
        _ ≤ (7 / 2 : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hf_tsum (by positivity)
        _ = (7 / 2 : ℝ) ^ 2 := mul_one _
    calc Real.sqrt (∑' h : F2, ‖∑ g ∈ Sgen, (1 : ℂ) * f (g⁻¹ * h)‖ ^ 2)
        ≤ Real.sqrt ((7 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt htsum_le
      _ = 7 / 2 := Real.sqrt_sq (by norm_num)

/-! ### Part 2: Compact metrizable group `K`, Haar probability measure `μK`, freeness, diffusion -/

abbrev ZPow (k : ℕ) : Type := Multiplicative (ZMod (2 ^ (k + 1)))
abbrev SL2Mod (m : ℕ) : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod (m + 2))

local instance instTopZPow (k : ℕ) : TopologicalSpace (ZPow k) := ⊥
local instance instDiscZPow (k : ℕ) : DiscreteTopology (ZPow k) := ⟨rfl⟩
local instance instSecZPow (k : ℕ) : SecondCountableTopology (ZPow k) :=
  ⟨⟨Set.univ, Set.to_countable _,
    le_antisymm bot_le (fun s _ => TopologicalSpace.GenerateOpen.basic s (Set.mem_univ s))⟩⟩
local instance instTopSL2Mod (m : ℕ) : TopologicalSpace (SL2Mod m) := ⊥
local instance instDiscSL2Mod (m : ℕ) : DiscreteTopology (SL2Mod m) := ⟨rfl⟩
local instance instSecSL2Mod (m : ℕ) : SecondCountableTopology (SL2Mod m) :=
  ⟨⟨Set.univ, Set.to_countable _,
    le_antisymm bot_le (fun s _ => TopologicalSpace.GenerateOpen.basic s (Set.mem_univ s))⟩⟩

abbrev Ambient : Type := (∀ k : ℕ, ZPow k) × (∀ m : ℕ, SL2Mod m)

def rhoZ (k : ℕ) : F2 →* ZPow k :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then Multiplicative.ofAdd (1 : ZMod (2 ^ (k + 1))) else 1)

def rhoSL (m : ℕ) : F2 →* SL2Mod m :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m + 2)))).comp sanovHom

def rho : F2 →* Ambient :=
  MonoidHom.prod (MonoidHom.pi rhoZ) (MonoidHom.pi rhoSL)

lemma rho_injective : Function.Injective rho := by
  rw [injective_iff_map_eq_one]
  intro w hw
  apply sanovHom_injective
  rw [map_one]
  set M := sanovHom w
  have hM : ∀ m : ℕ, Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m + 2))) M = 1 := by
    intro m
    have h := congrArg (fun p : Ambient => p.2 m) hw
    exact h
  ext i j
  set d : ℤ := M.1 i j - (1 : SL2Z).1 i j
  have hd_zero : d = 0 := by
    set m : ℕ := d.natAbs
    have hmod : ((M.1 i j : ℤ) : ZMod (m + 2)) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (m + 2))) i j := by
      have h := congrArg (fun N : SL2Mod m => N.1 i j) (hM m)
      simpa [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply] using h
    have hcast : ((d : ℤ) : ZMod (m + 2)) = 0 := by
      simp only [d, Int.cast_sub]
      rw [hmod]
      have h1 : (((1 : SL2Z).1 i j : ℤ) : ZMod (m + 2)) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (m + 2))) i j := by
        fin_cases i <;> fin_cases j <;> simp
      rw [h1, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
    have hdvd : (m + 2 : ℕ) ∣ d.natAbs := Int.natCast_dvd.mp hcast
    by_contra hne
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hne
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  linarith [hd_zero]

abbrev KSub : Subgroup Ambient := rho.range.topologicalClosure

abbrev K : Type := ↥KSub

local instance instSecK : SecondCountableTopology K :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance instCompactK : CompactSpace K :=
  isCompact_iff_compactSpace.mp rho.range.isClosed_topologicalClosure.isCompact

local instance instMeasK : MeasurableSpace K := borel K
local instance instBorelK : BorelSpace K := ⟨rfl⟩

noncomputable def μK : Measure K :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)

local instance instHaarμK : Measure.IsHaarMeasure μK :=
  Measure.isHaarMeasure_haarMeasure _

local instance instProbμK : IsProbabilityMeasure μK :=
  ⟨Measure.haarMeasure_self⟩

lemma μK_map_mul_right (g : K) : Measure.map (fun x : K => x * g) μK = μK := by
  have hcont : Continuous (fun x : K => x * g) := continuous_mul_const g
  have hmeas : Measurable (fun x : K => x * g) := hcont.measurable
  set μ' : Measure K := Measure.map (fun x : K => x * g) μK
  have hfin : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μK (fun x : K => x * g)
  have hleft : μ'.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
    have hcomm : (fun x : K => h * x) ∘ (fun x : K => x * g) =
        (fun x : K => x * g) ∘ (fun x : K => h * x) :=
      funext fun x => (mul_assoc h x g).symm
    rw [hcomm, ← Measure.map_map hmeas (continuous_const_mul h).measurable,
      (measurePreserving_mul_left μK h).map_eq]
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ' μK
  have huniv : μ' Set.univ = 1 := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : μ'.haarScalarFactor μK = 1 := by
    have h1 := congrArg (fun ν : Measure K => ν Set.univ) hsmul
    rw [huniv, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_inj.mp h1.symm
  rw [hsmul, hc, one_smul]

local instance instMulRightμK : μK.IsMulRightInvariant :=
  ⟨μK_map_mul_right⟩

lemma μK_map_inv : Measure.map (Inv.inv : K → K) μK = μK := by
  have hmeas : Measurable (Inv.inv : K → K) := continuous_inv.measurable
  set μ' : Measure K := Measure.map (Inv.inv : K → K) μK
  have hfin : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μK Inv.inv
  have hleft : μ'.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
    have hcomm : (fun x : K => h * x) ∘ (Inv.inv : K → K) =
        Inv.inv ∘ (fun x : K => x * h⁻¹) :=
      funext fun x => by change h * x⁻¹ = (x * h⁻¹)⁻¹; rw [mul_inv_rev, inv_inv]
    rw [hcomm, ← Measure.map_map hmeas (continuous_mul_const h⁻¹).measurable,
      μK_map_mul_right h⁻¹]
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ' μK
  have huniv : μ' Set.univ = 1 := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : μ'.haarScalarFactor μK = 1 := by
    have h1 := congrArg (fun ν : Measure K => ν Set.univ) hsmul
    rw [huniv, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_inj.mp h1.symm
  rw [hsmul, hc, one_smul]

local instance instInvμK : μK.IsInvInvariant :=
  ⟨μK_map_inv⟩

def rhoK : F2 →* K where
  toFun g := ⟨rho g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one rho)
  map_mul' a b := Subtype.ext (map_mul rho a b)

lemma rhoK_injective : Function.Injective rhoK := by
  intro a b h
  exact rho_injective (congrArg Subtype.val h)

lemma rhoK_denseRange : DenseRange rhoK := by
  rw [denseRange_iff_closure_range]
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have hx : (x : Ambient) ∈ closure (rho.range : Set Ambient) := x.2
  have hsub : (rho.range : Set Ambient) ⊆ Subtype.val '' Set.range rhoK := by
    rintro y ⟨g, rfl⟩
    exact ⟨rhoK g, ⟨g, rfl⟩, rfl⟩
  exact closure_mono hsub hx

local instance instMulActionF2K : MulAction F2 K where
  smul g x := rhoK g * x
  one_smul x := by change rhoK 1 * x = x; simp
  mul_smul g h x := by change rhoK (g * h) * x = rhoK g * (rhoK h * x); simp [mul_assoc]

lemma hmpK : ∀ g : F2, MeasurePreserving (fun x : K => g • x) μK μK :=
  fun g => measurePreserving_mul_left μK (rhoK g)

lemma freeK : IsFreeAction F2 K := by
  intro g hg x hx
  have h1 : rhoK g * x = rhoK 1 * x := by
    rw [map_one, one_mul]
    exact hx
  exact hg (rhoK_injective (mul_right_cancel h1))

lemma ga_pow_injective : Function.Injective (fun n : ℕ => ga ^ n) := by
  intro m n h
  have h2 := congrArg (fun w => (actSL (sanovHom w) (0, 1)).1) h
  have hm : sanovHom (ga ^ m) = matA ^ (m : ℤ) := by
    rw [map_pow, zpow_natCast]; simp [sanovHom, ga]
  have hn : sanovHom (ga ^ n) = matA ^ (n : ℤ) := by
    rw [map_pow, zpow_natCast]; simp [sanovHom, ga]
  rw [hm, hn, actSL_matA_zpow, actSL_matA_zpow] at h2
  simp only at h2
  omega

lemma diffuseK : ∀ x : K, μK {x} = 0 := by
  intro x
  by_contra hne
  have hpos : 0 < (μK {x}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top μK {x})
  have hsing : ∀ y : K, μK {y} = μK {x} := by
    intro y
    have hmp := measurePreserving_mul_left μK (x * y⁻¹)
    have hpre : (fun z : K => (x * y⁻¹) * z) ⁻¹' {x} = {y} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hz
        have := congrArg (fun t => (x * y⁻¹)⁻¹ * t) hz
        simpa [mul_assoc] using this
      · rintro rfl; simp
    rw [← hpre, hmp.measure_preimage (measurableSet_singleton x).nullMeasurableSet]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μK {x}).toReal)
  have hN_mul : (1 : ℝ) < (N : ℝ) * (μK {x}).toReal := by
    rwa [div_lt_iff₀ hpos] at hN
  let emb : ℕ ↪ K := ⟨fun n => rhoK (ga ^ n), rhoK_injective.comp ga_pow_injective⟩
  let S : Finset K := (Finset.range N).map emb
  have hScard : S.card = N := by simp [S]
  have hmeasS : μK (S : Set K) = ∑ y ∈ S, μK {y} := by
    have hSu : (S : Set K) = ⋃ y ∈ S, ({y} : Set K) := by
      ext z; simp
    rw [hSu]
    exact measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun a _ => measurableSet_singleton a)
  have hsum : μK (S : Set K) = (N : ENNReal) * μK {x} := by
    rw [hmeasS, Finset.sum_congr rfl (fun y _ => hsing y), Finset.sum_const, nsmul_eq_mul, hScard]
  have hle1 : (N : ENNReal) * μK {x} ≤ 1 := by
    rw [← hsum, ← measure_univ (μ := μK)]
    exact measure_mono (Set.subset_univ _)
  have hle1r : (N : ℝ) * (μK {x}).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simpa [ENNReal.toReal_mul] using this
  linarith

/-! ### Part 3: Ergodicity and Ozawa–Popa weak compactness of `F₂ ↷ (K, μK)` -/

noncomputable def leftTransLp (k : K) : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) (μ := μK) (μb := μK) ℂ
    (fun x : K => k⁻¹ * x) (measurePreserving_mul_left μK k⁻¹)).toContinuousLinearMap

lemma leftTransLp_norm (k : K) (f : Lp ℂ 2 μK) : ‖leftTransLp k f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) (μ := μK) (μb := μK) ℂ
    (fun x : K => k⁻¹ * x) (measurePreserving_mul_left μK k⁻¹)).norm_map f

lemma leftTransLp_toLp_apply (k : K) (φ : C(K, ℂ)) :
    leftTransLp k (ContinuousMap.toLp 2 μK ℂ φ) =
      ContinuousMap.toLp 2 μK ℂ (φ.comp ⟨fun x => k⁻¹ * x, continuous_const_mul k⁻¹⟩) := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μK ℂ φ)
    (measurePreserving_mul_left μK k⁻¹)
  have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) φ
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ)
    (φ.comp ⟨fun x => k⁻¹ * x, continuous_const_mul k⁻¹⟩)
  have h2' : ∀ᵐ x ∂μK, (ContinuousMap.toLp 2 μK ℂ φ) (k⁻¹ * x) = φ (k⁻¹ * x) :=
    (measurePreserving_mul_left μK k⁻¹).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h2', h3] with x hx1 hx2 hx3
  change (Lp.compMeasurePreserving (fun x : K => k⁻¹ * x) (measurePreserving_mul_left μK k⁻¹)
    (ContinuousMap.toLp 2 μK ℂ φ)) x = _
  rw [hx1, Function.comp_apply, hx2, hx3]
  rfl

lemma continuous_leftTransLp_toLp (φ : C(K, ℂ)) :
    Continuous (fun k : K => leftTransLp k (ContinuousMap.toLp 2 μK ℂ φ)) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let O : Set (K × K) := {p | ‖φ (p.1⁻¹ * p.2) - φ (k₀⁻¹ * p.2)‖ < ε / 2}
  have hO_open : IsOpen O := by
    have hc : Continuous (fun p : K × K => ‖φ (p.1⁻¹ * p.2) - φ (k₀⁻¹ * p.2)‖) :=
      ((φ.continuous.comp (continuous_inv.comp continuous_fst |>.mul continuous_snd)).sub
        (φ.continuous.comp ((continuous_const_mul k₀⁻¹).comp continuous_snd))).norm
    exact isOpen_lt hc continuous_const
  have hO_mem : ({k₀} : Set K) ×ˢ (Set.univ : Set K) ⊆ O := by
    rintro ⟨k, x⟩ ⟨hk, _⟩
    simp only [Set.mem_singleton_iff] at hk
    rw [hk]
    change ‖φ (k₀⁻¹ * x) - φ (k₀⁻¹ * x)‖ < ε / 2
    rw [sub_self, norm_zero]
    linarith
  obtain ⟨U, V, hU_open, _, hk₀U, hunivV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO_open hO_mem
  have hU_nhds : U ∈ nhds k₀ := hU_open.mem_nhds (hk₀U rfl)
  rw [Filter.Eventually]
  refine Filter.mem_of_superset hU_nhds fun k hk => ?_
  change dist _ _ < ε
  rw [dist_eq_norm, leftTransLp_toLp_apply, leftTransLp_toLp_apply, ← map_sub]
  set ψ : C(K, ℂ) := φ.comp ⟨fun x => k⁻¹ * x, continuous_const_mul k⁻¹⟩ -
    φ.comp ⟨fun x => k₀⁻¹ * x, continuous_const_mul k₀⁻¹⟩
  set g : Lp ℂ 2 μK := ContinuousMap.toLp 2 μK ℂ ψ
  have hsq : ‖g‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hre : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) := InnerProductSpace.norm_sq_eq_re_inner g
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    have hae : (fun x : K => RCLike.re (inner ℂ (g x) (g x))) =ᵐ[μK] fun x => ‖ψ x‖ ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) ψ] with x hx
      rw [hx, RCLike.inner_apply, Complex.mul_conj', RCLike.re_eq_complex_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [integral_congr_ae hae]
    have hpt : ∀ x : K, ‖ψ x‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      intro x
      have hlt : ‖ψ x‖ < ε / 2 := @hUV (k, x) ⟨hk, hunivV (Set.mem_univ x)⟩
      nlinarith [norm_nonneg (ψ x)]
    have hint : Integrable (fun x : K => ‖ψ x‖ ^ 2) μK :=
      Integrable.of_bound ((ψ.continuous.norm.pow 2).measurable.aestronglyMeasurable) ((ε / 2) ^ 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
    calc ∫ x, ‖ψ x‖ ^ 2 ∂μK ≤ ∫ _x : K, (ε / 2) ^ 2 ∂μK :=
          integral_mono hint (integrable_const _) hpt
      _ = (ε / 2) ^ 2 := by simp
  have hgnn : 0 ≤ ‖g‖ := norm_nonneg g
  nlinarith

lemma continuous_leftTransLp (f : Lp ℂ 2 μK) : Continuous (fun k : K => leftTransLp k f) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdense := ContinuousMap.toLp_denseRange (α := K) ℂ μK (p := 2) ℂ (by norm_num)
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 3) (by linarith)
  rw [dist_eq_norm] at hφ
  have hcont := Metric.tendsto_nhds.mp ((continuous_leftTransLp_toLp φ).continuousAt (x := k₀))
    (ε / 3) (by linarith)
  refine hcont.mono fun k hk => ?_
  rw [dist_eq_norm] at hk ⊢
  have htri1 := norm_add_le
    (leftTransLp k (f - ContinuousMap.toLp 2 μK ℂ φ) +
      (leftTransLp k (ContinuousMap.toLp 2 μK ℂ φ) -
        leftTransLp k₀ (ContinuousMap.toLp 2 μK ℂ φ)))
    (leftTransLp k₀ (ContinuousMap.toLp 2 μK ℂ φ - f))
  have htri2 := norm_add_le
    (leftTransLp k (f - ContinuousMap.toLp 2 μK ℂ φ))
    (leftTransLp k (ContinuousMap.toLp 2 μK ℂ φ) -
      leftTransLp k₀ (ContinuousMap.toLp 2 μK ℂ φ))
  have hsum_eq : leftTransLp k f - leftTransLp k₀ f =
      leftTransLp k (f - ContinuousMap.toLp 2 μK ℂ φ) +
      (leftTransLp k (ContinuousMap.toLp 2 μK ℂ φ) -
        leftTransLp k₀ (ContinuousMap.toLp 2 μK ℂ φ)) +
      leftTransLp k₀ (ContinuousMap.toLp 2 μK ℂ φ - f) := by
    simp only [map_sub]; abel
  rw [hsum_eq]
  rw [leftTransLp_norm, norm_sub_rev (ContinuousMap.toLp 2 μK ℂ φ) f] at htri1
  rw [leftTransLp_norm] at htri2
  linarith

lemma ergodicK : IsErgodicAction F2 μK := by
  intro s hs hinv
  let f : Lp ℂ 2 μK := indicatorConstLp 2 hs (measure_ne_top μK s) (1 : ℂ)
  have hf_ae : (f : K → ℂ) =ᵐ[μK] s.indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hfg : ∀ g : F2, leftTransLp (rhoK g) f = f := by
    intro g
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μK (rhoK g)⁻¹)
    have h2 : (f : K → ℂ) ∘ (fun x : K => (rhoK g)⁻¹ * x) =ᵐ[μK]
        (s.indicator (fun _ => (1 : ℂ))) ∘ (fun x : K => (rhoK g)⁻¹ * x) :=
      (measurePreserving_mul_left μK (rhoK g)⁻¹).quasiMeasurePreserving.ae_eq_comp hf_ae
    have hsymm : μK (symmDiff ((fun x : K => (rhoK g)⁻¹ * x) ⁻¹' s) s) = 0 := by
      simpa [HSMul.hSMul, SMul.smul, map_inv] using hinv g⁻¹
    have hind : ∀ᵐ x ∂μK,
        s.indicator (fun _ => (1 : ℂ)) ((rhoK g)⁻¹ * x) = s.indicator (fun _ => (1 : ℂ)) x := by
      have hae : ∀ᵐ x ∂μK, x ∉ symmDiff ((fun x : K => (rhoK g)⁻¹ * x) ⁻¹' s) s := by
        rw [ae_iff]; simpa using hsymm
      filter_upwards [hae] with x hx
      by_cases h1x : (rhoK g)⁻¹ * x ∈ s <;> by_cases h2x : x ∈ s
      · simp [Set.indicator_of_mem h1x, Set.indicator_of_mem h2x]
      · exfalso; exact hx (Or.inl ⟨h1x, h2x⟩)
      · exfalso; exact hx (Or.inr ⟨h2x, h1x⟩)
      · simp [Set.indicator_of_notMem h1x, Set.indicator_of_notMem h2x]
    filter_upwards [h1, h2, hind, hf_ae] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving (fun x : K => (rhoK g)⁻¹ * x)
      (measurePreserving_mul_left μK (rhoK g)⁻¹) f) x = f x
    rw [hx1, hx2, Function.comp_apply, hx3, ← hx4]
  have hfk : ∀ k : K, leftTransLp k f = f := by
    have heq : (fun k : K => leftTransLp k f) = (fun _ : K => f) :=
      rhoK_denseRange.equalizer (continuous_leftTransLp f) continuous_const (funext hfg)
    exact congrFun heq
  -- Fubini on (k, x) ↦ 1_s(x) * 1_s(k⁻¹ * x)
  let F : K × K → ℝ := fun p =>
    s.indicator (fun _ => (1 : ℝ)) p.2 * s.indicator (fun _ => (1 : ℝ)) (p.1⁻¹ * p.2)
  have hF_meas : Measurable F :=
    (measurable_const.indicator hs |>.comp measurable_snd).mul
      (measurable_const.indicator hs |>.comp ((continuous_inv.comp continuous_fst |>.mul
        continuous_snd).measurable))
  have hF_bdd : ∀ p : K × K, ‖F p‖ ≤ 1 := by
    intro p
    simp only [F, Real.norm_eq_abs, abs_mul]
    have h1 : |s.indicator (fun _ => (1 : ℝ)) p.2| ≤ 1 := by
      by_cases hp : p.2 ∈ s <;> simp [Set.indicator, hp]
    have h2 : |s.indicator (fun _ => (1 : ℝ)) (p.1⁻¹ * p.2)| ≤ 1 := by
      by_cases hp : p.1⁻¹ * p.2 ∈ s <;> simp [Set.indicator, hp]
    nlinarith [abs_nonneg (s.indicator (fun _ => (1 : ℝ)) p.2),
               abs_nonneg (s.indicator (fun _ => (1 : ℝ)) (p.1⁻¹ * p.2))]
  have hF_int : Integrable F (μK.prod μK) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hF_bdd)
  have hwayA : ∫ p, F p ∂(μK.prod μK) = (μK s).toReal := by
    rw [integral_prod F hF_int]
    have hinner : ∀ k : K, ∫ x, F (k, x) ∂μK = (μK s).toReal := by
      intro k
      have hk1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μK k⁻¹)
      have hk2 : (f : K → ℂ) ∘ (fun x : K => k⁻¹ * x) =ᵐ[μK]
          (s.indicator (fun _ => (1 : ℂ))) ∘ (fun x : K => k⁻¹ * x) :=
        (measurePreserving_mul_left μK k⁻¹).quasiMeasurePreserving.ae_eq_comp hf_ae
      have hkeq : (leftTransLp k f : K → ℂ) =ᵐ[μK] (f : K → ℂ) := by rw [hfk k]
      have hae_real : (fun x => F (k, x)) =ᵐ[μK] s.indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [hk1, hk2, hkeq, hf_ae] with x hx1 hx2 hx3 hx4
        have hc : s.indicator (fun _ => (1 : ℂ)) (k⁻¹ * x) = s.indicator (fun _ => (1 : ℂ)) x := by
          have : (Lp.compMeasurePreserving (fun x : K => k⁻¹ * x)
              (measurePreserving_mul_left μK k⁻¹) f) x = f x := hx3
          rw [hx1, hx2, Function.comp_apply] at this
          exact this.trans hx4
        have hr : s.indicator (fun _ => (1 : ℝ)) (k⁻¹ * x) = s.indicator (fun _ => (1 : ℝ)) x := by
          have := congrArg Complex.re hc
          by_cases h1x : k⁻¹ * x ∈ s <;> by_cases h2x : x ∈ s <;>
            simp [Set.indicator, h1x, h2x] at this ⊢
        simp only [F, hr]
        by_cases h2x : x ∈ s <;> simp [Set.indicator, h2x]
      rw [integral_congr_ae hae_real, integral_indicator_const (1 : ℝ) hs,
        smul_eq_mul, mul_one, Measure.real_def]
    simp [hinner]
  have hwayB : ∫ p, F p ∂(μK.prod μK) = (μK s).toReal * (μK s).toReal := by
    rw [integral_prod_symm F hF_int]
    have hinner : ∀ x : K, ∫ k, F (k, x) ∂μK =
        s.indicator (fun _ => (1 : ℝ)) x * (μK s).toReal := by
      intro x
      simp only [F, integral_const_mul]
      congr 1
      have hinv_int : ∫ k, s.indicator (fun _ => (1 : ℝ)) (k⁻¹ * x) ∂μK =
          ∫ k, s.indicator (fun _ => (1 : ℝ)) (k * x) ∂μK :=
        (Measure.measurePreserving_inv μK).integral_comp
          (MeasurableEquiv.inv K).measurableEmbedding
          (fun k : K => s.indicator (fun _ => (1 : ℝ)) (k * x))
      rw [hinv_int, integral_mul_right_eq_self (s.indicator (fun _ => (1 : ℝ))) x,
        integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, Measure.real_def]
    simp_rw [hinner, integral_mul_const]
    rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, Measure.real_def]
  have hsq : (μK s).toReal * (μK s).toReal = (μK s).toReal := hwayB.symm.trans hwayA
  have h01 : (μK s).toReal = 0 ∨ (μK s).toReal = 1 := by
    have : (μK s).toReal * ((μK s).toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases h01 with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff (μK s)).mp h0 |>.resolve_right (measure_ne_top μK s)
  · right
    exact (ENNReal.toReal_eq_one_iff (μK s)).mp h1

lemma weaklyCompactK : IsWeaklyCompactAction F2 μK := by
  intro F m v hv ε hε
  -- Approximate each v i in L² by a continuous function φ i : C(K, ℂ) within ε / 4
  have happrox : ∀ i : Fin m, ∃ φ : C(K, ℂ),
      ∫ x, ‖v i x - φ x‖ ^ 2 ∂μK < (ε / 4) ^ 2 := by
    intro i
    have hmem : MemLp (v i) 2 μK :=
      MemLp.of_bound (hv i).1.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [(hv i).2 x])
    have hdense := ContinuousMap.toLp_denseRange (α := K) ℂ μK (p := 2) ℂ (by norm_num)
    obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ :=
      Metric.mem_closure_iff.mp (hdense (hmem.toLp (v i))) (ε / 4) (by linarith)
    refine ⟨φ, ?_⟩
    rw [dist_eq_norm] at hφ
    have hnorm_eq : ‖hmem.toLp (v i) - ContinuousMap.toLp 2 μK ℂ φ‖ ^ 2 =
        ∫ x, ‖v i x - φ x‖ ^ 2 ∂μK := by
      set g : Lp ℂ 2 μK := hmem.toLp (v i) - ContinuousMap.toLp 2 μK ℂ φ
      have hae : (g : K → ℂ) =ᵐ[μK] fun x => v i x - φ x := by
        filter_upwards [Lp.coeFn_sub (hmem.toLp (v i)) (ContinuousMap.toLp 2 μK ℂ φ),
          hmem.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) φ] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hre : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) := InnerProductSpace.norm_sq_eq_re_inner g
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, RCLike.inner_apply, Complex.mul_conj', RCLike.re_eq_complex_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hnorm_eq]
    have hnn := norm_nonneg (hmem.toLp (v i) - ContinuousMap.toLp 2 μK ℂ φ)
    nlinarith
  choose φ hφ using happrox
  -- Tube lemma for {(u, x) | ∀ i : Fin m, ‖φ i x - φ i (x * u)‖ < ε / 4}
  let O : Set (K × K) := {p | ∀ i : Fin m, ‖φ i p.2 - φ i (p.2 * p.1)‖ < ε / 4}
  have hO_open : IsOpen O := by
    have : O = ⋂ i : Fin m, {p : K × K | ‖φ i p.2 - φ i (p.2 * p.1)‖ < ε / 4} := by
      ext p; simp [O]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    have hc : Continuous (fun p : K × K => ‖φ i p.2 - φ i (p.2 * p.1)‖) :=
      (((φ i).continuous.comp continuous_snd).sub
        ((φ i).continuous.comp (continuous_snd.mul continuous_fst))).norm
    exact isOpen_lt hc continuous_const
  have hO_mem : ({(1 : K)} : Set K) ×ˢ (Set.univ : Set K) ⊆ O := by
    rintro ⟨u, x⟩ ⟨hu, _⟩ i
    simp only [Set.mem_singleton_iff] at hu
    subst hu
    simp only [mul_one, sub_self, norm_zero]
    linarith
  obtain ⟨W, V, hW_open, _, h1W, hunivV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO_open hO_mem
  let U : Set K := W ∩ W⁻¹
  have hU_open : IsOpen U := hW_open.inter (hW_open.preimage continuous_inv)
  have h1U : (1 : K) ∈ U := ⟨h1W rfl, by rw [Set.mem_inv, inv_one]; exact h1W rfl⟩
  have hU_symm : ∀ u : K, u ∈ U ↔ u⁻¹ ∈ U := by
    intro u
    constructor
    · rintro ⟨hu1, hu2⟩
      exact ⟨hu2, by rw [Set.mem_inv, inv_inv]; exact hu1⟩
    · rintro ⟨hu1, hu2⟩
      rw [Set.mem_inv, inv_inv] at hu2
      exact ⟨hu2, hu1⟩
  have hU_pos : 0 < (μK U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_ne_zero μK ⟨1, h1U⟩) (measure_ne_top μK U)
  let c : ℝ := (Real.sqrt (μK U).toReal)⁻¹
  let η : K × K → ℝ := fun p => U.indicator (fun _ => c) (p.1⁻¹ * p.2)
  have hc_nn : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 * (μK U).toReal = 1 := by
    simp only [c, inv_pow, Real.sq_sqrt hU_pos.le]
    field_simp [hU_pos.ne']
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hη_meas : Measurable η :=
    (measurable_const.indicator hU_meas).comp
      ((continuous_inv.comp continuous_fst).mul continuous_snd).measurable
  have hη_nn : ∀ p, 0 ≤ η p := fun p => by
    dsimp only [η]
    by_cases h : p.1⁻¹ * p.2 ∈ U
    · rw [Set.indicator_of_mem h]; exact hc_nn
    · rw [Set.indicator_of_notMem h]
  have hη_sq_bdd : ∀ p, ‖(η p) ^ 2‖ ≤ c ^ 2 := fun p => by
    dsimp only [η]
    by_cases h : p.1⁻¹ * p.2 ∈ U
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
    · rw [Set.indicator_of_notMem h]; simp; positivity
  have hη_sq_int : Integrable (fun p => (η p) ^ 2) (μK.prod μK) :=
    Integrable.of_bound (hη_meas.pow_const 2).aestronglyMeasurable (c ^ 2)
      (Filter.Eventually.of_forall hη_sq_bdd)
  have hmarg1_real : ∀ x : K, ∫ y, (η (x, y)) ^ 2 ∂μK = 1 := by
    intro x
    have heq : (fun y : K => (η (x, y)) ^ 2) = fun y => U.indicator (fun _ => c ^ 2) (x⁻¹ * y) := by
      ext y; dsimp only [η]
      by_cases h : x⁻¹ * y ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
    rw [heq, integral_mul_left_eq_self (U.indicator (fun _ => c ^ 2)) x⁻¹,
      integral_indicator_const _ hU_meas, smul_eq_mul, Measure.real_def, mul_comm, hc_sq]
  have hmarg2_real : ∀ y : K, ∫ x, (η (x, y)) ^ 2 ∂μK = 1 := by
    intro y
    have heq : (fun x : K => (η (x, y)) ^ 2) = fun x => U.indicator (fun _ => c ^ 2) (y⁻¹ * x) := by
      ext x
      have hiff : x⁻¹ * y ∈ U ↔ y⁻¹ * x ∈ U := by
        rw [hU_symm (x⁻¹ * y), mul_inv_rev, inv_inv]
      dsimp only [η]
      by_cases h : x⁻¹ * y ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]; ring
    rw [heq, integral_mul_left_eq_self (U.indicator (fun _ => c ^ 2)) y⁻¹,
      integral_indicator_const _ hU_meas, smul_eq_mul, Measure.real_def, mul_comm, hc_sq]
  have hη_unit : ∫ p, (η p) ^ 2 ∂(μK.prod μK) = 1 := by
    rw [integral_prod _ hη_sq_int]
    simp [hmarg1_real]
  -- Exact marginals for bounded measurable real/complex functions
  have hmarg1_R : ∀ (f : K → ℝ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      ∫ p, f p.1 * (η p) ^ 2 ∂(μK.prod μK) = ∫ x, f x ∂μK := by
    intro f hf ⟨C, hC⟩
    have hint : Integrable (fun p : K × K => f p.1 * (η p) ^ 2) (μK.prod μK) :=
      Integrable.of_bound ((hf.comp measurable_fst).mul (hη_meas.pow_const 2)).aestronglyMeasurable
        (max C 0 * c ^ 2) (Filter.Eventually.of_forall fun p => by
          rw [norm_mul]
          exact mul_le_mul (le_trans (hC p.1) (le_max_left _ _)) (hη_sq_bdd p)
            (norm_nonneg _) (le_max_right _ _))
    rw [integral_prod _ hint]
    simp_rw [integral_const_mul, hmarg1_real, mul_one]
  have hmarg2_R : ∀ (f : K → ℝ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      ∫ p, f p.2 * (η p) ^ 2 ∂(μK.prod μK) = ∫ y, f y ∂μK := by
    intro f hf ⟨C, hC⟩
    have hint : Integrable (fun p : K × K => f p.2 * (η p) ^ 2) (μK.prod μK) :=
      Integrable.of_bound ((hf.comp measurable_snd).mul (hη_meas.pow_const 2)).aestronglyMeasurable
        (max C 0 * c ^ 2) (Filter.Eventually.of_forall fun p => by
          rw [norm_mul]
          exact mul_le_mul (le_trans (hC p.2) (le_max_left _ _)) (hη_sq_bdd p)
            (norm_nonneg _) (le_max_right _ _))
    rw [integral_prod_symm _ hint]
    simp_rw [integral_const_mul, hmarg2_real, mul_one]
  refine ⟨η, hη_meas, hη_nn, hη_sq_int, hη_unit, ?_, ?_, ?_⟩
  · -- Condition (1): ‖η - (v i ⊗ v̄ i) η‖₂² < ε²
    intro i
    have hpt_eq : ∀ p : K × K,
        ‖(η p : ℂ) - v i p.1 * starRingEnd ℂ (v i p.2) * (η p : ℂ)‖ ^ 2 =
        ‖v i p.1 - v i p.2‖ ^ 2 * (η p) ^ 2 := by
      intro p
      have hfac : (η p : ℂ) - v i p.1 * starRingEnd ℂ (v i p.2) * (η p : ℂ) =
          (v i p.2 - v i p.1) * starRingEnd ℂ (v i p.2) * (η p : ℂ) := by
        have hvv : v i p.2 * starRingEnd ℂ (v i p.2) = 1 := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, (hv i).2 p.2]
          simp
        linear_combination -(η p : ℂ) * hvv
      rw [hfac, norm_mul, norm_mul, Complex.norm_conj, (hv i).2 p.2, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hη_nn p), norm_sub_rev, mul_pow]
    simp_rw [hpt_eq]
    have h3 : ∀ p : K × K,
        ‖v i p.1 - v i p.2‖ ^ 2 * (η p) ^ 2 ≤
        3 * (‖v i p.1 - φ i p.1‖ ^ 2 * (η p) ^ 2) +
        3 * ((ε / 4) ^ 2 * (η p) ^ 2) +
        3 * (‖φ i p.2 - v i p.2‖ ^ 2 * (η p) ^ 2) := by
      intro p
      have htri : ‖v i p.1 - v i p.2‖ ≤
          ‖v i p.1 - φ i p.1‖ + ‖φ i p.1 - φ i p.2‖ + ‖φ i p.2 - v i p.2‖ := by
        have h1 := norm_add_le (v i p.1 - φ i p.1 + (φ i p.1 - φ i p.2)) (φ i p.2 - v i p.2)
        have h2 := norm_add_le (v i p.1 - φ i p.1) (φ i p.1 - φ i p.2)
        have hsum : v i p.1 - v i p.2 =
            v i p.1 - φ i p.1 + (φ i p.1 - φ i p.2) + (φ i p.2 - v i p.2) := by ring
        rw [hsum]
        linarith
      have hmid : ‖φ i p.1 - φ i p.2‖ * (η p) ≤ (ε / 4) * (η p) := by
        dsimp only [η]
        by_cases hmem : p.1⁻¹ * p.2 ∈ U
        · rw [Set.indicator_of_mem hmem]
          refine mul_le_mul_of_nonneg_right ?_ hc_nn
          have hW : p.1⁻¹ * p.2 ∈ W := hmem.1
          have hlt := @hWV (p.1⁻¹ * p.2, p.1) ⟨hW, hunivV (Set.mem_univ p.1)⟩ i
          simpa [mul_inv_cancel_left] using hlt.le
        · rw [Set.indicator_of_notMem hmem]; simp
      have hsq3 : (‖v i p.1 - φ i p.1‖ + ‖φ i p.1 - φ i p.2‖ + ‖φ i p.2 - v i p.2‖) ^ 2 ≤
          3 * (‖v i p.1 - φ i p.1‖ ^ 2 + ‖φ i p.1 - φ i p.2‖ ^ 2 + ‖φ i p.2 - v i p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v i p.1 - φ i p.1‖ - ‖φ i p.1 - φ i p.2‖),
                   sq_nonneg (‖φ i p.1 - φ i p.2‖ - ‖φ i p.2 - v i p.2‖),
                   sq_nonneg (‖v i p.1 - φ i p.1‖ - ‖φ i p.2 - v i p.2‖)]
      have hmid_sq : ‖φ i p.1 - φ i p.2‖ ^ 2 * (η p) ^ 2 ≤ (ε / 4) ^ 2 * (η p) ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hη_nn p)) hmid 2
        simpa [mul_pow] using this
      have h1 : ‖v i p.1 - v i p.2‖ ^ 2 ≤
          3 * (‖v i p.1 - φ i p.1‖ ^ 2 + ‖φ i p.1 - φ i p.2‖ ^ 2 + ‖φ i p.2 - v i p.2‖ ^ 2) :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq3
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (η p))
      linarith
    have hint_lhs : Integrable (fun p : K × K => ‖v i p.1 - v i p.2‖ ^ 2 * (η p) ^ 2)
        (μK.prod μK) :=
      Integrable.of_bound
        ((((((hv i).1.comp measurable_fst).sub ((hv i).1.comp measurable_snd)).norm.pow_const 2).mul
          (hη_meas.pow_const 2)).aestronglyMeasurable) (4 * c ^ 2)
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
          have hle2 : ‖v i p.1 - v i p.2‖ ≤ 2 := by
            calc ‖v i p.1 - v i p.2‖ ≤ ‖v i p.1‖ + ‖v i p.2‖ := norm_sub_le _ _
              _ = 2 := by rw [(hv i).2, (hv i).2]; norm_num
          exact mul_le_mul (by nlinarith [norm_nonneg (v i p.1 - v i p.2)]) (hη_sq_bdd p)
            (norm_nonneg _) (by norm_num))
    obtain ⟨Mφ, hMφ⟩ : ∃ M : ℝ, ∀ x : K, ‖φ i x‖ ≤ M :=
      ⟨‖φ i‖, fun x => ContinuousMap.norm_coe_le_norm (φ i) x⟩
    have hf1_meas : Measurable (fun x : K => ‖v i x - φ i x‖ ^ 2) :=
      (((hv i).1.sub (φ i).continuous.measurable).norm).pow_const 2
    have hf1_bdd : ∃ C : ℝ, ∀ x : K, ‖‖v i x - φ i x‖ ^ 2‖ ≤ C :=
      ⟨(1 + max Mφ 0) ^ 2, fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have : ‖v i x - φ i x‖ ≤ 1 + max Mφ 0 :=
          le_trans (norm_sub_le _ _) (by rw [(hv i).2]; linarith [hMφ x, le_max_left Mφ 0])
        nlinarith [norm_nonneg (v i x - φ i x), le_max_right Mφ 0]⟩
    have hint1 : Integrable (fun p : K × K => 3 * (‖v i p.1 - φ i p.1‖ ^ 2 * (η p) ^ 2))
        (μK.prod μK) := by
      rcases hf1_bdd with ⟨C, hC⟩
      exact (Integrable.of_bound
        ((hf1_meas.comp measurable_fst).mul (hη_meas.pow_const 2)).aestronglyMeasurable
        (max C 0 * c ^ 2) (Filter.Eventually.of_forall fun p => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [norm_mul]
          exact mul_le_mul (le_trans (hC p.1) (le_max_left _ _)) (hη_sq_bdd p)
            (norm_nonneg _) (le_max_right _ _))).const_mul 3
    have hint2 : Integrable (fun p : K × K => 3 * ((ε / 4) ^ 2 * (η p) ^ 2)) (μK.prod μK) :=
      (hη_sq_int.const_mul ((ε / 4) ^ 2)).const_mul 3
    have hint3 : Integrable (fun p : K × K => 3 * (‖φ i p.2 - v i p.2‖ ^ 2 * (η p) ^ 2))
        (μK.prod μK) := by
      have heq : (fun p : K × K => 3 * (‖φ i p.2 - v i p.2‖ ^ 2 * (η p) ^ 2)) =
          fun p => 3 * (‖v i p.2 - φ i p.2‖ ^ 2 * (η p) ^ 2) := by
        ext p; rw [norm_sub_rev]
      rw [heq]
      rcases hf1_bdd with ⟨C, hC⟩
      exact (Integrable.of_bound
        ((hf1_meas.comp measurable_snd).mul (hη_meas.pow_const 2)).aestronglyMeasurable
        (max C 0 * c ^ 2) (Filter.Eventually.of_forall fun p => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [norm_mul]
          exact mul_le_mul (le_trans (hC p.2) (le_max_left _ _)) (hη_sq_bdd p)
            (norm_nonneg _) (le_max_right _ _))).const_mul 3
    have hint12 : Integrable (fun p : K × K =>
        3 * (‖v i p.1 - φ i p.1‖ ^ 2 * (η p) ^ 2) + 3 * ((ε / 4) ^ 2 * (η p) ^ 2)) (μK.prod μK) :=
      hint1.add hint2
    have hle_int := integral_mono hint_lhs (hint12.add hint3) h3
    dsimp only [Pi.add_apply] at hle_int
    rw [integral_add hint12 hint3, integral_add hint1 hint2] at hle_int
    have hi1 : ∫ p, 3 * (‖v i p.1 - φ i p.1‖ ^ 2 * (η p) ^ 2) ∂(μK.prod μK) =
        3 * ∫ x, ‖v i x - φ i x‖ ^ 2 ∂μK := by
      rw [integral_const_mul, hmarg1_R _ hf1_meas hf1_bdd]
    have hi2 : ∫ p, 3 * ((ε / 4) ^ 2 * (η p) ^ 2) ∂(μK.prod μK) = 3 * (ε / 4) ^ 2 := by
      rw [integral_const_mul, integral_const_mul, hη_unit, mul_one]
    have hi3 : ∫ p, 3 * (‖φ i p.2 - v i p.2‖ ^ 2 * (η p) ^ 2) ∂(μK.prod μK) =
        3 * ∫ x, ‖v i x - φ i x‖ ^ 2 ∂μK := by
      have heq : (fun p : K × K => 3 * (‖φ i p.2 - v i p.2‖ ^ 2 * (η p) ^ 2)) =
          fun p => 3 * (‖v i p.2 - φ i p.2‖ ^ 2 * (η p) ^ 2) := by
        ext p; rw [norm_sub_rev]
      rw [heq, integral_const_mul, hmarg2_R _ hf1_meas hf1_bdd]
    rw [hi1, hi2, hi3] at hle_int
    have hφi := hφ i
    nlinarith
  · -- Condition (2): exact (g × g)-invariance (0 < ε²)
    intro g _
    have hzero : (fun p : K × K => (η p - η (g⁻¹ • p.1, g⁻¹ • p.2)) ^ 2) = fun _ => 0 := by
      ext p
      have heq : (g⁻¹ • p.1)⁻¹ * (g⁻¹ • p.2) = p.1⁻¹ * p.2 := by
        change (rhoK g⁻¹ * p.1)⁻¹ * (rhoK g⁻¹ * p.2) = p.1⁻¹ * p.2
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      dsimp only [η]
      rw [heq, sub_self, zero_pow (by norm_num)]
    rw [hzero, integral_zero]
    positivity
  · -- Condition (3): exact complex marginals
    intro a ha ⟨C, hC⟩
    have hint1 : Integrable (fun p : K × K => a p.1 * ((η p : ℂ) ^ 2)) (μK.prod μK) :=
      Integrable.of_bound
        ((ha.comp measurable_fst).mul ((Complex.continuous_ofReal.measurable.comp hη_meas).pow_const
          2)).aestronglyMeasurable (max C 0 * c ^ 2) (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, norm_pow, Complex.norm_real]
          have h1 := le_trans (hC p.1) (le_max_left C 0)
          have h2 : ‖η p‖ ^ 2 ≤ c ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hη_sq_bdd p
          exact mul_le_mul h1 h2 (sq_nonneg _) (le_max_right C 0))
    have hint2 : Integrable (fun p : K × K => a p.2 * ((η p : ℂ) ^ 2)) (μK.prod μK) :=
      Integrable.of_bound
        ((ha.comp measurable_snd).mul ((Complex.continuous_ofReal.measurable.comp hη_meas).pow_const
          2)).aestronglyMeasurable (max C 0 * c ^ 2) (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, norm_pow, Complex.norm_real]
          have h1 := le_trans (hC p.2) (le_max_left C 0)
          have h2 : ‖η p‖ ^ 2 ≤ c ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hη_sq_bdd p
          exact mul_le_mul h1 h2 (sq_nonneg _) (le_max_right C 0))
    constructor
    · rw [integral_prod _ hint1]
      have hinner : ∀ x : K, ∫ y, a x * ((η (x, y) : ℂ) ^ 2) ∂μK = a x := by
        intro x
        rw [integral_const_mul]
        have hslice : Integrable (fun y : K => (η (x, y)) ^ 2) μK :=
          Integrable.of_bound
            ((hη_meas.comp (measurable_const.prodMk measurable_id)).pow_const
              2).aestronglyMeasurable
            (c ^ 2) (Filter.Eventually.of_forall fun y => hη_sq_bdd (x, y))
        have hcast : ∫ y, ((η (x, y) : ℂ) ^ 2) ∂μK = ((∫ y, (η (x, y)) ^ 2 ∂μK : ℝ) : ℂ) := by
          have : (fun y => ((η (x, y) : ℂ) ^ 2)) = fun y => Complex.ofRealCLM ((η (x, y)) ^ 2) := by
            ext y; simp [Complex.ofRealCLM_apply]
          rw [this, Complex.ofRealCLM.integral_comp_comm hslice, Complex.ofRealCLM_apply]
        rw [hcast, hmarg1_real x, Complex.ofReal_one, mul_one]
      simp_rw [hinner]
    · rw [integral_prod_symm _ hint2]
      have hinner : ∀ y : K, ∫ x, a y * ((η (x, y) : ℂ) ^ 2) ∂μK = a y := by
        intro y
        rw [integral_const_mul]
        have hslice : Integrable (fun x : K => (η (x, y)) ^ 2) μK :=
          Integrable.of_bound
            ((hη_meas.comp (measurable_id.prodMk measurable_const)).pow_const
              2).aestronglyMeasurable
            (c ^ 2) (Filter.Eventually.of_forall fun x => hη_sq_bdd (x, y))
        have hcast : ∫ x, ((η (x, y) : ℂ) ^ 2) ∂μK = ((∫ x, (η (x, y)) ^ 2 ∂μK : ℝ) : ℂ) := by
          have : (fun x => ((η (x, y) : ℂ) ^ 2)) = fun x => Complex.ofRealCLM ((η (x, y)) ^ 2) := by
            ext x; simp [Complex.ofRealCLM_apply]
          rw [this, Complex.ofRealCLM.integral_comp_comm hslice, Complex.ofRealCLM_apply]
        rw [hcast, hmarg2_real y, Complex.ofReal_one, mul_one]
      simp_rw [hinner]

/-! ### Part 4: Orthonormal character sequence, `calkinNorm T ≥ 4`, and final contradiction -/

noncomputable def chi (k : ℕ) : C(K, ℂ) where
  toFun x :=
    Complex.exp (2 * Real.pi * Complex.I *
      ((Multiplicative.toAdd (x.1.1 k)).val : ℂ) / (2 ^ (k + 1) : ℂ))
  continuous_toFun := by
    have hproj : Continuous (fun x : K => x.1.1 k) :=
      (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)
    exact (continuous_of_discreteTopology (f := fun z : ZPow k =>
      Complex.exp (2 * Real.pi * Complex.I *
        ((Multiplicative.toAdd z).val : ℂ) / (2 ^ (k + 1) : ℂ)))).comp hproj

lemma chi_norm (k : ℕ) (x : K) : ‖chi k x‖ = 1 := by
  have hr : (2 * Real.pi * Complex.I *
      ((Multiplicative.toAdd (x.1.1 k)).val : ℂ) / (2 ^ (k + 1) : ℂ)) =
      ((2 * Real.pi * ((Multiplicative.toAdd (x.1.1 k)).val : ℝ) /
        (2 ^ (k + 1) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  change ‖Complex.exp _‖ = 1
  rw [hr, Complex.norm_exp_ofReal_mul_I]

lemma chi_mul (k : ℕ) (x y : K) : chi k (x * y) = chi k x * chi k y := by
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add]
  set N : ℕ := 2 ^ (k + 1)
  have hN_pos : (0 : ℕ) < N := pow_pos (by norm_num) (k + 1)
  have : NeZero N := ⟨hN_pos.ne'⟩
  set a : ℕ := (Multiplicative.toAdd (x.1.1 k)).val
  set b : ℕ := (Multiplicative.toAdd (y.1.1 k)).val
  set r : ℕ := (a + b) % N
  set q : ℕ := (a + b) / N
  have hval : (Multiplicative.toAdd ((x * y).1.1 k)).val = r := by
    change (Multiplicative.toAdd (x.1.1 k * y.1.1 k)).val = (a + b) % N
    rw [toAdd_mul, ZMod.val_add]
  have hdiv : (a : ℂ) + (b : ℂ) = (r : ℂ) + (N : ℂ) * (q : ℂ) := by
    have hnat : a + b = r + N * q := (Nat.mod_add_div (a + b) N).symm
    exact_mod_cast hnat
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_cast : (N : ℂ) = (2 ^ (k + 1) : ℂ) := by simp [N]
  rw [hval, ← hN_cast]
  have hexp_diff :
      2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (N : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / (N : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (N : ℂ) +
      (q : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (N : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / (N : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) + (b : ℂ)) / (N : ℂ) := by ring
    rw [h1, hdiv, Int.cast_natCast]
    field_simp [hN_ne]
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma chi_rhoK_ga (k : ℕ) :
    chi k (rhoK ga) = Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) := by
  have h1 : (Multiplicative.toAdd ((rhoK ga).1.1 k)).val = 1 := by
    have hmem : Multiplicative.toAdd ((rhoK ga).1.1 k) = (1 : ZMod (2 ^ (k + 1))) := by
      simp [rhoK, rho, rhoZ, ga]
    rw [hmem]
    have : Fact (1 < 2 ^ (k + 1)) := ⟨by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩
    exact ZMod.val_one (2 ^ (k + 1))
  change Complex.exp _ = _
  rw [h1]
  simp

lemma chi_rhoK_ga_inv (k : ℕ) :
    chi k (rhoK ga⁻¹) = Complex.exp (-2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) := by
  have hmul : chi k (rhoK ga⁻¹) * chi k (rhoK ga) = 1 := by
    rw [← chi_mul, ← map_mul, inv_mul_cancel, map_one]
    change Complex.exp _ = 1
    have h0 : (Multiplicative.toAdd ((1 : K).1.1 k)).val = 0 := by
      change (0 : ZMod (2 ^ (k + 1))).val = 0
      exact ZMod.val_zero
    rw [h0]; simp
  rw [chi_rhoK_ga] at hmul
  have h2 : Complex.exp (-2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -2 * (Real.pi : ℂ) * Complex.I / (2 ^ (k + 1) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I / (2 ^ (k + 1) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hmul.trans h2.symm)

lemma chi_rhoK_gb (k : ℕ) : chi k (rhoK gb) = 1 := by
  have h0 : (Multiplicative.toAdd ((rhoK gb).1.1 k)).val = 0 := by
    have hmem : Multiplicative.toAdd ((rhoK gb).1.1 k) = (0 : ZMod (2 ^ (k + 1))) := by
      simp [rhoK, rho, rhoZ, gb]
    rw [hmem, ZMod.val_zero]
  change Complex.exp _ = 1
  rw [h0]; simp

lemma chi_rhoK_gb_inv (k : ℕ) : chi k (rhoK gb⁻¹) = 1 := by
  have h0 : (Multiplicative.toAdd ((rhoK gb⁻¹).1.1 k)).val = 0 := by
    have hmem : Multiplicative.toAdd ((rhoK gb⁻¹).1.1 k) = (0 : ZMod (2 ^ (k + 1))) := by
      rw [map_inv]
      change -(Multiplicative.toAdd ((rhoK gb).1.1 k)) = 0
      simp [rhoK, rho, rhoZ, gb]
    rw [hmem, ZMod.val_zero]
  change Complex.exp _ = 1
  rw [h0]; simp

noncomputable def psi (k : ℕ) : Lp ℂ 2 μK :=
  ContinuousMap.toLp 2 μK ℂ (chi k)

lemma psi_orthonormal : Orthonormal ℂ psi := by
  rw [orthonormal_iff_ite]
  intro j k
  have hinner : inner ℂ (psi j) (psi k) =
      ∫ x, starRingEnd ℂ (chi j x) * chi k x ∂μK := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) (chi j),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) (chi k)] with x hx1 hx2
    dsimp only [psi]
    rw [RCLike.inner_apply, hx1, hx2, mul_comm]
  rw [hinner]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have h1 : ∀ x : K, starRingEnd ℂ (chi j x) * chi j x = 1 := by
      intro x
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, chi_norm j x]
      simp
    simp [h1]
  · simp only [hjk, ↓reduceIte]
    let H : K → ℂ := fun x => starRingEnd ℂ (chi j x) * chi k x
    have hH_mul : ∀ x y : K, H (x * y) = H x * H y := by
      intro x y
      simp only [H, chi_mul, map_mul]
      ring
    have hshift : ∫ x, H x ∂μK = H (rhoK ga) * ∫ x, H x ∂μK := by
      calc ∫ x, H x ∂μK
          = ∫ x, H (rhoK ga * x) ∂μK := (integral_mul_left_eq_self H (rhoK ga)).symm
        _ = ∫ x, H (rhoK ga) * H x ∂μK := by simp_rw [hH_mul]
        _ = H (rhoK ga) * ∫ x, H x ∂μK := integral_const_mul _ _
    have hH_ne : H (rhoK ga) ≠ 1 := by
      simp only [H, chi_rhoK_ga, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / (2 ^ (j + 1) : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I / (2 ^ (j + 1) : ℂ)) := by
        simp [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        ring
      rw [hconj]
      intro hexp
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨n, hn⟩
      have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiff : ((1 / (2 ^ (k + 1) : ℝ) - 1 / (2 ^ (j + 1) : ℝ) : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hrew : -(2 * (Real.pi : ℂ) * Complex.I / (2 ^ (j + 1) : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I / (2 ^ (k + 1) : ℂ) =
            ((1 / (2 ^ (k + 1) : ℝ) - 1 / (2 ^ (j + 1) : ℝ) : ℝ) : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [← hrew, hn]
      have hcast : ((1 / (2 ^ (k + 1) : ℝ) - 1 / (2 ^ (j + 1) : ℝ) : ℝ) : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ h2pi_ne hdiff
      have hreal : (1 : ℝ) / (2 ^ (k + 1) : ℝ) - 1 / (2 ^ (j + 1) : ℝ) = (n : ℝ) := by
        exact_mod_cast hcast
      have hpk : (2 : ℝ) ≤ 2 ^ (k + 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have hpj : (2 : ℝ) ≤ 2 ^ (j + 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have hlt1 : |(n : ℝ)| < 1 := by
        rw [← hreal, abs_lt]
        have hk1 : (0 : ℝ) < 1 / (2 ^ (k + 1) : ℝ) := by positivity
        have hj1 : (0 : ℝ) < 1 / (2 ^ (j + 1) : ℝ) := by positivity
        have hk2 : 1 / (2 ^ (k + 1) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hpk
        have hj2 : 1 / (2 ^ (j + 1) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hpj
        constructor <;> linarith
      have hn0 : n = 0 := by
        have hlt_int : |n| < 1 := by exact_mod_cast hlt1
        rw [abs_lt] at hlt_int
        omega
      rw [hn0, Int.cast_zero, sub_eq_zero] at hreal
      have hpow_eq : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (j + 1) := by
        have := congrArg (fun r : ℝ => r⁻¹) hreal
        simpa using this
      have hnat_eq : (2 : ℕ) ^ (k + 1) = 2 ^ (j + 1) := by exact_mod_cast hpow_eq
      have : k + 1 = j + 1 := Nat.pow_right_injective (by norm_num) hnat_eq
      exact hjk (by omega)
    have hzero : (1 - H (rhoK ga)) * ∫ x, H x ∂μK = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hH_ne))

noncomputable def T_op : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK :=
  ∑ g ∈ Sgen, (1 : ℂ) • koopmanOp hmpK g

lemma koopmanOp_psi (g : F2) (k : ℕ) :
    koopmanOp hmpK g (psi k) = chi k (rhoK g⁻¹) • psi k := by
  have heq : koopmanOp hmpK g (psi k) = leftTransLp (rhoK g) (psi k) := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (psi k) (hmpK g⁻¹)
    have h2 := Lp.coeFn_compMeasurePreserving (psi k) (measurePreserving_mul_left μK (rhoK g)⁻¹)
    filter_upwards [h1, h2] with x hx1 hx2
    change (Lp.compMeasurePreserving (fun x : K => g⁻¹ • x) (hmpK g⁻¹) (psi k)) x =
      (Lp.compMeasurePreserving (fun x : K => (rhoK g)⁻¹ * x)
        (measurePreserving_mul_left μK (rhoK g)⁻¹) (psi k)) x
    rw [hx1, hx2, Function.comp_apply, Function.comp_apply]
    have hg : g⁻¹ • x = (rhoK g)⁻¹ * x := by
      change rhoK g⁻¹ * x = (rhoK g)⁻¹ * x
      rw [map_inv]
    rw [hg]
  rw [heq]
  dsimp only [psi]
  rw [leftTransLp_toLp_apply, ← map_smul]
  congr 1
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    smul_eq_mul, ← map_inv, chi_mul]

lemma T_op_psi (k : ℕ) :
    T_op (psi k) = ((2 + 2 * Real.cos (2 * Real.pi / (2 ^ (k + 1) : ℝ)) : ℝ) : ℂ) • psi k := by
  rcases Sgen_distinct with ⟨h1, h2, h3, h4, h5, h6⟩
  have hsum : T_op = koopmanOp hmpK ga + koopmanOp hmpK ga⁻¹ +
      koopmanOp hmpK gb + koopmanOp hmpK gb⁻¹ := by
    simp only [T_op, Sgen, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h1, h2, h3, h4, h5, h6, or_self, not_false_eq_true, Finset.sum_singleton, one_smul]
    abel
  rw [hsum]
  simp only [FunLike.coe_add, Pi.add_apply, koopmanOp_psi, inv_inv,
    chi_rhoK_ga, chi_rhoK_ga_inv, chi_rhoK_gb, chi_rhoK_gb_inv, one_smul]
  have hcos : Complex.exp (-2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) =
      ((2 * Real.cos (2 * Real.pi / (2 ^ (k + 1) : ℝ)) : ℝ) : ℂ) := by
    set θ : ℝ := 2 * Real.pi / (2 ^ (k + 1) : ℝ)
    have h1 : (2 * (Real.pi : ℂ) * Complex.I / (2 ^ (k + 1) : ℂ)) = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have h2 : (-2 * (Real.pi : ℂ) * Complex.I / (2 ^ (k + 1) : ℂ)) = -(θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  calc Complex.exp (-2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) • psi k +
        Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) • psi k +
        psi k + psi k
      = (Complex.exp (-2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ))) • psi k +
        (1 : ℂ) • psi k + (1 : ℂ) • psi k := by
        rw [add_smul, one_smul]
    _ = ((2 + 2 * Real.cos (2 * Real.pi / (2 ^ (k + 1) : ℝ)) : ℝ) : ℂ) • psi k := by
        rw [← add_smul, ← add_smul, hcos]
        congr 1
        push_cast
        ring

lemma norm_T_op_psi (k : ℕ) :
    ‖T_op (psi k)‖ = 2 + 2 * Real.cos (2 * Real.pi / (2 ^ (k + 1) : ℝ)) := by
  rw [T_op_psi, norm_smul, psi_orthonormal.1 k, mul_one, Complex.norm_real]
  have hnn : 0 ≤ 2 + 2 * Real.cos (2 * Real.pi / (2 ^ (k + 1) : ℝ)) := by
    linarith [Real.neg_one_le_cos (2 * Real.pi / (2 ^ (k + 1) : ℝ))]
  exact Real.norm_of_nonneg hnn

lemma tendsto_norm_T_op_psi :
    Filter.Tendsto (fun k : ℕ => ‖T_op (psi k)‖) Filter.atTop (nhds 4) := by
  simp_rw [norm_T_op_psi]
  have hzero : Filter.Tendsto (fun k : ℕ => 2 * Real.pi / (2 ^ (k + 1) : ℝ)) Filter.atTop
      (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hpow
  have hcos : Filter.Tendsto (fun k : ℕ => Real.cos (2 * Real.pi / (2 ^ (k + 1) : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.cos_zero] using
      Real.continuous_cos.continuousAt.tendsto.comp hzero
  have hlim := (tendsto_const_nhds (x := (2 : ℝ))).add
    (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hcos)
  have h4 : (2 : ℝ) + 2 * 1 = 4 := by norm_num
  rwa [h4] at hlim

lemma four_le_norm_sub_compact (K_op : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK)
    (hK : IsCompactOperator K_op) : 4 ≤ ‖T_op - K_op‖ := by
  have hcomp : IsCompact (closure (K_op '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall K_op.toLinearMap one_pos).mp hK
  have hmem : ∀ k : ℕ, K_op (psi k) ∈ closure (K_op '' Metric.closedBall 0 1) := by
    intro k
    refine subset_closure ⟨psi k, ?_, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right, psi_orthonormal.1 k]
  obtain ⟨y, _, φ, hφ_strict, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  have hy_zero : y = 0 := by
    have hinner_tend : Filter.Tendsto (fun n : ℕ => inner ℂ (K_op (psi (φ n))) y)
        Filter.atTop (nhds (inner ℂ y y)) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hφ_tend
    have hinner_zero : Filter.Tendsto (fun n : ℕ => inner ℂ (K_op (psi (φ n))) y)
        Filter.atTop (nhds 0) := by
      have hrew : ∀ n : ℕ, inner ℂ (K_op (psi (φ n))) y =
          inner ℂ (psi (φ n)) (ContinuousLinearMap.adjoint K_op y) :=
        fun n => (ContinuousLinearMap.adjoint_inner_right K_op (psi (φ n)) y).symm
      simp_rw [hrew]
      have hsumm : Summable (fun n : ℕ =>
          ‖inner ℂ (psi (φ n)) (ContinuousLinearMap.adjoint K_op y)‖ ^ 2) := by
        refine summable_of_sum_le (c := ‖ContinuousLinearMap.adjoint K_op y‖ ^ 2)
          (fun _ => sq_nonneg _) (fun s => ?_)
        have horth : Orthonormal ℂ (fun n : ℕ => psi (φ n)) :=
          psi_orthonormal.comp φ hφ_strict.injective
        exact horth.sum_inner_products_le (ContinuousLinearMap.adjoint K_op y)
      have hsq_tend : Filter.Tendsto (fun n : ℕ =>
          ‖inner ℂ (psi (φ n)) (ContinuousLinearMap.adjoint K_op y)‖ ^ 2)
          Filter.atTop (nhds 0) := hsumm.tendsto_atTop_zero
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have heq : inner ℂ y y = 0 := tendsto_nhds_unique hinner_tend hinner_zero
    exact inner_self_eq_zero.mp heq
  rw [hy_zero] at hφ_tend
  have hK_norm : Filter.Tendsto (fun n : ℕ => ‖K_op (psi (φ n))‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hφ_tend
  have hT_norm : Filter.Tendsto (fun n : ℕ => ‖T_op (psi (φ n))‖) Filter.atTop (nhds 4) :=
    tendsto_norm_T_op_psi.comp hφ_strict.tendsto_atTop
  have hdiff : Filter.Tendsto (fun n : ℕ => ‖T_op (psi (φ n))‖ - ‖K_op (psi (φ n))‖)
      Filter.atTop (nhds (4 - 0)) := hT_norm.sub hK_norm
  have hbound : ∀ n : ℕ, ‖T_op (psi (φ n))‖ - ‖K_op (psi (φ n))‖ ≤ ‖T_op - K_op‖ := by
    intro n
    have h1 : ‖T_op (psi (φ n))‖ - ‖K_op (psi (φ n))‖ ≤ ‖T_op (psi (φ n)) - K_op (psi (φ n))‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖(T_op - K_op) (psi (φ n))‖ ≤ ‖T_op - K_op‖ * ‖psi (φ n)‖ :=
      ContinuousLinearMap.le_opNorm (T_op - K_op) (psi (φ n))
    rw [psi_orthonormal.1 (φ n), mul_one] at h2
    exact le_trans h1 h2
  have hle := le_of_tendsto hdiff (Filter.Eventually.of_forall hbound)
  linarith

lemma four_le_calkinNorm_T : 4 ≤ calkinNorm T_op := by
  unfold calkinNorm
  refine le_csInf ?_ ?_
  · refine ⟨‖T_op - 0‖, 0, ?_, rfl⟩
    refine ⟨{0}, isCompact_singleton, ?_⟩
    exact Filter.univ_mem' fun _ => rfl
  · rintro r ⟨K_op, hK, rfl⟩
    exact four_le_norm_sub_compact K_op hK

lemma disproof_main :
    ¬ (∀ (Γ : Type) [Group Γ] [Countable Γ]
      (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      [MulAction Γ X]
      (hmp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ),
      (∀ x : X, μ {x} = 0) →
      IsFreeAction Γ X →
      IsErgodicAction Γ μ →
      IsWeaklyCompactAction Γ μ →
      CalkinWeaklyContainedInLeftReg (koopmanOp hmp)) := by
  intro hmain
  have hwc := hmain F2 K μK hmpK diffuseK freeK ergodicK weaklyCompactK Sgen (fun _ => 1)
  have h4 : 4 ≤ calkinNorm T_op := four_le_calkinNorm_T
  have h72 : leftRegNorm Sgen (fun _ => 1) ≤ 7 / 2 := leftRegNorm_Sgen_le
  change calkinNorm T_op ≤ leftRegNorm Sgen (fun _ => 1) at hwc
  linarith

end Disproof203977

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203977.main) :=
  Disproof203977.disproof_main
