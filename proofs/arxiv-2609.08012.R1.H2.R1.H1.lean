import OMAReductions.R_arxiv_2609_08012_R1_H2_R1
import Mathlib

/-!
# Sidorenko-type labelled-copy bound for `3`-edge `r`-uniform tight trees (`arxiv-2609.08012.R1.H2.R1.H1`)

Every `3`-edge `r`-uniform tight tree is either:
1. a `3`-star (`e₀ = S ∪ {z₀}`, `e₁ = S ∪ {z₁}`, `e₂ = S ∪ {z₂}` with `|S| = r - 1`), handled
   directly by codegree double-counting and tangent-line convexity of `x ↦ x(x-1)(x-2)`, or
2. a `3`-path (`e₀ = C ∪ {v₀, v₁}`, `e₁ = C ∪ {v₁, v₂}`, `e₂ = C ∪ {v₂, v₃}` with `|C| = r - 2`),
   handled by decomposing over `(r - 2)`-cores `A` into link graphs `G_A` and applying the exact
   labelled `P_3` lower bound `#P_3(G) ≥ m · d(d-1)(d-2)` (proved by peeling vertices of degree
   `≤ 1` and the algebraic identity `(x-1)(y-1)(x+y)^2 - (2xy-x-y)^2 = (x-y)^2(xy-x-y) ≥ 0`).
-/

namespace OMA.P_arxiv_2609_08012_R1_H2_R1_H1

open Finset SimpleGraph OMA.S_arxiv_2609_08012
open scoped BigOperators Classical

/-! ### Part 1: Cubic tangent-line inequalities -/

private lemma tangent_cubic_real {d x : ℝ} (hd : 2 < d) (hx : 0 ≤ x) :
    d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (x - d) ≤
      if 2 ≤ x then x * (x - 1) * (x - 2) else 0 := by
  split_ifs with hx2
  · have hdiff : x * (x - 1) * (x - 2) -
        (d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (x - d)) =
        (x - d) ^ 2 * (x + 2 * d - 3) := by ring
    have hnn : 0 ≤ (x - d) ^ 2 * (x + 2 * d - 3) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · push Not at hx2
    have hslope : 0 ≤ 3 * d ^ 2 - 6 * d + 2 := by nlinarith
    have hlin : (3 * d ^ 2 - 6 * d + 2) * (x - d) ≤ (3 * d ^ 2 - 6 * d + 2) * (2 - d) :=
      mul_le_mul_of_nonneg_left (by linarith) hslope
    have hat2 : d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (2 - d) =
        -(d - 2) ^ 2 * (2 * d - 1) := by ring
    have hneg : -(d - 2) ^ 2 * (2 * d - 1) ≤ 0 := by
      have : 0 ≤ (d - 2) ^ 2 * (2 * d - 1) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    linarith

private lemma tangent_cubic_nat {d : ℝ} (hd : 2 < d) (k : ℕ) :
    d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * ((k : ℝ) - d) ≤
      ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := by
  have h := tangent_cubic_real hd (Nat.cast_nonneg k)
  by_cases hk : 2 ≤ k
  · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [if_pos hkR] at h
    have hcast : ((k * (k - 1) * (k - 2) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hk]
      push_cast; ring
    linarith
  · have hkR : ¬ ((2 : ℝ) ≤ (k : ℝ)) := by
      intro h2; exact hk (by exact_mod_cast h2)
    rw [if_neg hkR] at h
    exact h.trans (Nat.cast_nonneg _)

/-! ### Part 2: Exact labelled `P_3` lower bound for finite simple graphs -/

section GraphP3

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private noncomputable def degIn (W : Finset V) (v : V) : ℕ :=
  (W.filter (G.Adj v)).card

private noncomputable def degSumIn (W : Finset V) : ℕ :=
  ∑ v ∈ W, degIn G W v

private noncomputable def dirEdgesIn (W : Finset V) : Finset (V × V) :=
  (W ×ˢ W).filter (fun e => G.Adj e.1 e.2)

private noncomputable def p3In (W : Finset V) : Finset (V × V × V × V) :=
  (W ×ˢ W ×ˢ W ×ˢ W).filter (fun q =>
    q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.2 ∧
    G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.2.2.1 q.2.2.2)

private lemma dirEdgesIn_card (W : Finset V) : (dirEdgesIn G W).card = degSumIn G W := by
  unfold dirEdgesIn degSumIn degIn
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

private lemma p3In_mono {W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂) : p3In G W₁ ⊆ p3In G W₂ := by
  intro q hq
  simp only [p3In, Finset.mem_filter, Finset.mem_product] at hq ⊢
  exact ⟨⟨hsub hq.1.1, hsub hq.1.2.1, hsub hq.1.2.2.1, hsub hq.1.2.2.2⟩, hq.2⟩

private lemma degSumIn_erase {W : Finset V} {v : V} (hv : v ∈ W) :
    degSumIn G (W.erase v) + 2 * degIn G W v = degSumIn G W := by
  unfold degSumIn
  have hsplit : ∑ u ∈ W, degIn G W u = degIn G W v + ∑ u ∈ W.erase v, degIn G W u :=
    (Finset.add_sum_erase W (degIn G W) hv).symm
  rw [hsplit]
  have hdiff : ∀ u ∈ W.erase v,
      degIn G (W.erase v) u + (if G.Adj v u then 1 else 0) = degIn G W u := by
    intro u hu
    unfold degIn
    by_cases hadj : G.Adj v u
    · rw [if_pos hadj]
      have hmem : v ∈ W.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hv, hadj.symm⟩
      have heq : (W.erase v).filter (G.Adj u) = (W.filter (G.Adj u)).erase v := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_add_one hmem]
    · rw [if_neg hadj]
      have heq : (W.erase v).filter (G.Adj u) = W.filter (G.Adj u) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxW⟩, hux⟩; exact ⟨hxW, hux⟩
        · rintro ⟨hxW, hux⟩
          refine ⟨⟨?_, hxW⟩, hux⟩
          intro hxv; subst hxv; exact hadj hux.symm
      rw [heq, add_zero]
  have hsum := Finset.sum_congr rfl hdiff
  rw [Finset.sum_add_distrib] at hsum
  have hdegv : (∑ u ∈ W.erase v, if G.Adj v u then 1 else 0) = degIn G W v := by
    rw [← Finset.card_filter]
    unfold degIn
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxW⟩, h⟩; exact ⟨hxW, h⟩
    · rintro ⟨hxW, h⟩; exact ⟨⟨h.ne.symm, hxW⟩, h⟩
  rw [hdegv] at hsum
  linarith

/-- Algebraic core: for `x, y ≥ 2` and any `d : ℝ`,
`√((x-1)(y-1)) ≥ (2d - 1) - (d^2 / 2) * (1/x + 1/y)`. -/
private lemma sqrt_ge_linear_inv {x y d : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (2 * d - 1) - (d ^ 2 / 2) * (1 / x + 1 / y) ≤ Real.sqrt ((x - 1) * (y - 1)) := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hxypos : 0 < x + y := by linarith
  -- Step 1: (2d - 1) - (d^2/2)*(1/x + 1/y) ≤ 2xy/(x+y) - 1
  have h1 : (2 * d - 1) - (d ^ 2 / 2) * (1 / x + 1 / y) ≤ (2 * x * y - x - y) / (x + y) := by
    have hinv : 1 / x + 1 / y = (x + y) / (x * y) := by field_simp; ring
    rw [hinv]
    have hsq : 0 ≤ (d * (x + y) - 2 * x * y) ^ 2 / (2 * x * y * (x + y)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (2 * x * y - x - y) / (x + y) -
        ((2 * d - 1) - d ^ 2 / 2 * ((x + y) / (x * y))) =
        (d * (x + y) - 2 * x * y) ^ 2 / (2 * x * y * (x + y)) := by
      field_simp; ring
    linarith
  -- Step 2: (2xy - x - y) / (x + y) ≤ √((x - 1)(y - 1))
  have h2 : (2 * x * y - x - y) / (x + y) ≤ Real.sqrt ((x - 1) * (y - 1)) := by
    have hnum_nn : 0 ≤ (2 * x * y - x - y) / (x + y) :=
      div_nonneg (by nlinarith) hxypos.le
    rw [← Real.sqrt_sq hnum_nn]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hid : (x - 1) * (y - 1) * (x + y) ^ 2 - (2 * x * y - x - y) ^ 2 =
        (x - y) ^ 2 * (x * y - x - y) := by ring
    have hnn : 0 ≤ (x - y) ^ 2 * (x * y - x - y) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  exact h1.trans h2

/-- Base case when every vertex in `W` has `degIn G W v ≥ 2`. -/
private lemma p3In_ge_of_minDeg_ge_two {W : Finset V} (hWne : W.Nonempty)
    (hmin : ∀ v ∈ W, 2 ≤ degIn G W v) :
    let m := (W.card : ℝ)
    let d := (degSumIn G W : ℝ) / m
    2 < d → m * (d * (d - 1) * (d - 2)) ≤ ((p3In G W).card : ℝ) := by
  intro m d hd
  have hm_pos : 0 < m := by
    change 0 < (W.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hWne
  have hE_card : ((dirEdgesIn G W).card : ℝ) = m * d := by
    rw [dirEdgesIn_card]
    dsimp only [d]
    field_simp [hm_pos.ne']
  -- Fiber decomposition of p3In G W over middle directed edges (y, z) ∈ dirEdgesIn G W
  let fiber (e : V × V) : Finset (V × V) :=
    ((W.erase e.2).filter (G.Adj e.1) ×ˢ (W.erase e.1).filter (G.Adj e.2)).filter
      (fun p => p.1 ≠ p.2)
  have hp3_ge_sum : ∑ e ∈ dirEdgesIn G W, (fiber e).card ≤ (p3In G W).card := by
    have hbij : ((dirEdgesIn G W).sigma fiber).card ≤ (p3In G W).card := by
      refine Finset.card_le_card_of_injOn (fun t => (t.2.1, t.1.1, t.1.2, t.2.2)) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe] at ht
        simp only [Finset.mem_sigma, dirEdgesIn, fiber, Finset.mem_filter,
          Finset.mem_product, Finset.mem_erase] at ht
        rcases ht with ⟨⟨⟨hyW, hzW⟩, hyz⟩, ⟨⟨⟨hxz, hxW⟩, hyx⟩, ⟨⟨hwy, hwW⟩, hzw⟩⟩, hxw⟩
        rw [Finset.mem_coe]
        simp only [p3In, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hxW, hyW, hzW, hwW⟩, hxz, hxw, hwy.symm, hyx.symm, hyz, hzw⟩
      · intro t₁ _ t₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases t₁ with ⟨⟨y₁, z₁⟩, ⟨x₁, w₁⟩⟩
        rcases t₂ with ⟨⟨y₂, z₂⟩, ⟨x₂, w₂⟩⟩
        simp only at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        rfl
    simpa only [Finset.card_sigma] using hbij
  -- Bound each fiber card from below by u(e)^2 - u(e), where u(e) = √((deg y - 1)(deg z - 1))
  let u (e : V × V) : ℝ :=
    Real.sqrt (((degIn G W e.1 : ℝ) - 1) * ((degIn G W e.2 : ℝ) - 1))
  have hfiber_ge : ∀ e ∈ dirEdgesIn G W, u e ^ 2 - u e ≤ ((fiber e).card : ℝ) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have hyW : e.1 ∈ W := (Finset.mem_product.mp he'.1).1
    have hzW : e.2 ∈ W := (Finset.mem_product.mp he'.1).2
    have hadj : G.Adj e.1 e.2 := he'.2
    let Ny := (W.erase e.2).filter (G.Adj e.1)
    let Nz := (W.erase e.1).filter (G.Adj e.2)
    have hNy_card : Ny.card + 1 = degIn G W e.1 := by
      unfold Ny degIn
      have hmem : e.2 ∈ W.filter (G.Adj e.1) := Finset.mem_filter.mpr ⟨hzW, hadj⟩
      have heq : (W.erase e.2).filter (G.Adj e.1) = (W.filter (G.Adj e.1)).erase e.2 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_add_one hmem]
    have hNz_card : Nz.card + 1 = degIn G W e.2 := by
      unfold Nz degIn
      have hmem : e.1 ∈ W.filter (G.Adj e.2) := Finset.mem_filter.mpr ⟨hyW, hadj.symm⟩
      have heq : (W.erase e.1).filter (G.Adj e.2) = (W.filter (G.Adj e.2)).erase e.1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_add_one hmem]
    -- Count excluded diagonal elements (x, x) with x ∈ Ny ∩ Nz
    have hsplit := Finset.card_filter_add_card_filter_not (s := Ny ×ˢ Nz) (fun p : V × V => p.1 ≠ p.2)
    have hdiag_le_Ny : ((Ny ×ˢ Nz).filter (fun p => ¬ p.1 ≠ p.2)).card ≤ Ny.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    have hdiag_le_Nz : ((Ny ×ˢ Nz).filter (fun p => ¬ p.1 ≠ p.2)).card ≤ Nz.card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (h1.trans (heq.trans h2.symm)) heq
    have hNy_R : (Ny.card : ℝ) = (degIn G W e.1 : ℝ) - 1 := by
      have : (Ny.card : ℝ) + 1 = (degIn G W e.1 : ℝ) := by exact_mod_cast hNy_card
      linarith
    have hNz_R : (Nz.card : ℝ) = (degIn G W e.2 : ℝ) - 1 := by
      have : (Nz.card : ℝ) + 1 = (degIn G W e.2 : ℝ) := by exact_mod_cast hNz_card
      linarith
    have hprod_nn : 0 ≤ (Ny.card : ℝ) * (Nz.card : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hu_sq : u e ^ 2 = (Ny.card : ℝ) * (Nz.card : ℝ) := by
      dsimp only [u]; rw [← hNy_R, ← hNz_R, Real.sq_sqrt hprod_nn]
    have hdiag_le_u : (((Ny ×ˢ Nz).filter (fun p => ¬ p.1 ≠ p.2)).card : ℝ) ≤ u e := by
      set c := (((Ny ×ˢ Nz).filter (fun p => ¬ p.1 ≠ p.2)).card : ℝ)
      have hc1 : c ≤ (Ny.card : ℝ) := Nat.cast_le.mpr hdiag_le_Ny
      have hc2 : c ≤ (Nz.card : ℝ) := Nat.cast_le.mpr hdiag_le_Nz
      have hc_nn : 0 ≤ c := Nat.cast_nonneg _
      rw [← Real.sqrt_sq hc_nn]
      dsimp only [u]; rw [← hNy_R, ← hNz_R]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hfib_eq : ((fiber e).card : ℝ) +
        (((Ny ×ˢ Nz).filter (fun p => ¬ p.1 ≠ p.2)).card : ℝ) =
        (Ny.card : ℝ) * (Nz.card : ℝ) := by
      have hc : (fiber e).card + ((Ny ×ˢ Nz).filter (fun p => ¬ p.1 ≠ p.2)).card =
          Ny.card * Nz.card := by
        simpa only [fiber, Finset.card_product] using hsplit
      exact_mod_cast hc
    linarith
  -- Step 3: ∑_{e ∈ E_W} u e ≥ m * d * (d - 1)
  have hinv_sum : ∑ e ∈ dirEdgesIn G W,
      ((1 : ℝ) / (degIn G W e.1 : ℝ) + 1 / (degIn G W e.2 : ℝ)) = 2 * m := by
    rw [Finset.sum_add_distrib]
    have hleft : ∑ e ∈ dirEdgesIn G W, (1 : ℝ) / (degIn G W e.1 : ℝ) = m := by
      unfold dirEdgesIn
      rw [Finset.sum_filter, Finset.sum_product]
      have hrow : ∀ y ∈ W, (∑ z ∈ W, if G.Adj y z then (1 : ℝ) / (degIn G W y : ℝ) else 0) = 1 := by
        intro y hy
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hpos : (0 : ℝ) < (degIn G W y : ℝ) := by
          have := hmin y hy; positivity
        change (degIn G W y : ℝ) * (1 / (degIn G W y : ℝ)) = 1
        field_simp [hpos.ne']
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hright : ∑ e ∈ dirEdgesIn G W, (1 : ℝ) / (degIn G W e.2 : ℝ) = m := by
      have hswap : ∑ e ∈ dirEdgesIn G W, (1 : ℝ) / (degIn G W e.2 : ℝ) =
          ∑ e ∈ dirEdgesIn G W, (1 : ℝ) / (degIn G W e.1 : ℝ) := by
        refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
        · intro e he
          simp only [dirEdgesIn, Finset.mem_filter, Finset.mem_product] at he ⊢
          exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
        · intro e₁ _ e₂ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro e he
          refine ⟨(e.2, e.1), ?_, rfl⟩
          simp only [dirEdgesIn, Finset.mem_filter, Finset.mem_product] at he ⊢
          exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
        · intro _ _; rfl
      rw [hswap, hleft]
    linarith
  have hsum_u_ge : m * d * (d - 1) ≤ ∑ e ∈ dirEdgesIn G W, u e := by
    have hpt : ∀ e ∈ dirEdgesIn G W,
        (2 * d - 1) - (d ^ 2 / 2) * (1 / (degIn G W e.1 : ℝ) + 1 / (degIn G W e.2 : ℝ)) ≤ u e := by
      intro e he
      have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
      exact sqrt_ge_linear_inv (by exact_mod_cast hmin e.1 he'.1) (by exact_mod_cast hmin e.2 he'.2)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hE_card, hinv_sum] at hsum
    linarith
  -- Step 4: (u^2 - u) - (d-1)(d-2) = (u - (d-1))^2 + (2d - 3)(u - (d-1))
  have hstep4 : ∀ e ∈ dirEdgesIn G W,
      (d - 1) * (d - 2) + (2 * d - 3) * (u e - (d - 1)) ≤ u e ^ 2 - u e := by
    intro e _
    have hsq : 0 ≤ (u e - (d - 1)) ^ 2 := sq_nonneg _
    nlinarith
  have hsum4 := Finset.sum_le_sum hstep4
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hE_card] at hsum4
  have hsum_fib := Finset.sum_le_sum hfiber_ge
  have hp3_R : (∑ e ∈ dirEdgesIn G W, ((fiber e).card : ℝ)) ≤ ((p3In G W).card : ℝ) := by
    exact_mod_cast hp3_ge_sum
  have hextra : 0 ≤ (2 * d - 3) * ((∑ e ∈ dirEdgesIn G W, u e) - m * d * (d - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Full labelled `P_3` lower bound on any vertex subset `W` with average degree `> 2`. -/
private lemma p3In_ge_falling3 :
    ∀ k : ℕ, ∀ W : Finset V, W.card = k → 0 < k →
      let d := (degSumIn G W : ℝ) / (W.card : ℝ)
      2 < d → (W.card : ℝ) * (d * (d - 1) * (d - 2)) ≤ ((p3In G W).card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hcard hkpos d hd
    by_cases hlow : ∃ v ∈ W, degIn G W v ≤ 1
    · obtain ⟨v, hv, hdv⟩ := hlow
      let W' := W.erase v
      have hW'_card : W'.card = k - 1 := by rw [Finset.card_erase_of_mem hv, hcard]
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : W.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hk1
        have hzero : degSumIn G {x} = 0 := by
          unfold degSumIn degIn
          simp [G.loopless.irrefl]
        have : d = 0 := by simp [d, hzero]
        linarith
      have hW'_pos : 0 < W'.card := by omega
      have hsum_eq := degSumIn_erase G hv
      have hm_R : (W.card : ℝ) = (W'.card : ℝ) + 1 := by
        have : W'.card + 1 = W.card := Finset.card_erase_add_one hv
        exact_mod_cast this.symm
      have hW'_R_pos : (0 : ℝ) < (W'.card : ℝ) := by exact_mod_cast hW'_pos
      have hm_R_pos : (0 : ℝ) < (W.card : ℝ) := by linarith
      let d' : ℝ := (degSumIn G W' : ℝ) / (W'.card : ℝ)
      have hdeg_R : (degSumIn G W' : ℝ) + 2 * (degIn G W v : ℝ) = (degSumIn G W : ℝ) := by
        exact_mod_cast hsum_eq
      have hdv_R : (degIn G W v : ℝ) ≤ 1 := by exact_mod_cast hdv
      have hS_eq : (degSumIn G W : ℝ) = (W.card : ℝ) * d := by
        dsimp only [d]; exact (mul_div_cancel₀ _ hm_R_pos.ne').symm
      have hS'_eq : (degSumIn G W' : ℝ) = (W'.card : ℝ) * d' := by
        dsimp only [d']; exact (mul_div_cancel₀ _ hW'_R_pos.ne').symm
      have hS'_ge : (W.card : ℝ) * d - 2 ≤ (W'.card : ℝ) * d' := by linarith
      have hd'_sub2 : (W.card : ℝ) * (d - 2) ≤ (W'.card : ℝ) * (d' - 2) := by
        nlinarith
      have hd'_gt_d : d < d' := by
        have h1 : (W'.card : ℝ) * d < (W'.card : ℝ) * d' := by nlinarith
        exact lt_of_mul_lt_mul_left h1 hW'_R_pos.le
      have hd'_gt2 : 2 < d' := hd.trans hd'_gt_d
      have hih := ih (k - 1) (by omega) W' hW'_card (by omega) hd'_gt2
      have hrhs_le : (W.card : ℝ) * (d * (d - 1) * (d - 2)) ≤
          (W'.card : ℝ) * (d' * (d' - 1) * (d' - 2)) := by
        have hmul : d * (d - 1) ≤ d' * (d' - 1) := by nlinarith
        have hstep1 : (W.card : ℝ) * (d - 2) * (d * (d - 1)) ≤
            (W'.card : ℝ) * (d' - 2) * (d * (d - 1)) :=
          mul_le_mul_of_nonneg_right hd'_sub2 (by nlinarith)
        have hstep2 : (W'.card : ℝ) * (d' - 2) * (d * (d - 1)) ≤
            (W'.card : ℝ) * (d' - 2) * (d' * (d' - 1)) :=
          mul_le_mul_of_nonneg_left hmul (by nlinarith)
        linarith
      have hmono : ((p3In G W').card : ℝ) ≤ ((p3In G W).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (p3In_mono G (Finset.erase_subset v W))
      exact hrhs_le.trans (hih.trans hmono)
    · push Not at hlow
      exact p3In_ge_of_minDeg_ge_two G (Finset.card_pos.mp (by omega)) hlow hd

/-- Tangent-line corollary valid for ALL average degrees (even `d_G ≤ 2`)! -/
private lemma p3In_ge_tangent {W : Finset V} (hWne : W.Nonempty) {d : ℝ} (hd : 2 < d) :
    (W.card : ℝ) * (d * (d - 1) * (d - 2)) +
      (3 * d ^ 2 - 6 * d + 2) * ((degSumIn G W : ℝ) - d * (W.card : ℝ)) ≤
      ((p3In G W).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hWne
  let dW : ℝ := (degSumIn G W : ℝ) / (W.card : ℝ)
  have hdW_nn : 0 ≤ dW := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hS : (degSumIn G W : ℝ) = (W.card : ℝ) * dW := by
    dsimp only [dW]; field_simp [hm_pos.ne']
  have hlhs_eq : (W.card : ℝ) * (d * (d - 1) * (d - 2)) +
      (3 * d ^ 2 - 6 * d + 2) * ((degSumIn G W : ℝ) - d * (W.card : ℝ)) =
      (W.card : ℝ) * (d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (dW - d)) := by
    rw [hS]; ring
  rw [hlhs_eq]
  have htan := tangent_cubic_real hd hdW_nn
  by_cases h2 : 2 < dW
  · rw [if_pos h2.le] at htan
    have hmul := mul_le_mul_of_nonneg_left htan hm_pos.le
    exact hmul.trans (p3In_ge_falling3 G W.card W rfl (Finset.card_pos.mpr hWne) h2)
  · push Not at h2
    by_cases heq : dW = 2
    · rw [if_pos (by linarith)] at htan
      have hzero : dW * (dW - 1) * (dW - 2) = 0 := by rw [heq]; ring
      rw [hzero] at htan
      exact (mul_nonpos_of_nonneg_of_nonpos hm_pos.le htan).trans (Nat.cast_nonneg _)
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne h2 heq))] at htan
      exact (mul_nonpos_of_nonneg_of_nonpos hm_pos.le htan).trans (Nat.cast_nonneg _)

end GraphP3

/-! ### Part 3: Combinatorial helpers for `3`-edge tight trees -/

private lemma card_bijections_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (A : Finset β) (hcard : S.card = A.card) :
    Fintype.card ({x // x ∈ S} ≃ {y // y ∈ A}) = S.card.factorial := by
  have heq : Fintype.card {x // x ∈ S} = Fintype.card {y // y ∈ A} := by
    simp [hcard]
  have e : {x // x ∈ S} ≃ {y // y ∈ A} := Fintype.equivOfCardEq heq
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm, Fintype.card_coe]

private lemma choose_pred_mul (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose (k - 1) * (n - (k - 1)) = k * n.choose k := by
  have h := Nat.choose_succ_right_eq n (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at h
  linarith

private lemma falling3_eq (d : ℝ) : fallingFactorial d 3 = d * (d - 1) * (d - 2) := by
  unfold fallingFactorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_mul]

/-- Double counting `(r - 1)`-subsets of `host`. -/
private lemma double_count_r_sub_1 {n r : ℕ} (hr : 1 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 1),
      ((Finset.univ \ A).filter (fun x => insert x A ∈ host)).card = r * host.card := by
  let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)
  have hdeg_eq : ∀ A ∈ Uk,
      ((Finset.univ \ A).filter (fun x => insert x A ∈ host)).card =
      (host.filter (fun e => A ⊆ e)).card := by
    intro A hA
    have hAcard : A.card = r - 1 := (Finset.mem_powersetCard.mp hA).2
    refine Finset.card_bij (fun x _ => insert x A) ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx'.2, Finset.subset_insert x A⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁not : x₁ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₁).1).2
      have hx₂not : x₂ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2
      have h1 : x₁ ∈ insert x₂ A := heq ▸ Finset.mem_insert_self x₁ A
      rcases Finset.mem_insert.mp h1 with rfl | hA1
      · rfl
      · exact False.elim (hx₁not hA1)
    · intro e he
      have he' := Finset.mem_filter.mp he
      have hsub : A ⊆ e := he'.2
      have hdiff_card : (e \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hhost e he'.1, hAcard]; omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hx_mem : x ∈ e \ A := hx_eq ▸ Finset.mem_singleton_self x
      have hxe : x ∈ e := (Finset.mem_sdiff.mp hx_mem).1
      have hxnot : x ∉ A := (Finset.mem_sdiff.mp hx_mem).2
      have hins : insert x A = e := by
        ext y
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hyA)
          · exact hxe
          · exact hsub hyA
        · intro hye
          by_cases hyA : y ∈ A
          · exact Or.inr hyA
          · have : y ∈ e \ A := Finset.mem_sdiff.mpr ⟨hye, hyA⟩
            rw [hx_eq, Finset.mem_singleton] at this
            exact Or.inl this
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩, hins ▸ he'.1⟩, hins⟩
  rw [Finset.sum_congr rfl hdeg_eq]
  calc
    ∑ A ∈ Uk, (host.filter (fun e => A ⊆ e)).card
        = ∑ e ∈ host, (Uk.filter (fun A => A ⊆ e)).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _e ∈ host, r := by
          refine Finset.sum_congr rfl fun e he => ?_
          have heq : Uk.filter (fun A => A ⊆ e) = e.powersetCard (r - 1) := by
            ext A
            simp only [Uk, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            tauto
          rw [heq, Finset.card_powersetCard, hhost e he]
          have hr1 : r = (r - 1) + 1 := by omega
          have hch := Nat.choose_succ_self_right (r - 1)
          rw [← hr1] at hch
          exact hch
    _ = r * host.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Link graph of an `(r - 2)`-set `A` in `host`. -/
private def linkGraph {n : ℕ} (host : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ insert u (insert v A) ∈ host
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.insert_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Double counting ordered pairs extending `(r - 2)`-subsets of `host`. -/
private lemma double_count_r_sub_2 {n r : ℕ} (hr : 2 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2),
      degSumIn (linkGraph host A) (Finset.univ \ A) =
      r * (r - 1) * host.card := by
  let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 2)
  have hdeg_eq : ∀ A ∈ Uk,
      degSumIn (linkGraph host A) (Finset.univ \ A) =
      2 * (host.filter (fun e => A ⊆ e)).card := by
    intro A hA
    have hAcard : A.card = r - 2 := (Finset.mem_powersetCard.mp hA).2
    let G := linkGraph host A
    rw [← dirEdgesIn_card G (Finset.univ \ A)]
    -- Map each directed edge (u, v) to (insert u (insert v A), u < v)
    have hbij : (dirEdgesIn G (Finset.univ \ A)).card =
        ((host.filter (fun e => A ⊆ e)) ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_bij (fun p _ => (insert p.1 (insert p.2 A), decide (p.1 < p.2))) ?_ ?_ ?_
      · intro p hp
        simp only [dirEdgesIn, G, linkGraph, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.2.2, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)⟩, trivial⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Prod.mk.injEq] at heq
        simp only [dirEdgesIn, G, linkGraph, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp₁ hp₂
        have hsub1 : ({p₁.1, p₁.2} : Finset (Fin n)) = (insert p₁.1 (insert p₁.2 A)) \ A := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hp₁.1.1⟩
            · exact ⟨Or.inr (Or.inl rfl), hp₁.1.2⟩
          · rintro ⟨rfl | rfl | hxA, hxnot⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hxnot hxA)
        have hsub2 : ({p₂.1, p₂.2} : Finset (Fin n)) = (insert p₂.1 (insert p₂.2 A)) \ A := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hp₂.1.1⟩
            · exact ⟨Or.inr (Or.inl rfl), hp₂.1.2⟩
          · rintro ⟨rfl | rfl | hxA, hxnot⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hxnot hxA)
        have hpair : ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} := by
          rw [hsub1, hsub2, heq.1]
        have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self _ _
        have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
          hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp h1mem with h11 | h12
        · rcases Finset.mem_insert.mp h2mem with h21 | h22
          · exact False.elim (hp₁.2.1 (h11.trans h21.symm))
          · rw [Finset.mem_singleton] at h22
            exact Prod.ext h11 h22
        · rw [Finset.mem_singleton] at h12
          rcases Finset.mem_insert.mp h2mem with h21 | h22
          · -- Swapped: p₁.1 = p₂.2 and p₁.2 = p₂.1 contradicts decide (p₁.1 < p₁.2) = decide (p₂.1 < p₂.2)
            have hdec := heq.2
            rw [h12, h21] at hdec
            by_cases hlt : p₂.1 < p₂.2
            · have hnot : ¬ (p₂.2 < p₂.1) := not_lt.mpr hlt.le
              simp [hlt, hnot] at hdec
            · have hgt : p₂.2 < p₂.1 := lt_of_le_of_ne (not_lt.mp hlt) hp₂.2.1.symm
              simp [hlt, hgt] at hdec
          · rw [Finset.mem_singleton] at h22
            exact False.elim (hp₁.2.1 (h12.trans h22.symm))
      · rintro ⟨q1, q2⟩ hq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true] at hq
        have hdiff_card : (q1 \ A).card = 2 := by
          rw [Finset.card_sdiff_of_subset hq.2, hhost q1 hq.1, hAcard]; omega
        obtain ⟨a, b, hab, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
        have ha_mem : a ∈ q1 \ A := hdiff_eq ▸ Finset.mem_insert_self a {b}
        have hb_mem : b ∈ q1 \ A := hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hins_ab : insert a (insert b A) = q1 := by
          ext x; simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | rfl | hxA)
            · exact (Finset.mem_sdiff.mp ha_mem).1
            · exact (Finset.mem_sdiff.mp hb_mem).1
            · exact hq.2 hxA
          · intro hxq
            by_cases hxA : x ∈ A
            · exact Or.inr (Or.inr hxA)
            · have : x ∈ q1 \ A := Finset.mem_sdiff.mpr ⟨hxq, hxA⟩
              rw [hdiff_eq] at this
              rcases Finset.mem_insert.mp this with rfl | hb'
              · exact Or.inl rfl
              · rw [Finset.mem_singleton] at hb'; exact Or.inr (Or.inl hb')
        have hins_ba : insert b (insert a A) = q1 := by rw [Finset.insert_comm, hins_ab]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · cases q2
          · refine ⟨(b, a), ?_, Prod.ext hins_ba (by simp [not_lt.mpr hlt.le])⟩
            simp only [dirEdgesIn, G, linkGraph, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨⟨(Finset.mem_sdiff.mp hb_mem).2, (Finset.mem_sdiff.mp ha_mem).2⟩,
              hab.symm, hins_ba ▸ hq.1⟩
          · refine ⟨(a, b), ?_, Prod.ext hins_ab (by simp [hlt])⟩
            simp only [dirEdgesIn, G, linkGraph, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨⟨(Finset.mem_sdiff.mp ha_mem).2, (Finset.mem_sdiff.mp hb_mem).2⟩,
              hab, hins_ab ▸ hq.1⟩
        · cases q2
          · refine ⟨(a, b), ?_, Prod.ext hins_ab (by simp [not_lt.mpr hgt.le])⟩
            simp only [dirEdgesIn, G, linkGraph, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨⟨(Finset.mem_sdiff.mp ha_mem).2, (Finset.mem_sdiff.mp hb_mem).2⟩,
              hab, hins_ab ▸ hq.1⟩
          · refine ⟨(b, a), ?_, Prod.ext hins_ba (by simp [hgt])⟩
            simp only [dirEdgesIn, G, linkGraph, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨⟨(Finset.mem_sdiff.mp hb_mem).2, (Finset.mem_sdiff.mp ha_mem).2⟩,
              hab.symm, hins_ba ▸ hq.1⟩
    rw [hbij, Finset.card_product]
    simp [mul_comm]
  rw [Finset.sum_congr rfl hdeg_eq, ← Finset.mul_sum]
  calc
    2 * ∑ A ∈ Uk, (host.filter (fun e => A ⊆ e)).card
        = 2 * ∑ e ∈ host, (Uk.filter (fun A => A ⊆ e)).card := by
          congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = 2 * ∑ _e ∈ host, r.choose 2 := by
          congr 1
          refine Finset.sum_congr rfl fun e he => ?_
          have heq : Uk.filter (fun A => A ⊆ e) = e.powersetCard (r - 2) := by
            ext A
            simp only [Uk, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            tauto
          rw [heq, Finset.card_powersetCard, hhost e he, Nat.choose_symm hr]
    _ = 2 * (host.card * r.choose 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ = r * (r - 1) * host.card := by
          have hch2 : 2 * r.choose 2 = r * (r - 1) := by
            rw [Nat.choose_two_right]
            have hev : Even (r * (r - 1)) := Nat.even_mul_pred_self r
            obtain ⟨k, hk⟩ := hev
            omega
          calc
            2 * (host.card * r.choose 2) = host.card * (2 * r.choose 2) := by ring
            _ = host.card * (r * (r - 1)) := by rw [hch2]
            _ = r * (r - 1) * host.card := by ring

/-! ### Part 4: Star and Path copy lower bounds -/

private lemma star_copies_ge {n r : ℕ}
    (host : Finset (Finset (Fin n))) (tree : Finset (Finset (Fin (3 + r - 1))))
    (S : Finset (Fin (3 + r - 1))) (z₀ z₁ z₂ : Fin (3 + r - 1))
    (hS_card : S.card = r - 1)
    (hz₀S : z₀ ∉ S) (hz₁S : z₁ ∉ S) (hz₂S : z₂ ∉ S)
    (hz₀₁ : z₀ ≠ z₁) (hz₀₂ : z₀ ≠ z₂) (hz₁₂ : z₁ ≠ z₂)
    (huniv : (Finset.univ : Finset (Fin (3 + r - 1))) = insert z₂ (insert z₁ (insert z₀ S)))
    (htree : tree = {insert z₀ S, insert z₁ S, insert z₂ S}) :
    (r - 1).factorial *
      (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 1),
        ((Finset.univ \ A).filter (fun x => insert x A ∈ host)).card *
        (((Finset.univ \ A).filter (fun x => insert x A ∈ host)).card - 1) *
        (((Finset.univ \ A).filter (fun x => insert x A ∈ host)).card - 2)) ≤
      labelledCopies tree host := by
  let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)
  let Nhost (A : Finset (Fin n)) : Finset (Fin n) :=
    (Finset.univ \ A).filter (fun x => insert x A ∈ host)
  let triples (A : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
    (Nhost A ×ˢ Nhost A ×ˢ Nhost A).filter (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)
  have htriples_card : ∀ A : Finset (Fin n),
      (triples A).card = (Nhost A).card * ((Nhost A).card - 1) * ((Nhost A).card - 2) := by
    intro A
    let B := Nhost A
    have h1 : (triples A).card =
        ∑ x ∈ B, ∑ y ∈ B.erase x, ((B.erase x).erase y).card := by
      have hbij : (triples A).card =
          (B.sigma (fun x => (B.erase x).sigma (fun y => (B.erase x).erase y))).card := by
        refine Finset.card_bij (fun q _ => ⟨q.1, ⟨q.2.1, q.2.2⟩⟩) ?_ ?_ ?_
        · intro q hq
          simp only [triples, B, Finset.mem_filter, Finset.mem_product] at hq
          simp only [Finset.mem_sigma, Finset.mem_erase]
          exact ⟨hq.1.1, ⟨hq.2.1.symm, hq.1.2.1⟩, hq.2.2.2.symm, hq.2.2.1.symm, hq.1.2.2⟩
        · intro q₁ _ q₂ _ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases q₁ with ⟨a₁, b₁, c₁⟩; rcases q₂ with ⟨a₂, b₂, c₂⟩
          simp only at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · intro t ht
          simp only [Finset.mem_sigma, Finset.mem_erase] at ht
          refine ⟨(t.1, t.2.1, t.2.2), ?_, rfl⟩
          simp only [triples, B, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨ht.1, ht.2.1.2, ht.2.2.2.2⟩, ht.2.1.1.symm, ht.2.2.2.1.symm, ht.2.2.1.symm⟩
      rw [hbij, Finset.card_sigma]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_sigma]
    rw [h1]
    have hinner : ∀ x ∈ B, ∑ y ∈ B.erase x, ((B.erase x).erase y).card =
        (B.card - 1) * (B.card - 2) := by
      intro x hx
      have hterm : ∀ y ∈ B.erase x, ((B.erase x).erase y).card = B.card - 2 := by
        intro y hy
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
  unfold labelledCopies
  rw [Nat.card_eq_fintype_card]
  let Dom := Σ A : {A // A ∈ Uk}, ({x // x ∈ S} ≃ {y // y ∈ A.val}) × {q // q ∈ triples A.val}
  have hDom_card : Fintype.card Dom =
      (r - 1).factorial * ∑ A ∈ Uk, (Nhost A).card * ((Nhost A).card - 1) * ((Nhost A).card - 2) := by
    dsimp only [Dom]
    rw [Fintype.card_sigma, Finset.mul_sum, ← Finset.sum_coe_sort Uk]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Fintype.card_prod, Fintype.card_coe, htriples_card A.val,
      card_bijections_finset S A.val (by rw [hS_card, (Finset.mem_powersetCard.mp A.prop).2]), hS_card]
  rw [← hDom_card]
  refine Fintype.card_le_of_injective ?_ ?_
  · rintro ⟨⟨A, hA⟩, σ, ⟨q, hq⟩⟩
    have hqf := Finset.mem_filter.mp hq
    have hqN := Finset.mem_product.mp hqf.1
    have hqN2 := Finset.mem_product.mp hqN.2
    have hq0_not : q.1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqN.1).1).2
    have hq1_not : q.2.1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqN2.1).1).2
    have hq2_not : q.2.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqN2.2).1).2
    let ffn : Fin (3 + r - 1) → Fin n := fun v =>
      if hv : v ∈ S then (σ ⟨v, hv⟩).val
      else if v = z₀ then q.1
      else if v = z₁ then q.2.1
      else q.2.2
    have hffn_notA : ∀ v, v ∉ S → ffn v ∉ A := by
      intro v hv
      simp only [ffn, dif_neg hv]
      split_ifs <;> assumption
    have hfn_inj : Function.Injective ffn := by
      intro u v huv
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · simp only [ffn, dif_pos huS, dif_pos hvS] at huv
        exact congrArg Subtype.val (σ.injective (Subtype.ext huv))
      · exact False.elim (hffn_notA v hvS (huv ▸ by simp only [ffn, dif_pos huS]; exact (σ ⟨u, huS⟩).prop))
      · exact False.elim (hffn_notA u huS (huv.symm ▸ by simp only [ffn, dif_pos hvS]; exact (σ ⟨v, hvS⟩).prop))
      · have hu_or : u = z₀ ∨ u = z₁ ∨ u = z₂ := by
          have := huniv ▸ Finset.mem_univ u; simp only [Finset.mem_insert] at this; tauto
        have hv_or : v = z₀ ∨ v = z₁ ∨ v = z₂ := by
          have := huniv ▸ Finset.mem_univ v; simp only [Finset.mem_insert] at this; tauto
        simp only [ffn, dif_neg huS, dif_neg hvS] at huv
        rcases hu_or with hu0 | hu1 | hu2 <;> rcases hv_or with hv0 | hv1 | hv2
        · exact hu0.trans hv0.symm
        · simp only [hu0, hv1, if_true, if_neg hz₀₁.symm] at huv; exact False.elim (hqf.2.1 huv)
        · simp only [hu0, hv2, if_true, if_neg hz₀₂.symm, if_neg hz₁₂.symm] at huv; exact False.elim (hqf.2.2.1 huv)
        · simp only [hu1, hv0, if_true, if_neg hz₀₁.symm] at huv; exact False.elim (hqf.2.1 huv.symm)
        · exact hu1.trans hv1.symm
        · simp only [hu1, hv2, if_true, if_neg hz₀₁.symm, if_neg hz₀₂.symm, if_neg hz₁₂.symm] at huv; exact False.elim (hqf.2.2.2 huv)
        · simp only [hu2, hv0, if_true, if_neg hz₀₂.symm, if_neg hz₁₂.symm] at huv; exact False.elim (hqf.2.2.1 huv.symm)
        · simp only [hu2, hv1, if_true, if_neg hz₀₁.symm, if_neg hz₀₂.symm, if_neg hz₁₂.symm] at huv; exact False.elim (hqf.2.2.2 huv.symm)
        · exact hu2.trans hv2.symm
    let f : Fin (3 + r - 1) ↪ Fin n := ⟨ffn, hfn_inj⟩
    have hS_map : S.map f = A := by
      ext y
      simp only [Finset.mem_map, f, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        simp only [ffn, dif_pos hxS]; exact (σ ⟨x, hxS⟩).prop
      · intro hyA
        refine ⟨(σ.symm ⟨y, hyA⟩).val, (σ.symm ⟨y, hyA⟩).prop, ?_⟩
        simp only [ffn, dif_pos (σ.symm ⟨y, hyA⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨f, ?_⟩
    intro e he
    rw [htree] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rw [Finset.map_insert, hS_map]
      have : f z₀ = q.1 := by simp [f, ffn, hz₀S]
      rw [this]; exact (Finset.mem_filter.mp hqN.1).2
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · rw [Finset.map_insert, hS_map]
        have : f z₁ = q.2.1 := by simp [f, ffn, hz₁S, hz₀₁.symm]
        rw [this]; exact (Finset.mem_filter.mp hqN2.1).2
      · rw [Finset.mem_singleton] at he''; subst he''
        rw [Finset.map_insert, hS_map]
        have : f z₂ = q.2.2 := by simp [f, ffn, hz₂S, hz₀₂.symm, hz₁₂.symm]
        rw [this]; exact (Finset.mem_filter.mp hqN2.2).2
  · rintro ⟨⟨A₁, hA₁⟩, σ₁, ⟨q₁, hq₁⟩⟩ ⟨⟨A₂, hA₂⟩, σ₂, ⟨q₂, hq₂⟩⟩ heq
    have hfn : ∀ v : Fin (3 + r - 1),
        (if hv : v ∈ S then (σ₁ ⟨v, hv⟩).val else if v = z₀ then q₁.1 else if v = z₁ then q₁.2.1 else q₁.2.2) =
        (if hv : v ∈ S then (σ₂ ⟨v, hv⟩).val else if v = z₀ then q₂.1 else if v = z₁ then q₂.2.1 else q₂.2.2) :=
      fun v => congrArg (fun x => x.val v) heq
    have hAeq : A₁ = A₂ := by
      ext y
      constructor
      · intro hy
        have h := hfn (σ₁.symm ⟨y, hy⟩).val
        simp only [dif_pos (σ₁.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply] at h
        rw [h]; exact (σ₂ (σ₁.symm ⟨y, hy⟩)).prop
      · intro hy
        have h := hfn (σ₂.symm ⟨y, hy⟩).val
        simp only [dif_pos (σ₂.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply] at h
        rw [← h]; exact (σ₁ (σ₂.symm ⟨y, hy⟩)).prop
    subst hAeq
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      have h := hfn x; simp only [dif_pos hx] at h; exact h
    have hq0 : q₁.1 = q₂.1 := by have h := hfn z₀; simpa [hz₀S] using h
    have hq1 : q₁.2.1 = q₂.2.1 := by have h := hfn z₁; simpa [hz₁S, hz₀₁.symm] using h
    have hq2 : q₁.2.2 = q₂.2.2 := by have h := hfn z₂; simpa [hz₂S, hz₀₂.symm, hz₁₂.symm] using h
    have hqeq : q₁ = q₂ := Prod.ext hq0 (Prod.ext hq1 hq2)
    subst hσ; subst hqeq; rfl

private lemma path_copies_ge {n r : ℕ}
    (host : Finset (Finset (Fin n))) (tree : Finset (Finset (Fin (3 + r - 1))))
    (C : Finset (Fin (3 + r - 1))) (v₀ v₁ v₂ v₃ : Fin (3 + r - 1))
    (hC_card : C.card = r - 2)
    (hv₀C : v₀ ∉ C) (hv₁C : v₁ ∉ C) (hv₂C : v₂ ∉ C) (hv₃C : v₃ ∉ C)
    (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₀₃ : v₀ ≠ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (huniv : (Finset.univ : Finset (Fin (3 + r - 1))) =
      insert v₃ (insert v₂ (insert v₁ (insert v₀ C))))
    (htree : tree = {insert v₀ (insert v₁ C), insert v₁ (insert v₂ C), insert v₂ (insert v₃ C)}) :
    (r - 2).factorial *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2),
        (p3In (linkGraph host A) (Finset.univ \ A)).card ≤
      labelledCopies tree host := by
  let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 2)
  unfold labelledCopies
  rw [Nat.card_eq_fintype_card]
  let Dom := Σ A : {A // A ∈ Uk},
    ({x // x ∈ C} ≃ {y // y ∈ A.val}) × {q // q ∈ p3In (linkGraph host A.val) (Finset.univ \ A.val)}
  have hDom_card : Fintype.card Dom =
      (r - 2).factorial * ∑ A ∈ Uk, (p3In (linkGraph host A) (Finset.univ \ A)).card := by
    dsimp only [Dom]
    rw [Fintype.card_sigma, Finset.mul_sum, ← Finset.sum_coe_sort Uk]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Fintype.card_prod, Fintype.card_coe,
      card_bijections_finset C A.val (by rw [hC_card, (Finset.mem_powersetCard.mp A.prop).2]), hC_card]
  rw [← hDom_card]
  refine Fintype.card_le_of_injective ?_ ?_
  · rintro ⟨⟨A, hA⟩, σ, ⟨q, hq⟩⟩
    have hq1 := Finset.mem_filter.mp hq
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, linkGraph] at hq1
    have hq0A : q.1 ∉ A := hq1.1.1
    have hq1A : q.2.1 ∉ A := hq1.1.2.1
    have hq2A : q.2.2.1 ∉ A := hq1.1.2.2.1
    have hq3A : q.2.2.2 ∉ A := hq1.1.2.2.2
    have hq02 : q.1 ≠ q.2.2.1 := hq1.2.1
    have hq03 : q.1 ≠ q.2.2.2 := hq1.2.2.1
    have hq13 : q.2.1 ≠ q.2.2.2 := hq1.2.2.2.1
    have hq01 : q.1 ≠ q.2.1 := hq1.2.2.2.2.1.1
    have he01 : insert q.1 (insert q.2.1 A) ∈ host := hq1.2.2.2.2.1.2
    have hq12 : q.2.1 ≠ q.2.2.1 := hq1.2.2.2.2.2.1.1
    have he12 : insert q.2.1 (insert q.2.2.1 A) ∈ host := hq1.2.2.2.2.2.1.2
    have hq23 : q.2.2.1 ≠ q.2.2.2 := hq1.2.2.2.2.2.2.1
    have he23 : insert q.2.2.1 (insert q.2.2.2 A) ∈ host := hq1.2.2.2.2.2.2.2
    let ffn : Fin (3 + r - 1) → Fin n := fun v =>
      if hv : v ∈ C then (σ ⟨v, hv⟩).val
      else if v = v₀ then q.1
      else if v = v₁ then q.2.1
      else if v = v₂ then q.2.2.1
      else q.2.2.2
    have hffn_notA : ∀ v, v ∉ C → ffn v ∉ A := by
      intro v hv
      simp only [ffn, dif_neg hv]
      split_ifs <;> assumption
    have hfn_inj : Function.Injective ffn := by
      intro u v huv
      by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · simp only [ffn, dif_pos huC, dif_pos hvC] at huv
        exact congrArg Subtype.val (σ.injective (Subtype.ext huv))
      · exact False.elim (hffn_notA v hvC (huv ▸ by simp only [ffn, dif_pos huC]; exact (σ ⟨u, huC⟩).prop))
      · exact False.elim (hffn_notA u huC (huv.symm ▸ by simp only [ffn, dif_pos hvC]; exact (σ ⟨v, hvC⟩).prop))
      · have hmem_out : ∀ w : Fin (3 + r - 1), w ∉ C → w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ := by
          intro w hwC
          have h := huniv ▸ Finset.mem_univ w
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact Or.inr (Or.inr (Or.inr rfl))
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact Or.inr (Or.inl rfl)
              · rcases Finset.mem_insert.mp h3 with rfl | hw
                · exact Or.inl rfl
                · exact False.elim (hwC hw)
        have hu_or := hmem_out u huC
        have hv_or := hmem_out v hvC
        simp only [ffn, dif_neg huC, dif_neg hvC] at huv
        rcases hu_or with hu0 | hu1 | hu2 | hu3 <;> rcases hv_or with hv0 | hv1 | hv2 | hv3
        · exact hu0.trans hv0.symm
        · simp only [hu0, hv1, if_true, if_neg hv₀₁.symm] at huv; exact False.elim (hq01 huv)
        · simp only [hu0, hv2, if_true, if_neg hv₀₂.symm, if_neg hv₁₂.symm] at huv; exact False.elim (hq02 huv)
        · simp only [hu0, hv3, if_true, if_neg hv₀₃.symm, if_neg hv₁₃.symm, if_neg hv₂₃.symm] at huv; exact False.elim (hq03 huv)
        · simp only [hu1, hv0, if_true, if_neg hv₀₁.symm] at huv; exact False.elim (hq01 huv.symm)
        · exact hu1.trans hv1.symm
        · simp only [hu1, hv2, if_true, if_neg hv₀₁.symm, if_neg hv₀₂.symm, if_neg hv₁₂.symm] at huv; exact False.elim (hq12 huv)
        · simp only [hu1, hv3, if_true, if_neg hv₀₁.symm, if_neg hv₀₃.symm, if_neg hv₁₃.symm, if_neg hv₂₃.symm] at huv; exact False.elim (hq13 huv)
        · simp only [hu2, hv0, if_true, if_neg hv₀₂.symm, if_neg hv₁₂.symm] at huv; exact False.elim (hq02 huv.symm)
        · simp only [hu2, hv1, if_true, if_neg hv₀₁.symm, if_neg hv₀₂.symm, if_neg hv₁₂.symm] at huv; exact False.elim (hq12 huv.symm)
        · exact hu2.trans hv2.symm
        · simp only [hu2, hv3, if_true, if_neg hv₀₂.symm, if_neg hv₁₂.symm, if_neg hv₀₃.symm, if_neg hv₁₃.symm, if_neg hv₂₃.symm] at huv; exact False.elim (hq23 huv)
        · simp only [hu3, hv0, if_true, if_neg hv₀₃.symm, if_neg hv₁₃.symm, if_neg hv₂₃.symm] at huv; exact False.elim (hq03 huv.symm)
        · simp only [hu3, hv1, if_true, if_neg hv₀₁.symm, if_neg hv₀₃.symm, if_neg hv₁₃.symm, if_neg hv₂₃.symm] at huv; exact False.elim (hq13 huv.symm)
        · simp only [hu3, hv2, if_true, if_neg hv₀₂.symm, if_neg hv₁₂.symm, if_neg hv₀₃.symm, if_neg hv₁₃.symm, if_neg hv₂₃.symm] at huv; exact False.elim (hq23 huv.symm)
        · exact hu3.trans hv3.symm
    let f : Fin (3 + r - 1) ↪ Fin n := ⟨ffn, hfn_inj⟩
    have hC_map : C.map f = A := by
      ext y
      simp only [Finset.mem_map, f, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hxC, rfl⟩
        simp only [ffn, dif_pos hxC]; exact (σ ⟨x, hxC⟩).prop
      · intro hyA
        refine ⟨(σ.symm ⟨y, hyA⟩).val, (σ.symm ⟨y, hyA⟩).prop, ?_⟩
        simp only [ffn, dif_pos (σ.symm ⟨y, hyA⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨f, ?_⟩
    intro e he
    rw [htree] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rw [Finset.map_insert, Finset.map_insert, hC_map]
      have h0 : f v₀ = q.1 := by simp [f, ffn, hv₀C]
      have h1 : f v₁ = q.2.1 := by simp [f, ffn, hv₁C, hv₀₁.symm]
      rw [h0, h1]; exact he01
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · rw [Finset.map_insert, Finset.map_insert, hC_map]
        have h1 : f v₁ = q.2.1 := by simp [f, ffn, hv₁C, hv₀₁.symm]
        have h2 : f v₂ = q.2.2.1 := by simp [f, ffn, hv₂C, hv₀₂.symm, hv₁₂.symm]
        rw [h1, h2]; exact he12
      · rw [Finset.mem_singleton] at he''; subst he''
        rw [Finset.map_insert, Finset.map_insert, hC_map]
        have h2 : f v₂ = q.2.2.1 := by simp [f, ffn, hv₂C, hv₀₂.symm, hv₁₂.symm]
        have h3 : f v₃ = q.2.2.2 := by simp [f, ffn, hv₃C, hv₀₃.symm, hv₁₃.symm, hv₂₃.symm]
        rw [h2, h3]; exact he23
  · rintro ⟨⟨A₁, hA₁⟩, σ₁, ⟨q₁, hq₁⟩⟩ ⟨⟨A₂, hA₂⟩, σ₂, ⟨q₂, hq₂⟩⟩ heq
    have hfn : ∀ v : Fin (3 + r - 1),
        (if hv : v ∈ C then (σ₁ ⟨v, hv⟩).val else if v = v₀ then q₁.1 else if v = v₁ then q₁.2.1 else if v = v₂ then q₁.2.2.1 else q₁.2.2.2) =
        (if hv : v ∈ C then (σ₂ ⟨v, hv⟩).val else if v = v₀ then q₂.1 else if v = v₁ then q₂.2.1 else if v = v₂ then q₂.2.2.1 else q₂.2.2.2) :=
      fun v => congrArg (fun x => x.val v) heq
    have hAeq : A₁ = A₂ := by
      ext y
      constructor
      · intro hy
        have h := hfn (σ₁.symm ⟨y, hy⟩).val
        simp only [dif_pos (σ₁.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply] at h
        rw [h]; exact (σ₂ (σ₁.symm ⟨y, hy⟩)).prop
      · intro hy
        have h := hfn (σ₂.symm ⟨y, hy⟩).val
        simp only [dif_pos (σ₂.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply] at h
        rw [← h]; exact (σ₁ (σ₂.symm ⟨y, hy⟩)).prop
    subst hAeq
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      have h := hfn x; simp only [dif_pos hx] at h; exact h
    have hq0 : q₁.1 = q₂.1 := by have h := hfn v₀; simpa [hv₀C] using h
    have hq1 : q₁.2.1 = q₂.2.1 := by have h := hfn v₁; simpa [hv₁C, hv₀₁.symm] using h
    have hq2 : q₁.2.2.1 = q₂.2.2.1 := by have h := hfn v₂; simpa [hv₂C, hv₀₂.symm, hv₁₂.symm] using h
    have hq3 : q₁.2.2.2 = q₂.2.2.2 := by have h := hfn v₃; simpa [hv₃C, hv₀₃.symm, hv₁₃.symm, hv₂₃.symm] using h
    have hqeq : q₁ = q₂ := Prod.ext hq0 (Prod.ext hq1 (Prod.ext hq2 hq3))
    subst hσ; subst hqeq; rfl

private lemma path_bound_from_copies {n r : ℕ} (hr : 3 ≤ r) (hrn : r + 2 ≤ n)
    {d : ℝ} (hd : 2 < d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (M : ℕ)
    (hcopies_ge : (r - 2).factorial *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2),
        (p3In (linkGraph host A) (Finset.univ \ A)).card ≤ M) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * (d * (d - 1) * (d - 2)) ≤ (M : ℝ) := by
  let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 2)
  have hW_card : ∀ A ∈ Uk, (Finset.univ \ A).card = n - (r - 2) := by
    intro A hA
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hA).2]
  have hW_ne : ∀ A ∈ Uk, (Finset.univ \ A).Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [hW_card A hA]; omega)
  have hsum_tan : ∑ A ∈ Uk,
      (((Finset.univ \ A).card : ℝ) * (d * (d - 1) * (d - 2)) +
        (3 * d ^ 2 - 6 * d + 2) * ((degSumIn (linkGraph host A) (Finset.univ \ A) : ℝ) -
          d * ((Finset.univ \ A).card : ℝ))) ≤
      ∑ A ∈ Uk, ((p3In (linkGraph host A) (Finset.univ \ A)).card : ℝ) :=
    Finset.sum_le_sum fun A hA => p3In_ge_tangent (linkGraph host A) (hW_ne A hA) hd
  have hdouble := double_count_r_sub_2 (by omega) host hhost
  have hUk_card : Uk.card = n.choose (r - 2) := by simp [Uk, Finset.card_powersetCard]
  have hch_rel : n.choose (r - 2) * (n - (r - 2)) = (r - 1) * n.choose (r - 1) := by
    have h := choose_pred_mul n (r - 1) (by omega) (by omega)
    have hr2 : r - 1 - 1 = r - 2 := by omega
    rwa [hr2] at h
  have hsum_W : ∑ A ∈ Uk, ((Finset.univ \ A).card : ℝ) =
      ((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
    rw [Finset.sum_congr rfl (fun A hA => by rw [hW_card A hA]), Finset.sum_const, nsmul_eq_mul,
      hUk_card]
    exact_mod_cast hch_rel
  have hsum_deg : ∑ A ∈ Uk, (degSumIn (linkGraph host A) (Finset.univ \ A) : ℝ) =
      (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) := by
    have hc : ((∑ A ∈ Uk, degSumIn (linkGraph host A) (Finset.univ \ A) : ℕ) : ℝ) =
        ((r * (r - 1) * host.card : ℕ) : ℝ) := congrArg Nat.cast hdouble
    push_cast at hc; exact hc
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum_W, hsum_deg] at hsum_tan
  have hr_pos : (0 : ℝ) < r := by positivity
  have hdiff_nn : 0 ≤ (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) -
      d * (((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcard
      (mul_nonneg hr_pos.le (Nat.cast_nonneg (r - 1)))
    have hlhs : (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
        d * (((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ)) := by
      field_simp [hr_pos.ne']
    linarith
  have hslope : 0 ≤ 3 * d ^ 2 - 6 * d + 2 := by nlinarith
  have hextra : 0 ≤ (3 * d ^ 2 - 6 * d + 2) *
      ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) -
        d * (((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ))) :=
    mul_nonneg hslope hdiff_nn
  have hcore : ((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) * (d * (d - 1) * (d - 2)) ≤
      ∑ A ∈ Uk, ((p3In (linkGraph host A) (Finset.univ \ A)).card : ℝ) := by
    linarith
  have hfact_eq : ((r - 2).factorial : ℝ) * ((r - 1 : ℕ) : ℝ) = ((r - 1).factorial : ℝ) := by
    have hnat : (r - 2).factorial * (r - 1) = (r - 1).factorial := by
      have hr1 : r - 1 = (r - 2) + 1 := by omega
      conv_rhs => rw [hr1, Nat.factorial_succ]
      rw [← hr1, mul_comm]
    exact_mod_cast hnat
  have hmul_fact := mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg (r - 2).factorial)
  have hcopies_R :
      ((r - 2).factorial : ℝ) * ∑ A ∈ Uk, ((p3In (linkGraph host A) (Finset.univ \ A)).card : ℝ) ≤
      (M : ℝ) := by
    exact_mod_cast hcopies_ge
  calc
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * (d * (d - 1) * (d - 2))
        = ((r - 2).factorial : ℝ) * (((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) *
            (d * (d - 1) * (d - 2))) := by
          rw [← hfact_eq]; ring
    _ ≤ ((r - 2).factorial : ℝ) * ∑ A ∈ Uk, ((p3In (linkGraph host A) (Finset.univ \ A)).card : ℝ) := hmul_fact
    _ ≤ (M : ℝ) := hcopies_R

/-! ### Part 5: Main theorem (`H1`) -/

theorem solve : OMA.R_arxiv_2609_08012_R1_H2_R1.H1 := by
  intro n r hr hrn d hd host hhost hcard tree htree
  rw [falling3_eq]
  obtain ⟨htree_unif, htree_cov, order, horder_map, horder_tight⟩ := htree
  let e₀ := order (0 : Fin 3)
  let e₁ := order (1 : Fin 3)
  let e₂ := order (2 : Fin 3)
  have he₀_mem : e₀ ∈ tree := horder_map ▸ Finset.mem_map_of_mem order (Finset.mem_univ _)
  have he₁_mem : e₁ ∈ tree := horder_map ▸ Finset.mem_map_of_mem order (Finset.mem_univ _)
  have he₂_mem : e₂ ∈ tree := horder_map ▸ Finset.mem_map_of_mem order (Finset.mem_univ _)
  have htree_eq : tree = {e₀, e₁, e₂} := by
    rw [← horder_map]
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0 : Fin 3), rfl⟩
      · exact ⟨(1 : Fin 3), rfl⟩
      · exact ⟨(2 : Fin 3), rfl⟩
  have he₀_card : e₀.card = r := htree_unif e₀ he₀_mem
  have he₁_card : e₁.card = r := htree_unif e₁ he₁_mem
  have he₂_card : e₂.card = r := htree_unif e₂ he₂_mem
  -- Extract z₁ ∈ e₁ \ e₀ with e₁.erase z₁ ⊆ e₀
  obtain ⟨z₁, hz₁_e₁, p₁, hp₁_lt, hz₁_not, hS_sub_p₁⟩ := horder_tight (1 : Fin 3) (by decide)
  have hp₁_eq : p₁ = (0 : Fin 3) := by ext; exact Nat.lt_one_iff.mp hp₁_lt
  rw [hp₁_eq] at hS_sub_p₁
  have hz₁_not_e₀ : z₁ ∉ e₀ := hz₁_not (0 : Fin 3) (by decide)
  let S := e₁.erase z₁
  have hS_sub_e₀ : S ⊆ e₀ := hS_sub_p₁
  have hS_card : S.card = r - 1 := by rw [Finset.card_erase_of_mem hz₁_e₁, he₁_card]
  have he₁_eq : e₁ = insert z₁ S := (Finset.insert_erase hz₁_e₁).symm
  have hz₁_not_S : z₁ ∉ S := Finset.notMem_erase z₁ e₁
  -- Unique z₀ ∈ e₀ \ S
  have hdiff0_card : (e₀ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS_sub_e₀, he₀_card, hS_card]; omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hdiff0_card
  have hz₀_mem : z₀ ∈ e₀ \ S := hz₀_eq ▸ Finset.mem_singleton_self z₀
  have hz₀_e₀ : z₀ ∈ e₀ := (Finset.mem_sdiff.mp hz₀_mem).1
  have hz₀_not_S : z₀ ∉ S := (Finset.mem_sdiff.mp hz₀_mem).2
  have he₀_eq : e₀ = insert z₀ S := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hx
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · have : x ∈ e₀ \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        rw [hz₀_eq, Finset.mem_singleton] at this
        exact Or.inl this
    · rintro (rfl | hxS)
      · exact hz₀_e₀
      · exact hS_sub_e₀ hxS
  have hz₀z₁ : z₀ ≠ z₁ := fun h => hz₁_not_e₀ (h ▸ hz₀_e₀)
  -- Extract z₂ ∈ e₂ \ (e₀ ∪ e₁) with T := e₂.erase z₂ ⊆ order p₂ (p₂ ∈ {0, 1})
  obtain ⟨z₂, hz₂_e₂, p₂, hp₂_lt, hz₂_not, hT_sub⟩ := horder_tight (2 : Fin 3) (by decide)
  have hz₂_not_e₀ : z₂ ∉ e₀ := hz₂_not (0 : Fin 3) (by decide)
  have hz₂_not_e₁ : z₂ ∉ e₁ := hz₂_not (1 : Fin 3) (by decide)
  let T := e₂.erase z₂
  have hT_card : T.card = r - 1 := by rw [Finset.card_erase_of_mem hz₂_e₂, he₂_card]
  have he₂_eq : e₂ = insert z₂ T := (Finset.insert_erase hz₂_e₂).symm
  have hz₂_not_S : z₂ ∉ S := fun h => hz₂_not_e₀ (hS_sub_e₀ h)
  have hz₀z₂ : z₀ ≠ z₂ := fun h => hz₂_not_e₀ (h ▸ hz₀_e₀)
  have hz₁z₂ : z₁ ≠ z₂ := fun h => hz₂_not_e₁ (h ▸ hz₁_e₁)
  -- Split into Case 1 (T = S, 3-star) and Case 2 (T ≠ S, 3-path)
  by_cases hTS : T = S
  · -- CASE 1: 3-star! e₀ = insert z₀ S, e₁ = insert z₁ S, e₂ = insert z₂ S
    have he₂_S : e₂ = insert z₂ S := by rw [he₂_eq, hTS]
    have huniv_eq : (Finset.univ : Finset (Fin (3 + r - 1))) =
        insert z₂ (insert z₁ (insert z₀ S)) := by
      ext v
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert]
      obtain ⟨e, he, hve⟩ := htree_cov v
      rw [htree_eq] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [he₀_eq] at hve
        rcases Finset.mem_insert.mp hve with rfl | hvS
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr hvS))
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · rw [he₁_eq] at hve
          rcases Finset.mem_insert.mp hve with rfl | hvS
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hvS))
        · rw [Finset.mem_singleton] at he''; subst he''
          rw [he₂_S] at hve
          rcases Finset.mem_insert.mp hve with rfl | hvS
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hvS))
    let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)
    let Nhost (A : Finset (Fin n)) : Finset (Fin n) :=
      (Finset.univ \ A).filter (fun x => insert x A ∈ host)
    have hcopies_ge :
        (r - 1).factorial * ∑ A ∈ Uk, (Nhost A).card * ((Nhost A).card - 1) * ((Nhost A).card - 2) ≤
        labelledCopies tree host :=
      star_copies_ge host tree S z₀ z₁ z₂ hS_card hz₀_not_S hz₁_not_S hz₂_not_S hz₀z₁ hz₀z₂ hz₁z₂
        huniv_eq (by rw [htree_eq, he₀_eq, he₁_eq, he₂_S])
    -- Now apply tangent_cubic_nat + double_count_r_sub_1!
    have hdouble := double_count_r_sub_1 (by omega) host hhost
    have hUk_card : Uk.card = n.choose (r - 1) := by
      simp [Uk, Finset.card_powersetCard]
    have hr_pos : (0 : ℝ) < r := by positivity
    have hS_ge : d * (Uk.card : ℝ) ≤ ∑ A ∈ Uk, ((Nhost A).card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcard hr_pos.le
      have hlhs : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) = d * (n.choose (r - 1) : ℝ) := by
        field_simp [hr_pos.ne']
      have hrhs : (r : ℝ) * (host.card : ℝ) = ∑ A ∈ Uk, ((Nhost A).card : ℝ) := by
        have hc : ((r * host.card : ℕ) : ℝ) = ((∑ A ∈ Uk, (Nhost A).card : ℕ) : ℝ) :=
          congrArg Nat.cast hdouble.symm
        push_cast at hc; exact hc
      rw [hUk_card]; linarith
    have hsum_tan := Finset.sum_le_sum (fun A (_ : A ∈ Uk) => tangent_cubic_nat hd (Nhost A).card)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_tan
    have hslope : 0 ≤ 3 * d ^ 2 - 6 * d + 2 := by nlinarith
    have hextra : 0 ≤ (3 * d ^ 2 - 6 * d + 2) * ((∑ A ∈ Uk, ((Nhost A).card : ℝ)) - (Uk.card : ℝ) * d) :=
      mul_nonneg hslope (by linarith)
    have hcore : (n.choose (r - 1) : ℝ) * (d * (d - 1) * (d - 2)) ≤
        ∑ A ∈ Uk, (((Nhost A).card * ((Nhost A).card - 1) * ((Nhost A).card - 2) : ℕ) : ℝ) := by
      rw [← hUk_card]; linarith
    have hmul_fact := mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg (r - 1).factorial)
    have hcopies_R :
        (((r - 1).factorial : ℝ) * ∑ A ∈ Uk, (((Nhost A).card * ((Nhost A).card - 1) * ((Nhost A).card - 2) : ℕ) : ℝ)) ≤
        (labelledCopies tree host : ℝ) := by
      exact_mod_cast hcopies_ge
    linarith
  · -- CASE 2: 3-path! T ≠ S, so T ⊆ order p₂ (p₂ ∈ {0, 1}) gives C ∪ {v₀, v₁}, C ∪ {v₁, v₂}, C ∪ {v₂, v₃}
    have hex_path : ∃ (C : Finset (Fin (3 + r - 1))) (v₀ v₁ v₂ v₃ : Fin (3 + r - 1)),
        C.card = r - 2 ∧ v₀ ∉ C ∧ v₁ ∉ C ∧ v₂ ∉ C ∧ v₃ ∉ C ∧
        v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        tree = {insert v₀ (insert v₁ C), insert v₁ (insert v₂ C), insert v₂ (insert v₃ C)} := by
      have hp₂_cases : p₂ = (0 : Fin 3) ∨ p₂ = (1 : Fin 3) := by
        have : p₂.val < 2 := hp₂_lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp this with h0 | h1
        · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
        · exact Or.inr (Fin.ext h1)
      rcases hp₂_cases with hp₂0 | hp₂1
      · rw [hp₂0] at hT_sub
        have hz₀_in_T : z₀ ∈ T := by
          by_contra hnot
          have hsub : T ⊆ S := by
            intro x hx
            have hxe₀ : x ∈ e₀ := hT_sub hx
            rw [he₀_eq] at hxe₀
            rcases Finset.mem_insert.mp hxe₀ with rfl | hxS
            · exact False.elim (hnot hx)
            · exact hxS
          exact hTS (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hT_card]))
        let C := T.erase z₀
        have hC_card : C.card = r - 2 := by rw [Finset.card_erase_of_mem hz₀_in_T, hT_card]; omega
        have hC_sub_S : C ⊆ S := by
          intro x hx
          have hxT := Finset.mem_of_mem_erase hx
          have hxz₀ := (Finset.mem_erase.mp hx).1
          have hxe₀ : x ∈ e₀ := hT_sub hxT
          rw [he₀_eq] at hxe₀
          rcases Finset.mem_insert.mp hxe₀ with rfl | hxS
          · exact False.elim (hxz₀ rfl)
          · exact hxS
        have hdiff_card : (S \ C).card = 1 := by
          rw [Finset.card_sdiff_of_subset hC_sub_S, hS_card, hC_card]; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hw_mem : w ∈ S \ C := hw_eq ▸ Finset.mem_singleton_self w
        have hwS : w ∈ S := (Finset.mem_sdiff.mp hw_mem).1
        have hw_not_C : w ∉ C := (Finset.mem_sdiff.mp hw_mem).2
        have hS_eq : S = insert w C := by
          ext x; simp only [Finset.mem_insert]
          constructor
          · intro hxS
            by_cases hxC : x ∈ C
            · exact Or.inr hxC
            · have : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
              rw [hw_eq, Finset.mem_singleton] at this; exact Or.inl this
          · rintro (rfl | hxC); exact hwS; exact hC_sub_S hxC
        have hT_eq : T = insert z₀ C := (Finset.insert_erase hz₀_in_T).symm
        -- Path order: v₀ = z₁, v₁ = w, v₂ = z₀, v₃ = z₂!
        -- e₁ = insert z₁ (insert w C), e₀ = insert z₀ (insert w C) = insert w (insert z₀ C), e₂ = insert z₂ (insert z₀ C) = insert z₀ (insert z₂ C)
        refine ⟨C, z₁, w, z₀, z₂, hC_card,
          fun h => hz₁_not_S (hC_sub_S h), hw_not_C, fun h => hz₀_not_S (hC_sub_S h), fun h => hz₂_not_S (hC_sub_S h),
          fun h => hz₁_not_S (h ▸ hwS), hz₀z₁.symm, hz₁z₂, fun h => hz₀_not_S (h ▸ hwS),
          fun h => hz₂_not_S (h ▸ hwS), hz₀z₂, ?_⟩
        rw [htree_eq, he₀_eq, he₁_eq, he₂_eq, hS_eq, hT_eq]
        ext e
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h0 : insert z₀ (insert w C) = insert w (insert z₀ C) := Finset.insert_comm _ _ _
        have h2 : insert z₂ (insert z₀ C) = insert z₀ (insert z₂ C) := Finset.insert_comm _ _ _
        rw [h0, h2]; tauto
      · rw [hp₂1] at hT_sub
        -- p₂ = 1: T ⊆ e₁ = insert z₁ S, T ≠ S => z₁ ∈ T, C = T.erase z₁ ⊆ S
        have hz₁_in_T : z₁ ∈ T := by
          by_contra hnot
          have hsub : T ⊆ S := by
            intro x hx
            have hxe₁ : x ∈ e₁ := hT_sub hx
            rw [he₁_eq] at hxe₁
            rcases Finset.mem_insert.mp hxe₁ with rfl | hxS
            · exact False.elim (hnot hx)
            · exact hxS
          exact hTS (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hT_card]))
        let C := T.erase z₁
        have hC_card : C.card = r - 2 := by rw [Finset.card_erase_of_mem hz₁_in_T, hT_card]; omega
        have hC_sub_S : C ⊆ S := by
          intro x hx
          have hxT := Finset.mem_of_mem_erase hx
          have hxz₁ := (Finset.mem_erase.mp hx).1
          have hxe₁ : x ∈ e₁ := hT_sub hxT
          rw [he₁_eq] at hxe₁
          rcases Finset.mem_insert.mp hxe₁ with rfl | hxS
          · exact False.elim (hxz₁ rfl)
          · exact hxS
        have hdiff_card : (S \ C).card = 1 := by
          rw [Finset.card_sdiff_of_subset hC_sub_S, hS_card, hC_card]; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hw_mem : w ∈ S \ C := hw_eq ▸ Finset.mem_singleton_self w
        have hwS : w ∈ S := (Finset.mem_sdiff.mp hw_mem).1
        have hw_not_C : w ∉ C := (Finset.mem_sdiff.mp hw_mem).2
        have hS_eq : S = insert w C := by
          ext x; simp only [Finset.mem_insert]
          constructor
          · intro hxS
            by_cases hxC : x ∈ C
            · exact Or.inr hxC
            · have : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
              rw [hw_eq, Finset.mem_singleton] at this; exact Or.inl this
          · rintro (rfl | hxC); exact hwS; exact hC_sub_S hxC
        have hT_eq : T = insert z₁ C := (Finset.insert_erase hz₁_in_T).symm
        -- Path order: v₀ = z₀, v₁ = w, v₂ = z₁, v₃ = z₂!
        refine ⟨C, z₀, w, z₁, z₂, hC_card,
          fun h => hz₀_not_S (hC_sub_S h), hw_not_C, fun h => hz₁_not_S (hC_sub_S h), fun h => hz₂_not_S (hC_sub_S h),
          fun h => hz₀_not_S (h ▸ hwS), hz₀z₁, hz₀z₂, fun h => hz₁_not_S (h ▸ hwS),
          fun h => hz₂_not_S (h ▸ hwS), hz₁z₂, ?_⟩
        rw [htree_eq, he₀_eq, he₁_eq, he₂_eq, hS_eq, hT_eq]
        ext e
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h1 : insert z₁ (insert w C) = insert w (insert z₁ C) := Finset.insert_comm _ _ _
        have h2 : insert z₂ (insert z₁ C) = insert z₁ (insert z₂ C) := Finset.insert_comm _ _ _
        rw [h1, h2]
    obtain ⟨C, v₀, v₁, v₂, v₃, hC_card, hv₀C, hv₁C, hv₂C, hv₃C,
      hv₀₁, hv₀₂, hv₀₃, hv₁₂, hv₁₃, hv₂₃, htree_path⟩ := hex_path
    have huniv_path : (Finset.univ : Finset (Fin (3 + r - 1))) =
        insert v₃ (insert v₂ (insert v₁ (insert v₀ C))) := by
      ext v
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert]
      obtain ⟨e, he, hve⟩ := htree_cov v
      rw [htree_path] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Finset.mem_insert.mp hve with rfl | hve'
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases Finset.mem_insert.mp hve' with rfl | hvC
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hvC)))
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · rcases Finset.mem_insert.mp hve with rfl | hve'
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases Finset.mem_insert.mp hve' with rfl | hvC
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr hvC)))
        · rw [Finset.mem_singleton] at he''; subst he''
          rcases Finset.mem_insert.mp hve with rfl | hve'
          · exact Or.inr (Or.inl rfl)
          · rcases Finset.mem_insert.mp hve' with rfl | hvC
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr hvC)))
    exact path_bound_from_copies hr hrn hd host hhost hcard (labelledCopies tree host)
      (path_copies_ge host tree C v₀ v₁ v₂ v₃ hC_card hv₀C hv₁C hv₂C hv₃C
        hv₀₁ hv₀₂ hv₀₃ hv₁₂ hv₁₃ hv₂₃ huniv_path htree_path)

end OMA.P_arxiv_2609_08012_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_08012_R1_H2_R1.H1 :=
  OMA.P_arxiv_2609_08012_R1_H2_R1_H1.solve
