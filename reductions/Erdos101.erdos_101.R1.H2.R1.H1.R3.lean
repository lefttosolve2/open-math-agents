import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Smooth-locus four-partite rainbow regularization for irreducible curves

Reduction of `Erdos101.erdos_101.R1.H2.R1.H1` (the single-component quadruple-line bound for
irreducible plane curves `F` of degree `4 ≤ deg(F) ≤ d`) into:
1. `H1`: Finite singular-locus bound for irreducible plane curves of degree `4 ≤ deg(F) ≤ d`
   (at most `C(d)` points where `F = ∂F/∂x = ∂F/∂y = 0`).
2. `H2`: Smooth four-partite rainbow regularized quadruple-line bound: for four pairwise disjoint
   smooth subsets `U₀, U₁, U₂, U₃ ⊆ Z_sm(F)` of linear size `≥ η n`, if every point of
   `U₀ ∪ U₁ ∪ U₂ ∪ U₃` lies on at least `η n` rainbow four-point lines of a family `B`, then
   `|B| < η n^2`.

In `main`:
- By `H1` and `delete_points_bound`, removing the at most `C(d)` singular points of `F` in `S`
  destroys at most `(C(d) / 3) * n` four-point lines, leaving `> (ε / 2) * n^2` four-point lines
  on the smooth subset `T = S \ Sing(F)`.
- Averaging over all `4^|T|` colorings `c : T → Fin 4`, each four-point line of `T` is properly
  ordered-colored by `4^(|T| - 4)` colorings, yielding a four-partite partition `V₀, V₁, V₂, V₃`
  of `T` with at least `(1 / 256) * |A|` rainbow four-point lines.
- Four-sided iterative minimum-degree pruning at threshold `(ε / 4096) * n` removes at most
  `(ε / 1024) * n^2` lines, producing smooth linear-size disjoint subsets `U₀, U₁, U₂, U₃` and
  a dense rainbow family `B` with linear minimum degree at every point, contradicting `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Singular-locus bound: an irreducible plane curve of degree `4 ≤ deg(F) ≤ d` has at most
`C(d)` singular points in any finite set `S`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ S : Finset ℝ²,
    ∀ F : MvPolynomial (Fin 2) ℝ,
      Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (S.filter (fun p => eval (fun i => p i) F = 0 ∧
        eval (fun i => p i) (pderiv 0 F) = 0 ∧
        eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ C

/-- Smooth four-partite rainbow regularized quadruple-line bound on an irreducible curve `F`
of degree `4 ≤ deg(F) ≤ d`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F : MvPolynomial (Fin 2) ℝ,
      Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      ∀ U₀ U₁ U₂ U₃ : Finset ℝ²,
        U₀.card ≤ n → U₁.card ≤ n → U₂.card ≤ n → U₃.card ≤ n →
        Disjoint U₀ U₁ → Disjoint U₀ U₂ → Disjoint U₀ U₃ →
        Disjoint U₁ U₂ → Disjoint U₁ U₃ → Disjoint U₂ U₃ →
        NonCollinearFor 5 ((U₀ ∪ U₁ ∪ U₂ ∪ U₃ : Finset ℝ²) : Set ℝ²) →
        η * (n : ℝ) ≤ (U₀.card : ℝ) → η * (n : ℝ) ≤ (U₁.card : ℝ) →
        η * (n : ℝ) ≤ (U₂.card : ℝ) → η * (n : ℝ) ≤ (U₃.card : ℝ) →
        (∀ p ∈ U₀ ∪ U₁ ∪ U₂ ∪ U₃, eval (fun i => p i) F = 0 ∧
          (eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0)) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 ((U₀ ∪ U₁ ∪ U₂ ∪ U₃ : Finset ℝ²) : Set ℝ²) ∧
            (U₀.filter (fun p => p ∈ L)).card = 1 ∧ (U₁.filter (fun p => p ∈ L)).card = 1 ∧
            (U₂.filter (fun p => p ∈ L)).card = 1 ∧ (U₃.filter (fun p => p ∈ L)).card = 1) →
          (∀ p ∈ U₀ ∪ U₁ ∪ U₂ ∪ U₃, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

lemma card_filter_ne_add_eq (s : Finset (AffineSubspace ℝ ℝ²))
    (f : AffineSubspace ℝ ℝ² → ℝ²) (a : ℝ²) :
    s.card = (s.filter (fun x => f x ≠ a)).card + (s.filter (fun x => f x = a)).card := by
  have hdisj : Disjoint (s.filter (fun x => f x ≠ a)) (s.filter (fun x => f x = a)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : s.filter (fun x => f x ≠ a) ∪ s.filter (fun x => f x = a) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  conv_lhs => rw [← hunion]
  exact Finset.card_union_of_disjoint hdisj

/-- Any four-element finset can be listed as four pairwise distinct elements. -/
lemma exists_four_eq {U : Finset ℝ²} (hcard : U.card = 4) :
    ∃ p₀ p₁ p₂ p₃ : ℝ²,
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      U = {p₀, p₁, p₂, p₃} := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let U₁ := U.erase p₀
  have h1 : U₁.card = 3 := by rw [Finset.card_erase_of_mem hp₀, hcard]
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
  let U₂ := U₁.erase p₁
  have h2 : U₂.card = 2 := by rw [Finset.card_erase_of_mem hp₁, h1]
  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < U₂.card)
  let U₃ := U₂.erase p₂
  have h3 : U₃.card = 1 := by rw [Finset.card_erase_of_mem hp₂, h2]
  obtain ⟨p₃, hp₃eq⟩ := Finset.card_eq_one.mp h3
  have hp₃ : p₃ ∈ U₃ := hp₃eq ▸ Finset.mem_singleton_self p₃
  have h01 : p₀ ≠ p₁ := (Finset.mem_erase.mp hp₁).1.symm
  have h02 : p₀ ≠ p₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂).2).1.symm
  have h12 : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂).1.symm
  have hp₃' := Finset.mem_erase.mp hp₃
  have h23 : p₂ ≠ p₃ := hp₃'.1.symm
  have hp₃'' := Finset.mem_erase.mp hp₃'.2
  have h13 : p₁ ≠ p₃ := hp₃''.1.symm
  have h03 : p₀ ≠ p₃ := (Finset.mem_erase.mp hp₃''.2).1.symm
  refine ⟨p₀, p₁, p₂, p₃, h01, h02, h03, h12, h13, h23, ?_⟩
  calc
    U = insert p₀ U₁ := (Finset.insert_erase hp₀).symm
    _ = insert p₀ (insert p₁ U₂) := congrArg (insert p₀) (Finset.insert_erase hp₁).symm
    _ = insert p₀ (insert p₁ (insert p₂ U₃)) :=
      congrArg (fun s => insert p₀ (insert p₁ s)) (Finset.insert_erase hp₂).symm
    _ = {p₀, p₁, p₂, p₃} := by rw [hp₃eq]

/-- Fixing the colors of four distinct elements of `T` leaves `4^(|T| - 4)` colorings `T → Fin 4`,
so `256` times that count equals `Fintype.card (T → Fin 4)`. -/
lemma card_colorings_fixing_four (T : Finset ℝ²) {x₀ x₁ x₂ x₃ : T}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    256 * (Finset.univ.filter (fun c : T → Fin 4 =>
      c x₀ = 0 ∧ c x₁ = 1 ∧ c x₂ = 2 ∧ c x₃ = 3)).card =
    Fintype.card (T → Fin 4) := by
  let rest := {x : T // x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ x₃}
  let good := {c : T → Fin 4 // c x₀ = 0 ∧ c x₁ = 1 ∧ c x₂ = 2 ∧ c x₃ = 3}
  let toGood : (rest → Fin 4) → good := fun g =>
    ⟨fun x =>
      if h0 : x = x₀ then 0
      else if h1 : x = x₁ then 1
      else if h2 : x = x₂ then 2
      else if h3 : x = x₃ then 3
      else g ⟨x, h0, h1, h2, h3⟩,
      by simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]⟩
  let fromGood : good → (rest → Fin 4) := fun c x => c.1 x.1
  have e : (rest → Fin 4) ≃ good :=
    { toFun := toGood
      invFun := fromGood
      left_inv := fun g => by
        funext ⟨x, hx0, hx1, hx2, hx3⟩
        simp [toGood, fromGood, hx0, hx1, hx2, hx3]
      right_inv := fun ⟨c, hc0, hc1, hc2, hc3⟩ => by
        apply Subtype.ext
        funext x
        dsimp [toGood, fromGood]
        split_ifs with h0 h1 h2 h3
        · exact h0 ▸ hc0.symm
        · exact h1 ▸ hc1.symm
        · exact h2 ▸ hc2.symm
        · exact h3 ▸ hc3.symm
        · rfl }
  have hfilt : (Finset.univ.filter (fun c : T → Fin 4 =>
      c x₀ = 0 ∧ c x₁ = 1 ∧ c x₂ = 2 ∧ c x₃ = 3)).card = Fintype.card good := by
    rw [Fintype.card_subtype]
  have hrest_set : (Finset.univ.filter (fun x : T => x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ x₃)).card + 4 =
      Fintype.card T := by
    have hcomp : Finset.univ.filter (fun x : T => ¬ (x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ x₃)) =
        ({x₀, x₁, x₂, x₃} : Finset T) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hfour : ({x₀, x₁, x₂, x₃} : Finset T).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [h01, h02, h03]
    have hdisj4 : Disjoint (Finset.univ.filter (fun x : T => x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ x₃))
        ({x₀, x₁, x₂, x₃} : Finset T) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have h1 := (Finset.mem_filter.mp hx1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      tauto
    have hunion4 : Finset.univ.filter (fun x : T => x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ x₃) ∪
        ({x₀, x₁, x₂, x₃} : Finset T) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      tauto
    have hsum := congrArg Finset.card hunion4
    rw [Finset.card_union_of_disjoint hdisj4, hfour, Finset.card_univ] at hsum
    exact hsum
  have hrest_card : Fintype.card rest + 4 = Fintype.card T := by
    rw [Fintype.card_subtype]
    exact hrest_set
  rw [hfilt, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have hpow : 256 * 4 ^ Fintype.card rest = 4 ^ (Fintype.card rest + 4) := by
    rw [pow_add]
    ring
  rw [hpow, hrest_card]

/-- Four-partite rainbow extraction by averaging over all `Fin 4` colorings of `T`. -/
lemma extract_rainbow_four (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ V₀ V₁ V₂ V₃ : Finset ℝ²,
      V₀ ⊆ T ∧ V₁ ⊆ T ∧ V₂ ⊆ T ∧ V₃ ⊆ T ∧
      Disjoint V₀ V₁ ∧ Disjoint V₀ V₂ ∧ Disjoint V₀ V₃ ∧
      Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
      ∃ Arain ⊆ A, A.card ≤ 256 * Arain.card ∧
        ∀ L ∈ Arain,
          (V₀.filter (fun p => p ∈ L)).card = 1 ∧ (V₁.filter (fun p => p ∈ L)).card = 1 ∧
          (V₂.filter (fun p => p ∈ L)).card = 1 ∧ (V₃.filter (fun p => p ∈ L)).card = 1 := by
  let isRain (c : T → Fin 4) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∀ j : Fin 4, (T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = j)).card = 1
  have hline : ∀ L ∈ A,
      Fintype.card (T → Fin 4) ≤ 256 * (Finset.univ.filter (fun c : T → Fin 4 => isRain c L)).card := by
    intro L hL
    have h4 : (T.filter (fun p => p ∈ L)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL)
    obtain ⟨p₀, p₁, p₂, p₃, h01, h02, h03, h12, h13, h23, heq⟩ := exists_four_eq h4
    have hmem : ∀ p, p ∈ T ∧ p ∈ L ↔ p = p₀ ∨ p = p₁ ∨ p = p₂ ∨ p = p₃ := by
      intro p
      have := Finset.ext_iff.mp heq p
      simpa only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using this
    let x₀ : T := ⟨p₀, ((hmem p₀).mpr (Or.inl rfl)).1⟩
    let x₁ : T := ⟨p₁, ((hmem p₁).mpr (Or.inr (Or.inl rfl))).1⟩
    let x₂ : T := ⟨p₂, ((hmem p₂).mpr (Or.inr (Or.inr (Or.inl rfl)))).1⟩
    let x₃ : T := ⟨p₃, ((hmem p₃).mpr (Or.inr (Or.inr (Or.inr rfl)))).1⟩
    have hx01 : x₀ ≠ x₁ := fun h => h01 (congrArg Subtype.val h)
    have hx02 : x₀ ≠ x₂ := fun h => h02 (congrArg Subtype.val h)
    have hx03 : x₀ ≠ x₃ := fun h => h03 (congrArg Subtype.val h)
    have hx12 : x₁ ≠ x₂ := fun h => h12 (congrArg Subtype.val h)
    have hx13 : x₁ ≠ x₃ := fun h => h13 (congrArg Subtype.val h)
    have hx23 : x₂ ≠ x₃ := fun h => h23 (congrArg Subtype.val h)
    have hsub : Finset.univ.filter (fun c : T → Fin 4 =>
        c x₀ = 0 ∧ c x₁ = 1 ∧ c x₂ = 2 ∧ c x₃ = 3) ⊆
        Finset.univ.filter (fun c : T → Fin 4 => isRain c L) := by
      intro c hc
      obtain ⟨_, hc0, hc1, hc2, hc3⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun j => ?_⟩
      fin_cases j
      · change (T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 0)).card = 1
        have hs : T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 0) = {p₀} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hpT, hpL, _, hcp⟩
            rcases (hmem p).mp ⟨hpT, hpL⟩ with hp | hp | hp | hp
            · exact hp
            · subst hp; exact False.elim (by have : (1 : Fin 4) = 0 := hc1.symm.trans hcp; contradiction)
            · subst hp; exact False.elim (by have : (2 : Fin 4) = 0 := hc2.symm.trans hcp; contradiction)
            · subst hp; exact False.elim (by have : (3 : Fin 4) = 0 := hc3.symm.trans hcp; contradiction)
          · intro hp
            rw [hp]
            exact ⟨x₀.2, ((hmem p₀).mpr (Or.inl rfl)).2, x₀.2, hc0⟩
        rw [hs, Finset.card_singleton]
      · change (T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 1)).card = 1
        have hs : T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 1) = {p₁} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hpT, hpL, _, hcp⟩
            rcases (hmem p).mp ⟨hpT, hpL⟩ with hp | hp | hp | hp
            · subst hp; exact False.elim (by have : (0 : Fin 4) = 1 := hc0.symm.trans hcp; contradiction)
            · exact hp
            · subst hp; exact False.elim (by have : (2 : Fin 4) = 1 := hc2.symm.trans hcp; contradiction)
            · subst hp; exact False.elim (by have : (3 : Fin 4) = 1 := hc3.symm.trans hcp; contradiction)
          · intro hp
            rw [hp]
            exact ⟨x₁.2, ((hmem p₁).mpr (Or.inr (Or.inl rfl))).2, x₁.2, hc1⟩
        rw [hs, Finset.card_singleton]
      · change (T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 2)).card = 1
        have hs : T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 2) = {p₂} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hpT, hpL, _, hcp⟩
            rcases (hmem p).mp ⟨hpT, hpL⟩ with hp | hp | hp | hp
            · subst hp; exact False.elim (by have : (0 : Fin 4) = 2 := hc0.symm.trans hcp; contradiction)
            · subst hp; exact False.elim (by have : (1 : Fin 4) = 2 := hc1.symm.trans hcp; contradiction)
            · exact hp
            · subst hp; exact False.elim (by have : (3 : Fin 4) = 2 := hc3.symm.trans hcp; contradiction)
          · intro hp
            rw [hp]
            exact ⟨x₂.2, ((hmem p₂).mpr (Or.inr (Or.inr (Or.inl rfl)))).2, x₂.2, hc2⟩
        rw [hs, Finset.card_singleton]
      · change (T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 3)).card = 1
        have hs : T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = 3) = {p₃} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hpT, hpL, _, hcp⟩
            rcases (hmem p).mp ⟨hpT, hpL⟩ with hp | hp | hp | hp
            · subst hp; exact False.elim (by have : (0 : Fin 4) = 3 := hc0.symm.trans hcp; contradiction)
            · subst hp; exact False.elim (by have : (1 : Fin 4) = 3 := hc1.symm.trans hcp; contradiction)
            · subst hp; exact False.elim (by have : (2 : Fin 4) = 3 := hc2.symm.trans hcp; contradiction)
            · exact hp
          · intro hp
            rw [hp]
            exact ⟨x₃.2, ((hmem p₃).mpr (Or.inr (Or.inr (Or.inr rfl)))).2, x₃.2, hc3⟩
        rw [hs, Finset.card_singleton]
    rw [← card_colorings_fixing_four T hx01 hx02 hx03 hx12 hx13 hx23]
    exact Nat.mul_le_mul_left 256 (Finset.card_le_card hsub)
  have hswap : (∑ c : T → Fin 4, (A.filter (fun L => isRain c L)).card) =
      ∑ L ∈ A, (Finset.univ.filter (fun c : T → Fin 4 => isRain c L)).card := by
    exact (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (T → Fin 4))) (t := A) (r := fun c L => isRain c L))
  have htotal : A.card * Fintype.card (T → Fin 4) ≤
      ∑ c : T → Fin 4, 256 * (A.filter (fun L => isRain c L)).card := by
    rw [← Finset.mul_sum, hswap, Finset.mul_sum]
    calc
      A.card * Fintype.card (T → Fin 4) = ∑ _L ∈ A, Fintype.card (T → Fin 4) := by simp
      _ ≤ ∑ L ∈ A, 256 * (Finset.univ.filter (fun c : T → Fin 4 => isRain c L)).card :=
        Finset.sum_le_sum hline
  have hne : (Finset.univ : Finset (T → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hex : ∃ c ∈ (Finset.univ : Finset (T → Fin 4)),
      A.card ≤ 256 * (A.filter (fun L => isRain c L)).card := by
    by_contra! hlt
    have hsum_lt : (∑ c ∈ (Finset.univ : Finset (T → Fin 4)),
        256 * (A.filter (fun L => isRain c L)).card) <
        ∑ _c ∈ (Finset.univ : Finset (T → Fin 4)), A.card :=
      Finset.sum_lt_sum_of_nonempty hne (fun c hc => hlt c hc)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum_lt
    omega
  obtain ⟨c, _, hc_card⟩ := hex
  let part (j : Fin 4) := T.filter (fun p => ∃ hp : p ∈ T, c ⟨p, hp⟩ = j)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    obtain ⟨_, hp1, h1⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hpj
    exact hij (h1.symm.trans h2)
  refine ⟨part 0, part 1, part 2, part 3,
    Finset.filter_subset .., Finset.filter_subset .., Finset.filter_subset .., Finset.filter_subset ..,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    A.filter (fun L => isRain c L), Finset.filter_subset .., hc_card, ?_⟩
  intro L hL
  have hr := (Finset.mem_filter.mp hL).2
  have hfilt_eq : ∀ j : Fin 4, (part j).filter (fun p => p ∈ L) =
      T.filter (fun p => p ∈ L ∧ ∃ hp : p ∈ T, c ⟨p, hp⟩ = j) := by
    intro j
    ext p
    simp only [part, Finset.mem_filter]
    tauto
  exact ⟨by rw [hfilt_eq 0]; exact hr 0, by rw [hfilt_eq 1]; exact hr 1,
    by rw [hfilt_eq 2]; exact hr 2, by rw [hfilt_eq 3]; exact hr 3⟩

/-- Four-sided iterative minimum-degree pruning on a four-partite rainbow family. -/
lemma prune_four (p0 p1 p2 p3 : AffineSubspace ℝ ℝ² → ℝ²) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ k : ℕ, ∀ V₀ V₁ V₂ V₃ : Finset ℝ², ∀ B : Finset (AffineSubspace ℝ ℝ²),
      V₀.card + V₁.card + V₂.card + V₃.card ≤ k →
      (∀ L ∈ B, p0 L ∈ V₀ ∧ p1 L ∈ V₁ ∧ p2 L ∈ V₂ ∧ p3 L ∈ V₃) →
      ∃ U₀ U₁ U₂ U₃ : Finset ℝ², ∃ B' : Finset (AffineSubspace ℝ ℝ²),
        U₀ ⊆ V₀ ∧ U₁ ⊆ V₁ ∧ U₂ ⊆ V₂ ∧ U₃ ⊆ V₃ ∧ B' ⊆ B ∧
        (∀ L ∈ B', p0 L ∈ U₀ ∧ p1 L ∈ U₁ ∧ p2 L ∈ U₂ ∧ p3 L ∈ U₃) ∧
        (B.card : ℝ) + ((U₀.card + U₁.card + U₂.card + U₃.card : ℕ) : ℝ) * τ ≤
          (B'.card : ℝ) + ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) * τ ∧
        (∀ x ∈ U₀, τ ≤ ((B'.filter (fun L => p0 L = x)).card : ℝ)) ∧
        (∀ x ∈ U₁, τ ≤ ((B'.filter (fun L => p1 L = x)).card : ℝ)) ∧
        (∀ x ∈ U₂, τ ≤ ((B'.filter (fun L => p2 L = x)).card : ℝ)) ∧
        (∀ x ∈ U₃, τ ≤ ((B'.filter (fun L => p3 L = x)).card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro V₀ V₁ V₂ V₃ B hk hB
    have h0 : V₀.card = 0 := by omega
    have h1 : V₁.card = 0 := by omega
    have h2 : V₂.card = 0 := by omega
    have h3 : V₃.card = 0 := by omega
    refine ⟨V₀, V₁, V₂, V₃, B, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
      Finset.Subset.rfl, Finset.Subset.rfl, hB, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact False.elim (by have := Finset.card_eq_zero.mp h0; subst this; simp at hx)
    · intro x hx; exact False.elim (by have := Finset.card_eq_zero.mp h1; subst this; simp at hx)
    · intro x hx; exact False.elim (by have := Finset.card_eq_zero.mp h2; subst this; simp at hx)
    · intro x hx; exact False.elim (by have := Finset.card_eq_zero.mp h3; subst this; simp at hx)
  | succ k ih =>
    intro V₀ V₁ V₂ V₃ B hk hB
    by_cases h0 : ∀ x ∈ V₀, τ ≤ ((B.filter (fun L => p0 L = x)).card : ℝ)
    · by_cases h1 : ∀ x ∈ V₁, τ ≤ ((B.filter (fun L => p1 L = x)).card : ℝ)
      · by_cases h2 : ∀ x ∈ V₂, τ ≤ ((B.filter (fun L => p2 L = x)).card : ℝ)
        · by_cases h3 : ∀ x ∈ V₃, τ ≤ ((B.filter (fun L => p3 L = x)).card : ℝ)
          · exact ⟨V₀, V₁, V₂, V₃, B, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
              Finset.Subset.rfl, Finset.Subset.rfl, hB, le_rfl, h0, h1, h2, h3⟩
          · push Not at h3
            obtain ⟨x, hx, hdeg⟩ := h3
            let V₃' := V₃.erase x
            let B₁ := B.filter (fun L => p3 L ≠ x)
            have hc : V₃'.card + 1 = V₃.card := Finset.card_erase_add_one hx
            have hsp : B.card = B₁.card + (B.filter (fun L => p3 L = x)).card :=
              card_filter_ne_add_eq B p3 x
            obtain ⟨U₀, U₁, U₂, U₃, B', s0, s1, s2, s3, sB, hm, hloss, d0, d1, d2, d3⟩ :=
              ih V₀ V₁ V₂ V₃' B₁ (by omega) fun L hL => by
                obtain ⟨hLB, hne⟩ := Finset.mem_filter.mp hL
                exact ⟨(hB L hLB).1, (hB L hLB).2.1, (hB L hLB).2.2.1,
                  Finset.mem_erase.mpr ⟨hne, (hB L hLB).2.2.2⟩⟩
            refine ⟨U₀, U₁, U₂, U₃, B', s0, s1, s2, s3.trans (Finset.erase_subset ..),
              sB.trans (Finset.filter_subset ..), hm, ?_, d0, d1, d2, d3⟩
            have hspR : (B.card : ℝ) = (B₁.card : ℝ) + ((B.filter (fun L => p3 L = x)).card : ℝ) := by
              exact_mod_cast hsp
            have hcardR : ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) =
                ((V₀.card + V₁.card + V₂.card + V₃'.card : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show V₀.card + V₁.card + V₂.card + V₃.card =
                (V₀.card + V₁.card + V₂.card + V₃'.card) + 1 by omega)
            rw [hcardR]; nlinarith only [hloss, hspR, hdeg, hτ]
        · push Not at h2
          obtain ⟨x, hx, hdeg⟩ := h2
          let V₂' := V₂.erase x
          let B₁ := B.filter (fun L => p2 L ≠ x)
          have hc : V₂'.card + 1 = V₂.card := Finset.card_erase_add_one hx
          have hsp : B.card = B₁.card + (B.filter (fun L => p2 L = x)).card :=
            card_filter_ne_add_eq B p2 x
          obtain ⟨U₀, U₁, U₂, U₃, B', s0, s1, s2, s3, sB, hm, hloss, d0, d1, d2, d3⟩ :=
            ih V₀ V₁ V₂' V₃ B₁ (by omega) fun L hL => by
              obtain ⟨hLB, hne⟩ := Finset.mem_filter.mp hL
              exact ⟨(hB L hLB).1, (hB L hLB).2.1,
                Finset.mem_erase.mpr ⟨hne, (hB L hLB).2.2.1⟩, (hB L hLB).2.2.2⟩
          refine ⟨U₀, U₁, U₂, U₃, B', s0, s1, s2.trans (Finset.erase_subset ..), s3,
            sB.trans (Finset.filter_subset ..), hm, ?_, d0, d1, d2, d3⟩
          have hspR : (B.card : ℝ) = (B₁.card : ℝ) + ((B.filter (fun L => p2 L = x)).card : ℝ) := by
            exact_mod_cast hsp
          have hcardR : ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) =
              ((V₀.card + V₁.card + V₂'.card + V₃.card : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show V₀.card + V₁.card + V₂.card + V₃.card =
              (V₀.card + V₁.card + V₂'.card + V₃.card) + 1 by omega)
          rw [hcardR]; nlinarith only [hloss, hspR, hdeg, hτ]
      · push Not at h1
        obtain ⟨x, hx, hdeg⟩ := h1
        let V₁' := V₁.erase x
        let B₁ := B.filter (fun L => p1 L ≠ x)
        have hc : V₁'.card + 1 = V₁.card := Finset.card_erase_add_one hx
        have hsp : B.card = B₁.card + (B.filter (fun L => p1 L = x)).card :=
          card_filter_ne_add_eq B p1 x
        obtain ⟨U₀, U₁, U₂, U₃, B', s0, s1, s2, s3, sB, hm, hloss, d0, d1, d2, d3⟩ :=
          ih V₀ V₁' V₂ V₃ B₁ (by omega) fun L hL => by
            obtain ⟨hLB, hne⟩ := Finset.mem_filter.mp hL
            exact ⟨(hB L hLB).1, Finset.mem_erase.mpr ⟨hne, (hB L hLB).2.1⟩,
              (hB L hLB).2.2.1, (hB L hLB).2.2.2⟩
        refine ⟨U₀, U₁, U₂, U₃, B', s0, s1.trans (Finset.erase_subset ..), s2, s3,
          sB.trans (Finset.filter_subset ..), hm, ?_, d0, d1, d2, d3⟩
        have hspR : (B.card : ℝ) = (B₁.card : ℝ) + ((B.filter (fun L => p1 L = x)).card : ℝ) := by
          exact_mod_cast hsp
        have hcardR : ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) =
            ((V₀.card + V₁'.card + V₂.card + V₃.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show V₀.card + V₁.card + V₂.card + V₃.card =
            (V₀.card + V₁'.card + V₂.card + V₃.card) + 1 by omega)
        rw [hcardR]; nlinarith only [hloss, hspR, hdeg, hτ]
    · push Not at h0
      obtain ⟨x, hx, hdeg⟩ := h0
      let V₀' := V₀.erase x
      let B₁ := B.filter (fun L => p0 L ≠ x)
      have hc : V₀'.card + 1 = V₀.card := Finset.card_erase_add_one hx
      have hsp : B.card = B₁.card + (B.filter (fun L => p0 L = x)).card :=
        card_filter_ne_add_eq B p0 x
      obtain ⟨U₀, U₁, U₂, U₃, B', s0, s1, s2, s3, sB, hm, hloss, d0, d1, d2, d3⟩ :=
        ih V₀' V₁ V₂ V₃ B₁ (by omega) fun L hL => by
          obtain ⟨hLB, hne⟩ := Finset.mem_filter.mp hL
          exact ⟨Finset.mem_erase.mpr ⟨hne, (hB L hLB).1⟩, (hB L hLB).2.1,
            (hB L hLB).2.2.1, (hB L hLB).2.2.2⟩
      refine ⟨U₀, U₁, U₂, U₃, B', s0.trans (Finset.erase_subset ..), s1, s2, s3,
        sB.trans (Finset.filter_subset ..), hm, ?_, d0, d1, d2, d3⟩
      have hspR : (B.card : ℝ) = (B₁.card : ℝ) + ((B.filter (fun L => p0 L = x)).card : ℝ) := by
        exact_mod_cast hsp
      have hcardR : ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) =
          ((V₀'.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show V₀.card + V₁.card + V₂.card + V₃.card =
          (V₀'.card + V₁.card + V₂.card + V₃.card) + 1 by omega)
      rw [hcardR]; nlinarith only [hloss, hspR, hdeg, hτ]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1.H1 := by
  intro h1 h2 d ε hε
  obtain ⟨C, hC⟩ := h1 d
  let η : ℝ := ε / 4096
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₂, hN₂⟩ := h2 d η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * (C : ℝ) + 1) / ε)
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro n hn S hSn hcap F hF h4F hdF hzero
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hnN1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hnN2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_contra! hgt
  let Sing := S.filter (fun p => eval (fun i => p i) F = 0 ∧
    eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0)
  have hSingC : Sing.card ≤ C := hC S F hF h4F hdF
  let T := S \ Sing
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hST_eq : S \ T = Sing := by
    ext p
    simp only [T, Finset.mem_sdiff]
    constructor
    · rintro ⟨hpS, hnot⟩
      by_contra hns
      exact hnot ⟨hpS, hns⟩
    · intro hp
      exact ⟨(Finset.mem_filter.mp hp).1, fun h => h.2 hp⟩
  have hdel := OMA.R_Erdos101_erdos_101_R1.delete_points_bound hTS
  rw [hST_eq] at hdel
  have hdel_le : 3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard + C * n :=
    hdel.trans (Nat.add_le_add_left (Nat.mul_le_mul hSingC ((Nat.sub_le ..).trans hSn)) _)
  have hdelR : 3 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
      3 * ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) + (C : ℝ) * (n : ℝ) := by
    exact_mod_cast hdel_le
  have hN1_bound : 2 * (C : ℝ) + 1 < ε * (n : ℝ) := by
    have h1' : 2 * (C : ℝ) + 1 < ε * (N₁ : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN₁
      linarith
    have h2' : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN1
    nlinarith [mul_le_mul_of_nonneg_left h2' hε.le]
  have hCn : (C : ℝ) * (n : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by nlinarith [hN1_bound, hn_pos]
  let A := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite T).toFinset
  have hAcard : A.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R1.four_lines_finite T)).symm
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun _ hL => (OMA.R_Erdos101_erdos_101_R1.four_lines_finite T).mem_toFinset.mp hL
  have hAgt : (ε / 2) * (n : ℝ) ^ 2 < (A.card : ℝ) := by
    rw [hAcard]
    have hnn : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by positivity
    linarith only [hgt, hdelR, hCn, hnn]
  obtain ⟨V₀, V₁, V₂, V₃, hV0T, hV1T, hV2T, hV3T, h01, h02, h03, h12, h13, h23,
    Arain, hArainA, hArain_card, hArain_pts⟩ := extract_rainbow_four T A hA
  have hArain_gt : (ε / 512) * (n : ℝ) ^ 2 < (Arain.card : ℝ) := by
    have hcR : (A.card : ℝ) ≤ 256 * (Arain.card : ℝ) := by exact_mod_cast hArain_card
    linarith only [hAgt, hcR]
  have hex_pt : ∀ (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²),
      (V.filter (fun p => p ∈ L)).card = 1 → ∃ p : ℝ², p ∈ V ∧ p ∈ L := by
    intro V L hc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (V.filter (fun p => p ∈ L)).card)
    exact ⟨p, Finset.mem_filter.mp hp⟩
  let pick (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if h : (V.filter (fun p => p ∈ L)).card = 1 then Classical.choose (hex_pt V L h) else 0
  have hpick (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (h : (V.filter (fun p => p ∈ L)).card = 1) :
      pick V L ∈ V ∧ pick V L ∈ L := by
    simpa only [pick, dif_pos h] using Classical.choose_spec (hex_pt V L h)
  let p0 := pick V₀
  let p1 := pick V₁
  let p2 := pick V₂
  let p3 := pick V₃
  let τ : ℝ := η * (n : ℝ)
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  obtain ⟨U₀, U₁, U₂, U₃, B, hU0, hU1, hU2, hU3, hBA, hBmem, hloss, hd0, hd1, hd2, hd3⟩ :=
    prune_four p0 p1 p2 p3 τ hτ (V₀.card + V₁.card + V₂.card + V₃.card) V₀ V₁ V₂ V₃ Arain le_rfl
      (fun L hL => ⟨(hpick V₀ L (hArain_pts L hL).1).1, (hpick V₁ L (hArain_pts L hL).2.1).1,
        (hpick V₂ L (hArain_pts L hL).2.2.1).1, (hpick V₃ L (hArain_pts L hL).2.2.2).1⟩)
  have hTn : T.card ≤ n := (Finset.card_le_card hTS).trans hSn
  have hVsum_le : V₀.card + V₁.card + V₂.card + V₃.card ≤ 4 * n := by
    have c0 : V₀.card ≤ n := (Finset.card_le_card hV0T).trans hTn
    have c1 : V₁.card ≤ n := (Finset.card_le_card hV1T).trans hTn
    have c2 : V₂.card ≤ n := (Finset.card_le_card hV2T).trans hTn
    have c3 : V₃.card ≤ n := (Finset.card_le_card hV3T).trans hTn
    omega
  have hloss_ub : ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) * τ ≤
      (ε / 1024) * (n : ℝ) ^ 2 := by
    have hVsumR : ((V₀.card + V₁.card + V₂.card + V₃.card : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      exact_mod_cast hVsum_le
    have h1' := mul_le_mul_of_nonneg_right hVsumR hτ
    dsimp [τ, η] at h1' ⊢
    linarith only [h1']
  have hBgt : (ε / 1024) * (n : ℝ) ^ 2 < (B.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((U₀.card + U₁.card + U₂.card + U₃.card : ℕ) : ℝ) * τ :=
      mul_nonneg (Nat.cast_nonneg _) hτ
    linarith only [hArain_gt, hloss, hloss_ub, hnn]
  have hU0T : U₀ ⊆ T := hU0.trans hV0T
  have hU1T : U₁ ⊆ T := hU1.trans hV1T
  have hU2T : U₂ ⊆ T := hU2.trans hV2T
  have hU3T : U₃ ⊆ T := hU3.trans hV3T
  let Uall := U₀ ∪ U₁ ∪ U₂ ∪ U₃
  have hUallT : Uall ⊆ T := by
    intro p hp
    simp only [Uall, Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact hU0T h
    · exact hU1T h
    · exact hU2T h
    · exact hU3T h
  have hUallS : Uall ⊆ S := hUallT.trans hTS
  have hUdisj01 : Disjoint U₀ U₁ := Disjoint.mono hU0 hU1 h01
  have hUdisj02 : Disjoint U₀ U₂ := Disjoint.mono hU0 hU2 h02
  have hUdisj03 : Disjoint U₀ U₃ := Disjoint.mono hU0 hU3 h03
  have hUdisj12 : Disjoint U₁ U₂ := Disjoint.mono hU1 hU2 h12
  have hUdisj13 : Disjoint U₁ U₃ := Disjoint.mono hU1 hU3 h13
  have hUdisj23 : Disjoint U₂ U₃ := Disjoint.mono hU2 hU3 h23
  have hU_smooth : ∀ p ∈ Uall, eval (fun i => p i) F = 0 ∧
      (eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0) := by
    intro p hp
    have hpT := hUallT hp
    obtain ⟨hpS, hpNS⟩ := Finset.mem_sdiff.mp hpT
    refine ⟨hzero p hpS, ?_⟩
    by_contra! hbad
    exact hpNS (Finset.mem_filter.mpr ⟨hpS, hzero p hpS, hbad.1, hbad.2⟩)
  have hB_in_A : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => hA L (hArainA (hBA hL))
  have hB_single : ∀ (V U : Finset ℝ²) (hUV : U ⊆ V) (L : AffineSubspace ℝ ℝ²)
      (hL1 : (V.filter (fun p => p ∈ L)).card = 1) (q : ℝ²),
      q ∈ U → q ∈ L → U.filter (fun p => p ∈ L) = {q} := by
    intro V U hUV L hL1 q hqU hqL
    have hqV : q ∈ V.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hUV hqU, hqL⟩
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hL1
    have hqr : q = r := Finset.mem_singleton.mp (hr ▸ hqV)
    subst hqr
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hpU, hpL⟩
      exact Finset.mem_singleton.mp (hr ▸ Finset.mem_filter.mpr ⟨hUV hpU, hpL⟩)
    · rintro rfl
      exact ⟨hqU, hqL⟩
  have hB_props : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (Uall : Set ℝ²) ∧
      (U₀.filter (fun p => p ∈ L)).card = 1 ∧ (U₁.filter (fun p => p ∈ L)).card = 1 ∧
      (U₂.filter (fun p => p ∈ L)).card = 1 ∧ (U₃.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    have hLr := hArain_pts L (hBA hL)
    have hm := hBmem L hL
    have hp0L := (hpick V₀ L hLr.1).2
    have hp1L := (hpick V₁ L hLr.2.1).2
    have hp2L := (hpick V₂ L hLr.2.2.1).2
    have hp3L := (hpick V₃ L hLr.2.2.2).2
    have e0 := hB_single V₀ U₀ hU0 L hLr.1 (p0 L) hm.1 hp0L
    have e1 := hB_single V₁ U₁ hU1 L hLr.2.1 (p1 L) hm.2.1 hp1L
    have e2 := hB_single V₂ U₂ hU2 L hLr.2.2.1 (p2 L) hm.2.2.1 hp2L
    have e3 := hB_single V₃ U₃ hU3 L hLr.2.2.2 (p3 L) hm.2.2.2 hp3L
    have h4disj : ({p0 L, p1 L, p2 L, p3 L} : Finset ℝ²).card = 4 := by
      have n01 : p0 L ≠ p1 L := fun h => Finset.disjoint_left.mp hUdisj01 hm.1 (h ▸ hm.2.1)
      have n02 : p0 L ≠ p2 L := fun h => Finset.disjoint_left.mp hUdisj02 hm.1 (h ▸ hm.2.2.1)
      have n03 : p0 L ≠ p3 L := fun h => Finset.disjoint_left.mp hUdisj03 hm.1 (h ▸ hm.2.2.2)
      have n12 : p1 L ≠ p2 L := fun h => Finset.disjoint_left.mp hUdisj12 hm.2.1 (h ▸ hm.2.2.1)
      have n13 : p1 L ≠ p3 L := fun h => Finset.disjoint_left.mp hUdisj13 hm.2.1 (h ▸ hm.2.2.2)
      have n23 : p2 L ≠ p3 L := fun h => Finset.disjoint_left.mp hUdisj23 hm.2.2.1 (h ▸ hm.2.2.2)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [n23]
      · simp [n12, n13]
      · simp [n01, n02, n03]
    have hsub4 : ({p0 L, p1 L, p2 L, p3 L} : Finset ℝ²) ⊆ T.filter (fun p => p ∈ L) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hU0T hm.1, hp0L⟩
      · exact Finset.mem_filter.mpr ⟨hU1T hm.2.1, hp1L⟩
      · exact Finset.mem_filter.mpr ⟨hU2T hm.2.2.1, hp2L⟩
      · exact Finset.mem_filter.mpr ⟨hU3T hm.2.2.2, hp3L⟩
    have heq4 : ({p0 L, p1 L, p2 L, p3 L} : Finset ℝ²) = T.filter (fun p => p ∈ L) :=
      Finset.eq_of_subset_of_card_le hsub4
        (by rw [h4disj, OMA.R_Erdos101_erdos_101_R1.four_points (hB_in_A L hL)])
    have hkeep : ∀ p ∈ T, p ∈ L → p ∈ Uall := by
      intro p hpT hpL
      have hp4 : p ∈ ({p0 L, p1 L, p2 L, p3 L} : Finset ℝ²) :=
        heq4 ▸ Finset.mem_filter.mpr ⟨hpT, hpL⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp4
      rcases hp4 with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm.1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm.2.1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm.2.2.1)
      · exact Finset.mem_union_right _ hm.2.2.2
    exact ⟨OMA.R_Erdos101_erdos_101_R1.mem_after_restriction hUallT (hB_in_A L hL) hkeep,
      by rw [e0, Finset.card_singleton], by rw [e1, Finset.card_singleton],
      by rw [e2, Finset.card_singleton], by rw [e3, Finset.card_singleton]⟩
  have hB_deg : ∀ p ∈ Uall, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    simp only [Uall, Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · have hsub : B.filter (fun L => p0 L = p) ⊆ B.filter (fun L => p ∈ L) := by
        intro L hL
        obtain ⟨hLB, heq⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨hLB, heq ▸ (hpick V₀ L (hArain_pts L (hBA hLB)).1).2⟩
      exact (hd0 p h).trans (by exact_mod_cast Finset.card_le_card hsub)
    · have hsub : B.filter (fun L => p1 L = p) ⊆ B.filter (fun L => p ∈ L) := by
        intro L hL
        obtain ⟨hLB, heq⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨hLB, heq ▸ (hpick V₁ L (hArain_pts L (hBA hLB)).2.1).2⟩
      exact (hd1 p h).trans (by exact_mod_cast Finset.card_le_card hsub)
    · have hsub : B.filter (fun L => p2 L = p) ⊆ B.filter (fun L => p ∈ L) := by
        intro L hL
        obtain ⟨hLB, heq⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨hLB, heq ▸ (hpick V₂ L (hArain_pts L (hBA hLB)).2.2.1).2⟩
      exact (hd2 p h).trans (by exact_mod_cast Finset.card_le_card hsub)
    · have hsub : B.filter (fun L => p3 L = p) ⊆ B.filter (fun L => p ∈ L) := by
        intro L hL
        obtain ⟨hLB, heq⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨hLB, heq ▸ (hpick V₃ L (hArain_pts L (hBA hLB)).2.2.2).2⟩
      exact (hd3 p h).trans (by exact_mod_cast Finset.card_le_card hsub)
  have hB_le_mul : ∀ (U : Finset ℝ²) (f : AffineSubspace ℝ ℝ² → ℝ²),
      U ⊆ T → (∀ L ∈ B, f L ∈ U ∧ f L ∈ L) → B.card ≤ U.card * n := by
    intro U f hUT hf
    have hmaps : Set.MapsTo f (B : Set (AffineSubspace ℝ ℝ²)) (U : Set ℝ²) :=
      fun L hL => (hf L hL).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      ∑ p ∈ U, (B.filter (fun L => f L = p)).card
          ≤ ∑ _p ∈ U, n := Finset.sum_le_sum fun p hp => by
            have hsub : B.filter (fun L => f L = p) ⊆ B.filter (fun L => p ∈ L) := by
              intro L hL
              obtain ⟨hLB, hfp⟩ := Finset.mem_filter.mp hL
              exact Finset.mem_filter.mpr ⟨hLB, hfp ▸ (hf L hLB).2⟩
            have hpencil := OMA.R_Erdos101_erdos_101_R1.pencil_bound hB_in_A (hUT hp)
            have hle := Finset.card_le_card hsub
            omega
      _ = U.card * n := by simp
  have hpart_lb : ∀ (U : Finset ℝ²) (f : AffineSubspace ℝ ℝ² → ℝ²),
      U ⊆ T → (∀ L ∈ B, f L ∈ U ∧ f L ∈ L) → η * (n : ℝ) ≤ (U.card : ℝ) := by
    intro U f hUT hf
    have hb : (B.card : ℝ) ≤ (U.card : ℝ) * (n : ℝ) := by exact_mod_cast hB_le_mul U f hUT hf
    have hmul : η * (n : ℝ) * (n : ℝ) ≤ (U.card : ℝ) * (n : ℝ) := by
      dsimp [η] at hBgt ⊢
      have hnn : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
      nlinarith only [hBgt, hb, hnn]
    exact le_of_mul_le_mul_right hmul hn_pos
  have hU0_lb := hpart_lb U₀ p0 hU0T fun L hL =>
    ⟨(hBmem L hL).1, (hpick V₀ L (hArain_pts L (hBA hL)).1).2⟩
  have hU1_lb := hpart_lb U₁ p1 hU1T fun L hL =>
    ⟨(hBmem L hL).2.1, (hpick V₁ L (hArain_pts L (hBA hL)).2.1).2⟩
  have hU2_lb := hpart_lb U₂ p2 hU2T fun L hL =>
    ⟨(hBmem L hL).2.2.1, (hpick V₂ L (hArain_pts L (hBA hL)).2.2.1).2⟩
  have hU3_lb := hpart_lb U₃ p3 hU3T fun L hL =>
    ⟨(hBmem L hL).2.2.2, (hpick V₃ L (hArain_pts L (hBA hL)).2.2.2).2⟩
  have hBub := hN₂ n hnN2 F hF h4F hdF U₀ U₁ U₂ U₃
    ((Finset.card_le_card hU0T).trans hTn)
    ((Finset.card_le_card hU1T).trans hTn)
    ((Finset.card_le_card hU2T).trans hTn)
    ((Finset.card_le_card hU3T).trans hTn)
    hUdisj01 hUdisj02 hUdisj03 hUdisj12 hUdisj13 hUdisj23
    (NonCollinearFor.subset (Finset.coe_subset.mpr hUallS) hcap)
    hU0_lb hU1_lb hU2_lb hU3_lb hU_smooth B hB_props hB_deg
  have hnn : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  dsimp [η] at hBub
  linarith only [hBgt, hBub, hnn]

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
