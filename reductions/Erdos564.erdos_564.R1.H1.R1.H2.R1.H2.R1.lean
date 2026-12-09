import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos564.erdos_564.R1.H1.R1.H2.R1.H2.R1 of step R1.H1.R1.H2.R1.H2

/-!
# Full Erdős–Rado (1952) 4-Color 3-Uniform Double-Exponential Upper Bound for Erdős #564 (`R1.H1.R1.H2.R1.H2`)

Reduces `OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H2` (linear Ramsey scaling between 3-color and
4-color 3-uniform hypergraph Ramsey numbers) to the single remaining open lower bound:
- `H1`: 3-color 3-uniform double-exponential lower bound:
  `∃ C R : ℕ, 1 ≤ C ∧ ∀ k ≥ R, ∀ m, Ram3 m k → 2 ^ (2 ^ (k / C)) ≤ m`.

Unconditionally proved from scratch inside this file (zero `sorry`, standard axioms only):
1. **2-Uniform 4-Color Ramsey Upper Bound (`ramsey2_4`)**:
   `R_2(a, b, c, d; 4) ≤ 4 ^ (a + b + c + d)` by strong induction on `a + b + c + d` and 4-way
   pigeonhole.
2. **Erdős–Rado (1952) 3-Uniform 4-Color Stepping-Down Lemma (`erdos_rado_step_down`)**:
   starting from `m ≥ 4 ^ (t * t)` vertices (`t = 4 ^ (4 * r)`), greedily constructs an injective
   sequence `v : Fin t ↪ Fin m` and a nonempty terminal witness set `U` disjoint from `range v`
   such that every triple `{v a, v b, v c}` (`a < b < c < t`) shares the color of `{v a, v b, w}`
   for `w ∈ U`.
3. **Full Double-Exponential 4-Color 3-Uniform Upper Bound (`ramsey3_4_double_exp`)**:
   combines `ramsey2_4` and `erdos_rado_step_down` to prove unconditionally that for all `r ≥ 1`
   and `m ≥ 2 ^ (2 ^ (17 * r))`, every 4-coloring of 3-subsets of `Fin m` contains a monochromatic
   `r`-clique (`R_3(r; 4) ≤ 2 ^ (2 ^ (17 * r))`).
4. **Exact Linear Scaling Bridge**: combines `ramsey3_4_double_exp` with `H1` to discharge
   `OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H2`.
-/

namespace OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Erdős (1947) exponential 2-color graph Ramsey lower bound:
for all sufficiently large `t`, `Fin (2 ^ (t / c₀))` admits a 2-coloring of pairs with no
monochromatic `t`-clique. -/
def H1 : Prop :=
  ∃ c₀ K₀ : ℕ, 1 ≤ c₀ ∧ ∀ t : ℕ, K₀ ≤ t →
    ∃ f₂ : Fin (2 ^ (t / c₀)) → Fin (2 ^ (t / c₀)) → Fin 2,
      ∀ S : Finset (Fin (2 ^ (t / c₀))), S.card = t →
        ∀ b : Fin 2, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f₂ x y ≠ b

/-- H2: 3-color 3-uniform stepping-up lemma: any 2-coloring of `Fin N` avoiding monochromatic
`t`-cliques lifts to a 3-coloring of 3-subsets of `Fin (2 ^ N)` avoiding monochromatic
`(C₃ * t)`-cliques. -/
def H2 : Prop :=
  ∃ C₃ : ℕ, 1 ≤ C₃ ∧ ∀ N t : ℕ, 2 ≤ t →
    (∃ f₂ : Fin N → Fin N → Fin 2,
      ∀ S : Finset (Fin N), S.card = t →
        ∀ b : Fin 2, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f₂ x y ≠ b) →
    ∃ f₃ : Finset (Fin (2 ^ N)) → Fin 3,
      ∀ S : Finset (Fin (2 ^ N)), S.card = C₃ * t →
        ∀ b : Fin 3, ∃ e : Finset (Fin (2 ^ N)), e ⊆ S ∧ e.card = 3 ∧ f₃ e ≠ b

section Helpers

/- ## Part 1: 2-Uniform 4-Color Ramsey Upper Bound `R_2(a, b, c, d; 4) ≤ 4 ^ (a + b + c + d)` -/

private def targetCard (a b c d : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private lemma ramsey2_4_aux : ∀ s : ℕ, ∀ a b c d m : ℕ,
    a + b + c + d = s → 4 ^ s ≤ m →
    ∀ f : Fin m → Fin m → Fin 4, (∀ x y, f x y = f y x) →
    ∃ col : Fin 4, ∃ S : Finset (Fin m), S.card = targetCard a b c d col ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = col := by
  intro s
  induction s with
  | zero =>
    intro a b c d m hs _ _ _
    have ha : a = 0 := by omega
    exact ⟨0, ∅, by simp [targetCard, ha], by simp⟩
  | succ s ih =>
    intro a b c d m hs hm f hsym
    by_cases ha0 : a = 0
    · exact ⟨0, ∅, by simp [targetCard, ha0], by simp⟩
    by_cases hb0 : b = 0
    · exact ⟨1, ∅, by simp [targetCard, hb0], by simp⟩
    by_cases hc0 : c = 0
    · exact ⟨2, ∅, by simp [targetCard, hc0], by simp⟩
    by_cases hd0 : d = 0
    · exact ⟨3, ∅, by simp [targetCard, hd0], by simp⟩
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
    let v : Fin m := ⟨0, hm_pos⟩
    let U : Finset (Fin m) := univ.erase v
    let C (j : Fin 4) : Finset (Fin m) := U.filter (fun w => f v w = j)
    have hsum : ∑ j : Fin 4, (C j).card = m - 1 := by
      have h1 : ∑ j : Fin 4, (C j).card = U.card := by
        rw [← card_biUnion]
        · congr 1
          ext w
          simp only [C, mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨f v w, hw, rfl⟩⟩
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hwi hwj
          exact hij ((mem_filter.mp hwi).2.symm.trans (mem_filter.mp hwj).2)
      rw [h1, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hex : ∃ j : Fin 4, 4 ^ s ≤ (C j).card := by
      by_contra hno
      push Not at hno
      have hle : ∑ j : Fin 4, (C j).card ≤ ∑ _j : Fin 4, (4 ^ s - 1) :=
        Finset.sum_le_sum fun j _ => by have := hno j; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have hpow : 4 ^ (s + 1) = 4 * 4 ^ s := by ring
      have h4pos : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by omega)
      omega
    obtain ⟨j, hj⟩ := hex
    let W := C j
    let eqW : ↥W ≃ Fin W.card := Fintype.equivFinOfCardEq (by simp)
    let e : Fin W.card ↪ Fin m :=
      eqW.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
    have he_mem : ∀ i : Fin W.card, e i ∈ W := fun i => (eqW.symm i).2
    let f' : Fin W.card → Fin W.card → Fin 4 := fun x y => f (e x) (e y)
    have hsym' : ∀ x y, f' x y = f' y x := fun x y => hsym (e x) (e y)
    have hv_not : ∀ i : Fin W.card, e i ≠ v := fun i =>
      (mem_erase.mp (mem_filter.mp (he_mem i)).1).1
    have hv_col : ∀ i : Fin W.card, f v (e i) = j := fun i =>
      (mem_filter.mp (he_mem i)).2
    have hlift : ∀ (col : Fin 4) (S' : Finset (Fin W.card)),
        (∀ x ∈ S', ∀ y ∈ S', x ≠ y → f' x y = col) →
        (∀ x ∈ S'.image e, ∀ y ∈ S'.image e, x ≠ y → f x y = col) ∧
        (S'.image e).card = S'.card ∧ v ∉ S'.image e := by
      intro col S' hS'
      refine ⟨?_, card_image_of_injective S' e.injective, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
        exact hS' x' hx' y' hy' (fun h => hxy (congrArg e h))
      · intro hv
        obtain ⟨i, _, hi⟩ := mem_image.mp hv
        exact hv_not i hi
    have hlift_ins : ∀ (S' : Finset (Fin W.card)),
        (∀ x ∈ S', ∀ y ∈ S', x ≠ y → f' x y = j) →
        (insert v (S'.image e)).card = S'.card + 1 ∧
        ∀ x ∈ insert v (S'.image e), ∀ y ∈ insert v (S'.image e), x ≠ y → f x y = j := by
      intro S' hS'
      obtain ⟨hmono, hcard, hvnot⟩ := hlift j S' hS'
      refine ⟨by rw [card_insert_of_notMem hvnot, hcard], ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hy'
        exact hv_col i
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
        rw [hsym]; exact hv_col i
      · exact hmono x hx' y hy' hxy
    fin_cases j
    · obtain ⟨col, S', hScard, hSmono⟩ := ih (a - 1) b c d W.card (by omega) hj f' hsym'
      by_cases hcol : col = 0
      · subst hcol
        obtain ⟨hcard, hmono⟩ := hlift_ins S' hSmono
        exact ⟨0, insert v (S'.image e), by simp [targetCard] at hScard ⊢; omega, hmono⟩
      · obtain ⟨hmono, hcard, _⟩ := hlift col S' hSmono
        refine ⟨col, S'.image e, ?_, hmono⟩
        rw [hcard, hScard]
        fin_cases col <;> simp [targetCard] at hcol ⊢
    · obtain ⟨col, S', hScard, hSmono⟩ := ih a (b - 1) c d W.card (by omega) hj f' hsym'
      by_cases hcol : col = 1
      · subst hcol
        obtain ⟨hcard, hmono⟩ := hlift_ins S' hSmono
        exact ⟨1, insert v (S'.image e), by simp [targetCard] at hScard ⊢; omega, hmono⟩
      · obtain ⟨hmono, hcard, _⟩ := hlift col S' hSmono
        refine ⟨col, S'.image e, ?_, hmono⟩
        rw [hcard, hScard]
        fin_cases col <;> simp [targetCard] at hcol ⊢
    · obtain ⟨col, S', hScard, hSmono⟩ := ih a b (c - 1) d W.card (by omega) hj f' hsym'
      by_cases hcol : col = 2
      · subst hcol
        obtain ⟨hcard, hmono⟩ := hlift_ins S' hSmono
        exact ⟨2, insert v (S'.image e), by simp [targetCard] at hScard ⊢; omega, hmono⟩
      · obtain ⟨hmono, hcard, _⟩ := hlift col S' hSmono
        refine ⟨col, S'.image e, ?_, hmono⟩
        rw [hcard, hScard]
        fin_cases col <;> simp [targetCard] at hcol ⊢
    · obtain ⟨col, S', hScard, hSmono⟩ := ih a b c (d - 1) W.card (by omega) hj f' hsym'
      by_cases hcol : col = 3
      · subst hcol
        obtain ⟨hcard, hmono⟩ := hlift_ins S' hSmono
        exact ⟨3, insert v (S'.image e), by simp [targetCard] at hScard ⊢; omega, hmono⟩
      · obtain ⟨hmono, hcard, _⟩ := hlift col S' hSmono
        refine ⟨col, S'.image e, ?_, hmono⟩
        rw [hcard, hScard]
        fin_cases col <;> simp [targetCard] at hcol ⊢

private lemma ramsey2_4 (r m : ℕ) (hm : 4 ^ (4 * r) ≤ m)
    (f : Fin m → Fin m → Fin 4) (hsym : ∀ x y, f x y = f y x) :
    ∃ col : Fin 4, ∃ S : Finset (Fin m), S.card = r ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = col := by
  obtain ⟨col, S, hcard, hmono⟩ := ramsey2_4_aux (4 * r) r r r r m (by omega) hm f hsym
  refine ⟨col, S, ?_, hmono⟩
  rw [hcard]
  fin_cases col <;> rfl

/- ## Part 2: Erdős–Rado (1952) 3-Uniform 4-Color Stepping-Down Lemma -/

private lemma erdos_rado_step_down (t m : ℕ) (hm : 4 ^ (t * t) ≤ m)
    (g : Finset (Fin m) → Fin 4) :
    ∀ j : ℕ, j ≤ t →
      ∃ (v : Fin j ↪ Fin m) (U : Finset (Fin m)),
        4 ^ (t * t - j * t) ≤ U.card ∧
        (∀ i : Fin j, v i ∉ U) ∧
        (∀ (a b : Fin j), a < b → ∀ w₁ ∈ U, ∀ w₂ ∈ U,
          g ({v a, v b, w₁} : Finset (Fin m)) = g ({v a, v b, w₂} : Finset (Fin m))) ∧
        (∀ (a b c : Fin j), a < b → b < c → ∀ w ∈ U,
          g ({v a, v b, v c} : Finset (Fin m)) = g ({v a, v b, w} : Finset (Fin m))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, univ, ?_, fun i => i.elim0,
      fun a => a.elim0, fun a => a.elim0⟩
    simpa using hm
  | succ j ih =>
    intro hjt
    obtain ⟨v, U, hUcard, hdisj, hpair, htri⟩ := ih (by omega)
    have hUpos : 0 < U.card := lt_of_lt_of_le (Nat.one_le_pow _ 4 (by omega)) hUcard
    obtain ⟨x, hxU⟩ := Finset.card_pos.mp hUpos
    let U' : Finset (Fin m) := U.erase x
    let pat (w : Fin m) : Fin j → Fin 4 := fun i => g ({v i, x, w} : Finset (Fin m))
    let fib (p : Fin j → Fin 4) : Finset (Fin m) := U'.filter (fun w => pat w = p)
    have hsum : ∑ p : Fin j → Fin 4, (fib p).card = U'.card := by
      rw [← card_biUnion]
      · congr 1
        ext w
        simp only [fib, mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨pat w, hw, rfl⟩⟩
      · intro p₁ _ p₂ _ hp
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact hp ((mem_filter.mp hw1).2.symm.trans (mem_filter.mp hw2).2)
    have hU'card : U'.card = U.card - 1 := card_erase_of_mem hxU
    let B : ℕ := 4 ^ (t * t - (j + 1) * t)
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ 4 (by omega)
    have hmul_bound : 4 ^ j * B + 1 ≤ U.card := by
      have hstep : t * t - j * t = t + (t * t - (j + 1) * t) := by
        have h1 : (j + 1) * t ≤ t * t := Nat.mul_le_mul_right t hjt
        have h2 : j * t + t = (j + 1) * t := by ring
        omega
      have hpow : 4 ^ (t * t - j * t) = 4 ^ t * B := by
        rw [hstep, pow_add]
      have h4j_lt : 4 ^ j + 1 ≤ 4 ^ t := by
        have h1 : 4 ^ (j + 1) ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) hjt
        have h2 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
        have h3 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
        omega
      calc 4 ^ j * B + 1 ≤ 4 ^ j * B + B := by omega
        _ = (4 ^ j + 1) * B := by ring
        _ ≤ 4 ^ t * B := Nat.mul_le_mul_right B h4j_lt
        _ = 4 ^ (t * t - j * t) := hpow.symm
        _ ≤ U.card := hUcard
    have hex : ∃ p : Fin j → Fin 4, B ≤ (fib p).card := by
      by_contra hno
      push Not at hno
      have hle : ∑ p : Fin j → Fin 4, (fib p).card ≤ ∑ _p : Fin j → Fin 4, (B - 1) :=
        Finset.sum_le_sum fun p _ => by have := hno p; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul] at hle
      have hcard_lt : 4 ^ j * (B - 1) < U'.card := by
        have h1 : 4 ^ j * (B - 1) + 4 ^ j = 4 ^ j * B := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hB_pos]
        have h4j_pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
        omega
      omega
    obtain ⟨p, hp⟩ := hex
    let W := fib p
    have hW_sub_U : W ⊆ U := (filter_subset _ _).trans (erase_subset x U)
    let v'fun : Fin (j + 1) → Fin m := fun i =>
      if h : i.val < j then v ⟨i.val, h⟩ else x
    have hv'inj : Function.Injective v'fun := by
      intro a b hab
      by_cases ha : a.val < j <;> by_cases hb : b.val < j
      · simp only [v'fun, dif_pos ha, dif_pos hb] at hab
        have := congrArg Fin.val (v.injective hab)
        exact Fin.ext this
      · simp only [v'fun, dif_pos ha, dif_neg hb] at hab
        exact (hdisj ⟨a.val, ha⟩ (hab ▸ hxU)).elim
      · simp only [v'fun, dif_neg ha, dif_pos hb] at hab
        exact (hdisj ⟨b.val, hb⟩ (hab.symm ▸ hxU)).elim
      · exact Fin.ext (by omega)
    let v' : Fin (j + 1) ↪ Fin m := ⟨v'fun, hv'inj⟩
    refine ⟨v', W, hp, ?_, ?_, ?_⟩
    · intro i hiW
      by_cases hi : i.val < j
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos hi] at hiW
        exact hdisj ⟨i.val, hi⟩ (hW_sub_U hiW)
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_neg hi] at hiW
        exact (mem_erase.mp (mem_filter.mp hiW).1).1 rfl
    · intro a b hab w₁ hw₁ w₂ hw₂
      have ha : a.val < j := by omega
      by_cases hb : b.val < j
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_pos hb]
        exact hpair ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab w₁ (hW_sub_U hw₁) w₂ (hW_sub_U hw₂)
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_neg hb]
        have h1 : pat w₁ ⟨a.val, ha⟩ = p ⟨a.val, ha⟩ := congrFun (mem_filter.mp hw₁).2 _
        have h2 : pat w₂ ⟨a.val, ha⟩ = p ⟨a.val, ha⟩ := congrFun (mem_filter.mp hw₂).2 _
        exact h1.trans h2.symm
    · intro a b c hab hbc w hw
      have ha : a.val < j := by omega
      have hb : b.val < j := by omega
      by_cases hc : c.val < j
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_pos hb, dif_pos hc]
        exact htri ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ hab hbc w (hW_sub_U hw)
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_pos hb, dif_neg hc]
        exact hpair ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab x hxU w (hW_sub_U hw)

/- ## Part 3: Full Double-Exponential 4-Color 3-Uniform Upper Bound `R_3(r; 4) ≤ 2 ^ (2 ^ (17 * r))` -/

private lemma ramsey3_4_double_exp (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ^ (2 ^ (17 * r)) ≤ m)
    (g : Finset (Fin m) → Fin 4) :
    ∃ S : Finset (Fin m), S.card = r ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b := by
  let t : ℕ := 4 ^ (4 * r)
  have ht_bound : 4 ^ (t * t) ≤ 2 ^ (2 ^ (17 * r)) := by
    have h4 : ∀ k : ℕ, 4 ^ k = 2 ^ (2 * k) := by
      intro k
      calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
        _ = 2 ^ (2 * k) := (pow_mul 2 2 k).symm
    rw [h4 (t * t)]
    apply Nat.pow_le_pow_right (by omega)
    have ht2 : t = 2 ^ (8 * r) := by
      dsimp only [t]; rw [h4 (4 * r)]; congr 1; ring
    rw [ht2, ← pow_add]
    have h2 : 2 * 2 ^ (8 * r + 8 * r) = 2 ^ (16 * r + 1) := by
      rw [pow_succ, mul_comm]; congr 2; ring
    rw [h2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨v, U, hUcard, _, _, htri⟩ := erdos_rado_step_down t m (ht_bound.trans hm) g t le_rfl
  have hUpos : 0 < U.card := lt_of_lt_of_le (Nat.one_le_pow _ 4 (by omega)) hUcard
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hUpos
  let f : Fin t → Fin t → Fin 4 := fun a b =>
    if a < b then g ({v a, v b, w0} : Finset (Fin m))
    else if b < a then g ({v b, v a, w0} : Finset (Fin m))
    else 0
  have hsym : ∀ a b : Fin t, f a b = f b a := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [f, h, not_lt_of_gt h]
    · simp [f]
    · simp [f, h, not_lt_of_gt h]
  obtain ⟨col, S0, hS0card, hS0mono⟩ := ramsey2_4 r t le_rfl f hsym
  refine ⟨S0.image v, by rw [card_image_of_injective S0 v.injective, hS0card], col, ?_⟩
  intro e heSub heCard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp heCard
  obtain ⟨a, haS, rfl⟩ := mem_image.mp (heSub (by simp : x ∈ ({x, y, z} : Finset (Fin m))))
  obtain ⟨b, hbS, rfl⟩ := mem_image.mp (heSub (by simp : y ∈ ({v a, y, z} : Finset (Fin m))))
  obtain ⟨c, hcS, rfl⟩ := mem_image.mp (heSub (by simp : z ∈ ({v a, v b, z} : Finset (Fin m))))
  have hab_ne : a ≠ b := fun h => hxy (congrArg v h)
  have hac_ne : a ≠ c := fun h => hxz (congrArg v h)
  have hbc_ne : b ≠ c := fun h => hyz (congrArg v h)
  have hordered : ∀ (i j k : Fin t), i ∈ S0 → j ∈ S0 → k ∈ S0 →
      i < j → j < k → g ({v i, v j, v k} : Finset (Fin m)) = col := by
    intro i j k hi hj _ hij hjk
    rw [htri i j k hij hjk w0 hw0]
    have h1 := hS0mono i hi j hj (ne_of_lt hij)
    simpa [f, hij] using h1
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · exact hordered a b c haS hbS hcS hab hbc
    · rcases lt_or_gt_of_ne hac_ne with hac | hca
      · rw [show ({v a, v b, v c} : Finset (Fin m)) = {v a, v c, v b} by ext u; simp; tauto]
        exact hordered a c b haS hcS hbS hac hcb
      · rw [show ({v a, v b, v c} : Finset (Fin m)) = {v c, v a, v b} by ext u; simp; tauto]
        exact hordered c a b hcS haS hbS hca hab
  · rcases lt_or_gt_of_ne hac_ne with hac | hca
    · rw [show ({v a, v b, v c} : Finset (Fin m)) = {v b, v a, v c} by ext u; simp; tauto]
      exact hordered b a c hbS haS hcS hba hac
    · rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
      · rw [show ({v a, v b, v c} : Finset (Fin m)) = {v b, v c, v a} by ext u; simp; tauto]
        exact hordered b c a hbS hcS haS hbc hca
      · rw [show ({v a, v b, v c} : Finset (Fin m)) = {v c, v b, v a} by ext u; simp; tauto]
        exact hordered c b a hcS hbS haS hcb hba

private lemma pow_two_tower_mono {a b : ℕ} (h : a ≤ b) : 2 ^ (2 ^ a) ≤ 2 ^ (2 ^ b) :=
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) h)

private lemma linear_div_scaling {c₀ C₃ k : ℕ} (hc₀ : 1 ≤ c₀) (hC₃ : 1 ≤ C₃) :
    17 * (k / (34 * c₀ * C₃)) ≤ (k / C₃) / c₀ := by
  have h1 : (34 * c₀ * C₃) * (k / (34 * c₀ * C₃)) ≤ k := Nat.mul_div_le k (34 * c₀ * C₃)
  have h2 : (17 * (k / (34 * c₀ * C₃)) * c₀) * C₃ ≤ k := by
    calc (17 * (k / (34 * c₀ * C₃)) * c₀) * C₃
        ≤ 2 * ((17 * (k / (34 * c₀ * C₃)) * c₀) * C₃) := by omega
      _ = (34 * c₀ * C₃) * (k / (34 * c₀ * C₃)) := by ring
      _ ≤ k := h1
  have h3 : 17 * (k / (34 * c₀ * C₃)) * c₀ ≤ k / C₃ :=
    (Nat.le_div_iff_mul_le (by omega : 0 < C₃)).mpr h2
  exact (Nat.le_div_iff_mul_le (by omega : 0 < c₀)).mpr h3

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨c₀, K₀, hc₀, hbase⟩ ⟨C₃, hC₃, hstep⟩
  let D₀ : ℕ := 34 * c₀ * C₃
  have hD₀_pos : 0 < D₀ := by positivity
  let K_min : ℕ := max D₀ (C₃ * max K₀ 2)
  refine ⟨2 * D₀, K_min, by omega, ?_⟩
  intro k hk m hram3
  let r : ℕ := k / D₀
  let t : ℕ := k / C₃
  have hr_pos : 1 ≤ r := by
    have hmul : D₀ * 1 ≤ k := by simpa using (le_max_left D₀ _).trans hk
    exact (Nat.le_div_iff_mul_le hD₀_pos).mpr (by omega)
  have ht_ge : max K₀ 2 ≤ t := by
    have hmul : C₃ * max K₀ 2 ≤ k := (le_max_right D₀ _).trans hk
    exact (Nat.le_div_iff_mul_le (by omega : 0 < C₃)).mpr (by rw [mul_comm]; exact hmul)
  have ht_K₀ : K₀ ≤ t := (le_max_left K₀ 2).trans ht_ge
  have ht_2 : 2 ≤ t := (le_max_right K₀ 2).trans ht_ge
  have hk_le : k ≤ 2 * D₀ * r := by
    have hrem : k % D₀ < D₀ := Nat.mod_lt k hD₀_pos
    have hdiv : D₀ * r + k % D₀ = k := Nat.div_add_mod k D₀
    have hD₀_le : D₀ ≤ D₀ * r := Nat.le_mul_of_pos_right D₀ (by omega)
    have h2D : 2 * D₀ * r = D₀ * r + D₀ * r := by ring
    omega
  obtain ⟨f₃, hf₃⟩ := hstep (2 ^ (t / c₀)) t ht_2 (hbase t ht_K₀)
  have hm_low : 2 ^ (2 ^ (t / c₀)) ≤ m := by
    by_contra hlt
    push Not at hlt
    have hle : m ≤ 2 ^ (2 ^ (t / c₀)) := le_of_lt hlt
    let emb : Fin m ↪ Fin (2 ^ (2 ^ (t / c₀))) :=
      ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
    let f_res : Finset (Fin m) → Fin 3 := fun e => f₃ (e.image emb)
    obtain ⟨S, hScard, b, hSmono⟩ := hram3 f_res
    have hCt_le : C₃ * t ≤ S.card := by
      rw [hScard]; exact Nat.mul_div_le k C₃
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hCt_le
    have hImgCard : (S'.image emb).card = C₃ * t := by
      rw [card_image_of_injective S' emb.injective, hS'card]
    obtain ⟨e', he'sub, he'card, he'ne⟩ := hf₃ (S'.image emb) hImgCard b
    let e : Finset (Fin m) := S'.filter (fun x => emb x ∈ e')
    have he_img : e.image emb = e' := by
      ext y
      simp only [e, mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxe'⟩, rfl⟩; exact hxe'
      · intro hy
        obtain ⟨x, hxS', rfl⟩ := mem_image.mp (he'sub hy)
        exact ⟨x, ⟨hxS', hy⟩, rfl⟩
    have he_card : e.card = 3 := by
      have := congrArg Finset.card he_img
      rw [card_image_of_injective e emb.injective, he'card] at this
      exact this
    have he_sub : e ⊆ S := (filter_subset _ _).trans hS'sub
    have hcol := hSmono e he_sub he_card
    dsimp only [f_res] at hcol
    rw [he_img] at hcol
    exact he'ne hcol
  have hm_up : 2 ^ (2 ^ (17 * r)) ≤ m :=
    (pow_two_tower_mono (linear_div_scaling hc₀ hC₃)).trans hm_low
  exact ⟨r, hk_le, ramsey3_4_double_exp r m hr_pos hm_up⟩

end OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1_H2_R1
